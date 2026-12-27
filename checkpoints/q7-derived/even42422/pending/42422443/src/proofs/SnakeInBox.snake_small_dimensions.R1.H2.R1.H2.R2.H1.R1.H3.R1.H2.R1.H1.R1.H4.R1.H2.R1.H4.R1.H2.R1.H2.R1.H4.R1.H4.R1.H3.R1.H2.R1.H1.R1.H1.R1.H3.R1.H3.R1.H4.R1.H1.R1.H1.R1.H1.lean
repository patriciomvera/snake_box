import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s30473 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 109962102112272) (lf 747687704002871332) (lf 155655)) (node (lf 57728185999369) (lf 900822184887795728) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717255) (lf 1008926174976098350) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 127550328922120) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 107213659013160) (lf 8560118005998136262698) (lf 1171471)) (node (lf 1089973376620322978) (lf 9150341751067296202780) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134155184283858) (lf 9150449851752004452406) (lf 134155184283858) (lf 134155184283858)) (node (lf 14020102025499227422780) (lf 1004406083345154104) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12349341844) (lf 927847087293972544) (lf 8117459208518689669180) (lf 12349341844)) (node (lf 16711622825) (lf 6862972514117985091624) (lf 16711622825) (lf 16711622825)) (node (lf 123160135155924) (lf 7896161332227578953792) (lf 123160135155924) (lf 123160135155924)) (node (lf 3522847) (lf 11006148616) (lf 3522847) (lf 3522847))) (node (node (lf 2214830097) (lf 123159933640794) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 927833890537193512) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751456828358694338600) (lf 1117010363385823308) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359063) (lf 8560117989505461846028) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 10939760656) (lf 8560118002699601379364) (lf 1597587)) (node (lf 11745452171) (lf 963880277192015888) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418185) (lf 123157785034804) (lf 62127843418185) (lf 62127843418185)) (node (lf 16645005524) (lf 1004392886789505044) (lf 16645005524) (lf 16645005524))) (node (node (lf 5435957257) (lf 1116988376039227438) (lf 828760193877082162) (lf 5435957257)) (node (lf 64325524332597) (lf 954848888547082268) (lf 64325524332597) (lf 64325524332597)) (node (lf 999917328870719638) (lf 1008923976489680950) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056431) (lf 1044940129527726140) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 927851487487967304) (lf 134153707094086) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 963862685005807656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 141302345474209) (lf 1080969472007602240) (lf 141302345474209) (lf 141302345474209)) (node (lf 3244337) (lf 828760191729549320) (lf 3244337) (lf 3244337))) (node (node (lf 1466531) (lf 85767007469584) (lf 1466531) (lf 1466531)) (node (lf 8486466154191170060422) (lf 837765192095268910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621220008) (lf 1008923978100293710) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3514795) (lf 7748524300655548481548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 927848736091652124) (lf 7748542328248197529636) (lf 11208351879)) (node (lf 96218744414351) (lf 123159127375888) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 1080973869248479284) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077785) (lf 12819136548) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7748434236364146507923) (lf 131952334995508) (lf 9002947954557074407474) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 7822284264148849655836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 900822188377571386) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018081) (lf 14967079004) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682637) (lf 119859854393420) (lf 16375513176) (lf 121506840682637)) (node (lf 11658900736126696718364) (lf 8043618178033072422952) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1892515) (lf 8855392028460266979400) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 13288128520) (lf 3506491) (lf 3506491))) (node (node (lf 96218610196615) (lf 1080956277062172688) (lf 96218610196615) (lf 96218610196615)) (node (lf 127557309112518) (lf 8855274920576303972398) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449960527) (lf 1117015867118256212) (lf 7449960527) (lf 7449960527)) (node (lf 3449251) (lf 8560027921910960783380) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11476770955) (lf 864783498371137576) (lf 7453331373773036159014) (lf 11476770955)) (node (lf 7583637521) (lf 136354475212816) (lf 7583637521) (lf 7583637521)) (node (lf 8929206034056095482002) (lf 1117009263874179124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284664) (lf 122606687289382) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237139) (lf 107214598537270) (lf 127555697705016) (lf 1237139)) (node (lf 35737953558569) (lf 85770229088284) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 7822320312737077985344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 738667307118723080) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614215221262) (lf 113262784905294) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 7896107275837910876200) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 1117002667073142856) (lf 15638257863) (lf 15638257863)) (node (lf 3293515) (lf 7674512144379207122956) (lf 3293515) (lf 3293515))) (node (node (lf 57727112241189) (lf 105557411659792) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 900815591307804718) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192074449) (lf 105015306608690) (lf 132507192074449) (lf 132507192074449)) (node (lf 3506559) (lf 9002857866071852417044) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1138821) (lf 113260637044752) (lf 6936777502612443775012) (lf 1138821)) (node (lf 128105521160357) (lf 1080966172666970128) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297862) (lf 9150666020136072118318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 1004392886252634124) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 864786796906020910) (lf 111062083518506) (lf 11745222795)) (node (lf 33538930286643) (lf 7084333436405832597532) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098999269653364884) (lf 1008916279908171830) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1056879) (lf 101161445818424) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 981890282822516800) (lf 8560226102284798001212) (lf 6107389979)) (node (lf 33539064487963) (lf 7822203205952626606120) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510666338460) (lf 9150539929242110165056) (lf 121510666338460) (lf 121510666338460)) (node (lf 3260709) (lf 1044925280483049480) (lf 3260709) (lf 3260709))) (node (node (lf 12953329821) (lf 131956429316208) (lf 12953329821) (lf 12953329821)) (node (lf 118211393167559) (lf 1008923975550156840) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404841) (lf 1117012562409111628) (lf 132506789404841) (lf 132506789404841)) (node (lf 3539287) (lf 7674692288364302270476) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2483101701) (lf 783715955829489692) (lf 846766895805202468) (lf 2483101701)) (node (lf 102816082649227) (lf 1117002666804314128) (lf 102816082649227) (lf 102816082649227)) (node (lf 12396716465226540187664) (lf 900825483422728244) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986667575) (lf 12819005460) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 107214597963828) (lf 7674692309255023198258) (lf 5570207763)) (node (lf 33538661720085) (lf 85770228891676) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106603593) (lf 7822284280641524072506) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023647) (lf 14966898758) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 981894683016511560) (lf 120959835799626) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 1116985074618105896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397716005126304) (lf 963880277192048712) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227955) (lf 1098976173398310920) (lf 3227955) (lf 3227955))) (node (node (lf 10773348921001831055364) (lf 783718697226534928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874311) (lf 954858784151732270) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056427) (lf 1008926177123582030) (lf 2056427) (lf 2056427)) (node (lf 3178857) (lf 8117477196528920117260) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13356032135) (lf 981891931620196380) (lf 9002947946860493013028) (lf 13356032135)) (node (lf 1071961176664260774) (lf 123159530078224) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 15033008180) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445950943288) (lf 1004413778584485924) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981059645083369476) (lf 10939760692) (lf 9003056040948131495986) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 9150449837458353291292) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 102262903504954) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248821441) (lf 16376127604) (lf 17248821441) (lf 17248821441))) (node (node (lf 121508719730837) (lf 131954482479180) (lf 8117504250012521594950) (lf 121508719730837)) (node (lf 12953559197) (lf 837761897989619752) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 1008923977697640520) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 720904) (lf 3375425) (lf 3375425))) (node (node (lf 100617059360903) (lf 819750793317302288) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 7896071250339426730030) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 8855419057754612645974) (lf 16175194343) (lf 16175194343)) (node (lf 3219847) (lf 97866467393556) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476885643) (lf 107213658619944) (lf 108862791794726) (lf 11476885643)) (node (lf 1369155863667130384) (lf 136347764326416) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 48933972369429) (lf 1117012562409111604) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 11409285162) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 102265520750650) (lf 9002947957855609290808) (lf 12282159251)) (node (lf 66524816023605) (lf 1008922875233206300) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 8855337980866691924032) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457297) (lf 9395339272) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 123159530987604) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151800) (lf 9150485872852442087464) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 123159127375948) (lf 16577781959) (lf 16577781959)) (node (lf 3359055) (lf 7305649320498383061004) (lf 3359055) (lf 3359055))) (node (node (lf 31338833174537) (lf 15032811536) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688525) (lf 1080959575597350958) (lf 51132458688525) (lf 51132458688525)) (node (lf 141303419314385) (lf 122606552645640) (lf 141303419314385) (lf 141303419314385)) (node (lf 92369915805712) (lf 120956211920916) (lf 92369915805712) (lf 92369915805712))))) (node (node (node (node (lf 1138823) (lf 119857706909712) (lf 7748434241857140441124) (lf 1138823)) (node (lf 1044936279962468516) (lf 963875879145439248) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092016033906830) (lf 954863182198259764) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727329169461) (lf 12818939916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892968591) (lf 107214061273134) (lf 134151828045866) (lf 13892968591)) (node (lf 33538661834789) (lf 7895990175650529263644) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426915254355) (lf 123157516746806) (lf 65426915254355) (lf 65426915254355)) (node (lf 974943) (lf 12819333180) (lf 974943) (lf 974943))) (node (node (lf 14698127515) (lf 1080969474624847936) (lf 8560280145480326545468) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 783718702461075496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 8855401031261475225664) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 846767993437601800) (lf 3211559) (lf 3211559))) (node (node (lf 15101075617) (lf 1117024662070427760) (lf 15101075617) (lf 15101075617)) (node (lf 118210990497927) (lf 9150566937645734903848) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803273) (lf 1117024657037197388) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293529) (lf 114358605185036) (lf 3293529) (lf 3293529)))) (node (node (node (lf 10000375941) (lf 837759151358033948) (lf 108862657576996) (lf 10000375941)) (node (lf 1400973) (lf 119852807847952) (lf 1400973) (lf 1400973)) (node (lf 132506252353737) (lf 123158187737140) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130743) (lf 1044940126843371540) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 109964249595956) (lf 108863597101106) (lf 10403094675)) (node (lf 93089501971846011145191444) (lf 7084387479601361141788) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549287205854937160) (lf 8855301948771138011194) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9445859000902036996286) (lf 13959422032) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86322065875085) (lf 1117002671837872200) (lf 120960238452816) (lf 86322065875085)) (node (lf 68723839311931) (lf 819747496258879528) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 1117002666804346952) (lf 942181) (lf 942181)) (node (lf 3359031) (lf 101160975794184) (lf 3359031) (lf 3359031))) (node (node (lf 92370051022980) (lf 864783491727163408) (lf 92370051022980) (lf 92370051022980)) (node (lf 57729259986953) (lf 95665833541678) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 1080987069696573518) (lf 16846250187) (lf 16846250187)) (node (lf 3285391) (lf 9003001976861882023948) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605864921497911300) (lf 89620667662364) (lf 8560280132286187012132) (lf 79791760605864921497911300)) (node (lf 4362461225) (lf 981902372551442448) (lf 4362461225) (lf 4362461225)) (node (lf 120410819158163) (lf 954876376337989684) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775554745) (lf 1099000915631702052) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537312389) (lf 878307492667850806) (lf 8560136028093227171896) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 7822320292945868685340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 9150539925943575281722) (lf 138003407855819) (lf 138003407855819)) (node (lf 3219847) (lf 108858027212870) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939732) (lf 963883583041880142) (lf 990906273405534288) (lf 8117414157133615939732)) (node (lf 516151) (lf 7896071247040891846696) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 8855419050058031251528) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 114355115524104) (lf 3522881) (lf 3522881))) (node (node (lf 8486322024707362447522) (lf 95662612267024) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291233317385788735498) (lf 864786794288775214) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 1117015867252473942) (lf 16040943791) (lf 16040943791)) (node (lf 3441021) (lf 801722103438393364) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155085) (lf 981877088682983464) (lf 11140792358) (lf 1155085)) (node (lf 30240126951443) (lf 6862945485923151052828) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327672078421) (lf 1117024657037197364) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315739) (lf 1004406082942500914) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 981891933633462330) (lf 108864268189756) (lf 14429905047)) (node (lf 12953526455) (lf 8043744272225569259548) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556749) (lf 963875879145537600) (lf 68725718556749) (lf 68725718556749)) (node (lf 3440925) (lf 738671705165299720) (lf 3440925) (lf 3440925))) (node (node (lf 1564827) (lf 981902377450422358) (lf 1564827) (lf 1564827)) (node (lf 581699) (lf 963862685006004264) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 963886874261880908) (lf 1908841) (lf 1908841)) (node (lf 3490127) (lf 747674509863337996) (lf 3490127) (lf 3490127))) (node (node (lf 2751766537) (lf 864791188308672528) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929465358) (lf 1008919577906233390) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 122608163454984) (lf 7852679219) (lf 7852679219)) (node (lf 10939170832) (lf 8117504222524730900500) (lf 10939170832) (lf 10939170832))))) (node (node (node (node (lf 1204363) (lf 131952334995472) (lf 9002812838871671652388) (lf 1204363)) (node (lf 10994520702000933650442) (lf 105561438289936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535523155985) (lf 864793387331960884) (lf 44535523155985) (lf 44535523155985)) (node (lf 136355885498580) (lf 1004411577950584844) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1140957193) (lf 123156980588590) (lf 101167015591986) (lf 1140957193)) (node (lf 64324987412517) (lf 837755296490618908) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 1008919578443104310) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 1004418178241675324) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 107215269625920) (lf 114362497499206) (lf 14698111115)) (node (lf 138001394393243) (lf 900812289283096616) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827031) (lf 1080987068757049408) (lf 1827031) (lf 1827031)) (node (lf 3244331) (lf 1044926379994693640) (lf 3244331) (lf 3244331))) (node (node (lf 417827) (lf 85765396856848) (lf 417827) (lf 417827)) (node (lf 127007486173319) (lf 123156577615912) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465800) (lf 8043735292514105196622) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473755) (lf 127552744914956) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 900827138327379996) (lf 11006574628) (lf 1105927)) (node (lf 1548429) (lf 8322121744) (lf 1548429) (lf 1548429)) (node (lf 131956429430990) (lf 109956263641140) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577781943) (lf 1004396186398179364) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 116561319460916) (lf 134152364916786) (lf 14161207443)) (node (lf 31339772796951) (lf 9150422815860589019164) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 7822320309438543102010) (lf 1794139) (lf 1794139)) (node (lf 8658067521) (lf 14966997074) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730843) (lf 116561319460940) (lf 120960372670546) (lf 121508719730843)) (node (lf 35738221977629) (lf 819747499480105000) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 8855365006862502707272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522871) (lf 936852081955274760) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952419553314) (lf 954855485616750608) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745161) (lf 1008906383766503470) (lf 57730333745161) (lf 57730333745161)) (node (lf 1966314) (lf 1080977168588996686) (lf 1966314) (lf 1966314)) (node (lf 3252619) (lf 6936714443421567451156) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5033271307) (lf 92369915904040) (lf 9002812839971183280166) (lf 5033271307)) (node (lf 7583834159) (lf 117656066375696) (lf 7583834159) (lf 7583834159)) (node (lf 8929206034056162730178) (lf 1117005965339246644) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641238713) (lf 12819152934) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 954848892909928580) (lf 981891933365026870) (lf 114361557975096) (lf 954848892909928580)) (node (lf 1515577) (lf 8855337961075482624028) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 123157785575482) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 1099000918181838922) (lf 3350935) (lf 3350935))) (node (node (lf 270363) (lf 1080977171206242382) (lf 9003002015344788996178) (lf 270363)) (node (lf 1564855) (lf 864783495753891880) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 1117015866312949832) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 127550328864776) (lf 3342663) (lf 3342663))) (node (node (lf 1384489) (lf 1080959575597105168) (lf 1384489) (lf 1384489)) (node (lf 129207314768011) (lf 8043681231726390607918) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974385) (lf 1080987070501879898) (lf 1974385) (lf 1974385)) (node (lf 3359103) (lf 9002839851673342902292) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9887797112474035109892) (lf 1080971124227833896) (lf 8560226090190170095654) (lf 9887797112474035109892)) (node (lf 133603213631667) (lf 7822176177757792567324) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206611) (lf 7822284278442500816950) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846119099) (lf 1004411580500721714) (lf 16846119099) (lf 16846119099))) (node (node (lf 10738647188) (lf 107214866972730) (lf 12617187388) (lf 10738647188)) (node (lf 16711622839) (lf 1080949680798302236) (lf 16711622839) (lf 16711622839)) (node (lf 123709890978005) (lf 1116998268757835840) (lf 123709890978005) (lf 123709890978005)) (node (lf 3359007) (lf 747687700647411720) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 1080981571400237142) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 1116985074618302504) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 1117009263874179148) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162451) (lf 7305712370893166362636) (lf 3162451) (lf 3162451))) (node (node (lf 57727112224777) (lf 123157516566544) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858300559) (lf 9150539919346505515054) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 108858027065352) (lf 16443662547) (lf 16443662547)) (node (lf 102265520603152) (lf 6789149506826970382372) (lf 102265520603152) (lf 102265520603152)))))) (node (node (node (node (node (lf 155659) (lf 109964249595920) (lf 8560036937906308562980) (lf 155659)) (node (lf 101716168335525) (lf 102259682131984) (lf 101716168335525) (lf 101716168335525)) (node (lf 113813078204559) (lf 1080987067549089838) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 134153237331976) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 95668450787374) (lf 7674692304856976687146) (lf 3154255887)) (node (lf 1089971177395601554) (lf 756690507627036700) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120960574963860) (lf 864791192335286326) (lf 120960574963860) (lf 120960574963860)) (node (lf 14020088513050675216444) (lf 12819300408) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269787) (lf 927848738507571264) (lf 7674755365147364638780) (lf 1269787)) (node (lf 1116998273120780456) (lf 7084333443002902364200) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1008927827197329564) (lf 8043735284817523802176) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3178789) (lf 936838887815544840) (lf 3178789) (lf 3178789))) (node (node (lf 4362346525) (lf 1117012567442522202) (lf 4362346525) (lf 4362346525)) (node (lf 98530627489893313900199942) (lf 8855392010868080934952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 117656066375756) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408215) (lf 9002839847275296391180) (lf 3408215) (lf 3408215)))) (node (node (node (lf 7158066364012550996100) (lf 13087244304) (lf 9002839860469435924516) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 981894675969933328) (lf 15772016811) (lf 15772016811)) (node (lf 44535388905489) (lf 1080966172666970164) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023543) (lf 1004400583371014164) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 1116999921649516590) (lf 8560118010396182773810) (lf 5436088337)) (node (lf 31339638464533) (lf 123155771719708) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553951382) (lf 9150548930943806783542) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056415) (lf 1099000917242314812) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 954873085252239432) (lf 114362765934666) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 981877083783725096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564942032) (lf 1116998269026631744) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326257) (lf 11945787400) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 954848888546885648) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 864786790262145070) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 8855401038958056620110) (lf 1925227) (lf 1925227)) (node (lf 3162467) (lf 891789697939456012) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 954870333855924252) (lf 8560199067492894195748) (lf 13355835527)) (node (lf 131403384971431) (lf 1117005965339246608) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020456222141603906) (lf 1117002666804314164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306077753) (lf 11006631972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1220629) (lf 131954482479156) (lf 9002956961756329164850) (lf 1220629)) (node (lf 101717107957927) (lf 7896071240443822080028) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 954865381221695546) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018049) (lf 15570821224) (lf 17249018049) (lf 17249018049))) (node (node (lf 121508719763613) (lf 15033720908) (lf 127558113624156) (lf 121508719763613)) (node (lf 12953559227) (lf 1008908582387138600) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 9150539933640156676168) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 13556596744) (lf 3522875) (lf 3522875))) (node (node (lf 127005338443943) (lf 1116985074618007568) (lf 127005338443943) (lf 127005338443943)) (node (lf 15570903238) (lf 7379562416274619760686) (lf 15570903238) (lf 15570903238)) (node (lf 7449927759) (lf 123159530405972) (lf 7449927759) (lf 7449927759)) (node (lf 3506553) (lf 9002749779680795328532) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13624254603) (lf 878307491728326696) (lf 8117414160427787976742) (lf 13624254603)) (node (lf 7583834129) (lf 15033401360) (lf 7583834129) (lf 7583834129)) (node (lf 1744981) (lf 116556554731572) (lf 1744981) (lf 1744981)) (node (lf 1121531563521933496) (lf 1099000915765919782) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1237127) (lf 864793393975787578) (lf 134152767569976) (lf 1237127)) (node (lf 66524816023607) (lf 7896134290838605381660) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 7896107289032050409536) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 801717702841434120) (lf 3195149) (lf 3195149))) (node (node (lf 1319067) (lf 963886881576763476) (lf 1319067) (lf 1319067)) (node (lf 106115557171361) (lf 8043681228427855724584) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257831) (lf 954876376337989708) (lf 15638257831) (lf 15638257831)) (node (lf 3342667) (lf 8117234002149041668108) (lf 3342667) (lf 3342667))) (node (node (lf 3825541159) (lf 109955995041808) (lf 3825541159) (lf 3825541159)) (node (lf 8634058124478159274122) (lf 954858784151928878) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 105015977697340) (lf 17248952553) (lf 17248952553)) (node (lf 3539327) (lf 108861583835156) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204357) (lf 113262784528400) (lf 97867541135396) (lf 1204357)) (node (lf 101166412513444) (lf 900825483422728208) (lf 101166412513444) (lf 101166412513444)) (node (lf 8191291231262545068174) (lf 1080959576402952238) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727597867093) (lf 1004393985764278284) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 878307492130979886) (lf 114360618450986) (lf 13892706443)) (node (lf 31339638579237) (lf 7379481341585722294300) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184283796) (lf 8855337975369133785142) (lf 134155184283796) (lf 134155184283796)) (node (lf 1056863) (lf 1044936275599810616) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 981891934036115520) (lf 9002947960054632546364) (lf 10537361555)) (node (lf 94902964506261946789871642) (lf 1008901985317273640) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123160135106716) (lf 954868682440998976) (lf 123160135106716) (lf 123160135106716)) (node (lf 3309861) (lf 1098968476816801800) (lf 3309861) (lf 3309861))) (node (node (lf 15100813469) (lf 136354475827320) (lf 15100813469) (lf 15100813469)) (node (lf 127007486189767) (lf 8855401018067335692328) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 131956428636236) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178841) (lf 8117414146134136815628) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409392645) (lf 89620667072540) (lf 8117414159328276348964) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 109959484866576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573321) (lf 105558217064500) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130803) (lf 9932890132) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422773267) (lf 102265520603188) (lf 846774592386596914) (lf 3422773267)) (node (lf 64325524299813) (lf 7084369465202851627036) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426882133) (lf 7896071256936496496698) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023615) (lf 13557555274) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 123158725419080) (lf 127556905664586) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 92367298658344) (lf 1548349) (lf 1548349)) (node (lf 1153045214564843680) (lf 981894675969966152) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326259) (lf 846777889042399240) (lf 3326259) (lf 3326259))) (node (node (lf 88255274414891845003001860) (lf 92362466721808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 123156979679278) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925323) (lf 8855419053356566134862) (lf 1925323) (lf 1925323)) (node (lf 3211625) (lf 936825694213242892) (lf 3211625) (lf 3211625)))) (node (node (node (lf 891803995751956615) (lf 123158389817372) (lf 8117513238520078680100) (lf 891803995751956615)) (node (lf 1071961176664260750) (lf 1080980466318344208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953392339) (lf 131948912148532) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950812216) (lf 1004418176631062564) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312403) (lf 13087244340) (lf 103366441533496) (lf 10537312403)) (node (lf 135802102669479) (lf 864776898684125212) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 7896134307331279798330) (lf 138003542139083) (lf 138003542139083)) (node (lf 1157561459784024256) (lf 16375513183) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 121508719730829) (lf 136352529055820) (lf 936859779073704010) (lf 121508719730829)) (node (lf 105565801365660) (lf 7379562412976084877352) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990819) (lf 8855401035659521736776) (lf 1990819) (lf 1990819)) (node (lf 3408193) (lf 14764703752) (lf 3408193) (lf 3408193))) (node (node (lf 127005875364007) (lf 837765192095219728) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 1008911881324724270) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194319) (lf 9150566962934502342742) (lf 16175194319) (lf 16175194319)) (node (lf 3375485) (lf 7305712375291212873748) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13624369291) (lf 927833893154439208) (lf 111061815083046) (lf 13624369291)) (node (lf 1369155863667081232) (lf 6420223628153316507676) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 64327672045651) (lf 131956428636212) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615707) (lf 14966669354) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 927848738104918074) (lf 8117513249515194957880) (lf 14429642899)) (node (lf 66524279119913) (lf 8855392004271011168284) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605901) (lf 9150485886046581620800) (lf 68725718605901) (lf 68725718605901)) (node (lf 3277077) (lf 76971719622664) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 1080980471888609364) (lf 1826977) (lf 1826977)) (node (lf 9445602264933595545760) (lf 900812292772921384) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 1080977167783411788) (lf 16577781927) (lf 16577781927)) (node (lf 3408207) (lf 7674584201973245181964) (lf 3408207) (lf 3408207))) (node (node (lf 57728185999399) (lf 131948911951888) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132727140365) (lf 1116988373153185838) (lf 51132727140365) (lf 51132727140365)) (node (lf 1153054011731804368) (lf 122606686879752) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 107213658325008) (lf 127553281785876) (lf 107213658325008) (lf 107213658325008))))) (node (node (node (node (lf 1204359) (lf 119859854393360) (lf 801730899531415588) (lf 1204359)) (node (lf 127555698237606) (lf 123158187737104) (lf 127555698237606) (lf 127555698237606)) (node (lf 1712209) (lf 963870381587218484) (lf 1712209) (lf 1712209)) (node (lf 112434676557187077582389300) (lf 9396019212) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 927837190347636870) (lf 963865988708352046) (lf 936842186887659562) (lf 927837190347636870)) (node (lf 33538661834773) (lf 1008901984511967260) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587159) (lf 1080963973643862070) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138689183988937637950) (lf 12617244732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 1080971125838446656) (lf 9003002003250161090620) (lf 12550627475)) (node (lf 103916399648939) (lf 819747494782468136) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 9150548936441364922432) (lf 778319) (lf 778319)) (node (lf 3326247) (lf 11140382728) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 131952335093872) (lf 303139) (lf 303139)) (node (lf 127007083520135) (lf 981877086065737768) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803241) (lf 131949717749836) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342681) (lf 115458116829196) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074117765) (lf 878304192388087836) (lf 111061680865316) (lf 11074117765)) (node (lf 12684927117) (lf 15033008144) (lf 12684927117) (lf 12684927117)) (node (lf 1080987069898670280) (lf 1080969471201902644) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577880279) (lf 1099000914557960212) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 10939367476) (lf 114361155321906) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 7379535384781250838556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549304248486510676) (lf 9150449853951027707962) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2105473) (lf 14966980688) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 109964250021960) (lf 127557308317776) (lf 103914386186389)) (node (lf 33539064504349) (lf 1008906383363850280) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 109959484899400) (lf 876647) (lf 876647)) (node (lf 3408183) (lf 1044936275599491080) (lf 3408183) (lf 3408183))) (node (node (lf 1368103) (lf 900812289282998288) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 6863008546213539004462) (lf 57730333810761) (lf 57730333810761)) (node (lf 16846250155) (lf 1117015866715603022) (lf 16846250155) (lf 16846250155)) (node (lf 3482023) (lf 9003056020057410568204) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205152082650513412) (lf 107212853706780) (lf 9003001990056021557284) (lf 9740205152082650513412)) (node (lf 3154452497) (lf 123159664312336) (lf 3154452497) (lf 3154452497)) (node (lf 133605361377491) (lf 963883575726948404) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775456441) (lf 1004400584578973734) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295474325) (lf 900827140072210486) (lf 9002857885863061717048) (lf 14295474325)) (node (lf 9076653869361651925142) (lf 7896107269240841109532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 954865383906115642) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 122608834773062) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 981897979403911246) (lf 1098992666073038928) (lf 8117414157133615939724)) (node (lf 516143) (lf 1008911880922071080) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 9150566955237920948296) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 990906273405468680) (lf 3547567) (lf 3547567))) (node (node (lf 8486285992611741450374) (lf 954858784151683088) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 900815588086579246) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 123159664623702) (lf 16040911055) (lf 16040911055)) (node (lf 3473789) (lf 8560090972305744085012) (lf 3473789) (lf 3473789)))) (node (node (node (lf 42333143965709) (lf 123156577935400) (lf 127554489745446) (lf 42333143965709)) (node (lf 32439284424723) (lf 7084306414808068325404) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076821) (lf 136347764326452) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315707) (lf 12819251250) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416376981) (lf 123158390063162) (lf 111063291478076) (lf 12416376981)) (node (lf 136902151184567) (lf 1008923974744850460) (lf 136902151184567) (lf 136902151184567)) (node (lf 51132995575837) (lf 981890277923455040) (lf 51132995575837) (lf 51132995575837)) (node (lf 3473693) (lf 801722100888010760) (lf 3473693) (lf 3473693))) (node (node (lf 1826971) (lf 981902379597906006) (lf 1826971) (lf 1826971)) (node (lf 614467) (lf 981877083783921704) (lf 614467) (lf 614467)) (node (lf 66527500738633) (lf 981901273039798348) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539279) (lf 765688908372852748) (lf 3539279) (lf 3539279))) (node (node (lf 7046766629) (lf 900819985864507408) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929432590) (lf 8043735274921919152174) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 1564680) (lf 7718199347) (lf 7718199347)) (node (lf 13086654480) (lf 9002947938064399990804) (lf 13086654480) (lf 13086654480))))) (node (node (node (node (lf 1335435) (lf 131954482479120) (lf 6936804524210208047140) (lf 1335435)) (node (lf 10994736874783047434250) (lf 109956263641104) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434569) (lf 900822184887795764) (lf 62127843434569) (lf 62127843434569)) (node (lf 16645005554) (lf 122604942458892) (lf 16645005554) (lf 16645005554))) (node (node (lf 44531361882121) (lf 123158389964846) (lf 7305739413381651562546) (lf 44531361882121)) (node (lf 64324987412501) (lf 864776894657495068) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 1008922876978036790) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 122608163684412) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 109962102145096) (lf 115462009143366) (lf 14698373275)) (node (lf 102816351084699) (lf 92364077432872) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1117015865776078912) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 1098969576328445960) (lf 3309867) (lf 3309867))) (node (node (lf 1351843) (lf 837755296490422288) (lf 1351843) (lf 1351843)) (node (lf 8486466157489772093634) (lf 9150666016837537234984) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621465768) (lf 1008922878588649550) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490139) (lf 134149814779916) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617319431) (lf 89620667269148) (lf 127554355527716) (lf 2617319431)) (node (lf 103365502861452) (lf 954876376337989648) (lf 103365502861452) (lf 103365502861452)) (node (lf 1080987069898670280) (lf 954873077803057204) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577650871) (lf 1004400584444756004) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 117660831105076) (lf 7453376416366379712562) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 837755300919853084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 8043681238323460374586) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034753) (lf 778328) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 117658683621452) (lf 134154512400466) (lf 88521223348365)) (node (lf 68723839311925) (lf 7084387486198430908456) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 7896161336625625464904) (lf 1925351) (lf 1925351)) (node (lf 3359035) (lf 990895278289027080) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 963862685005709328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035271) (lf 8855256906177794457646) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 1008923978502946900) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 90169885884436) (lf 3375481) (lf 3375481)))) (node (node (node (lf 5033517067) (lf 819747502097350696) (lf 6936804525309719674918) (lf 5033517067)) (node (lf 7583686673) (lf 123159932780560) (lf 7583686673) (lf 7583686673)) (node (lf 8043744303020015894674) (lf 963886874261880884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303956185273) (lf 11140849702) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 123158390030390) (lf 115461069619256) (lf 1237015)) (node (lf 35737953558581) (lf 9150485866255372320796) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 1116994970491748410) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 1099000918718709842) (lf 3178761) (lf 3178761))) (node (node (lf 778273) (lf 1117005968225271886) (lf 9003056058540317540434) (lf 778273)) (node (lf 1564847) (lf 900812289551695912) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 123158725099592) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 1098999263142838280) (lf 3162443) (lf 3162443))) (node (node (lf 2751782949) (lf 1116988373152940048) (lf 2751782949) (lf 2751782949)) (node (lf 1053962173398212802) (lf 1008916279371300910) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584161873) (lf 1117015867520909402) (lf 7584161873) (lf 7584161873)) (node (lf 3383707) (lf 103364025614356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10537246859) (lf 1116985077504344104) (lf 8117513239619590307878) (lf 10537246859)) (node (lf 133602945163411) (lf 8043537106642709839900) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785941) (lf 7896071254737473241142) (lf 121510330785941) (lf 121510330785941)) (node (lf 1130536563082215610) (lf 122607492595762) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 101165808402580) (lf 900827140743299136) (lf 120958896275516) (lf 101165808402580)) (node (lf 12953526441) (lf 1116978477817331740) (lf 12953526441) (lf 12953526441)) (node (lf 123709890977949) (lf 105561438388288) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408159) (lf 801730896981164040) (lf 3408159) (lf 3408159))) (node (node (lf 1564815) (lf 1117010368419266646) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 92367298854952) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 116556554731596) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195219) (lf 101164465455116) (lf 3195219) (lf 3195219))) (node (node (lf 3825541129) (lf 1080963973643681808) (lf 3825541129) (lf 3825541129)) (node (lf 131405666967751) (lf 954858786836348974) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662515) (lf 122608834625544) (lf 16443662515) (lf 16443662515)) (node (lf 107214866432016) (lf 6936723459416915230756) (lf 107214866432016) (lf 107214866432016)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939367440) (lf 6936741473815424745508) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 954865381221548048) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717199) (lf 1117015864568119342) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 134155384815624) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 819750800632234030) (lf 9002857878166480322602) (lf 5301739535)) (node (lf 1089973376418857106) (lf 783712100559470620) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364884) (lf 900819986133090358) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020102025498824769596) (lf 12348809272) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3959660571) (lf 954870336271843392) (lf 936852082492309564) (lf 3959660571)) (node (lf 1531963) (lf 7379481348182792060968) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 1008922877649125440) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3195173) (lf 90165859352584) (lf 3195173) (lf 3195173))) (node (node (lf 4362346513) (lf 119859854671962) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 9150539916047970631720) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 123159932780620) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424599) (lf 103363488743436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 756694358065217564) (lf 103365099356196) (lf 1089541)) (node (lf 12550758539) (lf 123158724673552) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 1116994970222805044) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147479) (lf 846758100181942292) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907356971112272592904) (lf 95668451377198) (lf 9002839868166017318962) (lf 82209907356971112272592904)) (node (lf 64325255864357) (lf 1080949679992504348) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553853078) (lf 7379562422871689527354) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056383) (lf 13289119814) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 963880284506996808) (lf 115462277578826) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 123156577026088) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1013431976714698912) (lf 927851479636213832) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162419) (lf 945853783786012680) (lf 3162419) (lf 3162419))) (node (node (lf 10773132748219717271556) (lf 123155771523088) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646665) (lf 900815587817979950) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 9150548944137946316878) (lf 7181262891) (lf 7181262891)) (node (lf 3228003) (lf 9002902897670079692812) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11208417415) (lf 963877533110681628) (lf 8117504231320823922724) (lf 11208417415)) (node (lf 131403384938639) (lf 113258019799056) (lf 131403384938639) (lf 131403384938639)) (node (lf 102157552558725185994768402) (lf 109959484866612) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528305946681) (lf 14966620196) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 46732801187861) (lf 136350381572148) (lf 1098976173398622258) (lf 46732801187861)) (node (lf 101717107957911) (lf 1008911880116764700) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 123157785182266) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248952545) (lf 15570108511) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914386137229) (lf 15033983052) (lf 134155183489116) (lf 103914386137229)) (node (lf 106115557187741) (lf 8855274917277769089064) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925315) (lf 954873080487510088) (lf 1925315) (lf 1925315)) (node (lf 3277117) (lf 13959299080) (lf 3277117) (lf 3277117))) (node (node (lf 100616656707719) (lf 92367298560016) (lf 100616656707719) (lf 100616656707719)) (node (lf 127557309112518) (lf 864786791067549742) (lf 127557309112518) (lf 127557309112518)) (node (lf 7449731119) (lf 1117009264142909524) (lf 7449731119) (lf 7449731119)) (node (lf 3539321) (lf 6789203541226405904404) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11476787339) (lf 92369916100648) (lf 8560136018197622521894) (lf 11476787339)) (node (lf 1369155863667130408) (lf 1117024657037197328) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 51133264076883) (lf 123159664312372) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315186360) (lf 1004406082405629994) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1499287) (lf 878307492936286266) (lf 7674737348549831868472) (lf 1499287)) (node (lf 66524279136297) (lf 8043708243428550230044) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294605) (lf 8043681241621995257920) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326221) (lf 828739301008310280) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 981901280086278228) (lf 1319063) (lf 1319063)) (node (lf 141300197728441) (lf 1008916278968647720) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 963883575726948428) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 6789140486433576091660) (lf 3457357) (lf 3457357))) (node (node (lf 2751782921) (lf 5100699664) (lf 2751782921) (lf 2751782921)) (node (lf 51132727140427) (lf 981880382318805038) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175145169) (lf 122604941836296) (lf 16175145169) (lf 16175145169)) (node (lf 89620666875920) (lf 115458653700116) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 1335429) (lf 116561319460880) (lf 7305712384087305895972) (lf 1335429)) (node (lf 1044936279962468516) (lf 105558217064464) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8781650092566125297806) (lf 864791188308672564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867061) (lf 846753702135431180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 900827139535339566) (lf 11409227818) (lf 11745222791)) (node (lf 31339638579221) (lf 783712102170083356) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 9150485880549023481910) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 1098983324787834936) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 123158188548160) (lf 1044938474623008828) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 8855220874082240544808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 8043744292016778559552) (lf 1826911) (lf 1826911)) (node (lf 3326245) (lf 801731996492808200) (lf 3326245) (lf 3326245))) (node (node (lf 1581217) (lf 15033983100) (lf 1581217) (lf 1581217)) (node (lf 113812943986823) (lf 1008926174573445160) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835915945) (lf 136354475212876) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211609) (lf 108861046964236) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483134469) (lf 107212853116956) (lf 8560136017098110894116) (lf 2483134469)) (node (lf 1400997) (lf 113254932774928) (lf 1400997) (lf 1400997)) (node (lf 132505178595529) (lf 954868679756480564) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130791) (lf 14966489108) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 107214866432052) (lf 8117414167024857743410) (lf 5570453523)) (node (lf 64325524299797) (lf 7379517370382741323804) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882121) (lf 8043645209526441345082) (lf 66526426882121) (lf 66526426882121)) (node (lf 1958111) (lf 13556768842) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 123158725681224) (lf 134153975529546) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 7084369471799921393704) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 123158724706376) (lf 843877) (lf 843877)) (node (lf 3424565) (lf 12348489736) (lf 3424565) (lf 3424565))) (node (node (lf 10773348927598900822020) (lf 819747494782369808) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 1080959575597154350) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925291) (lf 9150566958536455831630) (lf 1925291) (lf 1925291)) (node (lf 3309929) (lf 8117504218126684389388) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40134926016521) (lf 1116982328255512604) (lf 1044925280483475492) (lf 40134926016521)) (node (lf 1071961176664227982) (lf 1117009263874179088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092925651) (lf 136347495530548) (lf 133605092925651) (lf 133605092925651)) (node (lf 113643749955258445145505848) (lf 122606553071652) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14295408787) (lf 878304194132918326) (lf 7674692312553558081592) (lf 14295408787)) (node (lf 135801968418983) (lf 900805692481929244) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733373595) (lf 1008919578711539770) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 16376389748) (lf 3162371) (lf 3162371))) (node (node (lf 6936696433977169445004) (lf 13087244364) (lf 9003056054142271029322) (lf 6936696433977169445004)) (node (lf 532543) (lf 864783492532666408) (lf 532543) (lf 532543)) (node (lf 1089999768120737954) (lf 963880279742267464) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3440961) (lf 15570108424) (lf 3440961) (lf 3440961))) (node (node (lf 127005338427527) (lf 864786790262095888) (lf 127005338427527) (lf 127005338427527)) (node (lf 99739700883462732043010058) (lf 8855301942174068244526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 981902374833176662) (lf 16175194287) (lf 16175194287)) (node (lf 3391869) (lf 7674647256766074994708) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13624500363) (lf 954870334661230632) (lf 114360350015526) (lf 13624500363)) (node (lf 1466419) (lf 756690502795198492) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 136354475212852) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389615675) (lf 1099000916034355242) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 954870335869190202) (lf 1098979471933505592) (lf 12282159239)) (node (lf 66524816023593) (lf 9150539909450900865052) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398229021) (lf 900825486912454720) (lf 51133398229021) (lf 51133398229021)) (node (lf 3375389) (lf 990868890009567240) (lf 3375389) (lf 3375389))) (node (node (lf 1269911) (lf 1117009268907638868) (lf 1269911) (lf 1269911)) (node (lf 1153027620231151776) (lf 927833887450169384) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 1117005965339246668) (lf 15503777959) (lf 15503777959)) (node (lf 3440975) (lf 9002749775282748817420) (lf 3440975) (lf 3440975))) (node (node (lf 57727112241161) (lf 136347495333904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495245659191222346) (lf 95665833738286) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1990771) (lf 122607492284424) (lf 1990771) (lf 1990771)) (node (lf 95668450738192) (lf 134150351650836) (lf 95668450738192) (lf 95668450738192))))) (node (node (node (node (lf 1335431) (lf 15033720848) (lf 8117369123332002562084) (lf 1335431)) (node (lf 127555698237604) (lf 1080969471201902608) (lf 127555698237604) (lf 127555698237604)) (node (lf 44535523156041) (lf 1116992771199516724) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434528969722038816768052) (lf 14966423564) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1140973581) (lf 963877534318641198) (lf 9003056036550084984874) (lf 1140973581)) (node (lf 64325524299827) (lf 783712105391308828) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 1116992771199696950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105595) (lf 14966816828) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 1116998271643877440) (lf 9003056046445689634876) (lf 14698111123)) (node (lf 103916399648923) (lf 837761893560385576) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 963875881695756352) (lf 1843423) (lf 1843423)) (node (lf 3162411) (lf 936839987327189000) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 136352529088632) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 1080987067146436648) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789159081) (lf 136347764326476) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359067) (lf 9395961868) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074183301) (lf 864780749122306076) (lf 114360215797796) (lf 11074183301)) (node (lf 1548453) (lf 131948912148496) (lf 1548453) (lf 1548453)) (node (lf 123159329751240) (lf 1116998268757737524) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577880247) (lf 1004393987374891044) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 13086851124) (lf 115460666966066) (lf 14161191059)) (node (lf 1499191) (lf 1008908581581832220) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495457864) (lf 864793391358541882) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8658067577) (lf 14094426194) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 113260637044812) (lf 134154378182736) (lf 121506572230805)) (node (lf 68723570860085) (lf 8855256902879259574312) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 8043708267617806041160) (lf 942183) (lf 942183)) (node (lf 3424567) (lf 1098979471933243400) (lf 3424567) (lf 3424567))) (node (node (lf 30239724216359) (lf 92364077334544) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852041) (lf 7084369475098456277038) (lf 48933703852041) (lf 48933703852041)) (node (lf 15772246187) (lf 123159127752782) (lf 15772246187) (lf 15772246187)) (node (lf 3277173) (lf 6567779561946705330196) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9740205152083120300036) (lf 783718705078321192) (lf 9003056033251550101540) (lf 9740205152083120300036)) (node (lf 7583686697) (lf 1080981565829988368) (lf 7583686697) (lf 7583686697)) (node (lf 120410953375891) (lf 981897974504865844) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956283625) (lf 1004403883113906214) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14295408773) (lf 107214598144054) (lf 108863999754296) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 8043681221830785957916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 8043744288718243676218) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 1099000917913403462) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 123159128072270) (lf 8560280156475442823248) (lf 8117414155484147122316)) (node (lf 1581247) (lf 8855301938875533361192) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 981894678251782216) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 1044949469739221000) (lf 3227975) (lf 3227975))) (node (node (lf 8486322021408760414342) (lf 963865983540641808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 7822320302841473335342) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 9150666042126304673878) (lf 16040911023) (lf 16040911023)) (node (lf 3506557) (lf 9002812830075578630164) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9887580933094851559428) (lf 123158389915688) (lf 134151559610406) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 7379454319987958022172) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327403610133) (lf 7379562420672666271798) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846250203) (lf 11946156082) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416458901) (lf 1080966176089964602) (lf 114361826410556) (lf 12416458901)) (node (lf 12416639145) (lf 1008926173768138780) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 123158187835456) (lf 68725718556701) (lf 68725718556701)) (node (lf 3490077) (lf 9932275720) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 123159664943190) (lf 1237135) (lf 1237135)) (node (lf 680003) (lf 123156577222696) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 123159530078284) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211601) (lf 6789203536828359393292) (lf 3211601) (lf 3211601))) (node (node (lf 31338833158153) (lf 100060658843664) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300615) (lf 1008922876441165870) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577896691) (lf 778248) (lf 16577896691) (lf 16577896691)) (node (lf 100066497314832) (lf 1098959680724205588) (lf 100066497314832) (lf 100066497314832))))) (node (node (node (node (lf 1597579) (lf 136350381572112) (lf 7674674287159932289060) (lf 1597579)) (node (lf 10994736881380117200906) (lf 927851479636181008) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523123217) (lf 102259682132020) (lf 44535523123217) (lf 44535523123217)) (node (lf 136355885498580) (lf 1099000914021089292) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 2214731789) (lf 1080959579020197934) (lf 7674674294856513683506) (lf 2214731789)) (node (lf 33538930286629) (lf 900805692213329948) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 9150539923744552026166) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105535) (lf 990896933999181884) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 109964249628744) (lf 13288276038) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 927833887449972776) (lf 138001260109995) (lf 138001260109995)) (node (lf 141302345474257) (lf 123158188228672) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326251) (lf 11408850952) (lf 3326251) (lf 3326251))) (node (node (lf 1368227) (lf 864776894657298448) (lf 1368227) (lf 1368227)) (node (lf 7896134315035445444742) (lf 1080956277868068904) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080992019110232232) (lf 8855392031758801862734) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3539291) (lf 7453376395475658784780) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4764803079) (lf 107212853313564) (lf 134151425392676) (lf 4764803079)) (node (lf 1433647) (lf 963883575726948368) (lf 1433647) (lf 1433647)) (node (lf 131956429430984) (lf 963880277192015924) (lf 131956429430984) (lf 131956429430984)) (node (lf 9150697582724241866934) (lf 860290893927120932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 119857706909748) (lf 9002902918560800620594) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 7379562406379015110684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 1008916280176607290) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8657969217) (lf 1826904) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638229) (lf 117660831105100) (lf 14764703832) (lf 103914654638229)) (node (lf 68723839311901) (lf 7379535391378320605224) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 8043735289215570313288) (lf 1990887) (lf 1990887)) (node (lf 3391803) (lf 1044938474622779400) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120682653817520134) (lf 981877083783626768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127557309112518) (lf 837765193303277614) (lf 127557309112518) (lf 127557309112518)) (node (lf 7584211023) (lf 8855401042256591503444) (lf 7584211023) (lf 7584211023)) (node (lf 3408249) (lf 7674584206371291693076) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9597722763) (lf 878301994170105896) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 4362412049) (lf 1080983764853276688) (lf 4362412049) (lf 4362412049)) (node (lf 8929188018558074372242) (lf 123159530078260) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153058410315284712) (lf 14966636582) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3691175943) (lf 1080963977066709046) (lf 12348751928) (lf 3691175943)) (node (lf 31339772813353) (lf 900805695703154716) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 900825483691229248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 127550328922200) (lf 3211529) (lf 3211529))) (node (node (lf 221207) (lf 1117005970372755534) (lf 1098999263142838360) (lf 221207)) (node (lf 1581121) (lf 7600959370658021179432) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 9150666034429723279432) (lf 16040927463) (lf 16040927463)) (node (lf 3244363) (lf 1099005860212703240) (lf 3244363) (lf 3244363))) (node (node (lf 31338833174565) (lf 95665833492496) (lf 31338833174565) (lf 31338833174565)) (node (lf 981897982089117834) (lf 8855337970971087274030) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194345) (lf 123159933059162) (lf 16175194345) (lf 16175194345)) (node (lf 3408255) (lf 7674692292762348781588) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10537246853) (lf 1116999921246863400) (lf 9003056034351061729318) (lf 10537246853)) (node (lf 133603213598867) (lf 1008898685977034780) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319253) (lf 1008911881861595190) (lf 134704470319253) (lf 134704470319253)) (node (lf 14020102025499227619388) (lf 990889780932476978) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12349259924) (lf 105564055633984) (lf 127555966140476) (lf 12349259924)) (node (lf 136902151184553) (lf 783718697629237288) (lf 136902151184553) (lf 136902151184553)) (node (lf 121510733455517) (lf 8043708263219759530048) (lf 121510733455517) (lf 121510733455517)) (node (lf 3440927) (lf 828752495148040200) (lf 3440927) (lf 3440927))) (node (node (lf 1826959) (lf 117660831416406) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 8043708250025619996712) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 981902372551442508) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227987) (lf 7674674273965792755724) (lf 3227987) (lf 3227987))) (node (node (lf 7046897705) (lf 1116992771199516688) (lf 7046897705) (lf 7046897705)) (node (lf 114912858267791) (lf 1008923975952810030) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880275) (lf 6376062984) (lf 16577880275) (lf 16577880275)) (node (lf 105564055535632) (lf 91270471270436) (lf 105564055535632) (lf 105564055535632)))))) (node (node (node (node (node (lf 1106053) (lf 13086851088) (lf 6789203550022498926628) (lf 1106053)) (node (lf 128105521160359) (lf 123157785034768) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532684431) (lf 123156980269102) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 860277698176778252) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 837765199141748782) (lf 108863060230186) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 6862972507520915324956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134154714497172) (lf 7822320307239519846454) (lf 134154714497172) (lf 134154714497172)) (node (lf 1056891) (lf 1004411580903374904) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 963877535526600768) (lf 8117504244514963456060) (lf 6107144219)) (node (lf 33539064487979) (lf 783718699239850024) (lf 33539064487979) (lf 33539064487979)) (node (lf 123160135155868) (lf 8855392024062220468288) (lf 123160135155868) (lf 123160135155868)) (node (lf 3227941) (lf 990882084149297160) (lf 3227941) (lf 3227941))) (node (node (lf 1319069) (lf 131956429054064) (lf 1319069) (lf 1319069)) (node (lf 98531217821735768159698950) (lf 954855488301465640) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404873) (lf 1080983764853276748) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490135) (lf 7453331359479384997900) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 878294296783290396) (lf 7674692301558441803812) (lf 872488965)) (node (lf 15772115115) (lf 1080973869248479248) (lf 15772115115) (lf 15772115115)) (node (lf 62127843385361) (lf 102262903357492) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147447) (lf 1004406080929234964) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 107214061666350) (lf 103366038880306) (lf 1204243)) (node (lf 64325255864341) (lf 1116978477548339228) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 864793388137316410) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023663) (lf 13288333382) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 981894680869027912) (lf 13556711498) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 1080956277062271016) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 954873077803089992) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195187) (lf 1044932977064558600) (lf 3195187) (lf 3195187))) (node (node (lf 10773348927599102173218) (lf 85770228695056) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 48933703852103) (lf 95662612316206) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958123) (lf 963883578277150798) (lf 1958123) (lf 1958123)) (node (lf 3342691) (lf 7748542315054057996300) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13355901063) (lf 981874339434151964) (lf 8560226089090658467876) (lf 13355901063)) (node (lf 855780147877691534) (lf 963886874261880848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020455122562727954) (lf 116553870311476) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66527500640313) (lf 1004411579561197604) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836931262867980292) (lf 136352529055796) (lf 9003001997752602951730) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 8855301932278463594524) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 1080966172667117626) (lf 138003542139091) (lf 138003542139091)) (node (lf 17248952513) (lf 15571083368) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572181645) (lf 131952334995532) (lf 134155988795496) (lf 121506572181645)) (node (lf 12685107357) (lf 9150422822457658785832) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 8043744296414825070664) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 14093533192) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 95661001654288) (lf 127005875314855) (lf 127005875314855)) (node (lf 15570960585) (lf 7822284274044454305838) (lf 15570960585) (lf 15570960585)) (node (lf 16175194347) (lf 1008926177660452950) (lf 16175194347) (lf 16175194347)) (node (lf 3187075) (lf 6936777493816350752788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624270987) (lf 92364077555752) (lf 9002857875967457067046) (lf 13624270987)) (node (lf 1369155862459121680) (lf 131949717749776) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 64327403610195) (lf 123159932780596) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410180968632) (lf 12819185706) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1761431) (lf 900827140340645946) (lf 8560199078488010473528) (lf 1761431)) (node (lf 35737953542185) (lf 1008919576698273820) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605909) (lf 1008916280579260480) (lf 68725718605909) (lf 68725718605909)) (node (lf 3408145) (lf 846753699786227720) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 123159530725460) (lf 1319055) (lf 1319055)) (node (lf 869299194305118368) (lf 8855337967672552390696) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 981897974504865868) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 90169349013516) (lf 3490125) (lf 3490125))) (node (node (lf 7046766631) (lf 116553870114832) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 123156979875886) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952529) (lf 122605478772744) (lf 17248952529) (lf 17248952529)) (node (lf 107212852920336) (lf 9932832788) (lf 107212852920336) (lf 107212852920336))))) (node (node (node (node (lf 1597573) (lf 117660831105040) (lf 7674647265562168016932) (lf 1597573)) (node (lf 127554691580068) (lf 954868679756480528) (lf 127554691580068) (lf 127554691580068)) (node (lf 8781650092566125265038) (lf 900819985864507444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528305913909) (lf 1004406080392364044) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706439) (lf 95668450983982) (lf 127554758180906) (lf 13892706439)) (node (lf 64325255864371) (lf 7822203199355556839452) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 954863182198439990) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007711) (lf 1099000916973879352) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 123158390112320) (lf 1098981670956761148) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 9150368779262130241576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1008923977160769600) (lf 778331) (lf 778331)) (node (lf 3162407) (lf 828753594659684360) (lf 3162407) (lf 3162407))) (node (node (lf 1843361) (lf 1117024659922944112) (lf 1843361) (lf 1843361)) (node (lf 127008023060679) (lf 8855419032465845207080) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 15033401420) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277145) (lf 111060070252556) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483200005) (lf 878301993364799516) (lf 9002857874867945439268) (lf 2483200005)) (node (lf 1548459) (lf 117653516156944) (lf 1548459) (lf 1548459)) (node (lf 132506252353743) (lf 963875879145439284) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130775) (lf 1004418175557320724) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 105564055535668) (lf 9002857882564526833714) (lf 10134659219)) (node (lf 64324987297813) (lf 819740902410338332) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426865737) (lf 1008911882130030650) (lf 66526426865737) (lf 66526426865737)) (node (lf 1958079) (lf 14966931530) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 1080973874818842696) (lf 13959364688) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 7379517376979811090472) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 1080973869248512072) (lf 876645) (lf 876645)) (node (lf 3506485) (lf 936849882931986440) (lf 3506485) (lf 3506485))) (node (node (lf 11342749829) (lf 837761893560287248) (lf 11342749829) (lf 11342749829)) (node (lf 48933166964745) (lf 1116988373152989230) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943819) (lf 981897976786665550) (lf 16040943819) (lf 16040943819)) (node (lf 3342697) (lf 9002947933666353479692) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9740061023700435124228) (lf 1116999920441557020) (lf 1098968476817227812) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 116556554731536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361361107) (lf 8322121780) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905775554793) (lf 1098983323445657636) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 117108525670547) (lf 864791194952532022) (lf 846777890921480248) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 7600959364060951412764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 1008922877246472250) (lf 138003542139035) (lf 138003542139035)) (node (lf 3195139) (lf 1004417079401119814) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 954876383787122766) (lf 945870276863344720) (lf 8117288054694580748428)) (node (lf 516155) (lf 7822284270745919422504) (lf 516155) (lf 516155)) (node (lf 7852597349) (lf 1008926176720928840) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 16375513096) (lf 3506497) (lf 3506497))) (node (node (lf 6715398561535624495238) (lf 900815587817930768) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233316286277107722) (lf 9150449847353957941294) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 1080987070233444438) (lf 16040943823) (lf 16040943823)) (node (lf 3416479) (lf 7748434233061047418900) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7453250302387237781643) (lf 963877533915988008) (lf 115459861659686) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 6715371533333206204444) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158293) (lf 15033401396) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 846774592856358962) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 963877535123947578) (lf 9003056044246666379320) (lf 14429642887)) (node (lf 106115288719529) (lf 954848891231698972) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718605853) (lf 927847081589702720) (lf 68725718605853) (lf 68725718605853)) (node (lf 3391773) (lf 1098955282677071880) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 116561319788628) (lf 1269903) (lf 1269903)) (node (lf 1153027620231119008) (lf 954855485617045544) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266164902) (lf 113258019799116) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457359) (lf 91268860657676) (lf 3457359) (lf 3457359))) (node (node (lf 3825541157) (lf 8321925136) (lf 3825541157) (lf 3825541157)) (node (lf 1495245659191222284) (lf 8043708253324154880046) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 7852679251) (lf 103360468844552) (lf 7852679251) (lf 7852679251)) (node (lf 107214061027344) (lf 7453376399873705295892) (lf 107214061027344) (lf 107214061027344))))) (node (node (node (node (lf 1597575) (lf 15033982992) (lf 8560090981101837107236) (lf 1597575)) (node (lf 1400875) (lf 1116998268757737488) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 100063880069172) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905641320661) (lf 891789696731439116) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5435957263) (lf 981880387217866798) (lf 6936804531906789441586) (lf 5435957263)) (node (lf 29140480991253) (lf 819740897712701468) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 100063880249398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105591) (lf 1004413780195098684) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 105564056027200) (lf 111063962566726) (lf 12550627467)) (node (lf 138001394393267) (lf 864783491727261736) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827035) (lf 1008926176184057920) (lf 1827035) (lf 1827035)) (node (lf 3195179) (lf 91265370996744) (lf 3195179) (lf 3195179))) (node (node (lf 352291) (lf 756690501989793808) (lf 352291) (lf 352291)) (node (lf 118211393151111) (lf 1117015864165466152) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835670185) (lf 7896161339924160348238) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391835) (lf 120955675049996) (lf 3391835) (lf 3391835)))) (node (node (node (lf 90169886736517) (lf 878307490923020316) (lf 115459727441956) (lf 90169886736517)) (node (lf 1351821) (lf 136347495530512) (lf 1351821) (lf 1351821)) (node (lf 131955422773448) (lf 105561438289972) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577781975) (lf 860280998322323492) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 113262784528436) (lf 11946098738) (lf 12013723795)) (node (lf 31339772796967) (lf 8855274910680699322396) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486510664) (lf 900822185156345914) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8658067569) (lf 14093639762) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230797) (lf 113262784528460) (lf 14093582418) (lf 121506572230797)) (node (lf 68723570860061) (lf 9150404808059149271080) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 1008919579651063880) (lf 942187) (lf 942187)) (node (lf 3506487) (lf 12616957960) (lf 3506487) (lf 3506487))) (node (node (lf 88858040197222780681601030) (lf 927833887449874448) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 819750794793762862) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974507) (lf 9150666037728258162766) (lf 1974507) (lf 1974507)) (node (lf 3342709) (lf 6789140490831622602772) (lf 3342709) (lf 3342709)))) (node (node (node (lf 2885787659) (lf 878297596123529256) (lf 6936777503711955402790) (lf 2885787659)) (node (lf 4362461201) (lf 1117010363385823248) (lf 4362461201) (lf 4362461201)) (node (lf 133605092909203) (lf 123159127375924) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956283577) (lf 1004406082137194534) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 117108525670533) (lf 963877534855512118) (lf 111063023042616) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 1008916278163341340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 1008923976758116410) (lf 138003407790235) (lf 138003407790235)) (node (lf 3318163) (lf 122609103208522) (lf 3318163) (lf 3318163))) (node (node (lf 8117414157133615890572) (lf 123159128334414) (lf 9003002014245277368400) (lf 8117414157133615890572)) (node (lf 1564859) (lf 9150449844055423057960) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 1080987069293920328) (lf 7047274567) (lf 7047274567)) (node (lf 3260743) (lf 990907372917112840) (lf 3260743) (lf 3260743))) (node (node (lf 8486322024707295297670) (lf 123156979630096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 7896107279136445759534) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 1080981566635507798) (lf 16040714415) (lf 16040714415)) (node (lf 3539325) (lf 6936804515414115024916) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9887797105876965343236) (lf 1080956280485314600) (lf 936839987864404006) (lf 9887797105876965343236)) (node (lf 92487031319405306755432466) (lf 756690504405811228) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 864791189114060854) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250171) (lf 14966734898) (lf 16846250171) (lf 16846250171))) (node (node (lf 101165808402580) (lf 1116999922454822970) (lf 115461338054716) (lf 101165808402580)) (node (lf 136901614297257) (lf 123155772309532) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718491165) (lf 1080969471202000960) (lf 68725718491165) (lf 68725718491165)) (node (lf 3522845) (lf 1098959680723648520) (lf 3522845) (lf 3522845))) (node (node (lf 1564823) (lf 123159665205334) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 1080956277062467624) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1080980466318344268) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342673) (lf 97865930522636) (lf 3342673) (lf 3342673))) (node (node (lf 57728185999397) (lf 954863182198259728) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967755) (lf 8855392014166615818286) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 1826824) (lf 16846332147) (lf 16846332147)) (node (lf 107214597963792) (lf 9003056024455457079316) (lf 107214597963792) (lf 107214597963792))))) (node (node (node (node (lf 1335443) (lf 136352529055760) (lf 828752497295687716) (lf 1335443)) (node (lf 12550791339) (lf 954873077803057168) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434513) (lf 954865381221548084) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443654356) (lf 860277698713649172) (lf 16443654356) (lf 16443654356))) (node (node (lf 5435957261) (lf 1080971124630487086) (lf 7748461271151486107698) (lf 5435957261)) (node (lf 33538930286613) (lf 85767007666204) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951430) (lf 8043744286519220420662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 990895278490615868) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 927851485340483656) (lf 127556637229126) (lf 1286173)) (node (lf 138001260109979) (lf 954855485616848936) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890896033) (lf 9150666030031676768320) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211569) (lf 93464394285064) (lf 3211569) (lf 3211569))) (node (node (lf 1400995) (lf 900805692213133328) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 1116985074887098408) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129196200) (lf 8043744299713359953998) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3318163) (lf 7674737324360576057356) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 927831143905607708) (lf 7453376408669798318116) (lf 4765048839)) (node (lf 3154468903) (lf 981897974504865808) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 123158724673588) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1004406082002976804) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 15033983028) (lf 936846584934170674) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 864776895462899740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104575551798932480008470554) (lf 8855337977568157040698) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 17249018097) (lf 14764728412) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506840682645) (lf 119857706909772) (lf 15570108504) (lf 121506840682645)) (node (lf 68723570810909) (lf 837761894768394280) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 1008922878185996360) (lf 1892547) (lf 1892547)) (node (lf 3440955) (lf 1098981670956531720) (lf 3440955) (lf 3440955))) (node (node (lf 100617059377319) (lf 123156576927760) (lf 100617059377319) (lf 100617059377319)) (node (lf 13960290502) (lf 1008908582789791790) (lf 13960290502) (lf 13960290502)) (node (lf 7584210991) (lf 1008926177526235220) (lf 7584210991) (lf 7584210991)) (node (lf 3424633) (lf 738671708655091732) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10403029131) (lf 878304193193394216) (lf 103365233573926) (lf 10403029131)) (node (lf 7583834153) (lf 131956428636176) (lf 7583834153) (lf 7583834153)) (node (lf 8929206032956583854226) (lf 1080980466318344244) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9445854497302812360888) (lf 1004411579695415334) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838921751) (lf 1116999922186387510) (lf 120958627840056) (lf 5838921751)) (node (lf 66524279136309) (lf 123155771916316) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 7600959383852160712768) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 1099005865245966440) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 113260637421646) (lf 778267) (lf 778267)) (node (lf 4362575929) (lf 7822320299542938452008) (lf 4362575929) (lf 4362575929)) (node (lf 16577798375) (lf 1080973870054113352) (lf 16577798375) (lf 16577798375)) (node (lf 3260747) (lf 81373255860236) (lf 3260747) (lf 3260747))) (node (node (lf 22542605918217) (lf 100059182432272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053955576127045770) (lf 9150485876150976970798) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194321) (lf 9150666044325327929434) (lf 16175194321) (lf 16175194321)) (node (lf 3473791) (lf 846758099712180244) (lf 3473791) (lf 3473791)))) (node (node (node (lf 85771370446980) (lf 92369916493864) (lf 6936777505910978658346) (lf 85771370446980)) (node (lf 837769598262853778) (lf 8855193845887406506012) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206549) (lf 8855301946572114755638) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658288700) (lf 1099000916571226162) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12349341846) (lf 107215269232704) (lf 134153036005436) (lf 12349341846)) (node (lf 16711688377) (lf 6715398561528040243240) (lf 16711688377) (lf 16711688377)) (node (lf 123709890928797) (lf 1008919579114192960) (lf 123709890928797) (lf 123709890928797)) (node (lf 3490079) (lf 846766893925957640) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627507527822) (lf 123159933378650) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834058006599) (lf 8855364989270316662824) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 123159664312396) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277139) (lf 828739303156154380) (lf 3277139) (lf 3277139))) (node (node (lf 7046766601) (lf 864793387331960848) (lf 7046766601) (lf 7046766601)) (node (lf 131405666967695) (lf 8855401021365870575662) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880243) (lf 14965997576) (lf 16577880243) (lf 16577880243)) (node (lf 107215269134352) (lf 7674593222366639472676) (lf 107215269134352) (lf 107215269134352)))))))
set_option maxRecDepth 524288 in
private def p30473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa02142c1a1050908ae0cf822a87470ddc1d1439f86ee0e7a1cdc37707350e761bb839c87bf0de41ef43e186f20f8222fc37b08bd127e28c849e89431464250436986aa0da21b5c35506d50d9e1aa83668a4f145429344e18a2e138226ec51709b9136e28b84da89bf145c26f516d86f245b2292c5150a49148e28a85228a531454294525386ee494a926c2f9249948961bd92248dd7146437551bb834246ea8d0c3592341463e0ce918ea4f7145493d89eca4ff17342f5527d8082074a93dc52b04c231c2125c1cf03aa159c1255279a2fe07542b183c28df71bec0b05277816a02bc90191dea4eb14f430d527381ce03e23c3c7a10f0d1cd63e08734a4e3498461a526f808205fa936c21f064149a69348c34a4d7039418180fca4d349845945267830e03e2932c10f029906c60e780070361498e0c4836ca4c309744f6525f831a0db292ec04124a2074a92dc56b0ac6197a92cc18f01fd495e02483c2a4ab1ac4122817ea4a701242b683a2a4a302340448022a49f14fc00b81d2a49b0d6431880e505a545d608b917488df11bc23384751fc911be89b846f1fcd492e0739232a493060c1979247820a04a2922c46f22711bde3a986f6a48704243378441098149062b1859ea47f17242e3854ca47b0d6407282ce8f7f1f043df523b8ac6166a91ccfed228211a489d523786f6121a91ac10d00f60532919c5190c6e0e3c2525231831e03ea917c3790b6a1532192c357064948b60b180f782da03da915c18f0a4d1c763a3871ca45302d422f5227a06e119481c52258a2e146422c52238ad6159c3585221843e0c8a13ac19904e92f3e12d8bce88bb0dec05a845ca43f0dec22e47ad8aae00f436fc58100a61eb43cf86dea43b039416a521b833a158c0e8432786ae0c9a90cc10f02a5485e35a860d0cfd09361ad824ca42b0d540c483668433065c02b8218a4270924908c5d50ba2153225ac48f0969483e0cb8057043914ae21886c50a5548361e383c307f60e8a905d13f076244721b7c6c906dd44a61f583e7225148265ef8ceb04ae28a2772c09f01423b92903c69f0d2a1992902c6b70cfd480e07384a2a4030d5c2fb85fb065147fe0b1816d01f147f61ab85f70bf60c8a8fdc19700b608728fcc16302da03fa8cdc0a9005e0abc23780c9233547de29d853d0cf545fe2b6917ea3eb031409451f386aa1b240c8836aa3e31b240c8836ca3df1ae41b051ed80f6458c0208022a3d70ddc28d851907453ff63648ffca3d3194c32d86b0a3cf016c10d51e58442088c1f047258f8e1c928f1c19b006a06c24e6c25504be27327fec515032214aa080c1f103ca3ff207ec0fd02ca04028f0c0bf08c10af61a882bca3bf0ddc021809107454776161917e84f7008c074827b05a5476e03183dca3b314648c18023021605fa377c7cf0ddd475e07380fe83a706740e951d580c60f7a8bfc19d22fd474e1aa86c305e60dba8e8c35506dd473e08384c2881b146c048840ca39b018c1f051cb8ce2113c26e51c98b6215328e3c0e5031a0bc407f51c58cde042418751c386ae19dc2e386b0a383145427f8526a37f145c1ab86790d6146f60c8836ea377181405f828282af17d42a6862d0c3905560aa816302ad46e62a881aaa36f156c01f8384a36b077c8d9c1a900a246c638286dd8f921b728d7c03100fd199e008807e8cc7199c34b8662a35b00c40a3807ea35707e40d451a9832600b40d651a783260aac0d651a5830e03ea8d1c1f30351468631d80f105a5467e2f185dd0d61467630186790509466e2a982af03591bae31d80f109451b4e38487b10dd5032638486d30dd603228ccc1610f2e1f3c37d464f8c9e1954358519782ce059412686a705a946562e6824ca32705ac0b284a30d6211342d9854ca3231454295477f86f21dfa8c7c563040e0b2402281d4a31b03d48c5c0f302fd1dfe2da806d07bd02c633b8322815f02c4057817e8e1f1dfc387440d8bae10328c4c35b049545e628d85d70821458e098813b00f605fc057819d00fe008c098813b22c51eae0d091788e27146c20646d98db21c4a3adc7c70eb51ea60cd81b08eff1f1c3d447658f661d9238ac7c70e291df6073817e8e4f1b4c3bf46d18da21eaa38dc75d0f721df2388c7110f921c9a36bc6d70e351d863e48710848f0d6c12346d78dae1d828c3c7110f921c5a8c2c7c70e1d1ca639487198f721c62374c7b30dd1460e07580ef004503a607680e90045460607180e100450db61aa836ca2ff01240ea517d81660a0a640c69d0d3208841254b2d965a0ba416d82e7166d2cb65968c8105ba2d5a596c2df05d62cb28bdd0dd08ca436a8bcc0b30bf60a0a86bd0df07d2435a8bbc18722e3039407f516d821a04441f041a9832606a284ec19d0a7a09e40eb5007a00e45c48b64289a13a45dc144829d201d45de854828b204d45c68b8902f051642ba8bac69d0d2a08941935007a00e0a84144829d203145ce34e8695021e0c928b8c28f054a4022489d16712261ffc12d888aa2cf459c44f8257103545b6803916ca2df02cc01185490509401e8b782950556401a8b7d023052242928b6d01b212e0a648695169a2da45a4696841b1ad145b66c58d5722d7108c20a8a40a2d3108420b8d36a13b427480e82912199459e12c82630fdd45960209163808a05fa8b0c25904c6276a8afc03101b1) (ReplayFast.packedGroup 6 0xf2c2e283f0a5c719cc19292e18bfe1ac296fc18925bb1b1c1b652db830e054296cc58125af1b4438252d5a2da1042964c10f25914b4e8f88c6ca5a319dc19352cd830e03fa366c6cd0e0606b260acc4d154e31cc27b8c14a34717d430e4c1593da2a9c6268c6d259a31c437391f1186a10bc62c8257175e173412e8b29010a144c362851500e6060446388c50572468c61242b9867a0d34082866d25a21bb4377873b0daa1d2c18783110f9a0ae410b8c15037e0922968c105065e04aa966c6e723e24b32967c6c724bd4b361318c34a597087c34a8699064e05bc94d52c9843e4b1e94d86a1064d4b1608292b58cda0c42955cc6d23cf1b1429447a198b2313427d8c6907ba4aaa3bec5190ef91b9e95a86e713da1e842098c6d0d8a479a95fc6c70bd51e8695a87a118da1b140c592bf23214b0e34092c18f6a1d2a95fc7a1256a062c3628527256a10bc62c8c4d0f42138c27d8c6907960d1c61292bd82124aa43cc876507d94aee06880cb004548b6916814ea57306fc16a817523294ad695a89eca56f1dc43d244978f0a125a95acc710f42098c1a48c34a5671b2494952b18896480a957c2d901f9479e8f38c4ca55b109462652ab8796448a954c66f0796130a953c0e905a94a9604383f2a5471b1c94952a18cf21382949c18d25254a7e1bf929d8c52037c24b47a18f4231b294ac0e505a51e8694a86c50a2a1b9c46388c50f4230d41a589ed04ae2ebc2e691a3a536059c2e6929b02ea05bc10f8249038616dc2a68673234617fc19452998ce6044c13e83288f431b9c1aa82fb0f414a5663892950d924a6294dc21f23114a566389295253330d413189eca52f1adc27b81070cd60f2c340928909854a56373819125270bec8e852918dde1bea938c68124d31bdc3eb51e7884610646218c590b2a479a90ec16702ea03e2373cc6d0dce49a2909c56303a51b9e6398ffd165249c4594921d242631344f68431188610bc62c80850dce0d2455346e7809a0cac27b818100e6029437386ef02560414612834324e1487690e8c4ca51f062c8c8521da43a310c21189eca51b044426f528b8ada0e82944c7470fa94a1e0c380d3029d4a1608d867909bd4a0e35384a4a5030c4410b9188a42731c49098b28a4f7030c07c527981ca0c0a93bc0e501f549b60c58526a4bb17348c452558bae4622921c66d0d0148e637486f2a443034c07c521da43a2ca21b7c35506dd48760c7927aa42709844f651ef8e3a1bfa8f6c38909491ee633587b8a3cf172c2f551e58b9a09228e7c0bf0c0a0a128dec007002603628dcc7b50d09464e0cf9192a36b0d6c93b51a7806247b28d1c35b24a909ee1ac827a84970674125519b833a49e28cbc359243945be1ad92128f5b0ec43d649cd805246d23f1c19d24b911be23792388fc306848b747df86ae49b23eec50f24851f6e1ad92208f9f09844e647cd869a47ba3e4c19323351f1e2d291e68f830de48f247b98a1e473a3d9c169232d1e8636291bc8f3f154c8d3479b832646e23a9c551234506960c981a4843b065c10e421b832e086a1e8c37307a10e061b88380870b0dc41c242bf86a20afa0dec195037906e60ca81b8837706540dd41b7832a06da160c35105810aee1a882ba861b0d3c18641ab832606aa0d3c193034d06b60c981ac84ef066413b4361869a0d821c1c37107050e1e1b8838688870dd4221444986ea1122222c375088912fe28784be8987143c26143f18a260fc225ec50f09791bf63a986fc8ea31d4c3a847438ea61d0a39cc7530e7105863d081608deb1e8437a47678f421d9a3b8c7a10ee11d1e3d0879a8e471d1c391470d8e8e1c32372c7470dc91b863a386e08e571d1c39540058f3e00123c8c79f0f211dbe3d9876e8e5b1f0439647858f821e123dac7cf0f991e5e3e787968e7b1f3c39e47a38fb61e8a36ac7db0da91e563ed87948f031f6c3c047698fb61da239dc7db0e751cc63ed87308f631ec43da478f8f621e3a3a2c7b10e891d763dc875c8e431ee4390478d8f921e323bac7c90ee91c7e3e4871e8e031f1c38046cd8f8e1b323bcc7c70ef11a4e3ef86928fb31f8c34947a78fba1a4a3d2c7e10d251e8e3ec86928a731e9429c47018f4614e237fc7a70a71058637f81608dfb1c040b046f98dfa058236ac6f902c1001636a80048d9f1b3c00246cd8d9a0012185c34f06150c3e1a7830e86230d3c18844c18a1e130224ac5110929125e288849687e7144c1f943cd86e60f321e7c373079d111e1ba84468a571454295436f83220dba915c5152455480e28c9202a45f067c917522986f648a28eec56d23b947ee2d291faa3b70de48ed51e18c0a47828e6c379239947060c591c0a33b06848ce51c5869e47128eac37923a946de1b891b6a397145c8e5519586b64652058c357016109261ad8248849f0d6c12744118a36104226cc51709b10f8e1bc83e287bb0de41ee43db86f20f6a8bec1a122f9102e28d840a8813146c204440f8a36103a168c35905a10b561ac82d485af0d6416b445986f61162194c35706510c8e1ab832286430d5c19041d5833a07520e8c19d03a1075e0ce81d684ff068413f428383420a0a230c37b08c1116e1bd845a839f06740e743a186ee0e82253c519094d129628c84a48947146425142cf86b20b3a169c35905a532060448c80850f068414342818342)) (q (ReplayFast.packedGroup 6 0x38dc7278e1f06e238f4156823f06ae0d6c1aa8ba117460cc45d853b1a30a06ea9d7c2371c213ad6005801900fd1f260ef81aa850f4eb471482871d6a1f24136937aa75b0d5c1ac92aca757190c30a43cf89760f3a9cacdf3004e384272cc5570afd0dc672c939506e14ea611d85ad04554e9e2f2859886e339641b893a704064dc28f7c5a523de47ea028c02700a14e9e0ce835906b606c21b8c3711d861544720437186e239629d2c7350df14e2e29d85b8a70f18648eac5430b713b7e131825b178d3a962d591d486e30dc47204e318c86025a1b8c3711c61014604c80509c634e1c7528ec31be607e401483b1007a4d22701c5430c350dc69c3835706aa4e8c7528e411ce64e941b8819305220a5c1458ec91d22380c7148e831c620d2c6f9847d028a08bc014803d1d6a38449c58e669d4317e405a847d243d38c61ac835b0c3e188429e830103a1380e1ac835b03b2074429e8e311dbe07e47014e3186ae0d540f98ea11c624da430f53a59c820a647394053807a014a9d1c35706b20d6c9d0c28104fe14f400981d6a6f70d5c1ac8ec926f639ca9cfc5b500da08aa3cdc02905321e6a96bd2d70afd4e769c881a88f5b00a43d6539582ee05a41ac835b272a486a9cdc26304b62f129ccc20323c54e5e50689d104b228d29cac20701fd4e4e1ab835926f54b662a892d90f354e468d88052a71f46c40d4538d8a9e19043d6538b80ae02b40d48005800a1c2a9c4d16b1a6e1064512538786b20d6c9c2c56d0092075a9c1c5910cb94e0600881d6a39b16ac8e643818aae0e023d8c05b0b4a0f3a309c7090f62184a143c35706b202fc3028286a6ff16ac2dc537d9866095c5d6537b8bf60a02613c32f184d4de60a3806300fd2aa60a3915e953717e430f4a9995362a641988aa8a6ef190404b40c9805e03229bac5610741032606481aa835b06b430a93738f621c229b5d36b06054dc60bb816901fd4dbe2fc9228a6db05dc0b480f8a6d71a74355865ca6d3034c1a552fd885e4bf29b3c33b0f994d961a7866d0f45306e9b28c290662306a9b2c335067632929b1c33101be18a413782db057a1f349b0c7310e914d7e54e8c45066e306a9aec19f033a0922970c60325c14d6e313826f05be0aea9acc2e90c1a43a2612c02324a230929abc073030204aa9aad189049a088c0e1854ca6a7063c07385270d2e12929a8c5ad0b714d3e0b684e0a69b30649a68ab1196b0cfc65a534d830e11fc19588e311ca47fc07c814d246a01f48c0534b831a0d9a9a4c053236206aa9a3c11b0cf213729a2c6c10cc14d0e27f93418d8249b299fc1050cda0c3a99ec6c1086e464299dc34906d90afe31480df057d4cd617e9334a6731cd439f533789ee30d299ac6c323a130d619b8c34a6674ccc0ff81f120414cce79981f31df94cc68c184a4a65f03c425340bd8c4a192a05cc0bd017205fa996c4510a0d4b165a28b9d258a29fa995c18b09fe1492994c357021e05fa993c10f064d4c9633986770a994c8e2eb8091081d31ce06f8c72a6434ab4803531f8e7a1d2a4fec2db13f94c7608384e923e94c6e2eb80a3012209343e081c103860e842085319811a07241265317819a035401153158896128a0dec03b03794c4e11c9286a4ab175c92a53118d92149a987c0d302a14c361a491f0a61719ac3405309988604a2983c34323e14c1634f919d05a54c0e1a39218a5eb09bc8e252d381323cfa956c0b304fd4aae07884a4a4e34944126526186f60de426d525581220932639c62905791db607f80fd01aa460224bc4970ed931c637e877298db1a5434c84df18b305bc3894aa785de474434b8699154d3136934812a98871bd43a04c35820a19b4938812a984b08848c44baf81ce47b2594c16f09bd27b60df8249048e1a9c4f64aa7837e09344f6c17505a91b9e22586ea8a530d0c97a42b9843e028e0489254812f27b40518aa7012e4b4c61a833d18e5028e9568c710a52104c37392df186a498412b8b29175e31b42e686c50bd6165462684231885025e63992ad18e2025c051852908264aaa04bcaa7012e028e0c78c6c812f138c9568c710a52025c04f80a30dce4c0c62c85cb25ba30d412e825716522ebc04891892536309415c82311c194c0e29484191899479e0c591e6a60319dc1138326a5c70d5c97152f78ad20e82976c747020e19ac0b0849309814ab69568528982b044427d8152918f460407f48c582561e8637a874e8a534b4c61a89ed182a4bdc131825718e22ebc462807b18da062c362852909f616dc8e6840d0f41231660a8257175e31cc37388c7118a4bb4612833125ff3e2404c8f38a5fb1b148c852fb830e053297cc22d04294bde9698c3513da3054553826304ae31c45d785cd25ee31b436282312312059c8c852f7982a31cc373833d189a01cc7c452d38dce4b4a97ad2cb043e0db40b18167258d4bce350929aa56b041495a52f18216043401152e981ce129295ac337256931a63cb876a98c3061c06991ff0299305660a89ed0dce31b40c591f1186a09741318257165231c45d786c5085e173462c8527189a2ebc373818b118e231427184fb09fe31a46308621257a309408787df043e4ba41248147037e4bbe8dd846ea57b0f2c95e52eda592059c97452eb8cda0cc434052e9821e1f7c10f92c9029a02cc11d803524a14b9e31986b0a5cb) (ReplayFast.packedGroup 6 0x4aaa8b5c55d0abe1ac2864c18926753eae27e8faa9fef189c15e4ff1868e3f4e10f93c29f57112c775c11109b93b660c585249daf061c9104ed38d4e1a84303923e9d0f14fc2cc4e799e920eac88e4e6d8b4e1532735c565073d399635786a70a3203bc2528e63808605fa730d16b146610746b44e5f9cbe297c2108a329cbf109c2118d8a838b071416a4e5783f64cca723ce470142027c7754e479ea202647d543a99cae0ea41d88e468753395c7a283a91e99395e7a08e47076e4462723ce472265395672a8297055e430272acff305323f32729ce5321920abc7e94e5385320a5c7fb4e49a2420a648584e47876e0eac88f4e3ba44645940ea4e3982e605c470ed2e1050938662888dd09c170cb41978aa29c0b09bc1594dff9fe2411415791569bf7173c2a64deb8d421c4a3cdc085083e16f41f9472783224c42380c06b099a0f8237fc6c327811b7e081816f2501160623484751d9a489475c4557855e0a6c71d437582f205ac93d81b91cd615c49e74313862646220dcc1b906ea15c43cd43758a32146c72341b98dbe06e41dc8ed2837337ec39386df005215442b885810e020dd415782a50dfe06e42ab45819bf61c9c36f81f90aa23b5438286d11bd616026fdc57127ba1b7c76983b9279d37ae3208ed2888f146428d8446963b02cc06c479b82f205ac93d87e08dff146428d86fe8e0307e40d54503828e140a37fce7924a6394a36fc5190a3637ec9298dea8aaf146428d8e8724a639521bac1f90f3506e61e78ec70a32146c1ba85590aae4f2c76383750ab24f3c2ab87270aaa06e49c78231047215443518173064e4ab41618e5f1cae47ac155803903e637ac0d386db80524e421bacec703724e3c9e783cf0dbe38741ba8e6303c2154470280290bdb00ec9ce43758a2e473476c93d71db60dd47638551032606cc16182310e4e45f473685ed0b4a1c0470286db03f200a402946df83724f3c34d86a90dbe19749c782c3255a146c28c92530d4605cc37f832704720f3c7638de5163a386237fd38f05864ab428d851924a60f3c76383130462386437f8b1d83f200a49c68e1a8dbf06e49e787e1079e3b1c34d86a90cba2c7436f46ff9bfe1bfc6f84b1d84622c7236fc5511c16386c6f281e10c821b7a58ec17d0d5a093c7638517239a08e40f9820f1c7239241558b1c9c93399474d823f0c822c3a58ec5170a362c6c04b8b23163a19041e58ed69c73395c73086ff85564dda0dcd38f27ae4f3c3f083cf1d8e38247288e4b0a9e17bc28b91cd1c924f5c72583750d4605cc11c8231064e38e495681970b4a0ad41618e350ab2079c11f86ff0db206e29e7c7e11c8a4e3c9e793df1d814f3e9c783cf0a2e38548e693cf27ee3aba9e7d3cf1d714fde25d87e127ee3b1c28a85190a2e146c1e19253041e07cc5c646df80521b7a9fbc5150a2e353a9a4c03b26914f3e23e93cea7e70b0c1404e6b875a3af24e6c28306511f861e782371c290f3e9e483ce8a7311e49124433807627321e7c3cf271e14e49e28ec70aa211fc21985d903e61c6438286d11d7a3b5476686410af91c660168752886700b42a885150a363b547668ebd03e619040d487050da216041d283b308663aca29cc3cf271e3b1c9f9854f27de01c4351817d02e63abc75c8e451daa0dcc2f78035046a3a54116806f064e39ac0cb85a523de14e418387191cee1f1c05987e104fe08fc3d481c51cb94fd60568276a7e74e3c1e793df1d994fc62ac803b03da06ea8d5c551235514160a485150a2e11fc28253ef88f64f3a723ce3524a6391a9f4c5fb27cf11fc30f4c7198e20fc276ac5190a3615642ab84479cba494c75443cf879e3b1c7668ebd0c821aa434d865d0a2a146428d8df7004e0ee42238e5d24a60f0c6ac44479d7a0ee476686410a9e156422346df80761b7a769c5190a3639849298ed28e4f146428d8e6324a63b52223c03b03da1b7a1e7c3cf1d823abc1f492250a2a145c75c84bb1b090f3e7168ec108c611f49f38e6b1d5e169475c84bb079e1d8c3af871d0e4e111c73b93e927db17ec9f5c0b305094fa6182920ea7cf08bc23e80710a2a05ac0b9851702a63ae47578ec11d2a12ec0928af4a7cb0b0c3d553e3823e141a3c2c7850df14f8617c861aa7bf145428b847f0a014f76061938ea7b7145428b8506a7b34b0433e53d78a32145c8f053d582f205ac07f538f82f205ac07c4055804e02649c78054a7a708fc0dd53d18bf6186a9e7c5190a2e4f32912c5f924494f3605a845aa3c30dec8f053cb9c32494c70553c98a2e146c9e3c5ab07b54f1628a85170a014f0e33c811b064d4f060c682ff23a14efe0ce819b04194a2e024928a9df71afc3324ef385ea0b521e7c05907d20f3a778cef305320a6c7784ef39de60abc77d53bd8bca16e429d85a90b4e47a49d353bb8ac20e7a96bc1f325ad4ee62d583de8b6b16d41f053b78a02044428553b58a02142c9d9c11109c14ebe16181d4837b15640de46cf8ec21b3a997c0e70941393e31d932e9c0f00b40148ee88e23089408b83208a631aec1b08e3d0c9509d67038703035614c429682750e2206e2703d1850e4a381a223c0ad0be6111a001c00304ed38f63a887c49c3f09dc39586fe9c0f06e429a8274850f0a1c9d78e0706ae0d6413f92ad050200642fd82391c3d38de1dd85989c3f0d5c2a1835b0456))) (q (q (ReplayFast.packedGroup 6 0x3dc67b8823f1ee53cc679880991efd53a619a8ab2a9cf47440b282d4a9cb2f6c12b8a248ccf001c33354e397ba095c67453f58be24fd2a2bc6a10d4e515aa70c26f2611537e35a8d1ca7f31abc35680b727f15376112806e8d7b1af41b054db805e3f9aa6cc6bb06c1535e5628caf066e3472a6ad0c105224122854d02721520a6488541bda30a06f2228c45109c1534e2fd828288a3137c228850aa36700a48d94cb1808a52ba552caa5196153468a08299216d533e87e83b91e6d533619f8d229cf339e489754cb8aca0e6aa64c293214932c66908ac7066e32c2998d0d31fae0a6c84b4e0b809239aa13dc1c504f53086a40933095770cb419c833b15752ad67058cd9156a0cfc61054c7a62e03e2a62d4c11315530e1748c8ca9671aec35e8d5ca96352c4a5984ad09563382906d20d0aca0f0aa60c977095a24b29d5c4f709de3612609c62518251e8619d93aa824f060c19c94a10f42049a611c33906762bea57cc76f0de52ade0c18339118a5282552cab7154a0cbc6114ab786720cb455b4a9595f2096419c833b15292be619c833b15f152f635786a10d5a1a64a5e54af8d5e1a843568699295d52fe2d783dea97b085410782f5295d52ee35786ad2973017c02e817e862b02ec18a827ea96f010c1cf54b584de31ca732c6990d4e4ba47328526a96733ac2548d08a963344c67184af1a0139962b28e64a95f488c0eb54ad8b9610d2a55c28505ad52a6241848b0bf2186aa53c60d0c162a82a52d3390615526633584ef020e5262a06c1050c1e0314702940d024d521e27e9486a9471a9c0e291a101e239ac55384a69fff1a6435393829e2b3c540f88ffe8abb15742ce50798b92172c353947301ce5204252923f002a0e7a782d07903fe3c127e0c0b3155139967e08e64a943060c19c8360a93f06740cd820aa93b114c303549b83e23c5aa47c513255219bca475499825249a69349216a92f059425140ed85a60b4407681d2a92b1134251545189ea5142a49c19d03420b42a48d1cf0dd5523e3cb87a6a6134cfc19b8105261152362ae8598a8e30e24a384dfb8ba637eaa45c6b50c16192aa44c1912669521e2278eeaa8fb0c04a3e5485a9021532a41d253078903be251849f01de0e7aa40c37b06ee127aa3fc0f105ae1bac553c1a106f618142a647b385de2a9c0df87b2a8fb1a643538e538b2e1992097ce53025d51ee156904ea8f30a6c80954778cde04242605079a0f23c12a3ac26d0c0d51ce2269202a8e3113424f4e578a9a113437541fd9cae07f2a37c18f0a553996353839b073e480c93980131cca11ec09a80d89f4712b41bf80731f4551b617a81d6a8d70c0477d54698bbe4642a33c60b0cfd5196049817ea8c7039c76b54618fa21f543df87710c9619241d692a4a8bf183c3068b86a86f1294a1b849ea8bb35846a2860f1889516e6ca860f189d51669548c6998d24b92a2bc4e102da129aa2ac087092f037c24b54538cd6041ca28c67f289f49a4094544d8796440aa25d44717f251263088096a88f18343058ba8a87b1ed43b54f598f7e1ed4306943c892f0dfc31484969e0b3c140f98f58a88b07cc0ed8f18a08f5114823507983e24132823d04703b641e2a22c1f303ce3ffaa21c1ff03ca07c4801540587525014107542d8d6a182ca1654418032004c0494e5582923952a1fc1910a55503e07882d6a02f104c1e3449581be1252729c1ff03e2394c80b90549cab39548248fbd0536403a097c12f281d50f633e868d0c95405e14d82af202d50ee14c8f26a873058c26e4497892e0fcaa1bc0eb08bd50d681d81f11e993d567aa81ff03e63c0aa19c16d05ad3f06003839e9eab411c0f88f548f7b1ed43de4e539ca63f02a18ce6b0751482e9058f48a85f0ec4818542d89e21a129fcc0bb02fd46e68dc874aa763046c089845e9def3bdc0d4530b81e20b52794d3b10e053bde9fc87029de3060c19e87cc82b3041c626930a825f068c7788ef7052e3ca2096c12d02b204baa15c02f035150a62099190a84f1f2c33e5425a4a6477c1235423a82601242eb8e6aa84327c416f89e0a83f01140ea541da83a3ccc0f38f0ea83b07fc0f2905ca8372cd416d8b2683c707ec0f18ef8a83313e43935417a07240d41da8f00a82b046c19454138092074aa08cef903ce3c22164c0450591400678281e520011c3e0ff855927e21c3c2bf540f9de23c2aa06c72d0de1502e1378ff6a8131a643538664a74b463c0bf4f6b9ed6026478142bf857e037c9d247c38ee21f0a8c3d18703750b2616481d4a80f40e478083af20615016024839ea8071d3439a82bea80310dc9ffc18f23214ff623c9202a7f705249364fb39f6602647ae53f98e2a1f1a9fbc0b908c14f7e34c86a70cb94f2e0df8ef2a783189c326507da0fa07947ae53ab8c1a0ba4869539d821603028d3c19d234d47be1b991ee984b4d746125355a4224d5213dc54904f54e462a793aa80ab07c402a4e6d8aba39b271cc0bb1c714e3601681a8a5cb021c97252c9868e4b22954c109255106c60cd81b0a6ef11e454d536f8d8e47420e2c0ed038916062318580a35700a48d541bd83da06f2779c0e51de54cfe19b933e982b062c60a533b831e475a3e3c1970f8d4cce06187e0a62311f49b741fda66607bc0fe8f08a55713141f05281806a48960a480d8a44302bc06c51eb8c76) (ReplayFast.packedGroup 6 0x3c6467c42e185c20bb464a4f1985ca31da646cf19191a0b941768c748acf159ca114b8997122d92646cc8d05c233aa735c3fb1cd546e62ee855ca36315942a64e0b9c1634fa872c5af07b541e62768dbea05b094412f8bf68eeb1dd43714b41820e04145a050038ace074278ccb4b16d20b8c5974f0996f22d341718b309df32d4c59982e3172d0806234847322b107aea219445282107a65848b4f04b22e0a0f0d1b1034907760f481dd1e123be40f58efc83bb07840fb81dd1e3107860f08f3283d340b410081e903ea400a816d02d1ff207b4810502d83f2077c82e4faf8ace074a0f0c1e11e1d3bfe7d78f3d1dfe07847884faf9f5e40b40f68ffa9f5f077c0fc90649efb12b425789629c1712ac6a44b89972e12b45c44c7f9e6e43f41db90f48c0b181463f4cdb9aba0b8c6454cbb820e041465d445b8172116a658c62705752fc687d83e521e52f261bb83c2976b0ddc1df4afb817e121a55cc21f021e0d1c19349f189d646e24d2c66d020a513c3404743816a181a228c11508a10cbe1978331067a2ae2197cafb065e336a1e4cc2904ae2e9213dc18f0d321a9c5e441c5838a063c34c946929e107162d386992526071435392890b92172c2ee85df0e86269417a9295292609b455391c5152653b4a6f89f12a1a48fc2fd827904f6543c30683c9013e028477743c98c1a4d6467f8caf0cda0cd41e49426952706bc10a49a58e864a2434c9293038a47144d2950f05be542a4d2c5cb0d324a4c2dd94ed2a26537c4f8950f2a1648fc3068627134a33fc2898a93291e32ba549c5cb0d324a4c67f8cf50832177c6588ac50302541c19f8073176a05647d7822f1a2e046c90049a58d324a4ca8789f10b9616ec12b818526ce2fc45f387490a2634849b28a9319622efa3e1c44f0a151d0e94485df0bba172c2e485a70d4e1f0c3a182f51de64a5455386eb29051d0e8e292890b961a6494985bb13be27a4a6f8a631482284c51989f90c1a0cec2898d21134a32c43a18a069a430cec7be94a08f874a242ef85cb0b92169c34c92930d4e34848e287c305ea3bcc94a94a31c164f4450989e905d24d648728a2b14b20dfc52247c3a38a4a242e58d210d324a4c2dd89df29be298c5208a1313ae27a45128a3313f2183419d86270f865184a1690789963061c2ee86a1068e043c993822d196208528e2c699252653aa1f8d4fb146d0f2635085bb0e761da48e283f10792345aa5dc72d1c090f261e4811909c15216a399484a91f0cd43a1c66d0e8550164d3899b143145c6141854923013fde7c180991e692a560b6817500de46021fbc5af07ee0f6a544cbd1152a0cfc54447d9831e0bd48b84743869e189c16f826f0fb21ce43a1815d9fee05741874bd1a9e6098c5e852898d324a4c68c526f89f649b28dcc6b906624aa494492429f130cd46534f7d89ee46e23e1c37f095a1f0c05e4ee59dca3df404c8f2e976b01cc20c8f8893ff067c0cd823a93fb286419f89e08f4f09bc3d3873d267d1f0e3e192a493e3347412b8c069337266c4ce833713fd1abe5da89f0838b071493781870d5e27f42ef823723ce085409b8cb0838b49bc0c3807b00fa1a6494986af0b9617244fe86a10b7653aca769513038a177c11c8231046e4c9c10a8cb102160444011948f280a083c02483c0838b039417a94bb0389546619983351595545e27d928caa2b0cec19a8cb2aa2720544868257113154461378cd6a9db205c44d8257121d5016a0294eca91f537c5098a4114c628cc4fc8a5b140e0d34a47550f9862095c5d554df8d76537aa86c08501062fc2a85cc7d04ae2ee2a4cc33f29315426a6790f8aa0f33d427b8d1ca91f189c275948eaa0b1ad461a499b86620cf44cd4f73883236c2357c9fd0d324a4c4898d1924de01ec03e86991ee61abc0cd9180aa07183435a818505d24d9c71e80bc9ee7063c7b9922aaa030aa47f954ff9dbe341c12b8bf6a97b283c525825913a5458e61b82df190532b63358cac99630bd42e48cb1041d1abe0c3807d0d5e1ab4a5e820f002e038c020916301f153f611b8214a9e72f4412b8c0aa2c3458450c526f93fa08dc33394bc976b2ed413194f2838b1a9c0e2929501264fe40114cb18d5e1ab4658926f03ad53ee67c825717d548e691c80a493fb27f42ca94f18b4e16e2a10c0e524b131fe05f845e976b2ed463f49fd8bba52324efc9df2842285a4efc9fd05d20b8c4ef49fd93fa025a3d0c9e30f4228aa690d3891cc2286a544cac704b62a225e8cd2104b62f424f8c9f129e227ea5dac25b176953e6306860f149d269e4d3833b067a26624d3c9a7067227baa7bc88d04ae23eaa7ac81904b21ff2a79c257177553c612c89c8a9df53bc4e3537da6fa098c12d8ba2a9df27ac12c89e0a9c72fa412b8cf6a2c3277412c8a669ee7051c07c4d1188564ffa5ffcf7329c52f2697483fb232129565059161144d27565e48a5513a92f265e4825b04ae34425e4cbc904c62ffa52aca1104b22952a76cce704ae2f6a83cca4920f2294aa75ca61180a095c68d4d19a9d653b468c8257180553b613194eea9d753b452f516184b2273a5e7d4eb179e347c12b8c08979f45845e754eba9d62992a77c25b179553b64eb8259142553ae8b08a16a8e31a9ca388dfa9ee7098c12d8bc29ee302d42404f1f801a006c03f4f179ee2026478f823f1e2d)) (q (ReplayFast.packedGroup 6 0x297420983bf0712143c6b3851314ba104c6ec8d87077e0e242878ffd19fa472451f8167089a254c24c837b084a36ac362923f04ae3c2492e8beea393144c1c4850f1ffa33f42958dab04c628fa6c3cd8723221a64925853d0a76144c28785111b3e11841c5801907c210226c3c5130a1e14440b281672466367c1c585d3081d29766ec850f1b0e1b1452e4e01805638026c3cdd92aa2104c7fe837b0a1e1434288919114ba05a4aa98d870b9617f4389840f2aaa108c6be893f2391555628685fd06f6143c288881114a2472624c839523921ac2aa9c5130a1e34d46728a230b961c4c2da825701462f626c3c5130a1e359c2118a3e94bb2974aa98d5094bb361c52e84211461361e21184271b0d554620981672322553e362850f2a9e5544aa9cd2b084a288aaa8c50f0842109c518554f8a1e35446c3842314b95526aa48d4e9bb3143c6ec8d4f28e3143caa44dd98a1e25fc2898da90a22371c1bd841300ea37646df94710812553620780672a9716ac1f04dd98a1e104c7658d852a9637642128a5aaa97144c2878da90a22371c2e5950b1bb6183c633554994b6551e2118d84aa8b102420586a72a8705d42534c5994a610946bf4b298812102c3508b2889b7136426d86a118b14a8608d92a0aa8324ac6dec8150846250a6d2c5130a223692523ca47084a36f2a2bcd811b06182c6b847238a26143c3914675a8ae1022338c6710cea1532a9fc6bf1f9217aa6d2cd971b4a182c6d3553d8a2235fc6a4842314a5296652c860b14ad3b766a78dad9b0a10846ec4d6f80d60f826b6c6a70802129a3bbc55f0c6615323bacd6f0c1635b2391cdad0c1636ba064c0a70191176e2388ebe8b0716ac2a644298a26143c02d85a507a101d6289850f0a22371c1c48da8805754f42c1802b046e384a015c7231c5600ac289822d046a39a474985db013e015c09084290eea01d2391c513006a08d4749822d1cd2176c04f84290eee1c8c3d481d904ce09ac11f835f1cb64e647424583aa7a390c6fa91ab1d761c143688e4303f23b2c2a786410bb6160a700cedd076a3802a9ec3b3076e37f2a86c6bf2a1954ee360950caa73190475d43cd8a26143c1e6553788f648a23c5c4671d751de675d83b51be902a62888469096202a43bc878a8703144c2888380879b01641e640a98a1e14440548444aa6b1b1429155338c5e480a1c1c03d07054de60189378886702842194219860e08fc10c55258d8248aaa1dd1d50c354e269c48d2ca85f0d6431886b0a82316dc2a653f38b9a50422dac06d0b6945960249532a10f063c2924fc98b0a15327ddd16503ad0996363929304c938ee7dd82af05323f22628d087211e0ec478e42699e0250bc81d42658b9a1b1ca9285eb085e0dbc8f88235086209a413281910a2a0d5429490c9047208bc124918902de0234a9993f305fe0bc471d81d50d3e47dc974941928ba54d4a1d809718a212bc9054c51988e3144631543ba87607c4a035535a8be2c6c4d58b2b162a29b404b80732a0b13dc0c09504a7e74b849f955338ada0e7aa1dcf0103e650ea805c63709493eee7dd829b2015529e29d859ea56b4b841404fa383aa0b2c3584c5b93ce53e45264c43820a4ad4621935698a31834a538c5b13ce3e8c628545da8ba453461d860d1a8506b62a981acaa6354c44b789950c1e232aa98d14d12da183445c53a5a74a4652a24c08d03a945363059448a12b041c9ab45fd8c0217f43584fb38c661ac430084a69af335ec623860d1af109a61aa86c70a2a1734a93836f0c36187c32887270d6213e42d485290cf509968f882391f361b1c11e95250b9a17ac21791f1046a54bc81e82390bb20d74132914d0bb208f4132822f212a1f1c38b871f1f6609a2a97d3b90efe54b6044918884cb1c640f987070e420992a95d3bb0ac252dc0249194aa53158c0ea55278bee17d435855258bca3ff2a91c22f049154861039240aa3f196431040d7819e035c92854c792ee25d4a63531fa63e0c32a8ec62d0c561532106c1bf13da08b4106551b998e0984501551385f2465aa86c62f0cb9542e3179507871247b40ba840ea9ff10bc2e586c50bd553ee1ea8410a9e7006c1f054ef8936011c1d054ed8c5e12924d4c9a9161a270412b8b54a97b53fca5e54cb8736532ca51c5690d615246a4885a0a8bf517ca51537d85be1aba369cc1b0da52ffe8ff814e94ab2ffc52a4b03a6fa53ba4d4cb0304c609644d44b039606096c4d854eba51609342eb94caa9bf1b0429354d781a2032c1ad925102fe043495d54a3812e2e143088b9ea92b2d5c4e182631735456617a91769de70cd419d8ca88c47188c77946d399da0cb466040c789ce11048ac402f805e06ac36980c6a923082c2b18598a91f14f42cc5487895225b2a41c53d296d45c60d080e101ca45c2a39c3a100861c4aa34c5b107b55186a4891a0a89f1a5434f865ca88b039416b544386ea3b1aa11c18f28271b048c854118b264d9635f85ea83c302640f0804ea6b3317c616826313cd4c2e29d85a923d2166a002c19303be00ec00281a4a5db059c8ca51b186ee46c2952ca7316b20cdc59d4ab5956a535a944c633292948362e292a4a40319c4a4351c58c6651ca8c9c63b26153c662b694129e1305a48c94e1f8a1e4bb2638c51318e106660cc8e1e9c172f249064c959c163562170cf0905c2) (ReplayFast.packedGroup 6 0x1014203850f089e136e1c49548880b113c20380750056104c20284db165217e4225849912ce148c2c187128a47173c8d84405889e101c03a802b0a1a148c0b7817b080a549c2c1869f0c6e296426e4523889e101c01584130a46295c35085f7081e0e24aa0824e94b3112c4b3824e94af1434015844f14b2104c291840700ea093c52b896694b317e426e816d02e235b4a934a57889e00ac286844b09ba05b40b88d6d2a4e113c209840f0712148c1e98379080e15344bac7791255113e203851112ea113a51ec51118b125d652b8075080e14446dd850f1b8e00ac2098a3d15e625dc4ba85cb2402044452c861b0b0a17aa52cc6710a9a0f4c26f4a3d882600ac2e584070a2225d44bb811f147a186c2f585852821295e03a84070a2236ec2878dc709fa374c5798a57067e319252bc02b080e01d42888dbb0a1e371c27e8af31afe374c27186090d1e057c345867f0faa1bd49ab8a52947b14445798dd30a1e371c28685f52a4e31948df8355067e0d2c6f147bf8fa21efca4541578bee17e4775407580ea18fc231809b8c4200aa03ac07500561824347815f02b61a2c288840702ae2bcc63280c501360caca288dd28137101c288807502ae2bcc63280c51c32118c0158a3d1c4a295c92680b322be294c6f7809b1c19295e28785111b8e32843d58e6f04de335c523c11b0cf20c92522c2ff06d128f619f8dd282af118c015861f0bee144420380751c3200ac231850d0a1e371c4bb8975147a187c2fd924d194231949d98d7f07a6055c5228dcf0b96549c8df95111bc12916288842514a528f654d802a94771944358440788264ffa03ac41300ea059c0ba8407147646442878a5b1bb628f4aa38d4e947b18bc8f64a3b880e01d40ba84630056143c31f8a3b147a353c8d191ec947b101ca388a3b80ea059ca14440780ea059c209919100ea101c2c1862f02f61434015952708c6187401547759a5a28942128d56889b1a7c24c844c8b0705ec0ba850d08261ac42c18377072a0e24aa086708b07129c2688408880f01d40ba86a7080e1292291c5d3072a103a210c4211b1101d601580750a461a9c2c185f92405160e35394810b0637ea291c075005614342098713081e0f641ca85228b07143c20993ff12fd148e1bc85ab14b9093e1bc858280eb118c015850d082601d4389840f06f20f4c1ca83d90a9a48bc0ce824f1cd2396c291823f1131148e29184c51bb218621ecd5270bf217d40bb84a28717063c97e40758b9653c2015c38b08264ffc209807507160f6434b8a3d00561b1428987751b3a358c2128a3a8eeb144c765838b0d8200ac3ba86c5148a36e43058db6948b00ac1c586c11d96144c2128a43948a182c5214a3d89f24c540b28524899b1a6434b950688a714f42a083951bd500ae1c586c526fe104c01583d90d320e2c36086c508120e241ca85991d890f661c5851107b2114c36086c51baa36042128a5688a7104c9ff838a87b30e2c03a8ecb0a2614442098453147a182c1ec919102ce369c266871287b33b2c51e860b0716144436283d91b0528f6209838b00ea144c2888a471b2e13e429186c51b4628f42128d64948f0e2c03a8413148e13e42918c6d0d8a4dfa523c38b082614446b893ff0d8a291a229c63f071601d4765851108261a6429184f928ae36942e58a4707b318fc3058a59084a375a1c5c51107b2114c62b838907163b2c63286111ba5113e62c8dce87170f6422980750a22104c2278c5706ee0e241c6838b12ea36ec3388481090e113427184fd0186374c5798c9907aa14444ba9316993314444ba815b25421c4c66b86a71bf651d49844c5788260efc229444f88a6104c1df837b07b2114c03a851108260e241c6838b12ea36ec2278dfb0a9a0f4c389816702ea022ca634115822a008a266cebb08e2119c75f84c51d6d0f66289845308260efc1e3856100ea3b2c1ec8d9b1b6a184462b43d98a2625544ab86710a2236840ad86e7089612042438fab1932138c0618ae71b6a0f649508ccd261209bc62b43d98a2636d44aa89570ce214446d08fab15ce030c27186e71932112c0ad877f099a0f641ef85431bf2002c62b8283065253846664df98a26255c4aa85111b42460c251862f18ae18346d943d98a2625544ab85111b420f6462ad1c50a990eae1d583a7076a37e21d5ced1075637f2229c51308a61de469b445380ea3b2c286841318aa0deca9e844b08a61de44958d3f1bf637ac24c83950ce215341e9871302f61ac45128e011aae10946964e018d7e356c3058d589bd737ec204840f07a605d4805854c8bb7176c75d4c5598aa54f26dec16d02ea37ac2704c5580ea104c6d58c550d4e1a84200934f0945315607384131b560e541bb807509461a7c319844d0e260f4c2a6892b1c02104c6d584a300ea0f4c1bb8dbd0eed11360b7840309c101d6289850f0a22104c2268c551b8e36a46d580752a9136ae250849f02ea1a9c2074d878a1e14446e386a7240531566d58a518a22143c6c3850f0a2231545288d47084635f26ecd4130c5e525a6d5c44d1b56480a6e4d2c306c136ae209869727fd2976a79854c889b1444226850f1bb2104c52e8c550d8a37247fe8d0d04c629426c3c6c51b9235f42128a5098ab144428785131a22367a226c41314ba3b2c289850f077e0e242268d991b5e184462a444d8a26)))) (q (q (q (ReplayFast.packedGroup 6 0x2966363836894af14f430f4a51866a057251ec6310cc925fe6bc914d28b525d681a83e72065259e2c6854c8f8b1a7c25347ad834638ec85c82971fd91d862a890e08e2f16e429d859a8d9f14fc2cd42b78a82166a143c5470b7109d62a285b884e714ec2cc42198dd645fa0f0c35b0d8a173435841bb85d20cec30682b2836f18c41694169a5e20532090c6cf037500163e2832b02d205c41ad8005045a08dc73387ad1c2206dc7399393275a3b24714814d055a048454241b79c220cac1b8835702d205c41ac835b060e08645d98717056e1d8474181b723c638a40a68121150d06de1b882091be64fc476140058f8a390400287ad046238440db82ab05224dea0dbce41005a0dc40ed8df300760782002ce410f8a0d5c1ad82871cce4e7c2d682311d5608ac708837300b23844016801906e2076c1398e73052200140d282750e0600048c281b684e70d5c1ac827e800b38441ab835b05222e841b8802d052209cc0028df2850f3904195835706b6085c11d8071050e39cc183829117411f161b88e91045e399c3d68df30076079411c82351c224e5402b8e408f5b0dc411f8e668f0703941ac86b105ae0c7c71c47798b8a5152348c6c70b4119d635c82e90f9a1d347ac874a8a5b10d4132843680af015c33a852f0a5a086e8c3821a8ceb06a42c187030a661c5410d464b8aa207e43d645839e5206a20aec2df04de19b435a860d02ba509a0a8c34902a1148e0c780f882bb1cc439d815c89bb09bc99f80c509b752ec39f44cd8222062c27d815088f3139c3ee442182ca4742203c62f093d10063cb87828757185c2a6439b86b61754358415f9dc63bbc14c8ee082af48fc2f540758ac20e6a015c41302ae3ff403a802b0c121a3c289850f02be056c34585110ef20eac6cf8cfd1a6a10046d784072322504c295869727fa4e1c015440783162b9451f84e3067a026c0398d668803104c84381568757104c0ab802b075617dc2fc840109f2101a200d4230c410eae20981570056063c292941309f218620abc0750056144c2888da102ae2b9c1d5842107220e3c20080e708f2128c2fa862f0c3911e6288851300ea3684015815708420eac1c78ae7072210042fc861d0a2601d421084790b2236c452084251ad11006289850f1b52255c4aa86710a223684347815b0d16112c4ab89550c12039c901862f1b66133426e84e308fe03e407e8db5031a0b642008cfe899b046498b91fe88f3405c210411582320452210c0750a26398469b43ab8a2601d421083ab1a6d108620983be82af055c29e842082af055c289807512ae25542888da1005615342fc85f52405114e1a492dc82af01d4289850f1b52055c27e802b089f150c30f44218a2601d4015850f1b52055c27e861e87a7039c933417b82220f4a0abc02b00ea144c2878da902ae04444ab8955082605ec29d85b90c3648fca9f43d3830e053a0bdc671049e137a04dcc4d0cfd01d603a83d30826133404d817b06cb397c3ba417b80ea1a5c1e9836502f600ac95886bf0c310f4e03a809b0a2205ec51e8dcf0d7e186c015409b86ca01d43628413013613e463683d30b71026e03a86c10135100619e844c86cb05ec03a869708260d9416c840108422942200c50f00ea0d942888dc705b21a5c0159203262203f21b2c0750a1e144420984011b8e0d942668d4e86cb0d94229840100ea143c0ad8dad0d8e37742278d1688a700ac30486910d16192c1d98648889f1f143a8936718cd1006528841300ea1334aa7436582f601d42098401089e0d92200c07508021a6428784131bb61afca858edc889f0b6420086970843039c0c7908701f654dc901436580ea0d94200c50f0a22371c3608dca86cb0d9403a869d0d321a54015850f0a1a104c6ed950b0c9e195c6a78e8b07663a221b2c0750a1e104c36086c51bbe13342108d5282f701d40bd86c90d820d9401585fb0d2e1824347850f02b61a2c2888413080237346868dcb210e138c227844d05b20b8c94a8c9e889f143c288832b067a0cc4578917319a9113633f8405a58253620bdc3650a1e104c03a86970d3200ac2fc85111b8e136c0bd4365805617e403a86950d2e1444202934709ba3bac0b1816d06ca113422784a31b762bcc2798ebe889f113403a8695005617e420284dd02da1a5c28884a31afd113603a84130d2a00ac2fc8405080f13740b1852486cb104c292802b0bf61a5c28892891ba635fc5798c6519ae13dc19f8e7d1d3e09bc1a58ca106ca0b4a202c02b0bf6138c20284f909fa185c8e2868f02be056c2888dd315e631946e8833f242e1f5437a81291cea3a4c14b82351c85101603a802b23aa1afc310440180ea00ac2fc83d98d2e480a0bdd543081d01d60158413080e113c03a85f90bea05ec1ec8dbd09450f6601585f90a1a361c1ec417b805601d42fc844f0a1a104c1ec84011b5501d6209844f080a113420380750a1a05ec4b3844b1b560e244ba444d86f60de41bb867482f737ec2298deb0ce215341e9871302f611343584405880a113c20380750056143c2098dbf08f2136c6d54405889e101c015850f0a1a10144bf85230b060e5420083d9049d160e227802b0826160c2fc8daa8b07104c2878407080a26044bf844f1bf6103c0ba85232016093a291c4070a1e10144bf8981089e00ac20985232a8a10242fc8dfa8a47) (ReplayFast.packedGroup 6 0x41c08288f1119a138417880e52609036e42b815d0a52005c29f837906f60ad406d8103020e041447884e10d2a1a84949925f03aa548a0aec37706f61444289932f12a1036e29481810ff61bfc36a80db01be1d0448386ff11ce0cdc4c5815d117d1d061bb837b094223ba36ac5490c360d4436a81610dda1cdc3a08f5b11f222b419f91f5025223b406192369eb73d6c465899505be502a7adc7d7267e09bc04b86b520991fee1a8852903021bf406d80df120e1bfc3fd88bb11de29444bd49079faa25f2473c6ff01be036c8f8832b0ff622ec477815d12f51fee1bb837b09411fde1bc837b11ce4a8449447e7902e47c4195836f05b2099440d86c910ae202c86485290fce1fec3f98823120e203430884dd05e21fda483c4f9100e4a5c40946df814a1b7c39388168dbf029436f845304e91b7e052801d001e01fc36f49058d2a0db236fc905120e09d429485cd04ca3d6c19586df10953d6e36385cd0a520d6c2a480170a8a14fc96e8a5902c6059c0b59261232a19ec7d146df91e6215c4ab807303020de44c684f7025619b47d486ed07961cec4c086df24c1241e13a826512892416951827491a3212c277898090c7212c27a89688dd33ec404c8f5a814b02942e68274814b215c48187ff0a920084007837906f609d447f890f014a2394950890b0796218c3748073106e062c55c8347021e087c71c869f0642092411d93990f524ae4141486390ae240c13a890f014a239443188ff06f60de4950890b07960074007837700fe4a6c27f8ab902ea241434f84a7120e1104892486391fe0dec1bc92a112160f2c3ff88630dd200740078e4100fd218e0388073106e062c98140a5814a2462374c3791f1d0296052890f0ffe215c48188ff04ea007400783790cda390441b807f030201cc27b833702563ea437683cb0e761b7c930890a814b243c3ff8857120623fc13a837706f20dec48c80a5030220dc874946f121623ec1e5834fa22e0dfc9978906814b138c1a7885712061064042851306ee0de41bd866d22f220dc0398105066e310c09582170dda1bcc39d87950daa1ba495480db014a242c36f824909c21a7c253890701be23440df946f10c6013447d517989c6215c481841921d24af4485412b80e604aa8b9c0c50c225142874c4fb1eb141d62cb8bc8a09b0cdc92148578bae0ddc1bc809108211fbe42b825d04a21fba42bc7eb04ae215a819c5490c3d40b631794809fab0ddc1bd932e9f6b0dec25784a9131654cc4bb4fab8b9610227acc11124c13ca604891789e1345cc9314eef85e60da2771c2f30c620b4c0b291d29dc30be493b4edda2fe4952768c1872651309e19e8a9895772a6455d8c269d93063436382f123a13b0e519825d19e93aae27a8ade9d3f43a4824829d22153a46336931e9bc7378c5bb4e8baa66473c9264e899d120aac64c4e899d123f0c14a8fb49d130a4c15690189cfb1ac42688e5e9ce709544e74e6fa3e210f2733c3f527712f365e68bc504a6283272fc5fd08bd395e5a58257160937f66fe89b49c831b149364e3b9616095c5a94e39868e4992706ce0d172938a65b3825b16093896178923c94e3045ca6e4a6f94e22a0c5288a6e9c332cf45288b6a9c23131c33d448989a212223d6ce3b0f5938364df825b161538062d385a90d6137f65a68257160d37e643087e904ae21526f9d4b928c937be58b89ab04ae2bf26f1c5d919ee098c4da463b871e18eca3f4db7aa324d32619cde3186636dc4f54deb9fea3efc14c8fd09bc7378c4f08261162d378e12f82631355378634b91d09bbf097c5074ddba42215342d691889bb3103410c4dd7828e3b626e6d255297e37326eac25f04ba28d267bca0d19ee2d3205fc0bf0dd5373e34c91889b9b1dfc1244dcb8d824a3a6e3c5f908bd360e0458d829b7b0d2490a4db9a09a190c8274db784ba2c9a683cd07292936d60c394d701f5341e683826104be285a683ca6504ba347a525ca4b1a0e2e0a6d9d0f91fb611d487f4d0784ba341a6d8c26104c62d3a6d7cb0f04b6270a6d6d0db08ce438a6d5cfed08e23fa26d4d4e31469369632090749b4740b45e382551a0d367635f81569b2f365c1298251141d365e5e3825d13a5359e996850a88a311442834a158a86359a4ecc377071e395a3e7c7cf142a276262ac377071e315267bc26119ed2f3612e825113a128561298251142927664ec825d179903ae1bb838f01d6128c22b854c9b13408432090229b0f17340e2421d8d2e1a9c2f54003860e000c10e4d8387ae1c4a172c2e518193606072941e9af318eca0747ad8f5a40f26b6c18d24ed359e111916e9acb0cd413792f5267231ca10cc21924a5358e17a938499ff16c426583e099ab16d405183dc87f3019c1fc83dc999b132ca344ca183aa486c0209188824308fc0904c9f85320aac1578fc69933326414b82a9215d32667f082911fa931b60ba816701aa03e262cc6312a25315e17d934a989b0cfc30686848257041419b812a82b313bc0ac4bb38b960e5c2074a458d862912558d4cf2415286650c89c504c62d6250cc25f04c2286254cca99157654645584125866e306203cc059024a0fa403c447d8bf211f430f4ba18bca16e2594c54308bd2bc629e859e95cf510ca934ae58a324b9a543d007012d2a16082830a88a70624229468d893a0e8a187c68d061d)) (q (ReplayFast.packedGroup 6 0x123c8ad41bb8a92160c31f81bb105f186c91b41bb8b0605240dd8845095a212c413c8390de3063c295c52b04e906ee473802108fe160c2a480170a7e06ec1ae80a5238e075c14186f105f6209c487901920b2076c43748278a92239c01082830b061834478405383e2014a378c54900420a0c378864521311bc62a480210506429448782df11ad06ee061832b09c6036c17486bb03060d843a6874f0e5a1bd40dd88df120626122c1c8e70656138c1bc837b11fe0b642c180c3029220bc06d86f105f2213c413874f0dea492446f88f72542260a413cef113291bc60a4882f01b6030c16c832b09c6152400b853f22fa21f418081d5104e21bc422885d0de21cb448582b090bb0de41bd924911be23bc9508972904f005c29f81d511f6209c639890b10b9209e00b853f03aa036c19584e30e6e1bd446c88df104e242e0f881db1e19237e0c18107025121f64bd884f11be060c63987310e924d9c4ca482f8a92005c29f835d05f60bc417f80a510fa07548be88df12f6228c47d81b503e23c322c1c8ff05b2152491b861b0b06493441782ff11b3036c4818973130a236463987310e923bc44c084ff109120be47f92370c12152430d8583249a0b6419582ff01b620bc47088f191e225f2470c4e3120e1f443eb87350ea231cc778897709fe2112417c4e311c2241c46d87d709fe1d44778882e920f19ac35c867e92070de41bd92a109fa0d2a2c1d2370a92186c010858291ff239c2a4802106f20dec48388ff05060a14950890312f618c44858ee1031e141a485c47f268a141a481c90b11a2240c489837721aa0a8c7f1490386f6123c481903706f60a8c7f2490b86f6242c48c848f227524661bb912092170ddc4858913054a4352489c3772061242e1bd848f12060a9481b490386f6436a47fc8e706ee0dec485890311f611fc48782a511fd243e1bb837b2186123c85e490b91ce25ec92688d70dfe036c16d9098920f239c2a48149028613fc91b861b120e240c4bb49078a920084770828292070ddc1bd88f911f60a8c47fd09b091e427a47dc37706f64044247900c91f30ddc1bd8fcf091e3f2a473c8e711f23f5445d48f98a92008400e800f11e20a0c8b888f9095a025c45f82f90c624d1247cc8b111f2496445f48f986ee0be417a83c30d9e51bc45f48f186ee0dec85a848f216123ae07280fb031e25a2473c5490042234430d88e705060be407e48e78a920dec30d902d1176239c24790b491cf0ddc85848e588c60084007837b11ca489423748e588c640ca469c1730d61234623f82588e5318c416843078cc6025a13bc0ad060e09dc39491fa919b043c19044498a22143c22446cd825a060491c4193832600b402c86cc9187034c241489f85560aa47fa488d948a036a445cc271575220637f80da90db44f489383e91f2921a6a92861a903715243f5c61b2686187a371d0a1053243b22c1c2f905050966010800f2449015e0168056809f1fac440891d0fd6013c1bb920b0a7e4e9c73c404f91021fac1bb804f24162472027c88b207221a42c987eb0a92008402790dd05fa196417b80db2282206c1418553216e0a6446182590b05013e445903905b221b487c804f1f2a4abc0a286dd803a003c03f404f9e9200a443481d911020ddc88e803d06f2449c04c805900ee1b8c36e804e911721a410490dd10da08d487c48699e92003c43481f10f5240e2434c86911030ddc4408e79241617941bb8881241639e43f5853f0b3a3a1c21e84372912215c489458383b20ddc9058f49223a00f41048207280e41c4014855b0b0522063f588031e920de489387eb003a003c0508099225e3e5403f887910ae2234a7b825b08a624ba43cc921086a0f2c874892890db0cac1af80db06d31b0c1b4485f840a075240dc37b226e0de489388b10a9200844698283216e0a6414b826f22823f9c3fb9033097611fc89e47eb8fd60764007881b014a493c3d48837a002076ca4d481b976a0ddc1e187eb106e179412f881a906f1fac1bb83c3176a09741308253014a179444f47ff84b6207a3f5c37707861fac2ca82748ff71a7c34a86608fd72ed41bb83c30fd610c443a47eb8d9e21e437f80db04c61faa3f3c0e505f249623ccc22d0415036e06d89188de7052424344918922130206dc90f0de620dc874890b031623fc13a86df12060f2c29580da8de71ffc1bd8379121e09d436f89030f324a8447288ff09ee0604039841902561bcc3b283ee8f33242c47f84f7014a222c1e587b90f321dbc97284190ffd1b7e1bb83790b9610bc204434f91a226320aec86d12d615dc4b640db92060ddc1bc837b069e23ea052c0a501b6057436f87e70ff64c3445f47fb8ff64c34294834921921b0c42f8c571101217e4c58a5118ae217a45bc3451e111fee00b82b50a7e07640ea800f0f52432436187fa9153327c64c47e78dbe0ad400b853f0fce0754413800f0f521bfc3fdc6cf03d51f9e17d836f10951b7e22982651095057606d80a502ba1b7c6de47418596075236fd30d0dab0bc446d415d8a9200844178529050a1b5206dc0a50dbe14a43f3885701b602144b088eb0dfe057445b8a5112b9036e29487e709c6036c0aec18109c6152401086ff050a057436a88df11c222a446686b50c1a19b419b809b00e6235236ac18d05e203946f082d282bb00841bc837b0206) (ReplayFast.packedGroup 6 0x1b567ea89630daa2494257897b0ee61bdc4224773924a0ddc1bc90e904ea25cc49e86df12a20f2c88b83af1e851b567ea879c82c305847ea897682c3021c2a4861f12d212ac4c58fb5125a00841bd846f17924a042c88597148a262443a815d84be036a095c30101f9021e043815d025605844b484ab131609b492688db06f20dec28092a111e609bc45f41618256021c1bc837b0ee6121c06988bf02c209d428392a1120623cc0c686c723a209bc36a416182560dec3b9848702ba22fc069884b02c2021c3678291052a23e47b647738ee609d42a48377097e186a3b9c15d02561234043826d06f20dec49694c51f6a25a492688db117e09bc47992a10a0e061c0698e388dfb0d341a980a511351a261bf920c8b7f16f42df895710ae226a0b0c94502571bc40ae8087025609b448e84ad09c6200c27f84f9107a252c4a0894d249a508c46a8413100e037c1a8866b020e0604344893710ae1b7c44889490b7e020c35b81608d13060406f83510cd6041c288808506fe387c37e87d50ee648341f988910d12029419e8680900724743dcc4a9127104ae0ae812b092609d23d2c37706f20dec42e449386ee0de436f8803101612a41bf880d09f2204c1e591168257057409584930f7212a43d287f7929e13fc42047b992421e9636f8274892705741bb80730926123c7c6449386f63e4a095c15d09c60de41bd87a509724a8427c90e90f72060403984930fee248c49983370cda04ac45186f50c121f54341449380e60604042851106ee0dec254837f11da25bc7d08e17020a04ac24992908f7320e425488428f4b0574043854906f61ffc12c87f307961e943dc8827124620e40a488498c3e11ba413c37706f212a41bf884302923fbc14b88b88f730ddc1bc84630f720dfc88b47f3909213fc3f947ff86ee01cc3ff83cb12520dfc7c647ff86ee0de41bd8f9d091e3e9a0aecfd502b91ee649184ff107105761bc837b02ba258c4bb87b9108a43a44b9893d04ea1b7c4a883cb224a119c40d912c8f7325dc0ae89630f3a2494257897b0def1bdc407893d00e60dec4518f851f2623442348f5e8f3b51bc4bc8895101d1bde19588ea8cff25f435a832b09c613fc27c8845127a25cc3358107101e0604039809b0c1a22ea0aec15d12fa0cac271897709fe13e4422893d12e623dc083895107961ee43ce86f726ae203a0aec97d0cfe0574422897b0a9222ec30d833f0c1a43fa33fc15d108a021c2718a4501b625f413688bb0cfe493446b467f8d720cf41bc837b04de0b6c4778ef125421d3c3a589730dea1ed433588df053619fa295d2a10a0d057627f8976810f15240ae8fd5010e14ac42287ff104e1ffc1bd884f01a6121a427c97d08fe182445d84fd12e6061c5228ee101b6235c19d88d88fff1ffc411897d148a036c19d88ba904725ec7be89250de225da3ffc96312fa15243ff897b0c32182c87f47ff948a036c49e87ff12ee43a44b983cb12a2215c36f91668fff0de4879452b82ba021c12c837906f61b3c3ff8463095614044c5898d2542291429588f28fff057404382590d9e212c41687ff12de208c4b647ff82ba021c12c884b0a92209c0ae808704b21b3c42587ff1196034c0c38a45029a036c087833111591ffe2a480210ffe0a0c06981871dc11ffe47d87ff055611fc48748339316263445f833b111920b62a4863f12d2209e069882e8a570cc406d44bf8b220f0a12cc259097e214c4b7818b095214ac49944bf84b2209c25584ad108612fc491482784b2209c0c78939095214ac48e482784b21524413896d0c3223948a688e6904f1b3c12c837906f6209c2848a452542036c1988832904f1b3c1bc837b21d2372c25f87f304ea1b7c41184a9088221e48924823948a036c19d88b88fe725942548928897f062c295425989fe214c3678259109e12b44134259948a036c19d882c810f12fc47884ad010e0964499833f1161021e043825991c223c2043c259097e23c431f815d010e21bc45a80730fe5021e08f8339067e029406d91f31ffa104c2158823010e2532411c5490042003c06c861d05e20a0c744408789c613e4453882312c226140c08107010d1bee37d84b90a0d23e6039881691e33f540ae897d11e2203a44ac25b04c6029444a48f191e224f443ec0731f0912fe7ea815d06f2096425f897b10fa258c27c893d12fa25cc47888f712a20f2c7c38073101d23de42b86df112a203c12d897891e30cfc45d487d823e21f4475c8eb111921f62318021001e21f406c8fda91d70ce445d48e786f644ea472c37708ce123c89048a386f63e4c2338f9a8fff23e415488fa897f238412c815d097e029406d8191148a228c96e87ff132123860ae86ce91b30b6c470487d86f611a487b42599faa25dc12c815d0df521be1bd886f091e3e4a437c3771f192176892848f222d1e961bb837906f640fc24790408d9f0ddc1bd86ce8df70ddc1bc837b13024a84479898d066e1b3e87b848f21e112fe19e83391195058628781610df61e943cb849084b312e49f1408787960d4c97285c5010e1dac6388797092612fa0ddc3cb0f7105767ea88e711ca152401081bb04b2258c0ae896d0c3e1b3c14182f911d51b3e47c88fb055e243a2c1d2a111d9057647281bb12c618fc7be892312d254c4a3785490c3a00841bd890f05061f64367815d1232))) (q (q (ReplayFast.packedGroup 6 0x418c128890911fa16e42838a5d20c20f2c480842f0e251fde24a84f709de24fa3f7c1a1033a067c19183210d3e50ca249cc570fde124c0cd819d148a0adc0f547f3820a45ca3f7c493003a1fa412d88768fdb06840ce8e2489271b1c86484928fd721cc00e825310291f7607394ec8f9f066c0ce81ea8f972024039883e8f7f152c3f547b9915e232419888aa8e7f105c2128808880310043ee40db8c52036a260c1eb041e219200ec01d033a067c8f28286803b0074444819b033e1cfc41481830982229435c833d04761e740388897111e125499b88868f3b066c0cf823b00e20562260c73f114a20a400e88830696130424a88968e7f1cfc44c879d09c639023cec773110e229444187ed003a222435c81850f3a1d2c3da92ea8f4f444c81582992159130600e888903061e743a587b50e9e1d1c37a874d0e6a1e9c19e819d020e13bc33587a5242e04a426088a1053610fc62c9533110a31cc44947a7803a22240ce82e905b6228462c88848f4b13bc483479d803a222419d81a1033a1f3416c82db247a22123b9c1a1033e0d1c466473f913a007444482630fd9108616882cf0d2e108200ec1a1033a00747128884803b1bfc00e4687856e077200ec8a1003a221c4418a5111490c3e18782bc86d70c840b18905064500760d0819f003a0d0c190832302c61a541b588a50d0e20a4441833f0a96066c0ce8a4505f6186c42a9067205e077c79f46879106183417f88a0892b046c24a468585fe1882341c6850d0e1a0a37ec3430cf613e430f46fb80c646ba37bc5df0bce549a378cd5b15ae13bc6a746df8c5a15ba36ecd3d1972351469d8d65190d1b566148ce318ea33946768d6519491b3e2df8e788d670cec570467f801e19cc33b8fc8835b0a640d645bf8b7e3d041d38f448b7f0ebc1da91188b07119c89c454988e2119489d45458b964d9229fd34d1b6e12fe19b8c36892b06840cf86790651124e78f89fe89231f3c4d4447988f20cec19c8aee88f3318c19e8aa086f7292c6d88ddf13710de667b8dd51bc5057617e815c86ef4a6c0b787de869f41cc1d89068868b1afc9c140a58c52029213bc597042509d63608e5284b3037c3c242018f7e50b20a5d1431f320fa489540db814a100423c40c78d4e129a052c4410929013e0ba841080430e9421e401d868a233200bc337248d003e0278fd5003a0dec00b80db2a4a212c00784810906182406188bf131a0cfc010834f1302029437a87d5120e2202052c1070252060440b4021803a036ca9280a51312003c4c68017109622fc19f837b0906030c24086090a9200841bc92a109b223cc142924d11b609bc99f873f0e5a381416c82dd240e164c43a40a5803a036ca92898d117e1bf400b884b018e14442a4802106f20dec2df86b7014a4a8426c88f3050a19a492688db0c521e9a052c01d01b65494007898d0d6e16fc00b884b117e0cfc1bd84810c121bf40638511069e2604083866b240a1f543e5874709221e8a007c00f002e008400e80db2a4a25a44c688630149036e06d801d0a920dec10080c70956052c33f40db802e0084007898b01b625b406c82588403186c24040c7818e258c4bb80db86f60074240854910d1031e00b8845003a15241bc837b08c625dc393818f0a4e036ca6f86b30d2a060c4bd84d912fa18644b9833d09ea182c1009452814b036400e837b1fd211a489c4017818e00749a0801712ed021e17c9176802f00749a08f59010e0074007837b0952260445f892d088241d443a87a9002e0be462c924f014a0b9c8bd90ea802f21d400e80170a7e0dec0ea8275209641ec0ef8f5684eb0dec913906f03be3d1a043c087003a4d044b440c7810e031c41142598a920dec30c846e818f021c33f801d1eb215241bd861d029612ac4c189952a62031a0a5c6f112d1021e00e837b118500767ea8275003a530412c80870926052c41986ce84230c040aec5930421007613a808706ee3f5412c898902ba262c2558969003a003c13b807e82bb41d443a86ff02b90dde043801d001e01fc1bb814b028e04dc0a092dd01b63b5c5e4936d01fa05e40ba8595274a1fba1bbc27512d209d47ea825906ee12ac25f898a84eb09d4a37808704ea1b7c7ea8259003a003c03f811f21d21fcc2c1891d0a8a24822c1c0870b061b5436e4583803a003c2c146dd9faa1ee412c46d59faa096425482750dbe021c00e800f00fe047c87487f30a8a1fda33fc67f126212ac491467f895a521a2c1c4ff00fd15161e587a489271b74043425984b225da13bc549028e20ba12cc08706f61b740a384ff103611bc4b141618be609da07bc18701ee0532043c16104b23f544bb8463010e08d43678493109620b4419449382c209647ea8977010e08d408f86fa84b3021c27f82590a8a3f54249884512fa24f406d833d10fa203a2a2c259010e003c7ea867f0f5225ec3ce9423060223dc07e843711a2164c3314259810e08d427c82590d9d124e0c7800f0d920dac17d87a884b30964249894d067e22d2249c259031e15142dc86df28de124c96e87ff01b60cf44b0416182c21b5437b877310061b3c08f837906f625bc28483370b05200e11a80868ee71b54043823504b11bde36a80870dee096436a84ab0a921dcc40f894b00e618644514773823e021c010800f0f52036409546f78a9200841bd92811091) (ReplayFast.packedGroup 6 0x1fd41a1882114a21fe220ac2110106527c0cd819d0d0e1fa2108c211003a19f412d87ed11b9084604181b5003a19f412d898f0686264c52888f481071bfc33e40158422020c00a84150422005424a8211002a130449a842328de247a260c419083a51bc48d4495928610644aa441592b210644a342119012020c40c8015100a105440a946f1001020e00a873f100a107c49a4015802a17640418211102a1fe4410867d003a06443f887ed0fea294440e933504aa1fa215bc2b70f9d084600e825b0029020e00a85d9036a0d0c33e40158106005400e821104a6095c43992a31219084600a881482bb095c4864083930e005600e80151032264c33e825306de020c43b82fd05de23d44c788dd14a22302041c3430369006e00d8df904a21ff200ac7bf0029006e00e823d04a637e200ac01d0336067400a87f10106006c0ae825310b1006e00d801c81071fc4041801d00364a8c42c889b0f9d020e24a943f115d006e12b88ae802b152c00a861b2846006c2a5861b0336067410880830336151c0ce84c1174207aa260cf1f0a8e1fa4412807317423e62041c19b0a8e06745d084c0803715c42a5861b0036147c3628515036a152c2a385df01060d549b786fd1475020e00e823d0336067410781eb1bf1006e2a58868802b06840cd87ad0d8a14540da832b003a007c00a8541001a030c06c818f28de3c7c1cf852709c613e423d87e501064cbc00d893b126a20ec48d893f06fe1714083818107e62be4094401b803a020c00a8541073e030c00d823d012606d4195819b033a130c4af883f123e254c3e581810d9a5264026895b042221aa261c1b50656007440892e528b21dac37787970f6a130c84a885089870f2c0da832b0342067c33581bb0986485c4188103109a0d5c194918b0ff520460d0819b124e211c4b8807306fe3de47b482991f491f9600e88050fca2024410881118d206ea3dfc1b50f7e22cc36288610fe24fec0d0819b0f5921860da87bf0692066c2a3819d092a22bc43088b51742083a45ac1b50342066c72a91e690c300741298860916706d41a4867c9163210c07c48ad808e398a455c2631375136e26d92f4914f40bc14d9008914b023c01148a3865205fc120927c8fe719b43f947ef89fa1fba450cf19081a459244ec20923c507de32c861c834f154c15281f727224dcc0d3489b8a82167a18cc3190695226635386990cbd225e23d845c912b13e429381652629224e2b1819d0caa193ca9385b30a9915962b294a288031004052400f801e3672448c00f1b69223e0078dda911b003c938488b801e2852444c00f12cd0eae00783aa8ce3003c3384777801e1dda08ac00f022905a6007816882af003c0ab40d7801e035a443c00f25e12216007951c9107003ca6b4881801e4a9a43fc00f1f9121f6007941090f3003c4634875801e2a52438c00f1bf521be0078ed290cb003c7364863801e309242ec00f26a9216e00792ba90af003c98b4855801e4842429c00f26491db6007876c8fc7003c3f1484f801e48fa425c00f22dd212600791a6908b003c8ec40e9801e03a2421c00f2301210600791828047003c011454d801e153241ec33d1de24b04341430f8e9a1d2439a873b061d20e63bf8cd521ca54b241ac601098e1182419c00f0c9e16cc1d541ad8be206b2417c6a10bd520b60b888d28f4b0cf43d2458388e2160a0ddc4eb037520ae1ae888a90530cac744482786e22b9a411ce61271109ee0c7827a903f1b0c777468d8ad21a3240dc08f17651e7e016879e902f0bc46b641e18a2a07822e7c5cf1b05204e0158eb0901f003c11e801d24a1202e16f940c900f0cdc4d248038d72348213dc27b1cc9065e0cb91ee8fff13cc83c47b9865a54623cec59328d51dce05194248cfb00743b982570cf91dcea7a801c8cfb096c488449584ae0072249c6c527fd06d63ff81b5033606741058493003a095c4104493892612543b9867d06761ee233ec495003a201c33e879d04de095c17a87f48f3b1dcc00e82570ff119f600e82570fe1125635c82d913fe01c4407880b03061e7433e88bd092a22ac99b88b28cfb201c0cd819f003a067433e8299200a08fc7fd467d9de21d2c3da86b91a42200c33e480b901e0c04415801d0a9606740cf861b10162132407c33b067a20aa406c6c52381200e0d0819f0cd219b419188e88fff06d43ff880306022032401c80310191ca617b8728901b124c4578917003a152c0ce819f122a186c405c60d20ce08fc8424807803a06840ce819f20fe08fc82b48038a8e4efc2c985b88fff124c48b87ff100e238a3ffc9ff0ee63c7a0dac493036a1ffc48b88e31006201e19a88ae9007124c430819b033a200c7fd81f11e21200e00e819b033e08fc0ed90048fff00741288493003a08f46fc47f7822213f494347ef8222061c98741b5836a21fc00e849304a2245a0dac1a1033e0c840878493036a1fbc41a833b10551fbe24981a1033e0c8408781b50fde0cf400e82530ff91fbe430833d104906d6249801d0fde1fdc0da87fe8fdf1fbc00e88cf04a2216a3fbc19d03363fec0d090570fde124c3ff87f705ba0a6482d90670606196477f47ff8342067c190810f092a218443888250d72060c3ce47f78342067c190810f1056003c0ce819f03420c84087816f06461a8424a8493003a152c2a385410fee)) (q (ReplayFast.packedGroup 6 0xa643e44045808a01040bf47e188f64f323e7c47f15511f2e7f48fe508d63fb23dfc59727751ef678c938505ee46823dbc06902fd17a630c87b70bea17dc2f085e903ed1edea4786188f5f2cb4589809705c62c5a029c05311451e0e02988ac8e7f014c449456580a6159237bc0530ded1bbe02988328d63014c95a46ad80a637ca354c0531c011a8e0298e7c8d37014c72f468780a63b42327c05311210e6e029839a8c2b014c3c1445b80a6116a2fec0531f6517b60298e1c8b37014c441458180a64e922bfc0532971155e02985fc8a8f014ca93453980a6532a28dc0531f751466029930a8a2f014ca17451580a64882286c05322d5141602993bc8a07014c97044bb80a64ca205cc053017112d602992e2891f014c8da444780a6488a1edc05310910f3e02991e8870b014c327437580a6467a189c05323850c46029918c8423014c8c540af80a602ba0fbc0530d6105fe029817e83db1ad4a3341df820a19b404d41b9830e48b20cac0530bfa4fda0bcc8850cc105ae02988ad073d048629e859c80a7014c75e41098e0a1b4472c40539bee4f540dc812100a60424760817902d6025c07c819503be11fc766419580a6145428c817d89563192090d3d502fa06e402980970c823b1c29c8553024206541038e5c832b014c9ea81950372025c3208ec700a61454592873f0a32146c0f6859b0bca0efc92984ba83db1cfc2b184ba83bf014c28a8c5c837318fc02981b90cb214e401481df1d9a154c34386150f6e1c340f881aa83bf3b342c081091d82119c71693ef1d7106e631f817d0e7e014c0bc869b02d61aa4763865d1daa0dd418881b924f6140a0dcc02925b106560be80530a2a30fa0bec5150a360e941dc83af076a3b1c2bf84351d9d048601481df2691016e1b9819500b60482029c17902d64f5402986a301f1014e75e83db03ee08441e78e4502f205ac07c86ef08c637dc75c802902fa12d4029879282fb00f4014817d00a61d620bec1ed1d9a1904763848f03724f54356817d0a8e0e1472e85550586081c0e883132559014e3708052879f143473b421183da39141e782111d990f3e1d285571d8e15fc75442118aa637dc223802903be17b20fbc109278a3b020f6c1b902123b04282938e83731ebc39f93d50a1a042476081b91be237a46f682a90bf6379c23f80b3155237940fb83ce83731ebc0848ec10a2e06e43de850d02123b040f68211079e4e3c73d8fc11c3508461548e9a83db1cfc72641b98a2e1ebc0dc93dd0a0506e628b8ec70f5e510c1dc81ed037208423dec47f271d145e0bc816b01f21ebc9ea86590212145c76047af9d9a3a5415585398e7e39121edc1091d8210fc29c93ef07b51cfe9ea86a3271d143639f817902d6143414a829305221ef43d780fe8f7b38cc72887bd26651ebe281817902d61ebc44e80f88f5f140c32c81091d82388428bc47f0c41140e0848ec10a2a145c3f0938f079e11fc2818e088a1b4f74136850d0f5e4e3a3dece8f113a39423d7c1091d82052408493db1d81143639f8e811c4e1ebc2868e3f113a1f823d7ce270e7e3a040848ec108fe547c71381091d8211fc28a8517079e140c707473f85b24f5237ec56310bd1bbe3778ebc8a1b143475182911cfd1bbe1d78df68d9b158c2ce46a3913a4cca2bfc5190a3601d22abcebd077237da2a3c48f236d143614c82ab1ce112ee0f281f11c690f6e28b85190a8e47842ab8e2e862307cc0f68de882e712b46dd4109821215fc36684e302e64c4a084c51507b60c4467a8c490a1a331419681090a2e361428d8e9909764f1c74b450d8a2a0f6c2868be7062233d412b8a328a1b1a8c55c857e821314541ed810919ea0c4634d90c90afd042628a83db27ae1cfc6628c490a3235fc1a686fd065a1ebc6c686250d7604243a486ef06c1042628a85171b0a0424337851b1ad205f4286873b0f460c442de85c5042e362c92e8be68f5f4f5c37e83db0a2a1cfc6628c491b1e145428b8d850a3235fc6b2924d19211cfe3518173064a0d1c2bf46fd87b605e428a86a905b20b4c64882db18911bbe0c28a328d9b0f6c28a85171b0a363c2738d748aff0f6c28a85171b1e36142778ade8aaf3b6c1578e4a8a8f151c7198e210532388a2a3c5571cfe0a5c72843dba7923abc1f283db0a2a146c21c8eb2837300ec01e81b887b715fc28d85170a8e0f6c757457f8afe0f9428a851b086a3aca2bfc3e91c2a1bbc2f282371d8e1bf40dc81b3074a05e40b581eb0afe49ec9e7457f9d8e3b541d285d90d9a15fc3d7870d1bee46ac72246fd8dde17941be83c28ddf0f9475945478a76150c2a3887c8db72e643068b968d9b153c2a88e508d0f17bc2f88eb927ae39da33ec62d0c5621f2244c4cb0911130e0ab858910f91306083850f010a46640dd44958c1a200a0cdc25704ba2c2a0aecf1923d5020e045808f10ad006e32c93d0802b006c00e801504a61fc200dc01b003a020c12b825b002a230495188ae810700543f8401b90b2005600a819b033a020c2e5815d092a006c260889b0bd607ac21788728983020c0ae946f0fd5006e0ae80830d8e006a24ac15d0dfe006e00e823d003505760ae8815002a0e2c041415d81064a8c00a838b02ba007220ac7bd0d050ade317866084231b6c8d540838422020c20a82b70fd1105620a8211010620740da867d05de) (q (ReplayFast.packedGroup 6 0xd2a55dc1b510b64bea559cc1b19d924e649c819d059d2ab681381f322110f961f28960953b5334564446d88da44ea0f8cf2f03e2407249dc6bf0342177449d4a958396465252ecc31067e2b12525caf71a3a0ce46374a3b9a160cfc5604897924e2622226c6b508991276270889709392206a4988809147228c16d94c2942b0ebc86a4a138aae128a502c225065127fe4c88af709e22ba213ec1b504fa0c9a4fbc0bb02fd27c679581e520b505ce0b98dc0907720ec3d449cd94ea2dac19e8b4a9377006408b89cc93531afc32f49a58b6e20724cac0e725d21aac2fe4993987234c465b8d3314a232124bec97d1539264627984f71b85263e5998b99164a2e5c5288b4292fb25f456d434f869e3c4a4c6c3311311262e1f48f4293131ae46e447cd8d724f643e64987980e2ee46028bab14a22efa324c6b50c1a192246ac8d51ab526165928b99067e29f2303c6710c0d09f6113827d0649260e2678506897f12fc60c47b98f7232d24b8c9711e75260642084a292fb2acc56e8a51155903ae034822a803f007c075497ba28a49143e5497986aa0c0a41ac8350915049619f81248ef331dc5e28cf119ba1de46774977953a30a419e8c4492eb20ac95249738a16131c24346dd8dba30ea4b8d1112056192c88040b981721a6a4b7c1f120a1235e46b81f68ceb0cec33a496da7f209fa4b5c9671dfa07947fc49698b9a400a4b3c1db03e207bc7874965862e17b2484c11112110bb63fa88bb0c290b9e17382ed012d24260b8882d021e2422351c1b303a2111e1b884468b63159447a448983ee1a8c2ab84890b6105760ae8d7892c70f141d180f892c344c48948f9683f31bc48158f3b03f244424afc16d00de03a24aec327022615cc19143eb92ea3d9a1f2c3eb07ca3e3a274cd851aea13a456f495b971a13b453e49598a8e18624abc4f714f917f62fe900b0a99255631b856e8de7141c379850092a70d5c0bf42e5965a0b921d1c04701ce0e8a4a8d0d91e5a0edc870494f815e02e4243494d8a7a18624a5c06b022a0f8a4a4cf1d076a4232494c929268d16c62d8867a874f40e41d39030928f0d642a688bb0a0603b24a2cb1916960b6c59749418d7e19743558940928700440e749418d7e1974a86869f0a711ebe6bc916523d50b963d7809705da0b9241ac835090d24fe2af863c927b0ebc724493b8a0621fa077c0ef02ea1c4a49cc8bb05a524de0c6936e926b22ec94a493382ea463c126493181121db2497c49903ed24b6490820a8f871f0c2834929a376242a493cb430cda2e62492c8530651248e03184109243158c28d491f8a8e155c243491d8486082a48dc6a70d32198248cc6730cee222205fc0bf2341245e2b0900a91b30d5c0fb831311b1245635581770949244e339832892233cb41da90d8921f221432e490d816e15ca485c67928292426354867a868b22141a249058dee187a481c5470c35171e2e383ab1ffd24068d0928a91ff30c43068d1a91fb33b4614860d19d5235665e8c8911aa30fa47dc60d163523e637f8b68905f1a5441748f7a8c2494a47ac7830741024e00c809291e7039c939857f10ae457a478c045039d0b5e34f831705ad23be223851a91db22ec0fb48df86b609248c4804111bd23ae02081d491d30234473c85701f123968bf83c288a3114401148e38f6a1a0a470c5cd047a00741ad86bf110a07da46fc44703a923767c68f9907623ba246dc9f114452366339854c91af2b9431b854c857b37ac15e9479209d139e2738d1691ab29446ac48d3949e279c52689f714a22812468c3c3078e10b492948cfa312232e0ba816701fd23261ad856523bd231e338949c918702e490f48c19efe19047c0447588ea11cc8a248bf8aca0e7a45ecfeb1dea0ec47f148bb8c7218d42a648b9847a00742ea85d107564f7a45ac5b103ed22ce328865703ed22be8dd932e915b16b42a6415f813e02840af4827904e186a454d4f913cd229e1c48438914731d416f8cea817b011c05e489b80ca024a449c89311364454322910c9137190c323910e9127434c8688641219d224634a83248e8315ac3a0488383660dc428182cd0d52153243bd253078521ce5f890f490d7075444380e902fd21a60518436828340d478083b7207504de0a0813702fd2186051843890bf061c3be4851a1a60abc7eb484d878e4592424c0b30ae509f613e854c8b87170c8854847882210e241fc0a11dcd20ee005857290670b0c9c24831854e40ba412c6bf281217aa410c44703ad20764428efa9033221c0bf48158166008a04dc1070cd6026a408c843234920260378022900b04740bf4801979e27542568a548ffb094c12e8ba28ff3275c1288a128f13288412b8ce286130c2404b4785875605e239cc6ff092119364e78a0b04a226ca2e1c2af1fb91706157910e8ae7140c14144d589aa20b20b0c309229e42fc849910502c2452a24ec67109bd125e1ab867f03ed0c2661f84ad18c90af66f582af052e43120ccc1170226008a05ec49d25ed02ae31286bb092e1e1494f82e301be170c2e087890f021ce43a887bb057a536405e864d0be202ac184857303311fd61ac80e502fd1fc617b89ec8fdb0c04a1047eb9152229c7dc42298452045c96347e983e207cc7ae47e58932131c26481f70f0639aa3c2c51306a212b406f8785253d03ee07380fa8f93) (ReplayFast.packedGroup 6 0x28a2092c83b1b0e37546f08de30b12165449b857113e208d4092495d99460b6c689412593be0054197812506ae214c2f1822d12b927c649b8ee5122225dc4cf89f3141628a44f18a2b0306189c35d8daf06c105ae3c1817f02d6022c011483f8f0605fc0328022865f4bfc04f883e824b0d7c54c832f024a458a41dc93710763784172483b9bc6375449b8ee51bc217742f182351d06478c41d890301ee25dc4f893311355378e11b8dd5926e078c1058de105ca37547728e83138626ac2ee85e31206271430690e29bc300548cb86350abe21f26eac20b03c624dc00a80fd006217742f185b7047208c48f28def1baa01ec06580d316861884a2f90071d1a15ca6eac937002a46bc02f90cb12ea33dc2c385611ba9377e45d9196981f05bc207481180fa01ec40848a39146303a3dbc0650f6d303e04b8c0f05c630a267bc4b519ed376e05985ec9bb33e5477483b91f31244648890dc80eb01d41d08011011e552c3894dd58d9e1932200c4011679373650a90dc97a7286c66e825717a510065978b6108022d8a690c62d1a4137065a9833b173116ce18e85b293fb1afc00a84970bd9248e02e8922934f3d2404c8f94933b08e41188a5923ca193226fcf33204237047c080990ec246ca036c06d09bd25de4d389fd1339257e459897685a3108c4df42cf85a20b3c45d81750b56257a6e4c23703b93706799803b20b936de033817e9b6b0e3c42988d69b630a541568fc496772c5c59d833516b136be71e8648809705bc0254daba1ba2d5e87083b91e59284e2bf807e8c9b19345ab4777922e15343bb8a129b47292452984ab14c136762e68baa844f089c2a64a15942a3cb25abce5713652c3e5ab8257161d07ee0f781fb1e05365e485850696d3173442e42e785ce2d2c58c82e916d13616a39807494772e5c5a982e9164905f604b817d18b90cbe1978a3a997b004c65e4d8393662d2c1318b668b6716cc33d4d7f8bca124a6b6c97b050535a60ca84809a630ee47a0496b87460f0a05ec0bd0821211e07391eb2016075232ac19f0ca91bbe1dd884685d7158447a42e785ce33ac1758c288cab1bbc32a4967aa52078e4b5896703c5348e45d88d89a4318bc1d04d1fa25e3d241db913e99ef4b442a64ca18ac6328266ac1f70aca18f265ec011023a011265bc8bb05a123064608f82996b0aac866479b8f362e0232ac6551967151c30f4c9f8266011264cc6eb22fe127c250856b283d32262b0859c90a3214480d4c8592f60a1262cc42513d115de4ba8aa518b215dc51d4c699f1233ea564c32d0676332251dcac919660cdc691447988f228ec61648b398d233b419f8abc8caf195c2a388b2916b4d1c45a4c7199d615dc6744c6986760ce456e4c25984a0e8260dccaf066a3472369cc1b0da6311262cc975154a15dc1974c4d855654022e1c5c3204d302630587cc92c310947b943e587ca30244b04c43a9a240e2574cf7705323e6a3ffc7ff15d12a7e14c90b28d671acc6158a9f067a313a459c67b1165309e87f882988ce43da3f5c8290fd51ace3598cfb067e2afa359c3390d652b261978ac8984b47dc2b24c198b721b2c354488f82da223a0a1c143027205fa08ac11509c127de6ec8f1892f702dc4fb47cb8532428a23bcb2f1c322da2236c97b0f9611dc2364c0b8d82188251ec6c114792f26318865c86374ea418d823a97472e8c5e444d589aa02e24a9c0bb016e254c14045af8b5e0f82402c35506c60d0c4024b13a3aa2c4a45aceeb069516be2d788b498133e441f49122980f0a54155900e980b113c2dc4bad847e015a57dc0b315f527ae4f58afd964e26ac12d8afc93d727ac1298261175927ae4f58255138d0bce361863105e52ffe1ac86310d51243632b890c8bfb4a0c2fe4bf1a1ae3dea5f4d0dd21c20eb486a4bcd977216e25d1c57b1746347a5e4cba316a92bfe35485b891db0d6447644df9b9a2bfa228c11509be01bc2284bbf9dba4c8a5a7c223169d2ee629d859c83d3368c0f44bb5946635a420f8d8a95ff16d4523939e94cf4d4411d49db93b62ed2532c25b15fd2776532825504c22772532ca6704a6302a4edca6504aa09844ed4a659812094c5324bb59b5e2e6a5d9c25304c22fa25d5d31910c52e8e2bc857516ad2d3e0e5854c968722ec4404b138916121c27c8460832f17c40cb47b19e3215b43b9456f8586140c2b746d78f8e1b5c3d8490d8ca21aa41d546398c6a18e443e42f385e6539a447c16502991f2601487c8892f1afc24b488d81ca52aa3f9c3350fe5172600a888e89bb184426e4169836a05a22cdc1870b350f9620983e48b8f17242e3417782ee243242ed35d1119212e27b8b128d1b005442e4447802a212a114c0890451011e023868c86e706cc223419386e6064a599c33f22e5137619b84dc8b030d6c2c0480b8666202a31dc63b23d52cb635a8c4c96270cdc6214b0b830e2ffa28cc5a70a31213e836906b07ce3dba2b7c01510fa213c2b7499193222ba257ccbcd1bf92b9e8d081cb154d0aa615482ab1fb109f6089827c88eb2b9c23a8daa95cf44f48a084771fcd14fe415853f153126e66cb89b89547121c24584fd08c126e65a789b904ae2c22326c64d04a609745e14a5d84ba337247dcb7911f62dea525ca4b14ba0cec19e8aa295cb0aac14a9014956720ac55940e985a6524c0744adb9216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c1258d668d974db417c86cb193e359e4748490993f0b2c57f4c1982e208ec64f8c1905ea0c041078cc10c42487405181c12312359c1e98e0b087251748b48c9522a5359e35086a70c4247fc1a583292376480c2378e0b1a7d347e1238490993f05c401b823b050e306417a8301041e327c66c8a55243a47fc05191890d420ca41a58187161613f49e38dba99b34f448dd8486993f0f1c1e18861270911461e383c31ace10e20b8c28708a2327c11a803523c6080c17a83010c421d0c31086cb23aa16e48be80b119b2032c0b88a5499b3142c25f8c9b29791d0e1248447048e1a9c350880f01661d0a64fcc1905ea083c6608c19041e08ec143845106020bd407981c10b360d2c051862123aa2184285917d078e242ca2e91690de2455a60ccc19092129c60d981cf06e229c260cc0a3183221841e34c199b0610ec8b48f5494e3327c8de47e98fd23c2c0ff905488a3033406a80d308a20c048f1823b0696306452a83c7078610e4041838d07ea29c442b4c1991722026407918888a3033406a845105ea252c52a83898d9605c61e383c323aa53c42dc84390b520e24404817119a9252e06680d501a603d41ad80a311d2203c10181c12312084411d88570b4e252c538834a88a31b2c06980f301ea0c0c1ac91e304760d2c0e48c1903d60b5c06a80d323aa336430d83c7078610e41fa83fb1b92020c1c4838d08a235a260cc30306b20b2c60c41c9819a0354474880f03921fd408b88568d57480c3558c5880cf019c9dc48e9848e059c0ba808911d133069c283b38786295218fcd1f07660c7c1dc8f44863f0ecc89942c5858a0b1c18f882d02fd1c4638888569847243430d4a9da6be2a74a748adc953b0cfc1998cc09533308c54e41bda04a381c60d81bc905710ac43b43b79e9e0edc8a347b999121b3a25fc4bf153220ac3dc4de19e32073c8018041082137565b2895f1dfd12fe41584bf1531374619f8b5893b345fc4ec9252948300dc6dd4961914a104220bc9611482105c52f4d679ace20226e4c38d019a034c42b80d51012046428348a5811622924c1ced70a0e260c4b980f502fd36fe020840e837b06a438190fd20be06f479b4dbb90ea03e26d7ccdd1a5e098c50d4337866e265a6d5d4450605369625784a91ba125561ca89549aef2c3c2514b57827e03e21dacb5721510ece1da83b31e9904fe09f813502fd35be6bc8d1395ca1baa67bc6011c21336671489b2925f54dc263892f08b920261c683fd07ea2022667cda520e5328e89583e71f311c06380817e9937326c87d4c9da04a429c14c90fe990b4ab48be8603264d0c7e0bf831f1909306e2a98551228d160e4c890fa88bb155c22e45778aee13d42798b7a8aef2a0c2788a7688d711ac2c144719836326c2bb913f08e2451a60dd0fb0aee450a2a4cef31a160cb4669446b8a9211ac2a491408fff306c19d832d19b113a63ff84e8993743e423890fe98bf54cc375830298b3039c2518c4d8d2e3132302c1b322fe0dc425286970bf90c8e9e186050645160e89e858322890c8e19183210c024ec2272c4e909ca13cc57a44e789ce34724c8c9911ae9313634f86a711ad30460a9810d10b5301e8be828301c203e2572cae50c0905de8be817701f105ce0b98c9495cb4f0c8e747a795ca1e9a19bc9c5066e26ba28cc5190b712f8e24391bb0fd52d5e60394d495cb2b948298291218d2c3e34f86a70d56235a575c5ab1add254e4a9828288d711ac89b4a8797c635dc12a8b6e933b2bac547825514f120465d48c5f04b6279a3b0c8111891170e3b085c29183326c6dd8ccf1aca36fa408cc5918d51d866269049055a3ef237dc85b2349050e0a1850a8c7314ec29e93eb1269137e40880f6824b137c092801513490ec67a791210762451a26fc1250d7e00542c285dd0b6e21f4442866126e2151a0eec67109c104960928213126e1d8426f8937024a084c07e80cb01a2034c31087a903ba2da46f7945f21c50a9e31c82a705d20b6c64e4639854e31e416f8d0889bf049410989370c720b9426f81251b55137e0928639042624dc26f86fb28de323231cc0150c72465a37dc4df28de049410986fb283a2d6c53a89b300e63dea26fc4df126e04941098761802a267226fcb0f0bbe179c5438125042624dc37d80fd26e2232c8ca89111206230426f8f31137d137e8f184df1b1219043b080551e692c3e5438125042624dc37d821d232e2c3c1e38c8c961f084c77283c713652a1e0928213126e0054a0e899d8b6e377c17242598a22096494e495b9d56363a37dc1251b92267400a8937042616dc37d8ddf1df2063c36285268df708c48f28239024a084c49b8dc9133a2be486f80fd0df646bc8658975250a45d4915895a933b049407e8213161e177c2f389371b9208e48d7806100ba017c3338eb526e22a1c99d946f031e4bf41ce87f5133a482c1728b56950f08dc285850708fe4f0c4ba85ed11262a1a587c12501fa084c49b8dc9047246bc030805f105e0c9c4ba8c7f078e26724f8ceb522bd0a9e04b8c2d05c63042146c28d054e0a3c7e3428d9fc20a348574227896a089c67b4911961e270a41dd45f1bdd04962f281248f433cdc04c8f84824b24dc41d85951bc204940c387a111464dc48fc86cf23ae0baa3d0cdd5046a378c772883b01fa049406986210b2a24dc4888a0b0f42) (ReplayFast.packedGroup 6 0x4e2c21b80a3197a075a1b1cf4f01323e6a02dc02705f60bc402d8363045e08d41aa84c90826405c8b48b65014607ac78c88f12006303a264c02705f6016c11a84c916ca10f47aa44c9804e0bec178805b046a132447281ea8993009c17d82f105fe016c1a1898e891f203c123445f9152183478b8bfa87b313247a543378382008a149c1e703fe3c6a13ec27d03fe07cc783427d92de3d3202dc1b5004e0d5402d843d0eea0bc462b938b23aa2a941d9833723c609f4140829321e90cde3ba843d066e45f41da43b393c631041308b18866f1dd421e85c3066d0e363658f18866f10f43b08f551631016e01382f118ae4e2c8ea805b0a5209f40e881eb18ae383202dc02705e24754140925f0d2a1a5c0da8355154a063462b83c3078e45fc21c925507ea0ff41c68baf00b60cdc06983d8866f47540da88c3276614042358811066e08dc03d885b0fd50cde0da8c111615016e013925f0d2a06d41aa8aa5031a315c1788a4508be016c11b848f01e615fc42b405b804e0d5452282f118ae063492f869508be475414081b5154a136427289db00b60cdc0608984866f0ecc19b44e5853627aa26cc1b523c6215c10880690475117e8ea8281036a2a94461850b09b211ac27288d31022267454387a700e608dc8f1845f1ec51a76443850102a519064f28c4b04b62e9a2ddca6b00e62c1a2acca651669132604c8f968537450426482ad053642aa264cfd1052a3f7a247c1eb17c62bf21b5ca6114c627e45288a0684fb08b40da885306d609f4141445f8dd20ab414d90ac87e733145288d8e87b3253c55143b393ae095452f411d9f5a02647a940c184c2094c60140278182009c08e82871bcd04760608027036a0472159c07d1161047655291d50d3a4db49f3922a804f047452a811d04be030408e8027045e028c21b91d5002a08d410781c11ada0bd41178239031e03cc4a5917d0a4a166c56d8508823b0304013823507860474556849083932a0403989c2823b063c1e1938b078e10ac1d180f923aa0054117823506561dcc1c8859b0696047415988e90392466a159d38b074603e43b98c5f016a0d6c061837d0826475416c93b108be1df4485808104da0a0c8ee82f9049207ac2dd83791866341c1bd945f05661cbc39687710fa20fcca168b80823b0d2c1178239031e0bd44a58c071216142491483d9245502c60c788e6804f04741d98027046e083c2484027823a12441d9820f035e08b418082f503b204740da80c1091e03cc8ea85b926fe45f4058917d0d5e2f3c0138ed7097e09c687c805ba1fe190487e4027960652f43079141199e42e47a78f9b228e309c89682710076009c2ac805a812746f428a809301b1123e0c7937f1b7511c62ab892e876704742388f19076511c608e82f519810476414811d08e208dc11881eb1b06091c0468249036a4f7c70588e91ade0c0a238c11d1bd2047441480c1031e08ec10f8c9f0786123c18180e501f24e2c8ea93eb08e1123e36093df0cba513c126862f119111c61818dab1af21a9c8ef824c823b20a41ad81b50182047412f925711e5047641480c104be06d40c783c724ae0f0c8cd882b08561d042b6821907460be4939848f23c6166c11d8241043e08843fa8857023a1324238837a905306d4414888b0b7120a61ad81b5018207044148231014623cc21b8c9d1adb4ffc90e8dce993b063c07980311bae284a479c18f10562ed475a88f29053070410191d506020bd41ad81b50182063c11d8241043e08846b68829193a00dc4584c9d8da606d442b945d21fd20a60da818f105649cc3be885710b602bc25f811d21f2327487f93591052132464d4de9845a114490e82469bcf47545528c050c360d5c9a1834a9bcb2f4451c4a8996062a244bb4de38d82243a6eac153243203aa6e4c51d15fd35a60519189086e059ca094d679b661fac61d482b90560f1a613d0910c82423a4cdcc2721f1097e6c1899b144e097c5054d63814616d47944d4199c235041318a1e81834d440604d1fa76e2aec2854cd9a3aa4e2c12794f10821308e03d807d19b1229e6208c2904c6278a060c0c1114e01f403d8239036a08dc611820f03d6360c1e383c308720e3466cc18710b622c2611c0c11846229a64fc1eb1b05308e11c81b5176b06cc1b8807d00f6061c45880cb07b5229e06082370472229c1078dd5018208dc4538bb4954b47549c58c231809229e06088a712be4e2c11c82370cce2a940eb82f503a5229e9c583c70786495c45387b10ee651b260cc229235d2ed610783c710c3218424844e9a5161bac9c244e589ca13a2556cd63041d2a9611e80a30872105c7528aad204e420c79c9109220600a42a88ef6881722ec6d54409881610240478fae943307cc0ff8f009337098412e8ce891732a944ba8a1904c2266a365c0a322ca111ca41824688a300d49cc874285270a4c7e682ad21810a4e14982951fe5105e20b8bb4864711e425f832308d90e260df820e829b05bc0b3814c82e322e412440c182e247fc90e8c19046a4bec06083890602080c310824708a212fc23c832308dd11466d994bc871348748ff936d0f52001c68f824b05f20b0c3108321097e36cc1bd40c182e2306411a82870d960bd40d78301040623a452a828729524dfc43a8cd923fe4bec1c4845101811b2e0b88c19050e48749b687a9000e)) (q (ReplayFast.packedGroup 6 0x1f640c791d5002a008407e88cb26e203fc8fc80af0506230c34a8325097e232411b822d035e234e9bf88749193232c9b880fd015e475414191f9200e025c449868d1259230e8ea87d927164cec31e937115fd22e68f180fc915306bc43a80fe8f3327b40df8798913f344c8d0483392f609fa31dc63b23d620cc0ae45c18b82227ca3d8fbe8ed34eac3b44887871e127a435d1e314cd21a654c80968b833f7c2e090288eeb1dd461f4861947233ec1318d928a5714ac1a548458b724e2c8ea888b28921722415c2c304f2111a414d17f1e523782204c40d1e321022408c23b00fe3ad48ba82849017020c20748078382218a400d165081a13a23f4c86303ad1f46181861b0c6a36aa205c40b06051ee61ac936a8f4f306c81e854f20751e6e036823a8eeb31ac21389e88d5f0d5c13f465b8442123a2b8c6971aed10561a583570d5d0ede19c8dd082531b2c9c240279e860ee48954021804e04a401084150602009c2b88128804304a41db865b0ca600841aa8afe80430edc01383a5004208bc4348301092115fe3138c12876f0edc094c027063e15fc0948739060215fa2ddccbd03a515fe013857f025247542dd89db0c3627ac1d8860d0e5f27745888b9d04b627122ddc027074a475421e857f0252186c1d892b303232f3c581860d032115fe094857f1e3216ea357c17f063207da2ddc021046a07ac01383a5087a04a411c8dd90922276c986834313d60bc42e186490b7601cc12d8b768c9326b44d78a51138915fe0948021046a2ab2094c021045e009c1d288688043009c0948021082a0c0409480270ae30e94272c2730b7110561d287b88043008409484150d82194c5d0845f800a1aa220ac129076f009c1d28273174104a60138129063d05de1db91348253105409491f102ee1242176c2ed060505de180817683232f448b04177804e04a420a91f102ee06445e783a5241612bc40094bd09fe4d4a0bbc301004e04a420a91f1002a0e940028177179e2ab411b822d040606bc21b937f08be21d42578ed72979117e581801507ea2a948a0860d0766379427f886c882b105418f8026882b009c1d28869004e04a422f8571082a00541d2822d0462088460a843703160d6c92a80911ac64e2c02484e510d515c601383a50a43087c4344415a3e2105228cd4eb011a02441ce445f8252117c0c58027074a0d6c00a843701464954048822d046208840e08c1526362114272c0d1006d117e01383a50252117c21b44c9888e4a64247445fa3e2028c10f8433897e542220ac8b92a11008601080268767183c22f419195122ac20bbca892a1104a601383a5007310f418f4027804e05dc1d980270b7253c42d485ad082a0ecc01c930d002a04a411c8235004e16e438b82071116064427f80d32951064600a8de70b7216a49bf951723aa10cc76c926d07761a5ca1b8459032110ce00a85b90b5a1322094c0270b7216b42d494f1076604a420ac6c10b2e0f3c5ff88df082904a601c80270b7216a42d683b326fe545c8ea80150e2e081c4458e03041208ec03e807b002a062c986843323824cac27f81290d2e0eec2408c2108c110cea5e8433002a22c2219c147245211aa01cc039004e05de2dc8bcd060209ca01cc02709ca009c01c859702ee146420ac355092105de01385970afd00e601383b30e2e081c00a85b9111600e475a823923e2082420a8433151205dc87a4433a3e210cc1dd94bd16062c4c8f58be288672a246d94415a35e017c02e83e7800a0c420bbd02521fe3cdc82f8553086500e6013871705f600e2097cf4f05323c8a01cc12f004e0ecc38b8207002a16e48ea937f111600e40bb848b08ea52f20bbc34b250a05dc1dd908682ef05dc094848126a611820bbd229032100e601383b30e2e081c00a85b9111616a49bf91d5025e08bc104857102ee14742908a4109c60cac0ec801505b20d2c39782f5180e035406689bb004600e45e78b030d5e189c1f38de50c1a105432443e787d6213c3b88ae907ce2eb48444771953e44d2397c50912160bd4603417787664ffc01383b3025e08bc38b801529e24dfc10483bb0a3e05dc520847b06960d5c17a932f0e5d05de8ea850906960bd40bb890a825f009c09787168ed3363c2768ddc87670ecc1aa80270a320bec1d947618142027c774474183ca076c781472fa3aa24fc57f43b3804e0ecc342c4910aff0d6c28c44e58cb250ea264c18726fe052452043b3802a009c10385b9111634620c8c46b297904be1048a6682533dc4245405b845e2182013c02705e2016a07cc1eb058604ba02dc0f9004e016c98691f1046a08bc1a192b3076604a427281eb03220d542648ffc89cb2dac59e8b2f14a223e2094d1f1068608d4986812905fe1a14a2e87e8825326cc5b38b6b14ea2cf45af86b703021fca07cc02700b64acc17891f1068608d498691f10656064436482d905fe0f0c688922b06fa45fc9c584e303d60e8c07c80c309ca170c2bf941916821cbc0c081290dda1bd43b487d50e822cb459b94e1168d1d063cd8b9c8e5f26dc4e289c1136a4a5c4de457f89ca170ca2f857f03021cbc34187d50dea005c0968073167d1cbe0c08b7b16722e7c5a48b8700e6202a2e1ca6f150115fe4e288d3135a265c26e89ae89cb025c4d58a6d16562c5435a8181100d13669d086b1048a25b2264c72709f2) (ReplayFast.packedGroup 6 0x548d7805f00ba497403485870bc61774909822704fa03d4176427d928e078c47c8b2480d301a43dc831080d351bc13e401f815e51bc1388195003e16dc1b4801500d203f49b6830311760ad42c385e30bba21f42818557023a121218dc5e711d90ad61e3819506d201a407e830301ca005405785b7037b51bc00f85e70bbe23b490e936d01fa260ca54406984e2065400f80af0b6e0da400a80d523c6033411d81bd060603d407983591176367403482b50b0e178c2ee837510fa236433885030b76102a15ac2b5078901a61818359047620fc78c80690636102a15ac0af0b6e06541b48303003e03540668d9d0c76005445d80f301ea179c2ef83590786234430a883e837b06548f180af28de09c41b4801526e209f42c385e50bc6177443e81bd0a06401c4f4427d83fa09f453e8b97076e224a13ec09714da2c5c595833d112509c6138807b00fa007c00a841684e3318400f4195815e16541e380af0b2a007c2db8369002a179c2ef8431085a06541e18c5524a621dc10782f5045a001413894a9090e247c28384c719a909c692991e5000a177c2f380cd01ea15cc13e8481129609c213ec507278609c625f827114c2346c12b8986832b02bc2ef85e7003e034c3f7818707a6121c9b6921d0329033e06783da84a31ff46f742199356278412889c68127024c61541bd94960cba08ec5070f86181a04fc09f0239024e12b8ba6803f02bc967801f28de024c11682370f52478c003800923fe487455d8d1f24ba0c8c6d989b88127007c057946f06d2005410c936d01260f1c2c385e30bba21f42ab850308de1fac62e409386d202bc00f8219243a47fc00a85b702fa51bc2f385df0bca10b492f83c306060ad43fa88ed030e142c0de8231012506f6285823b04fa23940de4219802a16dc0be80f501e64b741818359117608641e383bf0b0e178c2ee877706ea21f4338845d0a0621544fb840a843300542db817d01ea4b7418188bb06b203cc2f385df0bca10b447683c3052a08646d582ed0c2a376c021831d10561ab411d429588ba1804925887c837b086423581eb08f206f20bed371024a05f41e383bf0b0e178c2ee917f0483220c49a417d824a179c2ef85e5085a0f0c468917f1b6a23da033c0cb07b5007e0578595078e005405785df085a226c2ca83c300ce487400f823704624974556401fa3fe4a8ca3785b725f6142c00f822d01270c8c6d98582803f16541e1820f006e234419b886b003d019e00a80af0bbe10b444d85e70b6e03d403389f1237a05f40d7822d08a20014049417d8b2a0054107823b000a2344120886b240613543be4067815e165400a8067046e2ed4107406781a2032c00a80af0bbe10b444d80f301ea16541e182f505b2179c951946f0b6e0da419b822d040611446428067249621ac1c8887d118e1a72033c8cd000a1174033846b02a6044462e88c11b85019e28084e3119a117409f8067276619a40be83b31b460a542a48dc31f0a0274969898911fd0a563d08363052a119c85a43b3a2820ecc87c9515134e29a20bec17d134e27a219bc20f04760cdc556489b8b2a16dc5498215045a226a44fcbb104ae30da13ec7eb12aa142c13e8b249137165409283c310ee495c2b6886b113e007c3f440af815e0da600a834512d60da444d892f804203f244dc59723c50da64b585970b16475424e94f1113608ec0108369125e00c44b680cf1d6925b6404849092d70084331489b802a226c1a2c5b70689226e010889a92cb180443e495598ba31bc2788c48925f0a74619489b81fa226c00a896506d224bc33187fb0b16478c8ea937f093a08ec4f8928d245211ac1bd489b802a25944aa42418482226a4b2c5b70b2222144d4495581fa24bc8ea938b093a478c11d814713e1252e9e1832102de065249fcb1516560cc458b492f8b2e198a325d1491ea641143259154925b21aca4248f9a6420a72474c69511d11f262a987c8910f18dc44348ad8ba62552445c5a919ed205600a888a8343068440a449d833e22b2055c4ad01550d5e338849c80a70d5c029409b89de026a441c1a1110513060c084c0874f0e9c81a48f395ce464a474c6a112c921de43b821291cb0c748e743c18b1e0f042b6820e813f028404f8eec8ddf005443286ee9153081c1e3485595d636dcaa54851a7d645f4072868689bf223c93340ed8a7a18d4076443990aa4622057c021015d105e4218ed6815f02bc00a8417046e08b49bf818709be22a48f14417a3aa02bc00a841723e6214421c84de90a347cc0c39007053a4fac059917d01a2043c3ec87f51063203c2484417815e475420b88e5242a10e661980cb0416299c1edc1b306e20f6a20bc187002a401c14e93eb016645f4068810f0fea229421c841705090aa66278c2b0662307214ec2a9053a21444188fb890a30a8414f8fc2855321441549023055a3eda473c22110f1239600a84de90d71a5c587428590d63a7c15082a5204d02be010934b004202bc45c8021050a03f2464c1fd2476078a435ce9f196a4072142c0af092202bc0108c33200e02cc8ea886b18320a122b8c981108215c2461cb0326fa2f3a057c0af0042232c68c82a3a3aa1a3214ec2a3053a0a947f0433784420cda146c28d266111c623d8470815f02bc38b938b0042063c1e3842b06db25ac07f40af831e02bc364836c815f))) (q (q (ReplayFast.packedGroup 6 0x10b656e8393159910ae794841102de059c0ba87c511dd105e1a8834d18e90f866b1894307c10f7e456867087b347fc0c7878307b10f6e1ca892c87b310bc0c7927307390f1e245888b090d0f1650e8a01141628ac46d8a1a87830b2c0e843b7a35e46b493643b393163d2a1d1c1f7059620821c9c4f709d62b5210dc5030b6607da01fc23f007e086a108c13304210e4642d921c871f1d0478a43718c3e198a1acc56507410d160798344825f501c49e812e80d71044035835910590db6005888c86d73c641d442e399c2321c1718d4286c70674024802286b3135c1f04345806e21d219bc86b094d0c7618f93750d9d04be097940686232fa413482a507610b5e6498a51198d0a565d18c7084a32de42568b70822b2d14580825b135d012e270804b02290866128821883b72b24634410182023c040ed8f1284ef2864a1a41fba3d622ba0dec6af0ae501bea9785ab27020f7a02dd25d11d6092200fc06f037a016c00f82350b2e008410a419199ea28cc12b8be68127024c4f24143994644ca037c06f037a50ea037c1fb04ee06f402d801f047208bc11a801511960efc1e0806f02861d8414a819121c6277c3cc9396832300540c8897f23121dcc2e8892c852b0a541054143a25e44d486c8645012e0a9481a406f84160efc02483c126e2232c8fc80fd23aa53c49bf85c907ca1c4c03783630746215c3ec814284ef007c02d8235037a008410581b306e247e446582150b1e09dc3ec818f23aa172428d4277837a008413b429583660dc48fc88cb252606348e382150d3246244904277a3aa016c00f8235119608549bf86ee83f700840dec05b003e08d42ca81bd042907c66cb834a837b016c2ca801f046a083c454805b0b2a007c11a820f03660dc42db80150bce177c0de924b18b2259446b41bd80b6007c11a831c82fb47dc0eb415f8a22144c6d040af8482377a02dc05b02be162c2c880af23aa1bfc46585c9092105c60fd81f082bf02bc02d80150e2e16dc0be405b878e02bc0af805b031e10ac9c5836c80b7057c00f805b003e02bc11a81fd003e02bc1b783430dfe471c4c7415f815e16dc00a817c815f007c057815f06921a1400f815f069202bc11780150b6e161c2f285910bc6177443e830306b222ec2818557240636ac3d883be82bf008405780150b6e05c400a80af0b0e21f42ee85e30b2251bc2db801f045e06f41aa834305e2140c65091e504ee16442f2946f003e08e411a836b02be1dc47b54277964a09dc4f441bd8696348c1814195a6da247a057c021015e0a540ca83c701a609c20cac2950b6e007c0578187045e00540ca81bd14ae188435f82d70bd506f618886bf0c2e055a0cac2950b6e007c0578347047200542f385df037a0654328861712124a1c27e936d0cad0a561e380150b6e007c0578349068a0c0c45d8359068e179c2ef81f7066e034c6ed82950d5623442054337802a007c0578349068a0c0c191c0e524cd02be01080af078d0c46310927527a20f1462a87b10fa2063495f82d78b96258a057c01f015e16dc11c8235002a179c2ef81bd05fe19441a591bf11b251bc0348507062207ac1ec89be815f00541a283c70bbe179c2db801f002a02bc1a5830301ca22ec47688d906220b5a13bc253130d02be00f834305e251bc11a83c322fe07ac4c7401f803e02bc191833704ee50ec2cb947d11960854116918884ef03f4a1d859704ee481c8fc8215045a0c9c9f6924d270a0f0a1b1c20b270a0efa19bc363066e02bc00f8391180a034c06a838e87230c8c07e438f802a47549c585b92876211424e8bff102249321b4c33b065a2d221b1c0af06464d2c248433791720c8e01080af815e007c00a812503660dc4188887d0bea17dc37b8375078d0c462c3856d078502be057830106210c762ca88d1041d0c4600f8311015e165400a83c70c3617dc2fa862108fe49d42f385df08621bdc46c882d06aa472c06984bf00d23a72188c0af062216541e34311815e007c2f385df06024db4481427d84ae2f92057c5b7003e00540b880af078e09c60028904815f005400f85b7015e05c48f1847d078e06f41d580d3110e0f1c218847f002a4b3c17c88d1078607ac3d583930e2209c20dec1bd0c3502be2db801f002a05c4057827d0c42295c35f81950bd6172c0c3896284fb005400f85b702e202bc96f827d0ca21afc30b85c71212061c97d923505650bb66e08b24856b30c412e89e884fb49d49e8840b05923b5a0b8c6590c36178c2ee85f702e2240a057c0af003e0f1c0cad36d120902bea3780af0b6e007c00a827d0756171c17f921d249623440f5824d032909c625f827116e909f62db801f002a186c1e381bd8bee179c2ef86f702e323b44bc40af878e06f400f87a9001608b400285b7002a179c2ef842d0dee240c43e83c3090627641c7846102e24f0c17f84bf15f202bc138d0fb044f255c5cc41bd803e08b400285b7002a141c9e183c70786179c2ef842d13b2240c0b882ff0a7e02bc0cace3b137d02be0578f3d03ca4192057c1e720bd01a63b48adf15ee13ac57a401f815e4b3c1388195015e16dc1b48015003e08c43338eb500d203f48ff936d243a49740de85870bc6177490982270bda102a0dec3c7015e16dc034819501fa0da418180e5002a06f2034c271015e007c3338231046e51bc0ca85b706d2) (ReplayFast.packedGroup 6 0x45348ae4075a3821b243628c3280df01d404b84af095a01bc58f4075814201d435f83a5163e2c94254818b25fa49bc59085872a661f7413d8585000a52dc05c40a1874a01d458f8b2509521b040c58dcb24de2c84a9987dd04f6001421b83fd017101d69a18b2480df518c590406d935601cc2298a6c80cb1a7c34b83730781012e97987da80771794249804b0bba178c00285e500ca005426185470aae16dc07b806f0b261654075882301de00ec14d848101e6020c07a8700807703bc02585dd0bca01942ca858901ee01d4075882307aa01b42f18005002a130c2a385030aae01bc1048207007604642409201235a02843cd41199a7e11ac8d6850b02921e6a077c5dd0bc600142f28065002a130c2a3855701ee1654237891f09ae00ec69f40eb80da177400285e30bca019400a84c30a0616542c480f7009601d42a3855700de0824103811901d6247c07741198b12005433884811dd611ac26b899122a103ae9bc879b0292028617d81f080970194037820700da17742f180050bca0054261855701ee08242c485951b0a3eac41180a101d619c40ee93b502da012c06a91fe81d7141c28085470aae247c3798147047502862ee85e3000a179403280150986151c2ab80f7023101b62ee85e3000a179403280150986151c28185570b6e03dc03782070b121654117823100da36147d58d7f104603ac0508119890203ba075c1dd02de093495080ea81431404630850680df019400285e50bc6177400a85b70986155c2a3806f090231642f2806500de0284a9a8595104603be26b912e814317742f2806509aa02842c4859501dd01be2ee85e500ca135405085890b2a03dc03780ef8232082a037c0650b12177407784d5014201bc1054119a5164c8c24540f78b6e17742f180050bca019400a84c30aae3162077c0050bba178c2f28065002a130c2ab85b70b2a03bc2f280650b1216542ee8d851f5600142f180150986155c2a3850309aa164c07b82310472401c04b84931046058207bc015092603dc33881dd276a058c08c876c81ef141c28086f301a603da077cc4d01de127a03ac0752a9a4f1a057c2cd0415028605080650b12178c2ee80150b6e02ba050c2f500cb007c00285e50bc6177400a85b704ce1a7c032856110fa19c42ab920300e9019605085e50bba0054249819300ca1bfc967837523c6490411c882306b6202c2c840658326179424980a1000a178c2ee864d2646208c03280d3019603448f18bab10ba202440781bd0ac649046c0873f045e087c09f83b50da6326c61d4065814219342f28493000a16dc13385dd00ca161449d811d249a08bc02d40658c9a49040328b64823b1a7c2f285e30bba00542c2867f10fe24ec3388ab30a8e047437891068327178c00a85dd0b6e26542f284930142001413380fd243a103c41183750c9a46544999189253649040c9873f24ce08b41178ab31276004c41a8d6686eb179437f92cf24822d9411a838e8143179405086ce86b7391c41b89b28537124c0b942678bc600541ba850d110a167a0c9c563275e54a4926952081df15846c280ef0eed02862ee85e3002a158443e81931e320284092419386b6163c28c8557193102862b085e5002a177443e85e30ac2167c00a8005079e155c338953300e900ee2f286cf074a0a6c01d889d0ae6049201dc0050bca1b3c2b085e30bba00541d280a10b5a12742ab85470a0600ec2c785191002313446387c08077505c36783a5046213a441b90711c0e310c89b90b71e9245047ca81a5015a00ec2a9870303261c9489393f5060a4e7a050c5e5282e001436785610bc6177400a85d9074a126441b9071225e252411f80a104ce1c7c43e87050a8e140c85b8f490f92450214dc5e50d9e0e9414d9417225e1c44050c0a11e910a6e11685e509aa08dc72385610b3e00142f185dd002a126409282350cb2194c1e784970d52171c1e3893b0aae0a6c3774711800a0c7c2f185dd0d9e15841d281a329b61c444a48499106e41c411f871289331b2c2f185dd0ac20e34274928b0252081ca77849911060b4a389c1a3002a1764133871f10fa1c142a385030f5a0692388c49d0aae247c2a385030f5a1bbe23789e68d5f162410a46ad840a1b32078c0f1025117de2fb85a08d3b007c2ce41098aa20424a1546859e9e451c1dc91408c7718ec19f833d162d18ee536833b14e50d6646b835885270ec41d281d904ee0a4c78c822d0d950a4e149907c8c2b36c4a648fd88c27032c9ce44d584121352303d41f01fd17de92081248beb14442878d7c8357154c15286130355171e43f944e817b05d405e45bb9b12191c3229054858b0b144a945b38cc638c2032c1d904be49548ca808d23ca01940ba80150b66208c2cf89170b7605cc42b921c8b7741dc0f28f508b671b147fe919125da19322c8c17301ce245c2cf458fa4aa54aa2c5c0f3111d149629285270d8a10da2c3d53b153654ca01fc55b007d160e2209533164115ce9458049040a1bf4909838d1932088c479456589f2112c44a85270d3e50e229fc34b0a124a843bf890a89c3025c254895c89af16542c98d7f02e705cc6d28c9489ab0814092448ba70a36fc0eb441f9a5e286c20f8d24890b1ad435d8cfa89072a344d08257157d11861ca84a488bb13f48fb44518f122f5a218cb5b167a29d44d9884b16d5)) (q (ReplayFast.packedGroup 6 0x7dc2fa8cf119de104c33486250b8a4adc344427d84fa28c2354c03b0d510fc635283f08d531a944bf8621032251bc342809a8d4b103c00a83c915f11a8e2c989a48d2f16dc35f803b002a243a33fd0e703de410a0ffc005033a23b40ff81f68ca71fd421c464d886a170c2084649843201044f5450d83b2143231dc5690c73297450d450d8a1a09847394169830e05a20ffc88503cf010418141e583ce07fc0f2907283cf3d340f38f128c27044c26481c310a51816002803b0b72007ca78938b0b520e142cc4291852246a22fec0050cae18822f8d0f921e20ebc79b45eb840a48ea2f1c5e30bd6303419e8c168bd70cfc19c8c828bc72aac54b833b155d132610f84c88b770b644c4432190ca2262025c21f064205bc02543278b7636e480f4113836a087c11483270476044c0d780230382123a2eec3a9013502fe05f83628b8f46b47f645c3a95a10f226ec4e316b62d745828b5f16d62c645978b3d28b213745b184fb14e9167e2d6803b0b71165603183f500fe10d426683dc841308242cf455b807a156c0f293d28b2333845af825d143d163e08584d3165245b22c4c25d14050ec601d9364800717c400142ad95620ec415688bc85630b6c13782b087ab051c1ea4587860a473a2b9c03b1039152e9d68848879f152c1e7456f86ba026a2a0c0e10c2502f635380bc88c318dc230408b811653ea08bc1171409136635288e88873075429e819d0872073a267c2c70add12f60ec88c8890f06743024287850e3362228c9150bf910969d184d88833150431c43cf8a7a121a154c19f169d076e0ed82a88797109420c8d38813704b404d83cb04ae2f821e5ca2b0137026c09641eb807617aa096cce719da193452a80150792026c90486b514aa2f4c0968ce509d619ac28786c517860d4c9ff838b0826337c2e292e507961dac3b7879700da1a4c25e8c750c4a10fc3758450813707ac3268a55002a0ceca7286c517a6026c2c483cf04ae06142c38bd517b213c448387d70ea20f249b382e924110f3e0f58a5529ca1b1404d858917a60cec4e78a1f09e2133c90482e927fe0e2c2098a1d079e060c4cf926f1446241ca1e92e4879f48245e98a1f09e211341e7866b1445026e52a94e517a61b140f5833b0d7247042c4857304ae06142c38a8b17b201cc04d45898c9a295400a86090c1a482433e85930cb915ce52a864d002a15cc1e48a28825b193452a801507922954362926f2412295450581eb17a61b144598abd09ee01cc2c28ce1018a04b437a87d51659161e12b8ba504ae295432680150b0e0f245ef458784ae2f8452a825717a61b14306926f0b0e2a2a1e7ca550d8a49bc5e985d92412162412b83cf17aa2f843058587174916269048a550d8a49bc5e98a1f133e28ac30589e30b0f0ba4401457394aa539436285731446161627c922a8ae707ac306833b05d22954a728bd30d8a19ac275844d030647044cf452d8cd61132267c64d14aa11de00a83c98cfa1e721aac2db13e507ae1e489e280db0d4435a86270d2501ae1808662808300ec02092a30dfe4b3c764806b003e0d0c0e8406b8dfe01ac1aa86c712064b3c95182351d9201b41a1845303d61ac42e187ad13862cdc5a38b79173e060406184f729c107ae03686ff00d60d5436381eb0bca240c96792a31d920d0c22982390c92170c3428dd900e623ea036c6ff25464b3c04b834308a601b20f5c57300d73b2437f92a30bba01ac9678343003e07442ef831e83a311dc58c406b9d924a8c4b485df259e08d4823849300cb172c00f882280834b3c11a86c71d924a8c0f589690bd64b3c8bf8937031a0d5429681cf03a223c403286a30022004c02080e30a7614f44848805003e133c0358727086914b63638ec9254607ac4b485eb259e007c11780a30a5901b658d89ab16562c54536806d2a09160e31d8b5916560ce454141c7a13a15340e382828ae700ec95f45698ad24b3c2b94569868615a42b9cd2d00420dba2b4c6ff1d92264a2aec4a3094215a41cf4559a06a1544899450d944e2f741298b6686cf124401083668a0749542b693228917122c51c44d7851642e21fbc5ab098a4aac1fb80190d36179c9bf44c39ab613dc56b43df87be235a25ac89f13dd127e9ef9364893300ec18f449799de10743bc43cf879e095c545448b97da095c67d44878c66231a240c841066d092e92e824b0d5e075a22cc5591359110610981291561103e9cb939b1b510f5675a87ce879f2b1c562946f15790f060e38dde876b1b1493f438f830e4cf21bac01518450d6e6bd8d731986323c6b28d708567005403d82b2858b061c00a92350566137a14dcb9909d62dd2133c26704f7499c0718187002a308c71c406f80de2c62133c26702c603cc06880cb021e1a1c40780d3068e09ec19286730c3e513a13dc2f905fe0c040c38c070f5617fc32e86bf0921099e0b18207807600820c9c2312431058e0b19177068e04720b1c18701a208940b0c01510f104760878c850641046652b925a81ef3cd414c8f2081df140c16240a1836a066425a407588de121c6a1406f80de0e94592807516362cac58f84f1030e028427d8b2301de188407b91370bf203aa07bc43f0b0503be8a08b23000a2c7c42c914d28461b0407795331642110489b40ef81d6150c2ab890f0bc21572075c459245249ca050d3410c42) (q (ReplayFast.packedGroup 6 0x14c036830104cb001400a867d0b261afc2e6865f0a8e21f40e1821283b7076c5704251840606bc26441db838a094413281db0d6633ec6648d95030653643a6873510c201b410f8053002a479492e81b3037e070c0b78c97196209b4492426585b20202128c0810602014a0edc1c500a6076c6ca83010101076e67d81830666041435d82e906c21d343a487350e76076c64b81e180a60bd404041db80da09bc9ad830b0366085c8f28860838b014c17d8080814306fc4f68221110102060298081014200ec10a40e1800a061c40c40a1803e00140e2805300da020426a821303860054050867d10fa1bdc4d440a1838a014c036808109aa084c0e092a30b9a00540d780930032038437d86b300a606bc26a806d002a173410981c3037e07042f3823510fa08b4050844113250716029806d0102135410981bf002a4fcc11b801f045a1b2c0d782350c260ea44c941978032196a040c19701fa0204029806d002a232c0e2801f1b5e10dc0ed88150426082c12681af0d321754a4688790d9e1e140c391bd0f7d076e8b286ce838b065c0e2801f086d0716040801f00da08846d786cb0d9d065e03680a300da064611185b88203063c3b640ab884e106c5164093900e2172040c05325661bfc6c6805325663124036805301024a4c640818d0dfe005405580930eda25fa055c20b00a5024e029806d038203f403680532526320495986ff0f66005442b862121c60b7c6484081a52632040c68015035e21e2029c19716ea024c029837900da14a4040863f2a3606440808a510156205c8f184bc832f024c029836f06f1024e02983790126014c040806d05e214a4055810103222944a8d4191947209846c94101989609844f240ab992609844fa409380a60204036837905e214a45bd8b31167e294458d40538082014c5ba8ec300a7007c040863f00da014ca7f924124a9014e0368265010218fc02982e1012618e405581e522fe0c0c5f440ab95e24904223822d0201014e002806d04ca16dc049863900a60c1436285cd010218fc48181db01560794149819122ca25fc9b48ab08157005492080ab0201064600286c500da1734481801511da099431c8293078e25fa055caf1294e1ea492088bb06d9014e049806d04ca1b142e68015038a087c94d8249015605bc0b381751072014c03685cd04ca071410f824903661b14040863f05c2064402d826d194215541bb8827046a18ec181857b21de19fc81090810aa6065a0e2c589194d06460368265010218fc17085cd043e0924365805b036615ac31d84850af6071412e8c7719621cc497487bb032233c20e2c57b13ea32c439892e90f7628bc0c8c4ad2781024e03682650d8a1734040863f136a2d345ad8b6d030a024c59f821f16f6092436581b301562dcc33581c505c22cc402d86270ad60644025826d05761cdc974878704a24a7c5b8419196f60cac0c841c580da173494d817502ce05bc10f8249002a014e0e580530ce621f2029c1cb03c20b3402940ab849219e448591bf059a237a049cb6d16b6024c5b980ab136a01b41328b4d030a1b142e680810c7e00542db8b7b117623b433683310ce22a540e5817505aa0b640c8c8fb0f9902ae4da841d010a01b41328b4d030a219c36280810c7e0b845988b7b0cda29441988c0901562dbc2b28b70812701b41328b4d010218fc337809305c2063c29284e3136a06144c68b7a812712e418289b500da09945a6818516b61b142e680810c7e005498c85b716f623b433d91f70c020e7c72782510cea2c6a040c081012600ec1bc40938dfe2de451b826104ba36440208cf8810301b40408b79146e098412e8d9119f209946c6408181022dd40028191012601b42e686bf268632cc34b419181022dec049806d03222d344da81850b6e238433480150d7e29dc19e8b75110a378c332860905b21f320c8c06d04ca2dd2040c0930102001451c806d0b6e23843348015110a173435f86ff141a06444d082671d8649bc33286570d2d064637f8183067a3b0ca92866509c616ea040c06d0b6e2384334801f0c76005444286bf0b9a07940d9825d0dfe071455f81811856064410f929b11b246fc3658081039633cc3ee8c770a1e041c678835105ba0afa0e2c06d003e18ec37f825d0b6e23843348015110a0794133819199f61afc03685cd03b619940028c2b194e01b411e82d905f231dc358917f04de1f7467894b51aca1ccc39e830d042e1b5c051952f19de0dfc85d40938dfe0de2036c06d008201b40498a3517662ddc6c986411b1652241b791f11b220bbc1a182d68127024c5f6809313a20984583806d0c8206445de834318ad06465f3948906de2fac1778a51176d024e036825b04aa26d404983431406190451c819105fa0bbc51b8a5113e906461b78a328127096c12a89b518ae01b6207848b01261aa40e283f10c1a01b417486bb0d5252843a587b50f4a09f40c881eb8d8a16120e2c483101a0642036cbc506a61aa41f88af90d4a071400f848d06fa00ec0c886c50b0a53fc0f58cf3091633bc8b284130a1e1ad433585c5241a1dbc03686930c4631da246c6a9002a17d42468cf1238a18dc43e448d803e026c50683f1002a1234256803b0b6e22ec24b94ff032117d601d800507e22be435281c509161ad400f809b178a0d4c35481910d8a161497494ff03d6) (ReplayFast.packedGroup 6 0x13fc27d8015119603fc0718119092e15ea096c0a500ea01341ae84fb09fe138c0c3945d02d6456407282e724ce145409680cb01a2203c2558bd704ae28820b5c35d28ba228c09684ab1a9a288461e8d47030a0cec296412d812e354c5148d610676061435c83612582241a052c04d06ba13ec27f84e31a8a34ec50f8d3d030a19ac0528d43025a0b8ca2e844d187504b61ae91590b21029602684ff143e06146a282670fce32e46439363187501d60c384ff09f60c2c27180a5025a03f493382d901ca01d413383010dba1004237865914ae0b240f24075825a02940c384ff09f60c2c026862108de01d46a28d3b143e540c61d412d814a01340c380cb01a204b40b580f30a2a203c2b7416b809a0d7427f8187002a232c07f917701c6036c36085892845036ea2e862101b504b609a80a5009a0d7427f8187002a12841f882eb22ee14ec52b8de328ba036e45190ec814b061c052813501b64a2c250816a81b702940a4804d0be2036c1af90dc81b712a436740a5830e13fc27d830b009a0d7407e9267243a038c18e80a52416463c06d865908de0bfc8ca812c81b747fc905921d01fa0d7406d846f228204b42c083f704ae316a096c43724aa52f2052d26701c60c7428e84fb04f6125a026c4ff09f60134986812d07a603f416c926701ca0294071818706160c7428e832104ce125c905865908de16c4616432181c60c748ff80db08de342468591410c1a30b206dc94d06da0fc490540a599c2338c6768ce518ea029406d86290f0232943dd8267291633aa096c04d261a061c09a812d0a8e45dc26d83211b961b3c19a4321830e0134986813509fe04b42a384db01fe038c8bb851d0642046419a85e524150cd645190dc864314740c384fb009a4c3409a84ff025a151c26d91771196052400a8437066a4754190863d09910cd629e85d3082216d408e83350c5a157c90588a30da9136e945816b87e204949c5412d89f604b40b584a0825b032c0688015030e03cc28a88a5101e13fc026930d025a372c24986cf0c4223f45058cdd0796454a096c12d095308ac905404da61a0132250c187002a03cc06580d1026a04fc45283d786a60e7219ac3d703c10c2e3f0921d061503ae0c3816b01d5013627d84a1009a039c252932f07a618cca9b404d8b260b6427d84ff030e52c413387e7060216bc0ba830b0a0a1b542ab85b1095234545088d0d18f62d446558611009a0cd413784db08d23c922d8cd0b1a02340c6548d6518f116bea1186c109fe061c00a92670a2a032c06888a5071e19f4138822b0cb9128627d84ff030e1284a5886c104ce125c07180430a29128627d816b81ce00540c392670a2a032c0688135008622940b5855d0a7a54da075c0e70942129431980ea87af12141eb867a8b2703f427f85472962508c3f382670d8213ec00a818701a205840088497259a05d42c4c1190af70c8421b4557985e12a46164321980a4754190937f082104660ba8015024a04640eb925d0b5a15ca2a0c271121d0bfe4dc8593297900761fb801d05fe150200ec3f70dfe26e41fb801d0aae1a8c5fb455793a60fdc37f8ede8a8f061c8eb4541860226e21fbc01f17ea151c1fb8541008210da2a3c18f13a60fdc5fc8bc7030a149427185470aae2a3c27d8bfb17e619ac5d4944b089b0cec226455797f20fdc5e3818f0a4a138c2a38bfb289620f22a0cffd092615021fbcbf507ee0e2c5fb43f793a60fdc5e392b304c22c222a3c2e917510d6e1ad8c468357190c0d541bd91da06f22a0cbc717ee0fde13189d2800b00141fb43df800a0f7a125c005049514e600287b686b300141ac451b800a25621ecc00507b103be00280ee8857001421543a3800a0e8a108c0050421086e002821a8a2b00145ab4505800a20ca26ac00510a9133e0028a12899300146e44471800a11c209fc005027d12f600289fc897300146ed4137800a04da0b5c00502d5125e0028c24891b001466a448b800a195a175c00505d512260028654890b00142d74483800a253a22dc00515fd02e600280b88883001449d4427800a133a212c0051219106e00288d6881f00142d843f3800a12221f8c00511e90e460028902870b001445f437f800a23c21bcc00510bd0dde00287e4808b0014022436d800a17a21a9c0050f050cce00286f686530014358430d800a1a6a185c00508b50bbe00285ec85c300142ab42df800a151a16bc0050a710b56002851a852b001428a4243800a1df2115c0050a0907de002838483c300140fb417f800a05fa0edc00504861cfa0e2c0050f6e08aa0e0d50f13d1035e14a8ba31695020606b926680db002400c809280a70784040806d03b607140298015032e4654046839080a7001403681c50b9a076c02980150386080c0c381c1052621f421285570a82024c068827d80fa00da0e0c06d002a076c02981c11902216c0e2926706ea48742c5822f24b9065e004819684a30d1c02541db80d20716010808080d30b542f381e100a6020416b806d043e0b5434a85cd253605bc19491bb01464b2c128827d0076071436293d1003e54bc3658823254214ac0348c4922ae192c30681da85af0b5436281e104fa363464883f318910b5601d805300da078413e81c50d66007c1498993057f0d2ca8442938b6e173400a821f253647940b781c30a9a23642ff892484fb))))) (q (q (q (ReplayFast.packedGroup 6 0xb472191e3045a08d43658c57013500b6001802d00ee17642f283330b6e0054762854d0aa2155496b871880ef00f475f80771d5a0fd421b40778042143c02c83e9079a1d8c372807900ee3a4c1178e690d961b5c04d825b00a30dbc6ab403d9d4e204c01e805103de17940d6d37f1d5901460d68df4807b3b141c087590e1a1b846fa803d2356390c8f181d900a107be00187550eba1d6438685130a1e01641e6842907a20fa4734852f1d7e08b411793e91c863a4c1488e74815b17cc0568448837b16a40fb41ad8a2614441c141a380c601840d1415f8a26057c2258d9a8357144425841a787763b120d1ce6908523ab2038c3af1be9000e40981ab00e2068c0018ecb1d8a3a1432181bd046a08bc7218e69005a09ec0d381ad0e0614dc2f78e750e2a483c2c38eb6837b3b2c0d18e851d260a840d585b31d8906ae5d0801f0bca01c40d18ecb0b5616b45dc8e851d5a39a421487630e3a1c343e3827b047e390c1028e5a80e301c470941a380e20084015c01f102617947098ec5005605ae6fa83b91d7500ae01580991be900ae2898a2529fe2872002c41b07be132c33884c70ada05aa001c0711d96204c70982c9000600842f280151d8a001411a822f1c8639a401687530e061d6c2148ead044a0abc14c8e2b037a39d2002cecb00e2204c00180210bca16dc1648e1308c6144c74980051c8608b46fa80990056142c28089e925be4f0c3ff402b802a53fc6f18a42800b204c01085e51d8a153c2ec8e130a26143c11581f305561c0c38282250eb61b44756805907a214cca9c857c80073b2c03888130592014c70984630a223a140158e9306be000c08f8073000a390c0f7827b003e1c1c390826b0bb210f428e836f1d76284432282b7142d0016116850b0a120dbc9e1940480073b2c0388e851c260b240d18e4300061e2c75b4003845a39a4231802b1d260a8440980051d5a10a42d287630e3a1cac0018ae51ce9068e76580711d0a118c70982c900563a4c1508813034609ec11d87090b5a1d14153860b17420c1a015c81300a6138c015868f0d160cac11a822f1c8639a401681ef04f61c0c3ad84291d5a0fb42d580050eca2e8475b87d31d8a17bc34081aa8593176c76542a786be0d0213dc55303de4e32115c79f1c2508962d5801f002a144c28880210456177c2f38225083631942178c52844b143c66684cb29fe319a0dec5e70bbe16ac059854b084e06f41fa8ccc80e301c411885111026008400f8239046e10f421b91f1014612444ea94fd0416158c2cc815b8d820ada038c2311026007c11284350146014c2f385e50bbe01c40ad868b0a2208e42db827b27860a9c5298cd71ba62ff499b825715e6114c68742a7802a106c43583df0ce215b449182a701360b2403e848108aa13444b042c9956a2ac2153c92325ba114c0b281671d6a46bc25383f3082109ee2878a5b1802095c0208d16844b204c2f385e50bbe005476585130a1e144421782390b6e47c41128a3f1b3e33f4a9d841b04ae09743918bef16fa36640368293076e0f1a112c5b7047208dc409842f00a6179c11880711d96144c0ad868b0a224f0c937822515c6332c99b8da6844b47c42f385e50bbe00542b2953b083621ac33882250ada4ba2112c5e50bbe0794124820f1075066e0cd8b5304a62f2a0f4ce6707ea004421a8ccd0a3a0e120b5ce4f0855054e3368cac82970e842018242828f15246168c1f0662318a08cc62128ba1b4c87f40eb89aa0f92013c01f004d036e0c38015246a22c2026c015101e08840264075a4f2148a013c187004e1494843807507ea549406d80a51616034c31080eb1bb21a144bf811790da052c1dc83b281d7009c03a95251c8215842cc40db804e549403a80a50e4e39040c38525210e0fd429386952a2e2c2c069825f22b2228c31080d107fa4754010922910a24cec0b08bf101b636b408b835a814b061c00a837500f601f41a98131116101d6013807524ce2c2c0718374807f00fc9054075804e4d4c0c385250a4e1a6434a95251c821c9c00a80d30196034431088a5082201d4775846b09aa4d4c03a8eeb01a60344a928187002a05b407988431246054c9c582350b3208546b181e880eb034400a80cb114a10440698187279a163c045804d908605fa013c4ff09f603ac013827b030e009c00a80d1029201348bb8879044a0472026c075014a12842df822b007f00fc1d783ad1e9900fe698911e804f029403a818709fe13ec185801502d6032c06881470292046402680f3094214542df880f114a0fe421b822b0b6e1a146ec8027038a016411d8c51273207942d2834f047e00fc00e84672235013627f80a500ea01341ae84fb030e005446580ff22ee038c18e851d092e28542c482a7095e138208cc4ff02d6061c60586210fce0b2407f80e302323012164c4ff18164ffc22784fb030e03cc2fe851507fe09c421b416ba4ce038c1ba84fb23fe499c0b580fd25f600549e3822f046a0d120b5c38b125d04b69359266814b01341ae812d02d60c04052838b04bd0296096826702d6061c3f382e324ce0c04a1180a509fe13ec185838f08de0b64209865914ae113c24582c90b9a079426e42e3825a099c026835d02d61b4ca1180a5030e13fc27d830b002a032c068814901e61454452838f04e2266a0b5c12d28461f9c13386c1030e) (ReplayFast.packedGroup 6 0x24a2027c031099d00a6010803b063e421c00f8b6500420104014847d18be478c01d908701ea03cc00f81e51e0a4f9402783b1249a0204801404f88fa010441786210172289406a895f009e08e445a81b5013d013e267832e80530084020803b210e03d400f802906062d940f282c300ca0cac52586d30326013a032c021008200a4181803b003e421c5b281e50586478c7828f55043a005407a80f300ca082425287af1036317c0ae88a10ada028c2cd814b09a608bc0fc4209802a05cc945880b104508165148d5d04c633aa0fac2a1053e3fb20f9c01f034d03c6078928a81ef03dc7fb80991eea0a647b240f781ee3bf20f7c5630b9a1a720eec217109501661fe805883830a6c5c641bd83c20c5c177401b80360a720dac1b5085a13bc2768d32836b34ac1c98d54835b0b445b241ab854a135a0d3c03b0b310696945820a834714e4404415f91960932040c03b00b71afc2e6805b0102173400a86bf02be198c16f85c90343059c498415f8102173435f8015084a2f24180815e8103068435f922b008202042e693650c7e007c21a92550122028c2b6929b045e08b425f8971007e130c69641a18d7e005429d857306020104487862d073617349b2937708fe007c62f85190342122c90e929a834316142658f290869020635f80330b9a00540d08081121e238444282df07562424133845d250d02060d080150a76150c2e481750101068635f85cd00b7067429d85ad17fe016c18085cd033a113c331419d802a4d9435f8540833747448e986908317005429d83c082d72a9c49c415f8d7e016c2d683ab121d03b61f08828801f18c44d48015105e003c47085fb01d9011e1809423086e09d42cb9259008e0f0a0abc19b0ff226fa09ec03b041d04ee1a1811588b2276c3978a510229048e40a8b4281d30784338848481b751746438c3b1972033e13790b8815f0b1c05740b981a605ca008c00700220582000c0010df102b600087a281530684074407f807e0f0c04d407981a20382038c3e500a5018e09e821080c301140ea405f9a7e35d42118a4880bb356c56b84f51a7d01662ae839c806700ec02c80331049016601986970d7e005432c801f046208e493f815723fa151430b8ea5063e026c8f884530ad2142c54e8872806711dc2f285df0d2e0ccc35f80150066007c328845f0a9a09c4118823900820be402c805d00fa033c06d405d8cce10e402e91af243901660f284470dbe02942c195090135013e36988cd12bd00ce00a802b8b6e15ca014c03b093d006e07787ea8007084c480812880033aec0008ea71bea00cc721802b1d8a000c03188130052030c90e80fd0cb2013ca9083d9008246540e0801b052e39d2019c02b1d8a158403180290186000c07e8659041100ae01480631026030c01583b900b2390c019823300c2017c2ca8eac80b30ee48d58003005202a475b85f90a221c2c3c8805880c70e9401488131bea02a475b81a7018600ac28880610346017c75683f523b6131475f84730962057c3c9870d2356390c0198233099a01fa030c003005202a475b85f90a221d7c3c78059896212dc231805880bf00ac21482311cd1016631f861c805338ac015800300b2017c031806101ea08dc0d18e431bea3a147568e690ec600a40fa871d0e1a47ec0d2830505164fb473a405f805604ec8d7405980e200ac00a805900be04c41a9885a80bf00ac8d780598056000c02e805f0fea090c3d58ea103463adc02c8e7480e30004753404f8ac238da000cebb00e23b141d683810eaa1d743ac86d900023adc409804f1be901c600180710bf200ac00f803b047206d49c588650b3206f42a6407180023ada027c0030bf200ac1188e690ab610a472d8ead033a47342d5824f09a2013c1b940019d7600ac001800108ca11a471583d51d7d000628880010ef61e3403884b08003144c2878511088a110c0008535070e1d5c3c78071035501de00f843c80b31c6c056404f8bce16e2016c5b929e216a40fb8272805700b470980030a26143c0278ead00b200ac8ea85b90042168c74283d10ebe3aec3c786051d8a191c30f851108c612ca027c81326fe17940b58ec4807b009c21e402d803e00b4709850f0a2200f46a38d491a5228840398ad309f604440c5814e807b00b471588131c26144c01e804f1d7e048c5678ad7159a10bc1f481ac809f00f40168e2b1026384c03b851f0a3a3aec03c804f1a4e38ac56680c51871013e289850f002a02e40398acf15aa013c56840b9802a144c2878a23143e2874027c469009e0ddc75b40798a1e13e456a8d2b00e6288a03bc03d1c262b5c6968073144900f60168e2b1026144c287803d00ee009c6a78d37125613f469f8ebb009f000c2348eb70bf2131430c8871009e53b203bc5130a1e3aec03b851f0a3a13ec27f8d351a7a0fec1fe846901723ada03bc5130a1e353c69b811107fa0de201ec8131c26144c75f803d00ee34dc1fa8ead07d234b203bcebf102600b470985130a1e062c0a781111a6a0fd469583e91d5900f6409802d0a26143c01e818b029e05bc0888d35085e0a1a01ec02d0a1e05ec6a7402d9026384c00f802d007a144c2878d351a6e13ec6928acf00e6287201ec00308fe00f4287851107ea0ff403b8d4f1256352428593b7072a04fc24d81dc80ef000c23f842f180900b6709801f007a)) (q (ReplayFast.packedGroup 6 0x4a6c8c481dd168d00c65c280311502022402981c909ea025c310914d018a45142e38f9a8063009c5cb402d92b62642015c5b7257e361c17e8572804b278c1aa8a0a801f003c27b84f31a15003e56584f1158100360c181851331002e00f800f004a00d4018800d001600b401580d70bbe16dc2f388bb03c2017409e80d51b5613648ce80b881ab009417c800e80bb00b406b85e50056003c012805d05ee035404d8f19007d035602e808101ad017601680d70bbe00342db80251176179c0f080530bca00ac018800900ba072c07488d90ce2034406a834b097e142443694cf02310176007802500560bd4003805c81af0084007405da4263c6403f402d801e0094178805d005a003c0108025006a00ec18f809b07122d9202ec00f0042001c7fe803b0d8a20bca7f83b5070a1772016c00f004200d401d82768057073c007c0d7022600d401581fd001e0dbc00f802d004a04948c9842105e64f445b2805d12a205040bb8529054a27aa089c025001e035c2109193024a00d401581fd003e00b402e83431cdd0176003805d27d614f41d040d7801e007c016802501ae3c64945852928c1035e01a802b03fa003c00f802d00bb0dbc02dc03f16c900ae007801f005a00940c6819a801f007c01680250016001c015805d024a0b34007921303de12f42fb400f80ba049402d801f005a003c04cc36b0135003e01a802b00ba049402d85b7005a009400793d100a607f400f800d03960ed443e81ad04f20264068834a81330a1449f8c7f16310176015805b003e00b401a825f1866124402e83a912a2050436582a5043e4fb40bb405d803e00b409093eb043e1b34223402b80b6007c0168025000e4684015831d04bd00ae006802b004a468400f8125251600c402d802d006a01740fe83a913660b9c772405d803e00b42fb405b803e00b4012803500620034072805b00ba468491e82d3251615ac31a887d0b42097c6198d0703fa2fa413488dd05160ba406b89b101323c9a02ec05b01aa007c0168025006a01742d0825f186612441bd8d070c1e044c9f68684822709e410f86cb0c360c4202ec025006a00c40058125059a01742ef85e7037a46fc05cc21b04750176092802d004a0034003841927d6074c2a186030b9a0c6a02dc0250c62493402d86bf00ba4fb425c85e11351017635f80250c620c4c2208efa80b7009400f802d04be30cc2488521249a00d49f68e8b27d614640908310805b00d410582150ac600b42cb81f2805b00d410a803b0416158c01285990fda00c401a80070012002c0068025041608542b1803b0b32016c11d80d1005a150c2d385ab033e0d2c02e85070a16046c373835680bb00b40188035042a00ec02985ab087a0f92016c031006a001c004800b001a009410582150ac600ec2cc805b04760344444802d069653c40cf402d837e00340058007038e00b4489405b837e08bc2d693a91232071c192802d82da06da012c05b001a009418083c903f1009602d8035004a082c10a856303e5009600f820700b600d41078025256604540e1818f01aa0344006802110fa361c36292fd0a4a152c14982e122ca14fc01f8118804b016c01a8031001a00940168113041e057c6c382fb01a2035408a81c30b6e21f4285801f005201742f380b880bb01740c9d28b007d017602e945d0c42289428586e882bf00840124115a70a01fa089c207004900b6012830100b5009600f803500b6085401281b50415009602d8035042a00ec003820b0ac6075c018800d004a24640fb8112804b00d402d82150b2e00ec003820b0ac6075c01291690eea028c0ed811511f10096005827f00b600d410a803b0b2e001c105856303ae08f40ec8031004a00240af821701461b2c21d802d1e8a02647c8402d8876064c0d48553005a44d20d4c1a90e064ee438a87c72245064e1d3900f140227cc13789e282bf00d402d82150b2e00ec003820b0ac6075c0af80a30876422a0afc05b006a167c10a4115806a08540068223110a082c48e80d10ac60d2c361819280b7075402d8035000e045452c936f024a08bc0b3824a822b001c02d81d5006a057c37f836f0e2e03549a5801f0c420d0c1178b65164a0454365831083ab016c0e7c0410041045608a864882bf259c0fe40f79236057a02dc00703c616dc00f805b0606035434b808100760674138809b0b9650c202dc1e3003e00d40188007024a54a40ea917f039e07f429e917d007e016c4d98b19128a186c07b41e3803e001c12f81e32a5245fc01f41e384be12440f186cb049246e401f41e3892200d401081e304be034410f822f12ea17c46449508842300846de41f7804208bc0fb420989220854105856303ad07e69a881f7800e00d410a820b0ac6075ca7888ce836b158c0d3419f8d86207c7718517062e12e20ccc19f033201048e391d522f9066645b91bd163a0664448925e82f31b040fb8178834714f41b8419383c2481c2448660817f464c05f8c208157107c0558d6b083a28d20aec41306ca3eac41140c78b9a172ca2040b985c21aaa04fc01501aa215c06681a280cb210401188a5072e031c20840178cda49a400b4029804200ec84380f501e6007c417804100520c0417a849900ca034ca2e8621013e43fc3698193264d027e06580d101ea0844407809a80cb257c512804f013e0cbc378834b045e) (ReplayFast.packedGroup 6 0x1baa058c0b10651005e00b8a7f004e2e5200bc0d3171603440188625018e2e0c25589c103022c9c3078b95002e2d5419c82e90a6103465ca80d1002e2d543f3941a81a35494271801716aa031c5c18b2701a22e72069c0c717062e540c7801716aa2e7427a91d705b22c9c068c6111079033e35d82e9156d032e06581a12535032e2e8891b0baa0eaa063cb950196009c53f801716aa2e7419e89c116ee01cc0678b8f09f2031c7c5822f003e2d9c2488423014610dc7d640cf93822ddc5aa8b9d067a047c083849126ae1bb439d879503762dfc04885d701464a6c10b92c4818f047c75a8b77164e2704039801716aa0cf435c81812a4a48ac01886990c1a095c0ef8b0d168a3f4c10f880918da031a00bd1f10d9227040c0832b06862e745938b450dfe00c45288b3505e20394915923109c6030c00b40cb80ce2dda063c34325361242058c27f018e1412052c9ed0442048a043c561034d01c6058828c805b27fc016406b80224b6a033c4e300ce1c9c035806709c60704088818900220542033c06b010e019c4938267002204b2033c08700e20bb4592806716a626fc0c280a50db628ec3e640a58102055a033c06716a5021e013806a80e301ac0138b9880d7021c11384e300d62a0c275807114f501ae04384f709da01ac5c940878aee29e427b8b8680d7089c271806b00e31c9c4cb8a7303d6098c53f406b844e138c27b89c50e4e2d640f582631739019e4df826317290196178836e80c7150c29e941f090d016e00881870566016a030c01124cd016e0138d1d00c200440c3806709c6018c03580fb00ca009c1338d051862184402d832b0022061c6878ee1195e30c463e94b511c61cca035c027186200440438c7d05ba04ac5a94063804e30c4030805b0022061c68d834700c632ba033c06700c3009c0328d0500b60cac0088187186234743088061029e05ec085810f1a2e139c0a98caf00d601c417c8d1b03da1f543a39477087e11b2038c0a5186101ae68e82d90c420be40358c7c80c3009c032805b030e04e4038862114ae547c17c830116a601840f2406b9a2e371c0354071804e30c468e805b01960c0417a8d1b18fa294403840cb80220c8c01380651a0a30c468e8611002231f41818267195e09bc97790b8814b31f418a80ce80e30d1c6574065804e34743fb8d1700ca0b6402d8011030e0d1c6578c31014a346c770807118f90296013805b068e32bc618801114a20c8c63e407980222c2a038cd6524e6343a035d5331aca343a033c0110371019600880fc80c7294493b8c7c80b7004426f404d89ee3bc419e88c4807b0b14008c18700220d2496e82108023007c0c380d10196004401e805b00c601ac032802700f202942db806700e208bc0268d9d02222bac95680ed02ba10d4144817100dd019e0c380d10196004401e805b00c6019c0b7880f0fc610641bf40a58022032c068883101a2018c0c38015014a239c02d806780ce019411d8011030e04cc0228652814b016c033806b00ca0044069818700e208ec09987f514e101c611780d680c7007c02d807901e6019c0358027030e018c0bf811109aa1934075805280c701ac06580d1004e0054052405b80d6032c0688027002a007c02d8071024a018c052c0d5005101c600880d100e2032c247849080b701c400880cb01a2061c02d848f06cd016e038801f00760194008802704760794052805a80e301ac06580d1004e061c073804d044204c4088801f16d249541ee843b00e1039e117806b030e035e11885ad1ba901ae032803d0196034c0688187155204d40a4806b01ae16b402681c501c6162c07281250411035e069814901962aa4032823a80d7061c00880d1026a034c0a480cb1552019400a804510b608ec026853901ca0dfa032c01123c500f6032801501960344087816307ce229401e8027004200ec035406581a2058c1a380d305e2066408e403d868e043c06580d1030e203c55c87df0fea19cc4a9401180ca0344065803d01e6009c00882fb027e203c00a88a500d7007c21a831f01350196035803d05f603cc18080cb01a603440138187002a007c01086210052179c2ef8435114a0f9c25d810d02222bac186806508d605cc0a390f880d708d406580d1007a018c40782fb05ea004408a820e807b36f401e801100d603440659409012501ae01e82670022034c0c3806b03464fb4926821323f20b5201ec0d70022061c8eb83c30079035e0c391d70022456410980cb01a2494c9c285d7012500f601e80d3004e05cc8ac833480f34a2c0738078807b00440c3803d04250356452843480f3032c0688015009245944528078807b0e948eb81928023007c008803b0042232a008c0e9007a035406580d107ce061c0b0807b2696004406b87f50136065c02686fd047503a606a80d10076032c0138187002a0d240a2822f01d2234c0bf40e9901e346206bc24305d61b3a01ec03b0079035608680d10076061c00a802110f103160d586e28173108c1e540b183ea1852044c2f50315017607c81fc806b150c2fd893480632e7c5cb8031004e01044e18a811736060435b8097067e00d45c287f3260e2d1a01ac6b7172e009c54089c3030200c4364858516f22e440e481588063341c5cb8031004e2a02018c9c3173e2de448885cd006a02240468175172e21ec0588030806b))) (q (q (ReplayFast.packedGroup 6 0x14109402195b2267c1318abc803b087c485401ba0260a3c827400d800a03f2004c8c31b99001ea018ef0800b00140268020800b003400880050042007c0068015006e007400383f5001208dc118807d00f6028c0158023027a13a42b6928b08ae21f2004c01d000a001c1fe800d002a00dc00d888f0051001600f82390009001e0068015000e00b40b292351085001e01085b7001a172c0218007001201f455d402d804216dc00685cb00864bec00f80210b6e005400e85e708a200342e58043006e00eca7f845303b208dc1188033072201ac3d380a3023e005409b88a5005a118c57d87eb01360c2413480c91fcd00b605387a702e6170404d8269005e3f9a00ec01f003a08e401e800c8057023c00985cb008a1042002c01d001a00840158271006e179c2db822f046a004405183470656114c01d94ff0b96005416c869705ea061c03c80b10a0200140b982bd012e3174029857f040212d2015c22f014600341a38235004200742f385cb003600dc09e83a305ea1fdc0be401d806e0bd4010803700360034008801d00564e1409e8235035e05a2015c00d004200742e5803b257e1772014c01101c206bc13e401d8a06013c991401b801a038c030400d8042007c014800d006e008401d831f003e0b6400a803b00d200ac007c03b01364fcc1da8ad7187e339c6ad84951ab100360068301006d003600694a90042179c2ef8391001a0654007803705f6007c010803b243a47fc939868d090620d4207807e801f008400a887d006e0bd417d85df0bce007c01d816502ce063c34684350a0e01fc230897309190036010801b04e2003423a8021003e00ec02c850a801b008400d85df0b6e00ec0ce802100a6006c2f3801f05b2073c006801d001e35145688ce128ba200a00eca4f1346283c52694f91005003e00d80210bce073c23c8053006e00ec016800f04ae007414982be805b006c20980210bce073c006847900a600dc16c805f00ba01d4039806f00ce033c00e8803005901d65778ac10d060614202406f80e6095c033cd0b165a1f543b383ee80bf0084029803715da34246e2818100e61ae461a825719a20a4c00e405d8042014c01b860d1a162bbc0398257019e0074016c1050526334a006c02100a600dc16c8097185a318c4f38aa10d76003427b807304ae20f461a94470526307a00dc01f004200dc01d830105f6188400d94ff0a1611d4016850b003e017c23c8c5d220e08d46ff4059a9fe006a02ac0b9015500de010803b006e53fc026c01f003500de010820700ce00dc0f2801f0bce10d42e1804d0b6e07fc34f801f0052010401982f922fe20a40768083011633fc0bd91bf069501361038067003e10d40208029006e079402685c30bce0e440f3805d0569013600f822d046a1ea4051838d000e08640e9809b03620ab429e93e0806f007c0338029008210d42e18037046e08d402980550b0601642c5814d0d0d00de020803700a6019c00f85c3086a01540968582806f019c2f3801f0b8616dc00a888503c2013402080530d2e16dc0338207003e170c0ce847f086a020400a83ab006600dc03f805507320cac0b4858280cf081c033801f0036151402085b7002a01bc0f2840901324c8c0518519177e477415483db0b6a18841e7406f80ce007c00d94ff063e2d92033c041003e019c07e88cb063e004404d91892536085c11681fd0861019e09285cd0ace177202cc97500de0da459d405580ce0b645cc8b53137e055c0c280912536225a026c01b007653fc5b2803b00a61a54417804d04720162026c0410052014c03390fb0b0604b40198154803700ec014921d0082006c24988230bb20c7c04d85cd24fe4624116809b2a5e08f40298f550ab201d41f58f4500aa01347b04075813608e496586d321e901362ac814307d61c3c0848055109e45947cf401b805201042f385df086a009c0c7921d23fe49cc07787f507ae02540f5803f00a60b6404d8081232a462494d822f00ea0e4410183c512fa006c0398181197631140268c28812b01fc01f8081232a46244af80750a36080c1178d668107172c2db801505f200cc44280811e3206c4076808b237e4ea2027c187081a16ac8b683530295011609e827d06c5010e0b792d48053005402080290bbe010c04d800b010201142f3801101e603d44af8391009e079c16581cb26322eac46c809f016a0d2c4cd8590809f010404d8081072200444af800b05ea024c149854b019a02d41a5899b01b501165b48249016616b4205822d0279010e07a80f3002200a401d803f0016011406685df009e37641be85e700820054029804307ce03bc081805908e207a423f808329fe45944a081e516d20254a848415063216dc43582d6812b010400a858310d225dc17a85b7012a027403985e31aee0d4406884ad04b1034656182571521020e283852b148e10ca02cc03f1bb248ac21a83f5022d010e00a80830086016421a847b245501168de829501b202d402c402980760c7c24980f5002203cc027804101a2257c5128029027a08d4197402985ea00a424980f5002203cc0278041065e08bc00581f122fa0c54059853d07ce01143f4824505a9034624980d1007607945b240d1802201048f18029092600ec00a850b08fe11ec34b8c5f06062d9494582c310de202c4118f54818f3c648bf928b11e6) (ReplayFast.packedGroup 6 0xe2013c02f004d00ce00f800d034e02242d0402f803e00348b284e9154e10f42e74029801a01da00cc00d09220064002934a80331924006801909220d0c3978029000e276c248802f04aa282452889fb05e20dbc52f402f939629444e482f106de275a014c00713b609841298bc114a22eec24882f106de030200cc00d000e124409d82f109220dbc7064007801a001c39c401591562d42003c005000e024492a802f0032072c00a85c8803300a4003925522fe003a003c029001a502490380070d8228f40c888de800f232c0068007087600a4a04824d0786494c8bf804901fa18bc00c40078052502400388cb109a0932003c029000d00be33180298c0a03dc00685630d3900660058863003202a2007c03f001d004e3678012802b005401a4027802a02fa012c01502f1008e00a8570802300540084021802a1aaa00ec01510e9004e1df800080230b3c2d68cb6801f0f0c000400d803e000400684990bca00fa006c03b000a0034109803b001a003c10e85b7003e001497c928b0ada03c4094816b0945003e2f385df0b6e007c00a800f0ada0124945887d06b21804355400f801a00ec011400d803e16dc00280c70249001e1d483bd0003000402080050002026c0078015000e46548f28175011a085c10f800d03ca193c218400d80760002003c09b0002003c00a8081000e003400c801301fa215c05a82e7193200da003c00101361734007803b010206cc00a86c529fe009c2db805322ca26540088417191a001c86e8a0b19da337c55e8ce318ea52c406f81eb09823392008c1cb0481001e000800f191a00740088a2b133e001c510401184ba061401889cd16c2500ca6c400d81360004040800f002a339c0088c8d21ba00345c4825d144900368bf800c803b00040078b2f04ba27ca008c00100523672006c84700c6073443e4001801a00746738001003a00944518005001a026c00882b921ba008499d94b0804300540808c8128010046652803d19d9000600e800d00b600740068033194a00bc0d9802518ea105c505809b004206040828011000209bc6144011803a003450580210066329410b801119d9000636580a30fba337c67180850c52037c00082c08067003400e809b04be0ae40238ce6805f007404d800d24aa339c00e804704bd009600e825f00b2026a00ec02f004a00740328b64803b1bfc0178025003a26cc12d8b050a520742012c01d0dfe143413080250a5200ca012c04f003a09841b78a24803b0034674802f16ce1bfc2868529197e357c0288d5d188229441788c8a8023212c029400d86ba097c2b78015114e0114006804b0022087c36587f113e60094515833b26ce1d343a787350dea099c18080cb0fba00846a08a21263a31cc511826d00390046006804b144e01141ae88a704be15bc500832d00221b2c3f889f3004a1af43a68735296a1f745104011801a280410b804313e60044025c183144a009c4cf401186ba229c006804b14550036022826300220032025c26f05b60cb47489366808b010c022800c80870d7412f856f002a06fc0278042808b002c061835d04be15bc45388a3008a013413186690d4227cc04980b300aa0d74102862704c652cc2b7834d29421d343a4872d015a012c2de8a0105722872026d4b306ba081400580c30ade229c451804504c627cc026826d01664ab4407821f1572091c01081b329424d84658404d93e60d7445188a70ade013402ac99f04a200ca026d4b306ba08142b7818329421d34396804b1402007451194991455012e19c818300ae0ac2022c35d114e08142b78a27191601340258055008a29446af404d944e002c2b7804d01664ab456c880f25910046005835d114e289c12f856f002202cc40780930d4e0174956805525920ce4010405d85ee0282008c35d04be15bc00881bf0e5100461ae8a270ade229c0258055008a322c137801080970cac196804b197d00461ae825f06020d744538c8b05b6425c02e801115b101761ae8a2700aa047c1a5405784de041419c82db06ba097c0ec856f047a0814a59862729b2049c3a68749061e1cd439d80dd0576015c542404d84da098c66d8c8b29660d74102856f002a229c8dd8339294201543a68045050209fc39a8105296a14f42a18013016e01346a5839f066d016600a81bf05ea010e9e5923d008602ba02ac35d04be098c0c2856f043e1b2c02a802100b21fc4645805d1aa2007445391bb04da357c16d86b906c21d3439a8c73080e352a02ec35d00aa008402c825f04c606142b78015020e229c6af86b90cd62ccc6a0830101950156131856f057234e41a38ab91fe208a433b83e31aa2014c21b8055289901661318c4129660d74102856f043e1b2c12f826305d252843a6874b0e6a1ed400289ed1916357c174860d0f4a354400e826d03f631cc6a5404f85e20bd412f40018e6a0002026d255014606cc10b94a5196101166528263197d010e0d781bf0149003e017809b0b9a00ec0218015000a099410688a3001e01b4013810106960462021c02f01360014132803b041a228c46a800f80a6026c14992cb0bce0d1c007403d985231d45288cea806f05cc86e402fa54600ba019c9f31452278c5008a51145500be9598c570dfe00bc6ab8a2504b62f6a017c3430f662352016c005292100ae2ba8579006100a600580fc8047)) (q (ReplayFast.packedGroup 4 0x5e0018005002608dc00a823500e2002c11680070ff6246c01285ab031e007407f400f80364372001c01f002e003400180211605000e00b8013004e003c0028019045a000a00dc0c50035009e00280150026401c00b822f00020064001826903562fa200bc01f004e0054002866300260034003821503fa008c0188017064e00046198685005606ac3e54027803e08b4365800e8043008c0034015801a50ec0068007003e3014360845b26fe063c360800d000a149c99e847f017a48c2009c007000a508400691d5002608d40068283050202ec98085b88027004c01382830bfe150c29e94d323760034002800706de007c9a281a70052084c0f282e50062005c86e8001095a008400a4029800e007c0098027050614f400285ff29a64d140d3818f042a181a013c0b3016e00149188006804700141b74013800a5084003c0230026001c006800511960a8a009c02f0052008c003801f000a03f410a820b0026002c2c6804925164e1469080270f7900be0148023003e1bfc006822d00261b2c68c4023803e003401185a1001a10f418f80008047007c0028023006a084a011c02f003e0034002843d000200d454983a922ca4a2c024856d270a04a401987e900da16b424e8457004500d600684e48067175ca57402f803e0004019801f001a) (q (ReplayFast.packedGroup 2 0x7c0028015001a4d14316862b093a246c0118d6916050026002800706de005400280110006003400f86ad00124d14315862d093a002a008c01f046a001c8f8822d000600342f58009291e002e2238b028013000c11b801500260034002801f046a08b4356800723e201c4000800b0e86004400b80870011) (ReplayFast.packedGroup 1 0x3801f0012000c006802d003e0024001801500260034002934502b618b42ce81a50016003c09780008017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30473 : (runProg 6 (evenMask 217) (s30473,get4 s30473 0) p30473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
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
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h34 h48 h68 h72 h76 h86 h88 h90 h98 h102 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30473 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4010 u72 72),(R Z7183 u108 108),(R u1 Z9 1)⟩,⟨Z990,(R Z4839 u72 72),Z990,Z990⟩,⟨Z2015,(R Z5499 u48 48),Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z6019 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,(R Z4252 u126 126),Z7431,Z300⟩,⟨(R Z1283 u90 90),Z5071,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5606,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R Z3201 u54 54),Z6452,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4522,Z7701,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u76 Z1440 76),Z5210,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R (R Z2395 u102 102) u126 126),Z5732,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3467,(R (R (R Z6754 u34 34) u68 68) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z760 15),(R Z4696 u48 48),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1786,(R Z5291 u126 126),Z1786,Z1786⟩,⟨Z2671,(R Z5805 u102 102),Z2671,Z2671⟩,⟨Z3716,Z6979,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4046 u72 72) u126 126),Z7235,(R u65 Z32 65)⟩,⟨(R u86 Z1052 86),(R Z4862 u72 72),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2042,(R (R Z5528 u48 48) u90 90),Z2042,Z2042⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),Z6104,(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u24 Z372 24),Z4362,(R Z7573 u108 108),(R u24 Z372 24)⟩,⟨Z1301,(R Z5108 u90 90),Z1301,Z1301⟩,⟨(R Z2237 u108 108),(R Z5639 u48 48),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3254 127),Z6522,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,Z4560,(R (R Z7740 u34 34) u98 98),Z688⟩,⟨Z1494,(R Z5229 u90 90),Z1494,Z1494⟩,⟨Z2496,(R Z5751 u126 126),Z2496,Z2496⟩,⟨Z3547,(R Z6806 u68 68),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4759 u72 72) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1815,(R Z5419 u90 90),Z1815,Z1815⟩,⟨(R Z2699 u114 114),(R Z5824 u48 48),(R Z2699 u114 114),(R Z2699 u114 114)⟩,⟨Z3763,Z7003,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,Z7266,(R u65 Z126 65)⟩,⟨Z1167,(R (R Z4879 u48 48) u72 72),Z1167,Z1167⟩,⟨Z2084,(R Z5548 u90 90),Z2084,Z2084⟩,⟨Z3085,(R (R Z6194 u34 34) u98 98),Z3085,Z3085⟩⟩,⟨⟨Z455,(R Z4410 u90 90),Z7617,Z455⟩,⟨Z1367,Z5141,Z1367,Z1367⟩,⟨Z2318,(R Z5671 u126 126),Z2318,Z2318⟩,⟨(R u127 Z3296 127),(R (R Z6556 u34 34) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z712,(R Z4604 u102 102),(R (R (R Z7762 u34 34) u98 98) u108 108),Z712⟩,⟨(R Z1526 u22 22),Z5253,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2533 113),Z5771,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3595,(R (R (R Z6839 u34 34) u68 68) u98 98),Z3595,Z3595⟩⟩,⟨⟨Z949,(R Z4781 u72 72),Z949,Z949⟩,⟨(R (R Z1867 u68 68) u98 98),Z5451,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u63 Z2820 63),(R Z5848 u48 48),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3861,Z7050,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4210,Z7345,(R u65 Z226 65)⟩,⟨(R u24 Z1201 24),(R (R Z4899 u48 48) u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2135,(R Z5570 u90 90),Z2135,Z2135⟩,⟨(R Z3120 u108 108),(R Z6276 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4468 u126 126),(R (R Z7649 u34 34) u98 98),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1399,(R (R Z5164 u102 102) u126 126),Z1399,Z1399⟩,⟨Z2347,Z5710,Z2347,Z2347⟩,⟨Z3359,(R Z6714 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z741 15),(R Z4648 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,Z5271,Z1629,Z1629⟩,⟨(R u113 Z2623 113),(R Z5788 u126 126),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3668,Z6894,Z3668,Z3668⟩⟩,⟨⟨Z974,(R (R Z4815 u72 72) u90 90),Z974,Z974⟩,⟨(R Z1922 u102 102),(R Z5472 u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2891,Z5903,Z2891,Z2891⟩,⟨Z3885,Z7127,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4018 u72 72),Z7216,(R u65 Z20 65)⟩,⟨Z1011,(R Z4846 u72 72),Z1011,Z1011⟩,⟨Z2024,Z5506,Z2024,Z2024⟩,⟨Z2965,Z6036,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z4326,(R (R Z7445 u34 34) u98 98),(R u79 Z340 79)⟩,⟨Z1289,Z5091,Z1289,Z1289⟩,⟨(R Z2187 u98 98),(R Z5613 u48 48),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3234 63),(R Z6475 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4534,Z7715,(R u15 Z634 15)⟩,⟨Z1453,Z5215,Z1453,Z1453⟩,⟨(R (R Z2399 u102 102) u126 126),Z5736,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3493,(R Z6761 u68 68),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z787 79),(R Z4712 u48 48),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1796,(R Z5299 u48 48),Z1796,Z1796⟩,⟨Z2680,(R Z5809 u102 102),Z2680,Z2680⟩,⟨Z3724,Z6985,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4130,(R Z7243 u108 108),(R u1 Z38 1)⟩,⟨Z1063,(R Z4866 u72 72),Z1063,Z1063⟩,⟨(R Z2055 u48 48),(R Z5532 u90 90),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z3037 63),(R (R Z6130 u34 34) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4372 u90 90),Z7581,(R u1 Z415 1)⟩,⟨Z1305,(R (R Z5114 u90 90) u126 126),Z1305,Z1305⟩,⟨Z2244,Z5656,Z2244,Z2244⟩,⟨(R u127 Z3258 127),(R (R Z6536 u34 34) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z4572,(R (R Z7744 u34 34) u98 98),Z694⟩,⟨Z1499,(R Z5233 u90 90),Z1499,Z1499⟩,⟨Z2504,(R Z5755 u102 102),Z2504,Z2504⟩,⟨Z3557,(R Z6817 u68 68),Z3557,Z3557⟩⟩,⟨⟨(R Z887 u22 22),(R Z4769 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1824,(R Z5424 u90 90),Z1824,Z1824⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z5828 u48 48),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3793,Z7012,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4172,Z7277,(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),(R (R Z4885 u48 48) u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2109,(R (R (R Z5555 u48 48) u90 90) u102 102),Z2109,Z2109⟩,⟨Z3093,Z6204,Z3093,Z3093⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4418 u90 90) u126 126),Z7631,(R Z483 u12 12)⟩,⟨Z1375,Z5146,Z1375,Z1375⟩,⟨Z2328,(R (R Z5679 u102 102) u126 126),Z2328,Z2328⟩,⟨(R u127 Z3300 127),(R (R Z6566 u34 34) u98 98),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z716,(R Z4612 u102 102),Z7778,Z716⟩,⟨(R u86 Z1540 86),(R Z5257 u126 126),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2537 113),(R Z5775 u48 48),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3614,(R (R (R (R Z6843 u34 34) u68 68) u98 98) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z960,(R Z4800 u72 72),Z960,Z960⟩,⟨Z1871,Z5458,Z1871,Z1871⟩,⟨(R u127 Z2837 127),Z5854,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3868,(R (R Z7097 u34 34) u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4220 u102 102),(R (R Z7353 u34 34) u98 98),(R u65 Z237 65)⟩,⟨(R u24 (R Z1206 u22 22) 24),(R (R Z4903 u72 72) u126 126),(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2140,(R Z5579 u90 90),Z2140,Z2140⟩,⟨Z3124,(R (R Z6311 u34 34) u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R Z4478 u102 102),Z7672,(R u79 Z550 79)⟩,⟨Z1407,(R Z5174 u48 48),Z1407,Z1407⟩,⟨Z2355,Z5714,Z2355,Z2355⟩,⟨Z3395,(R (R (R Z6721 u34 34) u68 68) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R Z4660 u48 48),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1654 u88 88),Z5275,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2634 113),(R (R Z5792 u48 48) u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3680,Z6908,Z3680,Z3680⟩⟩,⟨⟨Z978,(R (R (R Z4822 u48 48) u72 72) u90 90),Z978,Z978⟩,⟨Z1933,(R Z5478 u102 102),Z1933,Z1933⟩,⟨Z2902,(R Z5964 u68 68),Z2902,Z2902⟩,⟨(R Z3982 u72 72),(R (R Z7133 u34 34) u98 98),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4030 u72 72),Z7221,(R u65 Z24 65)⟩,⟨(R Z1020 u68 68),(R Z4853 u72 72),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2029,(R Z5514 u90 90),Z2029,Z2029⟩,⟨Z2984,(R (R Z6062 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z346 79),(R Z4336 u102 102),(R (R Z7452 u34 34) u98 98),(R u79 Z346 79)⟩,⟨Z1293,Z5096,Z1293,Z1293⟩,⟨Z2192,(R (R Z5621 u48 48) u102 102),Z2192,Z2192⟩,⟨(R u63 Z3242 63),(R (R Z6494 u34 34) u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4542,Z7727,(R u79 Z648 79)⟩,⟨Z1471,(R Z5221 u126 126),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5740,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3500,(R Z6768 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z794 79),Z4724,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1800,Z5305,Z1800,Z1800⟩,⟨Z2690,(R Z5814 u102 102),Z2690,Z2690⟩,⟨Z3730,(R (R Z6994 u34 34) u98 98),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,(R (R Z7248 u34 34) u98 98),(R u65 Z66 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z4871 u72 72) u102 102),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2073,(R (R Z5538 u48 48) u90 90),Z2073,Z2073⟩,⟨(R u127 Z3051 127),Z6158,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4384 u90 90),(R (R Z7588 u34 34) u98 98),(R u65 Z437 65)⟩,⟨Z1309,Z5127,Z1309,Z1309⟩,⟨(R (R Z2264 u12 12) u48 48),Z5660,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3263 127),(R (R Z6543 u34 34) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z702,Z4584,(R (R Z7750 u34 34) u98 98),Z702⟩,⟨Z1504,(R Z5238 u102 102),Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R Z5759 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3572,(R (R Z6824 u68 68) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R Z4773 u72 72),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1828,(R (R Z5430 u90 90) u126 126),Z1828,Z1828⟩,⟨(R u113 Z2743 113),(R Z5832 u48 48),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3823,Z7033,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z164,(R Z4186 u126 126),Z7287,Z164⟩,⟨(R u24 Z1187 24),(R Z4889 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2116,(R Z5559 u90 90),Z2116,Z2116⟩,⟨Z3101,Z6232,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z496 76),Z4428,Z7640,(R u76 Z496 76)⟩,⟨Z1389,Z5150,Z1389,Z1389⟩,⟨Z2338,Z5691,Z2338,Z2338⟩,⟨Z3320,(R Z6583 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z720,Z4628,(R Z7823 u108 108),Z720⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5262,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),Z5780,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3619,(R (R Z6864 u68 68) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z965,(R (R Z4804 u72 72) u102 102),Z965,Z965⟩,⟨Z1897,(R Z5463 u126 126),Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z5858 u48 48),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3876,(R Z7102 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z247,Z4234,(R (R (R Z7357 u34 34) u98 98) u108 108),Z247⟩,⟨Z1238,Z5061,Z1238,Z1238⟩,⟨Z2148,(R Z5584 u90 90),Z2148,Z2148⟩,⟨(R u127 Z3162 127),Z6408,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4496,(R (R Z7688 u34 34) u98 98),(R u79 Z557 79)⟩,⟨(R u76 Z1426 76),Z5178,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2365,(R Z5719 u102 102),Z2365,Z2365⟩,⟨Z3454,(R Z6731 u68 68),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z749 79),Z4674,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5279 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z5796 u102 102),Z2647,Z2647⟩,⟨Z3686,(R Z6927 u108 108),Z3686,Z3686⟩⟩,⟨⟨(R u24 Z982 24),(R Z4827 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2001,(R Z5484 u48 48),Z2001,Z2001⟩,⟨(R u49 Z2921 49),(R Z5988 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R (R Z3994 u72 72) u90 90),Z7154,(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4038 u72 72),Z7226,(R u65 Z28 65)⟩,⟨(R Z1044 u22 22),(R (R Z4858 u72 72) u126 126),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2034,(R Z5521 u90 90),Z2034,Z2034⟩,⟨(R (R Z3012 u114 114) u126 126),Z6068,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4354 u48 48),(R (R Z7568 u34 34) u98 98),(R u24 Z365 24)⟩,⟨Z1297,(R Z5103 u90 90),Z1297,Z1297⟩,⟨Z2229,(R Z5628 u48 48),Z2229,Z2229⟩,⟨(R u127 Z3250 127),Z6512,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4552 u126 126),(R (R Z7734 u34 34) u98 98),(R u79 Z659 79)⟩,⟨Z1483,(R Z5225 u90 90),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5747 u48 48),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3521,(R Z6776 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4754 u72 72) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1810,(R (R Z5309 u48 48) u126 126),Z1810,Z1810⟩,⟨(R Z2694 u114 114),Z5818,(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨Z3738,(R (R Z6998 u34 34) u98 98),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,Z4152,(R (R (R Z7252 u34 34) u98 98) u108 108),Z88⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R (R Z4875 u72 72) u102 102) u126 126),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5542 u90 90) u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3062 127),Z6176,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4396 u90 90),(R (R Z7596 u34 34) u98 98),(R u65 Z447 65)⟩,⟨Z1344,Z5136,Z1344,Z1344⟩,⟨Z2295,Z5665,Z2295,Z2295⟩,⟨(R u63 Z3268 63),(R (R Z6548 u34 34) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z707,(R Z4596 u102 102),(R (R Z7755 u34 34) u98 98),Z707⟩,⟨Z1512,(R Z5246 u126 126),Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z5765,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3579,(R Z6832 u68 68),Z3579,Z3579⟩⟩,⟨⟨Z939,(R Z4777 u72 72),Z939,Z939⟩,⟨Z1838,(R Z5439 u48 48),Z1838,Z1838⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R Z5836 u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩,⟨Z3854,Z7042,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4198 u90 90),Z7331,(R u1 Z201 1)⟩,⟨(R u24 Z1191 24),(R (R Z4893 u72 72) u126 126),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2130,(R Z5564 u90 90),Z2130,Z2130⟩,⟨Z3112,(R (R Z6254 u34 34) u98 98),Z3112,Z3112⟩⟩,⟨⟨(R Z510 u90 90),Z4452,(R (R Z7645 u34 34) u98 98),(R Z510 u90 90)⟩,⟨Z1394,Z5154,Z1394,Z1394⟩,⟨Z2342,(R (R Z5704 u48 48) u126 126),Z2342,Z2342⟩,⟨Z3328,Z6628,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z726 15),Z4638,Z7839,(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5267 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z5784 u48 48),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3651,(R (R Z6875 u68 68) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z970,(R Z4810 u72 72),Z970,Z970⟩,⟨Z1917,Z5468,Z1917,Z1917⟩,⟨Z2859,(R Z5863 u48 48),Z2859,Z2859⟩,⟨Z3880,Z7117,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z272 u22 22),Z4244,Z7380,(R Z272 u22 22)⟩,⟨Z1274,Z5066,Z1274,Z1274⟩,⟨Z2168,Z5601,Z2168,Z2168⟩,⟨(R u127 Z3166 127),Z6416,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4512 u126 126),(R (R (R Z7692 u34 34) u98 98) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u76 Z1430 76),(R Z5191 u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2375,(R Z5723 u102 102),Z2375,Z2375⟩,⟨Z3460,(R Z6748 u68 68),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),Z4684,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5283 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2666,(R Z5800 u102 102),Z2666,Z2666⟩,⟨Z3697,Z6962,Z3697,Z3697⟩⟩,⟨⟨Z986,(R (R Z4834 u48 48) u72 72),Z986,Z986⟩,⟨Z2007,Z5492,Z2007,Z2007⟩,⟨(R u113 Z2946 113),(R Z5995 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z4002 u72 72),Z7176,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4012 u72 72),Z7185,(R u1 Z12 1)⟩,⟨Z998,(R (R Z4840 u72 72) u102 102),Z998,Z998⟩,⟨Z2016,(R Z5503 u48 48),Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z6026 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4314 u90 90),Z7437,(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),(R Z5072 u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5607 u126 126),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R Z3202 u54 54),(R (R Z6454 u34 34) u98 98),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z618,Z4524,Z7705,Z618⟩,⟨(R Z1442 u90 90),Z5211,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2396 u102 102),Z5733,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3488,(R Z6757 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z761 15),Z4704,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1787,Z5295,Z1787,Z1787⟩,⟨Z2673,(R (R Z5806 u102 102) u126 126),Z2673,Z2673⟩,⟨Z3718,Z6981,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4048 u72 72) u126 126),Z7237,(R u65 Z34 65)⟩,⟨(R u86 Z1053 86),(R Z4863 u72 72),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2043,(R Z5529 u90 90),Z2043,Z2043⟩,⟨Z3018,Z6120,Z3018,Z3018⟩⟩,⟨⟨(R u24 Z373 24),Z4364,Z7575,(R u24 Z373 24)⟩,⟨Z1302,(R (R Z5111 u48 48) u90 90),Z1302,Z1302⟩,⟨(R Z2238 u108 108),Z5641,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3255 127),Z6532,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,Z4564,(R (R Z7741 u34 34) u98 98),Z689⟩,⟨Z1495,(R Z5230 u90 90),Z1495,Z1495⟩,⟨(R Z2501 u108 108),(R Z5752 u126 126),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3551,(R (R (R Z6808 u34 34) u68 68) u98 98),Z3551,Z3551⟩⟩,⟨⟨Z864,(R Z4761 u72 72),Z864,Z864⟩,⟨Z1817,(R Z5420 u90 90),Z1817,Z1817⟩,⟨Z2700,Z5825,Z2700,Z2700⟩,⟨Z3765,(R Z7004 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4164,Z7269,(R u65 Z127 65)⟩,⟨Z1168,(R Z4881 u72 72),Z1168,Z1168⟩,⟨Z2104,(R Z5549 u90 90),Z2104,Z2104⟩,⟨Z3086,(R (R Z6195 u34 34) u98 98),Z3086,Z3086⟩⟩,⟨⟨Z459,(R Z4412 u90 90),Z7622,Z459⟩,⟨Z1369,Z5142,Z1369,Z1369⟩,⟨Z2319,(R Z5673 u102 102),Z2319,Z2319⟩,⟨(R u127 Z3297 127),(R (R Z6558 u34 34) u98 98),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z713,(R (R Z4606 u48 48) u102 102),(R (R Z7763 u34 34) u98 98),Z713⟩,⟨(R u86 Z1528 86),(R Z5254 u48 48),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2534 113),Z5772,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3596,(R (R (R Z6840 u34 34) u68 68) u98 98),Z3596,Z3596⟩⟩,⟨⟨Z950,(R Z4782 u72 72),Z950,Z950⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5454,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u63 Z2823 63),(R (R Z5849 u48 48) u126 126),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3863,Z7052,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4212,Z7349,(R u65 Z227 65)⟩,⟨(R u24 Z1202 24),(R (R (R Z4900 u48 48) u72 72) u126 126),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2136,(R (R Z5571 u90 90) u126 126),Z2136,Z2136⟩,⟨(R Z3121 u108 108),Z6292,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4470,(R (R Z7651 u34 34) u98 98),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,Z5166,Z1401,Z1401⟩,⟨Z2348,Z5711,Z2348,Z2348⟩,⟨Z3373,(R Z6718 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z742 79),Z4652,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1644,Z5272,Z1644,Z1644⟩,⟨(R u113 Z2624 113),(R Z5789 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3670,Z6897,Z3670,Z3670⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z4816 u72 72) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1923,(R Z5474 u102 102),Z1923,Z1923⟩,⟨(R u118 Z2896 118),Z5911,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3886,(R (R Z7128 u34 34) u98 98),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4020 u72 72),(R (R Z7217 u34 34) u98 98),(R u65 Z21 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4849 u72 72),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2025,(R Z5507 u126 126),Z2025,Z2025⟩,⟨Z2977,Z6040,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4328,(R (R Z7446 u34 34) u98 98),(R u79 Z341 79)⟩,⟨Z1290,Z5092,Z1290,Z1290⟩,⟨(R (R Z2188 u98 98) u108 108),Z5614,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u63 Z3235 63),Z6483,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4536,Z7717,(R u79 Z645 79)⟩,⟨Z1468,(R Z5218 u48 48),Z1468,Z1468⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z5737 u126 126),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3495,(R Z6763 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z788 79),(R Z4716 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1797,Z5300,Z1797,Z1797⟩,⟨Z2681,(R (R Z5811 u48 48) u102 102),Z2681,Z2681⟩,⟨Z3725,Z6988,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4134 u90 90),Z7244,(R u1 Z40 1)⟩,⟨Z1075,(R (R Z4867 u72 72) u126 126),Z1075,Z1075⟩,⟨Z2061,(R (R Z5533 u90 90) u102 102),Z2061,Z2061⟩,⟨(R u127 Z3045 127),(R (R Z6131 u34 34) u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4374 u90 90),(R Z7583 u108 108),(R u1 Z423 1)⟩,⟨Z1306,Z5116,Z1306,Z1306⟩,⟨Z2245,Z5657,Z2245,Z2245⟩,⟨(R u127 Z3259 127),(R (R Z6538 u34 34) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R Z4574 u48 48),(R (R Z7745 u34 34) u98 98),Z695⟩,⟨Z1500,(R (R Z5234 u90 90) u126 126),Z1500,Z1500⟩,⟨(R Z2505 u108 108),(R Z5756 u102 102),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3561,(R Z6818 u68 68),Z3561,Z3561⟩⟩,⟨⟨Z888,(R (R Z4770 u72 72) u90 90),Z888,Z888⟩,⟨Z1825,(R (R Z5427 u48 48) u90 90),Z1825,Z1825⟩,⟨(R u118 (R u113 Z2732 113) 118),Z5829,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3794,(R Z7017 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4176 u48 48),Z7279,(R Z139 u68 68)⟩,⟨(R Z1179 u88 88),(R Z4886 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2110,(R (R Z5556 u90 90) u102 102),Z2110,Z2110⟩,⟨Z3094,Z6212,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4420 u90 90) u126 126),(R (R Z7633 u34 34) u98 98),(R u76 Z486 76)⟩,⟨Z1376,(R Z5147 u126 126),Z1376,Z1376⟩,⟨Z2329,Z5681,Z2329,Z2329⟩,⟨(R Z3316 u126 126),(R (R Z6567 u34 34) u98 98),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z717,(R Z4616 u102 102),(R Z7798 u108 108),Z717⟩,⟨(R (R Z1549 u90 90) u126 126),Z5258,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2538 113),Z5776,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3615,(R (R (R Z6844 u34 34) u68 68) u98 98),Z3615,Z3615⟩⟩,⟨⟨Z961,(R Z4801 u72 72),Z961,Z961⟩,⟨Z1873,(R Z5460 u48 48),Z1873,Z1873⟩,⟨(R u127 Z2840 127),Z5855,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3873,Z7098,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4222,(R (R Z7354 u34 34) u98 98),(R u65 Z238 65)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z5058,(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2142,(R (R Z5581 u48 48) u90 90),Z2142,Z2142⟩,⟨(R u63 Z3127 63),(R (R Z6312 u34 34) u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4484,Z7674,(R u79 Z551 79)⟩,⟨Z1409,Z5175,Z1409,Z1409⟩,⟨Z2356,Z5715,Z2356,Z2356⟩,⟨Z3417,(R (R Z6726 u68 68) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),Z4664,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1655,(R Z5276 u126 126),Z1655,Z1655⟩,⟨(R u113 Z2635 113),(R Z5793 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3682,Z6910,Z3682,Z3682⟩⟩,⟨⟨Z979,(R (R Z4823 u72 72) u90 90),Z979,Z979⟩,⟨Z1939,(R Z5479 u102 102),Z1939,Z1939⟩,⟨(R Z2910 u88 88),(R Z5968 u68 68),(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨(R Z3984 u72 72),(R (R Z7134 u34 34) u98 98),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u72 72),(R Z7222 u108 108),(R u65 Z25 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4855 u48 48) u72 72),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2030,(R Z5515 u90 90),Z2030,Z2030⟩,⟨Z2987,(R (R Z6063 u34 34) u98 98),Z2987,Z2987⟩⟩,⟨⟨(R Z349 u72 72),Z4346,(R Z7469 u108 108),(R Z349 u72 72)⟩,⟨Z1294,(R Z5098 u48 48),Z1294,Z1294⟩,⟨Z2193,(R Z5622 u102 102),Z2193,Z2193⟩,⟨(R u63 Z3247 63),(R (R Z6495 u34 34) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4544,Z7729,(R u79 Z656 79)⟩,⟨Z1478,(R Z5222 u90 90),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5741,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3506,(R (R (R Z6769 u34 34) u68 68) u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4726 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1801,(R Z5306 u126 126),Z1801,Z1801⟩,⟨Z2691,(R (R Z5815 u102 102) u126 126),Z2691,Z2691⟩,⟨Z3732,(R (R Z6995 u34 34) u98 98),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4144,(R (R Z7249 u34 34) u98 98),(R u65 Z67 65)⟩,⟨(R u86 Z1119 86),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2077 u102 102),(R Z5539 u90 90),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z3056 127),Z6168,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4386 u90 90) u102 102),(R (R Z7590 u34 34) u98 98),(R u65 Z440 65)⟩,⟨Z1311,Z5128,Z1311,Z1311⟩,⟨(R (R Z2265 u12 12) u48 48),Z5661,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3264,(R (R Z6544 u34 34) u98 98),Z3264,Z3264⟩⟩,⟨⟨Z703,(R Z4588 u126 126),(R (R Z7751 u34 34) u98 98),Z703⟩,⟨Z1506,(R Z5243 u48 48),Z1506,Z1506⟩,⟨(R u49 Z2514 49),(R (R Z5760 u102 102) u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3574,(R Z6826 u68 68),Z3574,Z3574⟩⟩,⟨⟨Z917,(R Z4774 u72 72),Z917,Z917⟩,⟨Z1835,Z5431,Z1835,Z1835⟩,⟨(R u113 Z2744 113),(R Z5833 u48 48),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3830,Z7035,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4188 u126 126),Z7289,(R Z165 u12 12)⟩,⟨(R u24 Z1188 24),(R (R Z4890 u48 48) u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2121,(R Z5560 u90 90),Z2121,Z2121⟩,⟨Z3106,Z6244,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z498 76),Z4432,Z7642,(R u76 Z498 76)⟩,⟨Z1390,Z5151,Z1390,Z1390⟩,⟨Z2339,(R Z5692 u126 126),Z2339,Z2339⟩,⟨Z3324,(R Z6584 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z721,Z4630,(R Z7826 u108 108),Z721⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5264 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z5781,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3620,(R Z6865 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z966,(R Z4806 u72 72),Z966,Z966⟩,⟨Z1911,(R Z5464 u102 102),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R (R Z5859 u48 48) u126 126),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3877,Z7104,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z262,(R Z4238 u48 48),(R (R Z7359 u34 34) u98 98),Z262⟩,⟨Z1247,Z5062,Z1247,Z1247⟩,⟨Z2149,(R (R Z5586 u90 90) u126 126),Z2149,Z2149⟩,⟨(R u127 Z3163 127),(R (R Z6410 u34 34) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4500 u48 48),(R (R Z7689 u34 34) u98 98),(R u76 Z594 76)⟩,⟨Z1427,(R Z5179 u48 48),Z1427,Z1427⟩,⟨Z2366,(R Z5720 u102 102),Z2366,Z2366⟩,⟨Z3455,(R Z6735 u68 68),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z750 79),Z4676,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5280 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2661,(R Z5797 u102 102),Z2661,Z2661⟩,⟨Z3688,(R Z6941 u108 108),Z3688,Z3688⟩⟩,⟨⟨(R u24 Z983 24),(R Z4828 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2002,Z5489,Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R (R (R Z5990 u34 34) u68 68) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R (R Z3996 u72 72) u90 90),Z7157,(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4040 u72 72),Z7227,(R u65 Z29 65)⟩,⟨(R Z1046 u22 22),(R (R Z4859 u72 72) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2036,(R Z5522 u90 90),Z2036,Z2036⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),(R Z6084 u108 108),(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨Z366,(R Z4356 u48 48),Z7569,Z366⟩,⟨Z1298,(R Z5104 u90 90),Z1298,Z1298⟩,⟨Z2230,(R Z5634 u48 48),Z2230,Z2230⟩,⟨(R u127 Z3251 127),(R Z6516 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4554 u102 102),(R (R Z7735 u34 34) u98 98),(R u79 Z660 79)⟩,⟨Z1490,(R (R Z5226 u90 90) u102 102),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5748 u48 48),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3524,(R Z6778 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4756 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1812,Z5310,Z1812,Z1812⟩,⟨(R Z2695 u114 114),(R Z5819 u48 48),(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3739,(R (R Z7000 u34 34) u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4154 u102 102),(R (R Z7254 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R (R u86 Z1123 86) u88 88),(R Z4876 u72 72),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R Z2081 u72 72),(R Z5544 u90 90),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z3063 127),Z6184,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4400 u90 90),Z7597,(R u65 Z449 65)⟩,⟨Z1363,(R Z5137 u126 126),Z1363,Z1363⟩,⟨Z2300,Z5667,Z2300,Z2300⟩,⟨(R u63 Z3271 63),(R (R (R Z6551 u34 34) u98 98) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,(R Z4598 u102 102),(R (R Z7758 u34 34) u98 98),Z708⟩,⟨Z1513,Z5247,Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z5768,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3589,(R Z6835 u68 68),Z3589,Z3589⟩⟩,⟨⟨Z940,(R Z4778 u72 72),Z940,Z940⟩,⟨Z1850,Z5440,Z1850,Z1850⟩,⟨Z2806,(R Z5839 u48 48),Z2806,Z2806⟩,⟨Z3858,(R (R Z7043 u34 34) u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4202,Z7332,(R u1 Z213 1)⟩,⟨(R u24 Z1192 24),(R (R Z4894 u48 48) u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2131,(R Z5566 u90 90),Z2131,Z2131⟩,⟨Z3115,(R (R Z6255 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨Z512,(R Z4456 u48 48),(R (R Z7646 u34 34) u98 98),Z512⟩,⟨Z1395,Z5155,Z1395,Z1395⟩,⟨Z2343,(R Z5707 u126 126),Z2343,Z2343⟩,⟨Z3351,Z6672,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z730 15),Z4642,Z7841,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5268 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R (R Z5785 u48 48) u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3661,(R Z6880 u68 68),Z3661,Z3661⟩⟩,⟨⟨(R u24 Z971 24),(R Z4811 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1918 u102 102),(R Z5469 u48 48),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u24 Z2878 24),(R Z5864 u48 48),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3881,(R (R Z7118 u34 34) u98 98),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4246,Z7384,(R u86 Z281 86)⟩,⟨Z1277,Z5068,Z1277,Z1277⟩,⟨Z2169,Z5602,Z2169,Z2169⟩,⟨(R Z3175 u126 126),(R Z6432 u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4516,(R (R Z7693 u34 34) u98 98),(R (R u76 Z614 76) u108 108)⟩,⟨(R u76 Z1437 76),(R Z5192 u126 126),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2378,(R (R Z5724 u102 102) u126 126),Z2378,Z2378⟩,⟨Z3462,(R Z6751 u68 68),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z754 79),Z4688,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5284 u102 102) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2667,(R (R Z5801 u102 102) u126 126),Z2667,Z2667⟩,⟨Z3699,(R (R Z6972 u34 34) u98 98),Z3699,Z3699⟩⟩,⟨⟨(R u24 Z987 24),(R Z4835 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2009,(R Z5493 u126 126),Z2009,Z2009⟩,⟨(R u113 Z2947 113),(R Z5996 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z4004 u72 72),Z7177,(R Z4004 u72 72),(R Z4004 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4014 u72 72) u102 102),Z7191,(R u1 Z18 1)⟩,⟨Z1000,(R Z4842 u72 72),Z1000,Z1000⟩,⟨Z2019,(R Z5504 u48 48),Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R Z6028 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4318,Z7443,(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R Z5088 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2185 u108 108),(R Z5608 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3203 u54 54),(R (R Z6455 u34 34) u98 98),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z621 15),Z4528,(R Z7713 u108 108),(R u15 Z621 15)⟩,⟨Z1447,Z5212,Z1447,Z1447⟩,⟨(R Z2397 u126 126),(R Z5734 u48 48),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3489,(R (R Z6759 u68 68) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z766 15),(R Z4708 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1789,Z5296,Z1789,Z1789⟩,⟨Z2678,(R (R Z5807 u48 48) u102 102),Z2678,Z2678⟩,⟨Z3719,(R (R Z6982 u34 34) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4122,(R (R Z7238 u34 34) u98 98),Z35⟩,⟨(R u86 Z1057 86),(R (R Z4864 u48 48) u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2046,(R Z5530 u90 90),Z2046,Z2046⟩,⟨(R u63 Z3024 63),Z6127,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z375,(R Z4366 u126 126),Z7577,Z375⟩,⟨Z1303,(R Z5112 u90 90),Z1303,Z1303⟩,⟨(R Z2240 u108 108),Z5653,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3256 127),(R (R Z6534 u34 34) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z4568,(R (R Z7742 u34 34) u98 98),Z691⟩,⟨Z1496,(R (R Z5231 u48 48) u90 90),Z1496,Z1496⟩,⟨(R Z2502 u108 108),(R Z5753 u102 102),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3553,(R Z6812 u68 68),Z3553,Z3553⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4764 u48 48) u72 72),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1818,(R Z5421 u90 90),Z1818,Z1818⟩,⟨(R u49 Z2719 49),Z5826,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3769,Z7008,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4168,Z7274,(R u65 Z128 65)⟩,⟨Z1174,(R (R Z4882 u72 72) u126 126),Z1174,Z1174⟩,⟨Z2105,(R (R Z5550 u90 90) u126 126),Z2105,Z2105⟩,⟨Z3087,(R (R Z6196 u34 34) u98 98),Z3087,Z3087⟩⟩,⟨⟨Z478,(R Z4414 u90 90),(R Z7626 u108 108),Z478⟩,⟨Z1370,(R Z5144 u48 48),Z1370,Z1370⟩,⟨Z2326,(R (R Z5676 u48 48) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3298 127),(R (R Z6559 u34 34) u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z714,(R (R Z4608 u48 48) u102 102),(R (R Z7765 u34 34) u98 98),Z714⟩,⟨Z1529,Z5255,Z1529,Z1529⟩,⟨(R u113 Z2535 113),(R Z5773 u126 126),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3602,(R (R (R Z6841 u34 34) u68 68) u98 98),Z3602,Z3602⟩⟩,⟨⟨Z951,(R (R Z4783 u72 72) u126 126),Z951,Z951⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5455 u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u63 Z2826 63),(R Z5852 u126 126),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3864,Z7095,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4218 u102 102),Z7350,(R u65 Z232 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z4901 u72 72),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2137,(R (R Z5573 u48 48) u90 90),Z2137,Z2137⟩,⟨(R Z3122 u108 108),Z6308,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4472,Z7653,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1403,Z5167,Z1403,Z1403⟩,⟨Z2353,Z5712,Z2353,Z2353⟩,⟨Z3380,(R Z6719 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),Z4656,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1645,(R Z5273 u48 48),Z1645,Z1645⟩,⟨(R u113 Z2632 113),(R Z5790 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3675,Z6905,Z3675,Z3675⟩⟩,⟨⟨(R u24 Z976 24),(R (R (R Z4817 u72 72) u90 90) u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1926,(R Z5476 u102 102),Z1926,Z1926⟩,⟨(R u118 Z2897 118),(R Z5956 u68 68),(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨(R Z3978 u72 72),(R (R Z7131 u34 34) u98 98),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4024 u72 72),Z7218,(R u65 Z22 65)⟩,⟨(R Z1018 u88 88),(R (R Z4850 u72 72) u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2027,(R Z5510 u90 90),Z2027,Z2027⟩,⟨Z2978,Z6059,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),Z4332,(R (R (R Z7448 u34 34) u98 98) u108 108),(R u79 Z343 79)⟩,⟨Z1291,(R Z5093 u102 102),Z1291,Z1291⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨(R u63 Z3237 63),Z6490,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4538 u48 48),(R Z7724 u108 108),(R u79 Z646 79)⟩,⟨Z1469,Z5219,Z1469,Z1469⟩,⟨Z2401,Z5738,Z2401,Z2401⟩,⟨Z3496,(R Z6766 u68 68),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4720 u48 48) u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1798,(R Z5303 u48 48),Z1798,Z1798⟩,⟨Z2682,(R (R Z5812 u48 48) u102 102),Z2682,Z2682⟩,⟨Z3726,(R (R Z6992 u34 34) u98 98),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4136 u90 90),Z7245,(R u1 Z41 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R (R Z4868 u72 72) u102 102),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨Z2062,(R Z5535 u90 90),Z2062,Z2062⟩,⟨(R u127 Z3049 127),(R (R Z6132 u34 34) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4376 u90 90),Z7584,(R u1 Z426 1)⟩,⟨Z1307,Z5117,Z1307,Z1307⟩,⟨Z2250,Z5658,Z2250,Z2250⟩,⟨(R u127 Z3260 127),(R (R Z6539 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,(R Z4576 u48 48),(R (R Z7747 u34 34) u98 98),Z696⟩,⟨Z1501,Z5236,Z1501,Z1501⟩,⟨(R u49 Z2509 49),(R (R Z5757 u48 48) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3566,(R (R (R Z6819 u34 34) u68 68) u98 98),Z3566,Z3566⟩⟩,⟨⟨(R Z889 u22 22),(R Z4771 u72 72),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1826,(R Z5428 u90 90),Z1826,Z1826⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5830,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3799,Z7018,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z160,Z4182,(R Z7284 u108 108),Z160⟩,⟨(R Z1180 u88 88),(R Z4887 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2112,(R (R Z5557 u90 90) u102 102),Z2112,Z2112⟩,⟨Z3096,(R Z6216 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z489 76),Z4424,Z7636,(R u76 Z489 76)⟩,⟨Z1382,(R Z5148 u102 102),Z1382,Z1382⟩,⟨Z2330,(R Z5683 u48 48),Z2330,Z2330⟩,⟨Z3317,(R (R Z6568 u34 34) u98 98),Z3317,Z3317⟩⟩,⟨⟨Z718,(R (R Z4620 u102 102) u126 126),Z7816,Z718⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5259 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z5778 u126 126),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3616,(R (R (R Z6845 u34 34) u68 68) u98 98),Z3616,Z3616⟩⟩,⟨⟨Z962,(R Z4802 u72 72),Z962,Z962⟩,⟨Z1893,Z5461,Z1893,Z1893⟩,⟨(R u127 Z2841 127),(R Z5856 u126 126),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3874,Z7100,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4228,(R (R Z7355 u34 34) u98 98),(R u65 Z239 65)⟩,⟨Z1235,(R Z5059 u90 90),Z1235,Z1235⟩,⟨Z2143,(R (R Z5582 u48 48) u90 90),Z2143,Z2143⟩,⟨(R u63 Z3128 63),Z6348,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4488,(R Z7681 u108 108),(R u79 Z555 79)⟩,⟨Z1412,Z5176,Z1412,Z1412⟩,⟨Z2357,(R Z5716 u126 126),Z2357,Z2357⟩,⟨Z3451,(R Z6727 u68 68),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z747 79),Z4668,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1656 u88 88),(R Z5277 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),(R Z5794 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3683,Z6916,Z3683,Z3683⟩⟩,⟨⟨Z980,(R (R Z4824 u72 72) u90 90),Z980,Z980⟩,⟨(R (R Z1945 u34 34) u54 54),(R (R Z5480 u102 102) u126 126),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2912,(R Z5980 u68 68),Z2912,Z2912⟩,⟨(R Z3990 u72 72),(R (R Z7136 u34 34) u98 98),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4034 u48 48) u72 72),Z7223,(R u65 Z26 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4856 u72 72),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2031,(R Z5519 u90 90),Z2031,Z2031⟩,⟨Z2989,(R (R Z6064 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u24 Z356 24),Z4348,Z7487,(R u24 Z356 24)⟩,⟨Z1295,(R Z5101 u126 126),Z1295,Z1295⟩,⟨Z2212,(R Z5623 u102 102),Z2212,Z2212⟩,⟨(R u127 Z3248 127),(R (R Z6496 u34 34) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4546,Z7731,(R u79 Z657 79)⟩,⟨Z1479,(R Z5223 u90 90),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5742 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3517,(R Z6772 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4732 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5307 u48 48),Z1808,Z1808⟩,⟨Z2692,(R (R Z5816 u102 102) u126 126),Z2692,Z2692⟩,⟨Z3733,(R (R (R Z6996 u34 34) u98 98) u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,(R (R Z7250 u34 34) u98 98),(R u65 Z69 65)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R (R Z4873 u72 72) u102 102),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5540 u90 90),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3057 127),Z6172,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4388 u90 90) u102 102),(R (R Z7591 u34 34) u98 98),(R u65 Z441 65)⟩,⟨Z1341,(R Z5134 u48 48),Z1341,Z1341⟩,⟨(R Z2266 u12 12),(R Z5662 u126 126),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3265 63),(R (R Z6546 u34 34) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,(R Z4590 u102 102),(R (R Z7753 u34 34) u98 98),Z704⟩,⟨Z1507,Z5244,Z1507,Z1507⟩,⟨(R u49 Z2515 49),Z5763,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3575,(R Z6828 u68 68),Z3575,Z3575⟩⟩,⟨⟨Z922,(R (R Z4775 u72 72) u102 102),Z922,Z922⟩,⟨Z1836,Z5432,Z1836,Z1836⟩,⟨(R u113 Z2745 113),(R (R Z5834 u48 48) u126 126),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3847,Z7040,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4194,Z7291,(R Z167 u12 12)⟩,⟨(R u24 Z1189 24),(R Z4891 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2122,(R Z5561 u90 90),Z2122,Z2122⟩,⟨Z3108,Z6248,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z500 76),(R Z4436 u102 102),(R (R Z7643 u34 34) u98 98),(R u76 Z500 76)⟩,⟨Z1392,Z5152,Z1392,Z1392⟩,⟨Z2340,Z5693,Z2340,Z2340⟩,⟨Z3325,Z6600,Z3325,Z3325⟩⟩,⟨⟨Z722,(R Z4634 u48 48),Z7827,Z722⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5265,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z5782 u126 126),Z2594,Z2594⟩,⟨Z3645,(R Z6866 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z967,(R Z4807 u72 72),Z967,Z967⟩,⟨Z1912,Z5466,Z1912,Z1912⟩,⟨(R u127 Z2850 127),Z5860,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3878,Z7106,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4240 u48 48),(R (R Z7361 u34 34) u98 98),(R Z268 u22 22)⟩,⟨Z1259,Z5063,Z1259,Z1259⟩,⟨Z2152,Z5598,Z2152,Z2152⟩,⟨(R u127 Z3164 127),(R (R Z6411 u34 34) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4502,(R (R Z7690 u34 34) u98 98),(R u76 Z603 76)⟩,⟨(R u76 Z1428 76),(R Z5183 u48 48),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2367,(R (R Z5721 u48 48) u102 102),Z2367,Z2367⟩,⟨Z3456,(R (R (R Z6738 u34 34) u68 68) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R Z4678 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5281 u48 48) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R (R Z5798 u48 48) u102 102),Z2664,Z2664⟩,⟨Z3690,Z6959,Z3690,Z3690⟩⟩,⟨⟨Z984,(R (R Z4829 u72 72) u102 102),Z984,Z984⟩,⟨Z2004,(R Z5490 u48 48),Z2004,Z2004⟩,⟨(R u113 Z2940 113),(R (R (R Z5991 u34 34) u68 68) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z3998 u72 72),(R Z7166 u108 108),(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4042 u72 72),Z7231,(R u65 Z30 65)⟩,⟨(R Z1048 u22 22),(R Z4860 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2037,(R (R Z5523 u90 90) u102 102),Z2037,Z2037⟩,⟨(R (R Z3015 u90 90) u114 114),Z6100,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u24 Z367 24),Z4358,Z7571,(R u24 Z367 24)⟩,⟨Z1299,(R Z5105 u90 90),Z1299,Z1299⟩,⟨Z2235,Z5636,Z2235,Z2235⟩,⟨(R u127 Z3252 127),Z6518,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,(R Z4556 u102 102),(R (R (R Z7736 u34 34) u98 98) u108 108),Z669⟩,⟨Z1491,(R Z5227 u90 90),Z1491,Z1491⟩,⟨Z2494,(R (R Z5749 u48 48) u126 126),Z2494,Z2494⟩,⟨Z3525,(R (R (R Z6783 u34 34) u68 68) u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4757 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1813,(R Z5311 u126 126),Z1813,Z1813⟩,⟨(R Z2696 u114 114),Z5820,(R Z2696 u114 114),(R Z2696 u114 114)⟩,⟨Z3741,Z7001,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4156 u102 102),(R (R Z7256 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z1129,(R Z4877 u72 72),Z1129,Z1129⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5545 u90 90),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z3068,Z6190,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),(R Z4402 u90 90),Z7604,(R u65 Z450 65)⟩,⟨Z1364,Z5138,Z1364,Z1364⟩,⟨Z2316,(R Z5668 u48 48),Z2316,Z2316⟩,⟨(R u63 Z3273 63),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z709,(R Z4600 u102 102),(R (R (R Z7759 u34 34) u98 98) u108 108),Z709⟩,⟨Z1516,Z5248,Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z5769,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3591,(R Z6836 u68 68),Z3591,Z3591⟩⟩,⟨⟨Z941,(R Z4779 u72 72),Z941,Z941⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5445 u102 102),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u63 Z2814 63),Z5840,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3859,Z7046,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4204,Z7340,(R u65 Z221 65)⟩,⟨(R u24 Z1199 24),(R Z4895 u72 72),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2133,(R (R Z5568 u48 48) u90 90),Z2133,Z2133⟩,⟨(R Z3118 u108 108),(R (R Z6256 u34 34) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z529 15),Z4458,(R (R (R Z7647 u34 34) u98 98) u108 108),(R u15 Z529 15)⟩,⟨Z1396,(R Z5156 u126 126),Z1396,Z1396⟩,⟨Z2344,(R Z5708 u102 102),Z2344,Z2344⟩,⟨Z3352,(R Z6679 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z731 15),Z4644,(R Z7845 u108 108),(R u15 Z731 15)⟩,⟨Z1606,Z5269,Z1606,Z1606⟩,⟨(R u113 Z2621 113),Z5786,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3665,(R Z6882 u68 68),Z3665,Z3665⟩⟩,⟨⟨Z972,(R (R Z4812 u72 72) u126 126),Z972,Z972⟩,⟨(R Z1919 u102 102),Z5470,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 Z2886 118),(R (R Z5865 u48 48) u126 126),(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3882,Z7121,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4248,Z7396,(R u86 Z290 86)⟩,⟨Z1280,(R Z5069 u48 48),Z1280,Z1280⟩,⟨Z2172,(R Z5604 u48 48),Z2172,Z2172⟩,⟨(R Z3199 u54 54),Z6435,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4518 u102 102),(R (R Z7694 u34 34) u98 98),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1438,(R Z5208 u90 90),Z1438,Z1438⟩,⟨Z2381,Z5727,Z2381,Z2381⟩,⟨Z3463,(R Z6752 u68 68),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z755 79),(R Z4692 u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨Z2669,(R Z5802 u102 102),Z2669,Z2669⟩,⟨Z3701,Z6975,Z3701,Z3701⟩⟩,⟨⟨(R u24 Z988 24),(R Z4836 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2010,(R Z5495 u48 48),Z2010,Z2010⟩,⟨(R u113 Z2952 113),(R (R Z6011 u68 68) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R Z4006 u72 72),(R (R Z7178 u34 34) u98 98),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4016 u72 72) u102 102),Z7215,(R u65 Z19 65)⟩,⟨Z1005,(R (R Z4845 u48 48) u72 72),Z1005,Z1005⟩,⟨Z2022,(R (R Z5505 u48 48) u126 126),Z2022,Z2022⟩,⟨Z2961,Z6034,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),Z4322,(R (R Z7444 u34 34) u98 98),(R u15 Z320 15)⟩,⟨Z1287,Z5090,Z1287,Z1287⟩,⟨(R (R Z2186 u98 98) u108 108),Z5610,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u63 Z3232 63),Z6460,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4532,Z7714,(R u15 Z622 15)⟩,⟨Z1452,(R Z5213 u102 102),Z1452,Z1452⟩,⟨(R (R Z2398 u102 102) u126 126),Z5735,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3491,(R Z6760 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4710 u48 48),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1791,(R Z5297 u126 126),Z1791,Z1791⟩,⟨Z2679,(R Z5808 u102 102),Z2679,Z2679⟩,⟨Z3722,Z6984,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4124,Z7241,(R u1 Z36 1)⟩,⟨(R u86 Z1058 86),(R Z4865 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2049,(R (R Z5531 u90 90) u126 126),Z2049,Z2049⟩,⟨(R u63 Z3025 63),Z6128,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,(R Z4368 u126 126),(R (R Z7578 u34 34) u98 98),Z406⟩,⟨Z1304,(R Z5113 u90 90),Z1304,Z1304⟩,⟨Z2241,(R Z5654 u102 102),Z2241,Z2241⟩,⟨(R u127 Z3257 127),(R (R Z6535 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,Z4570,(R (R (R Z7743 u34 34) u98 98) u108 108),Z692⟩,⟨Z1497,(R Z5232 u90 90),Z1497,Z1497⟩,⟨(R Z2503 u108 108),(R Z5754 u102 102),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3555,(R Z6815 u68 68),Z3555,Z3555⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4767 u72 72) u126 126),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1823,(R (R Z5422 u90 90) u102 102),Z1823,Z1823⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z5827 u126 126),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3774,Z7010,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4170,Z7275,(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),(R Z4883 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2108,(R (R Z5552 u90 90) u102 102),Z2108,Z2108⟩,⟨Z3091,Z6200,Z3091,Z3091⟩⟩,⟨⟨(R Z480 u12 12),(R Z4416 u90 90),Z7629,(R Z480 u12 12)⟩,⟨Z1371,Z5145,Z1371,Z1371⟩,⟨Z2327,(R Z5677 u102 102),Z2327,Z2327⟩,⟨(R u127 Z3299 127),(R (R Z6560 u34 34) u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z715,(R Z4610 u102 102),(R (R Z7767 u34 34) u98 98),Z715⟩,⟨(R u86 Z1534 86),Z5256,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2536 113),Z5774,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3613,(R (R (R Z6842 u34 34) u68 68) u98 98),Z3613,Z3613⟩⟩,⟨⟨Z952,(R (R Z4799 u72 72) u90 90),Z952,Z952⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),Z5457,(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u127 Z2834 127),(R Z5853 u48 48),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3866,Z7096,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4219 u102 102),Z7352,(R u65 Z233 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z4902 u72 72) u126 126),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2139,(R (R Z5577 u48 48) u90 90),Z2139,Z2139⟩,⟨(R Z3123 u108 108),(R (R Z6310 u34 34) u98 98),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4476,Z7664,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1405,(R Z5168 u48 48),Z1405,Z1405⟩,⟨Z2354,(R Z5713 u48 48),Z2354,Z2354⟩,⟨Z3393,(R Z6720 u68 68),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),(R Z4658 u48 48),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),Z5274,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2633 113),(R Z5791 u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3677,(R (R Z6907 u34 34) u98 98),Z3677,Z3677⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z4819 u72 72) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1928,(R (R Z5477 u48 48) u102 102),Z1928,Z1928⟩,⟨(R u118 Z2899 118),(R Z5960 u68 68),(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨(R Z3980 u72 72),(R (R (R Z7132 u34 34) u98 98) u108 108),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4028 u72 72),Z7220,(R u65 Z23 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4852 u72 72),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2028,(R Z5511 u90 90),Z2028,Z2028⟩,⟨Z2981,Z6060,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z344 79),(R Z4334 u102 102),(R (R Z7450 u34 34) u98 98),(R u79 Z344 79)⟩,⟨Z1292,Z5095,Z1292,Z1292⟩,⟨Z2191,(R Z5618 u102 102),Z2191,Z2191⟩,⟨(R u63 Z3239 63),Z6492,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4540 u48 48),(R Z7726 u108 108),(R u79 Z647 79)⟩,⟨Z1470,Z5220,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5739 u48 48),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3498,(R Z6767 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4722,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1799,Z5304,Z1799,Z1799⟩,⟨Z2683,(R (R (R Z5813 u48 48) u102 102) u126 126),Z2683,Z2683⟩,⟨Z3729,(R (R Z6993 u34 34) u98 98),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4140,Z7247,(R u1 Z43 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z4870 u72 72) u102 102),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2064,(R Z5536 u90 90),Z2064,Z2064⟩,⟨(R u127 Z3050 127),Z6148,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4378 u90 90),Z7587,(R u65 Z434 65)⟩,⟨Z1308,(R Z5126 u126 126),Z1308,Z1308⟩,⟨Z2256,(R Z5659 u48 48),Z2256,Z2256⟩,⟨(R u127 Z3261 127),(R (R Z6540 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,Z4580,(R (R (R Z7749 u34 34) u98 98) u108 108),Z697⟩,⟨Z1503,Z5237,Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R Z5758 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3569,(R Z6822 u68 68),Z3569,Z3569⟩⟩,⟨⟨(R u86 Z902 86),(R Z4772 u72 72),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1827,(R Z5429 u90 90),Z1827,Z1827⟩,⟨(R u113 Z2738 113),(R Z5831 u126 126),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3800,Z7021,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4184,(R Z7286 u108 108),(R Z162 u12 12)⟩,⟨Z1181,(R (R Z4888 u72 72) u126 126),Z1181,Z1181⟩,⟨Z2115,(R (R (R Z5558 u90 90) u102 102) u126 126),Z2115,Z2115⟩,⟨Z3099,Z6230,Z3099,Z3099⟩⟩,⟨⟨Z492,Z4426,(R Z7638 u108 108),Z492⟩,⟨Z1388,Z5149,Z1388,Z1388⟩,⟨Z2331,(R Z5689 u48 48),Z2331,Z2331⟩,⟨Z3319,Z6576,Z3319,Z3319⟩⟩,⟨⟨Z719,Z4624,(R Z7818 u108 108),Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5261,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2543 49),(R Z5779 u48 48),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3618,(R (R (R Z6847 u34 34) u68 68) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z964,(R Z4803 u72 72),Z964,Z964⟩,⟨Z1896,Z5462,Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R Z5857 u48 48),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3875,Z7101,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z244,Z4232,(R (R Z7356 u34 34) u98 98),Z244⟩,⟨Z1236,Z5060,Z1236,Z1236⟩,⟨Z2146,(R (R (R Z5583 u48 48) u90 90) u126 126),Z2146,Z2146⟩,⟨(R u63 Z3140 63),Z6407,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4492,Z7686,(R u79 Z556 79)⟩,⟨Z1425,(R Z5177 u126 126),Z1425,Z1425⟩,⟨Z2358,(R Z5717 u102 102),Z2358,Z2358⟩,⟨Z3452,(R Z6730 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),(R Z4672 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1657 u88 88),(R Z5278 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2645,(R (R Z5795 u102 102) u126 126),Z2645,Z2645⟩,⟨Z3684,(R (R Z6922 u34 34) u98 98),Z3684,Z3684⟩⟩,⟨⟨(R u24 Z981 24),(R (R (R Z4825 u72 72) u90 90) u126 126),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5483,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u49 Z2920 49),(R Z5987 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z3992 u72 72),Z7137,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4036 u48 48) u72 72),Z7224,(R u65 Z27 65)⟩,⟨Z1023,(R Z4857 u72 72),Z1023,Z1023⟩,⟨Z2033,(R (R Z5520 u90 90) u126 126),Z2033,Z2033⟩,⟨Z2994,Z6065,Z2994,Z2994⟩⟩,⟨⟨(R u24 Z363 24),Z4350,Z7567,(R u24 Z363 24)⟩,⟨Z1296,(R Z5102 u90 90),Z1296,Z1296⟩,⟨Z2214,(R (R Z5624 u102 102) u126 126),Z2214,Z2214⟩,⟨(R u127 Z3249 127),Z6504,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4550 u126 126),(R (R Z7733 u34 34) u98 98),(R u79 Z658 79)⟩,⟨Z1480,(R Z5224 u90 90),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5743 u48 48),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3519,(R (R Z6774 u68 68) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4751 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,(R Z5308 u48 48),Z1809,Z1809⟩,⟨Z2693,Z5817,Z2693,Z2693⟩,⟨Z3735,(R (R Z6997 u34 34) u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4148,(R (R Z7251 u34 34) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R (R Z4874 u72 72) u102 102),(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5541 u90 90) u126 126),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3061 127),Z6174,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4392 u90 90),(R (R (R Z7592 u34 34) u98 98) u108 108),(R u65 Z446 65)⟩,⟨Z1343,Z5135,Z1343,Z1343⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5663 u102 102),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨(R u63 Z3266 63),(R (R Z6547 u34 34) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z706,(R Z4592 u102 102),(R (R (R Z7754 u34 34) u98 98) u108 108),Z706⟩,⟨Z1510,Z5245,Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z5764 u48 48),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3578,(R (R (R Z6829 u34 34) u68 68) u98 98),Z3578,Z3578⟩⟩,⟨⟨Z938,(R Z4776 u72 72),Z938,Z938⟩,⟨Z1837,(R Z5434 u102 102),Z1837,Z1837⟩,⟨(R u118 (R u86 Z2783 86) 118),Z5835,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3849,Z7041,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4196,Z7321,(R u1 Z200 1)⟩,⟨(R u24 Z1190 24),(R Z4892 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2125,(R (R Z5562 u48 48) u90 90),Z2125,Z2125⟩,⟨Z3110,Z6252,Z3110,Z3110⟩⟩,⟨⟨Z503,Z4448,(R (R Z7644 u34 34) u98 98),Z503⟩,⟨Z1393,(R Z5153 u48 48),Z1393,Z1393⟩,⟨Z2341,(R Z5694 u48 48),Z2341,Z2341⟩,⟨Z3326,(R Z6612 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z723,(R Z4636 u48 48),Z7829,Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5266,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z5783 u48 48),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3647,(R Z6870 u68 68),Z3647,Z3647⟩⟩,⟨⟨Z969,(R (R Z4809 u48 48) u72 72),Z969,Z969⟩,⟨Z1913,Z5467,Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R Z5861 u126 126),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3879,Z7107,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4242,(R Z7378 u108 108),(R Z270 u22 22)⟩,⟨Z1260,(R Z5064 u102 102),Z1260,Z1260⟩,⟨Z2155,(R Z5599 u102 102),Z2155,Z2155⟩,⟨(R u127 Z3165 127),(R (R Z6412 u34 34) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4508,(R (R Z7691 u34 34) u98 98),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1429,(R (R Z5189 u48 48) u126 126),Z1429,Z1429⟩,⟨Z2368,(R Z5722 u102 102),Z2368,Z2368⟩,⟨Z3458,(R Z6747 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z752 79),(R Z4680 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5282 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R Z5799 u102 102),Z2665,Z2665⟩,⟨Z3696,(R (R Z6961 u34 34) u98 98),Z3696,Z3696⟩⟩,⟨⟨Z985,(R Z4831 u72 72),Z985,Z985⟩,⟨Z2006,Z5491,Z2006,Z2006⟩,⟨(R u113 Z2943 113),(R (R (R Z5992 u34 34) u68 68) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z4000 u72 72),Z7171,(R Z4000 u72 72),(R Z4000 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4044 u72 72),(R Z7233 u108 108),(R u65 Z31 65)⟩,⟨(R u86 Z1051 86),(R Z4861 u72 72),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2040,(R Z5525 u90 90),Z2040,Z2040⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),Z6102,(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u24 Z369 24),Z4360,Z7572,(R u24 Z369 24)⟩,⟨Z1300,(R (R Z5106 u90 90) u102 102),Z1300,Z1300⟩,⟨(R Z2236 u108 108),Z5638,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3253 127),Z6519,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,Z4558,(R (R Z7738 u34 34) u98 98),Z671⟩,⟨Z1492,(R Z5228 u90 90),Z1492,Z1492⟩,⟨Z2495,Z5750,Z2495,Z2495⟩,⟨Z3546,(R (R Z6788 u68 68) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4758 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1814,(R Z5312 u126 126),Z1814,Z1814⟩,⟨(R Z2697 u114 114),Z5823,(R Z2697 u114 114),(R Z2697 u114 114)⟩,⟨Z3756,Z7002,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4158,Z7257,(R u1 Z104 1)⟩,⟨(R u24 Z1130 24),(R Z4878 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2083,(R (R Z5547 u48 48) u90 90),Z2083,Z2083⟩,⟨Z3071,Z6192,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4408 u48 48) u90 90),(R Z7613 u108 108),(R u65 Z452 65)⟩,⟨Z1366,(R Z5139 u102 102),Z1366,Z1366⟩,⟨Z2317,Z5669,Z2317,Z2317⟩,⟨(R u127 Z3295 127),(R (R Z6555 u34 34) u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z710,(R Z4602 u102 102),(R (R (R Z7760 u34 34) u98 98) u108 108),Z710⟩,⟨Z1519,(R Z5249 u102 102),Z1519,Z1519⟩,⟨(R u113 Z2532 113),(R Z5770 u48 48),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3593,(R Z6838 u68 68),Z3593,Z3593⟩⟩,⟨⟨Z948,(R (R Z4780 u48 48) u72 72),Z948,Z948⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z5450 u48 48),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u63 Z2815 63),(R Z5843 u48 48),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3860,(R Z7048 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4208,(R (R Z7343 u34 34) u98 98),(R u65 Z225 65)⟩,⟨(R u24 Z1200 24),(R (R Z4898 u48 48) u72 72),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2134,(R Z5569 u90 90),Z2134,Z2134⟩,⟨Z3119,Z6260,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z531 15),Z4464,(R (R Z7648 u34 34) u98 98),(R u15 Z531 15)⟩,⟨Z1398,(R (R Z5161 u48 48) u102 102),Z1398,Z1398⟩,⟨Z2345,Z5709,Z2345,Z2345⟩,⟨Z3357,Z6706,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),(R Z4646 u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u24 Z1617 24),Z5270,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2622 113),(R Z5787 u126 126),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3666,(R (R Z6891 u34 34) u98 98),Z3666,Z3666⟩⟩,⟨⟨Z973,(R (R Z4813 u72 72) u90 90),Z973,Z973⟩,⟨(R Z1920 u102 102),Z5471,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 Z2888 118),Z5866,(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z3884,(R Z7123 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z4250 u126 126),Z7412,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1282 u90 90),Z5070,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2181,Z5605,Z2181,Z2181⟩,⟨Z3200,Z6448,Z3200,Z3200⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4520 u102 102),(R (R Z7696 u34 34) u98 98),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u76 Z1439 76),Z5209,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2387,(R Z5728 u48 48),Z2387,Z2387⟩,⟨Z3465,(R Z6753 u68 68),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z757 79),(R Z4694 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1770,Z5289,Z1770,Z1770⟩,⟨Z2670,(R (R Z5803 u48 48) u102 102),Z2670,Z2670⟩,⟨Z3703,(R Z6977 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u24 Z989 24),(R Z4838 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2013,Z5496,Z2013,Z2013⟩,⟨(R u113 Z2953 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R Z4008 u72 72),Z7181,(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30473 ok30473)
