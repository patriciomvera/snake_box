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
private def s31273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658325008) (lf 936846584397053960) (lf 57349)) (node (lf 31338833174537) (lf 117661166649360) (lf 8117477220718175928376) (lf 31338833174537)) (node (lf 131405666967755) (lf 131956428636212) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 860278798225293332) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 92369916493864) (lf 7305757406889440149516) (lf 13624369291)) (node (lf 1369155862459121680) (lf 864776895462899740) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 7852499029) (lf 1008919579114192960) (lf 7852499029) (lf 7852499029)) (node (lf 16846315739) (lf 1004411579695415334) (lf 16846315739) (lf 16846315739))) (node (node (lf 1499287) (lf 123158188548160) (lf 9002956945263654748180) (lf 1499287)) (node (lf 66524816023593) (lf 9150422822457658785832) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839352759550854397980) (lf 123159932780620) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3326221) (lf 1044936275599810616) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 136352529088632) (lf 8117396146029278461990) (lf 1319063)) (node (lf 1153027620231119008) (lf 864786794288775214) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870068535266164902) (lf 103360468844552) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 990907373118521426) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 113262784528400) (lf 1044946171204288520) (lf 1204363)) (node (lf 128105521160357) (lf 963886874261880848) (lf 909830484728037436) (lf 128105521160357)) (node (lf 62127843434513) (lf 123157516746806) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727329169461) (lf 1004423673115541524) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301985295) (lf 1080971124630487086) (lf 8560199054298754662412) (lf 5301985295)) (node (lf 31339638579237) (lf 85770229088284) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254355) (lf 116561655005260) (lf 65426915254355) (lf 65426915254355)) (node (lf 1007711) (lf 1099000915765919782) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 15034024131) (lf 9002776810074652622884) (lf 3959660571)) (node (lf 94905178124558541550665770) (lf 1117002670025932840) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827035) (lf 9150548944137946316878) (lf 1827035) (lf 1827035)) (node (lf 3195173) (lf 990895278490615868) (lf 3195173) (lf 3195173))) (node (node (lf 4362346513) (lf 981877083783626768) (lf 1044926379995103270) (lf 4362346513)) (node (lf 118211393167559) (lf 8855392014166615818286) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 127556167467016) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342673) (lf 134155384815704) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 89620667072540) (lf 666609716570521612) (lf 10000375941)) (node (lf 15772115115) (lf 136347764326416) (lf 909835982286176326) (lf 15772115115)) (node (lf 47834460741651) (lf 954873084648259642) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712130775) (lf 1004406082002976804) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 15033983028) (lf 7674584206371291693076) (lf 5570256915)) (node (lf 64325524299813) (lf 783718697629237288) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 1117009269243183188) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 1099000916034355242) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 136352529055820) (lf 7453331372673524531236) (lf 51131384569869)) (node (lf 35738222026781) (lf 1080987067146436648) (lf 35738222026781) (lf 35738222026781)) (node (lf 843811) (lf 1117015867118256212) (lf 843811) (lf 843811)) (node (lf 3244337) (lf 1044943978019749958) (lf 3244337) (lf 3244337))) (node (node (lf 10773348927599102173218) (lf 100059182432272) (lf 1098971775352111146) (lf 10773348927599102173218)) (node (lf 127557309112518) (lf 102259682132020) (lf 127557309112518) (lf 127557309112518)) (node (lf 16846250187) (lf 765688908842614796) (lf 16846250187) (lf 16846250187)) (node (lf 3162467) (lf 1044912086343319560) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188959098322862084) (lf 878297596123529256) (lf 8560036924712169029644) (lf 1188959098322862084)) (node (lf 1071961176664260774) (lf 783712105391308828) (lf 9003002014245277368400) (lf 1071961176664260774)) (node (lf 8929206032956583854226) (lf 123157785575482) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775554745) (lf 990882084351082532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981059645083369476) (lf 878307492936286266) (lf 9002812830075578630164) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 981877083783725096) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 954876376337989708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195139) (lf 1098983324385181746) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 123159664943190) (lf 8560226089090658467876) (lf 103914386137229)) (node (lf 516155) (lf 7084369475098456277038) (lf 516155) (lf 516155)) (node (lf 958565) (lf 105015977697340) (lf 958565) (lf 958565)) (node (lf 3522875) (lf 1044957722653294666) (lf 3522875) (lf 3522875))) (node (node (lf 127005875314855) (lf 1116992771199516688) (lf 9002920932959310135346) (lf 127005875314855)) (node (lf 981897982089117834) (lf 136352864600116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 1004418175020449804) (lf 16040911023) (lf 16040911023)) (node (lf 3187075) (lf 1098968476816801800) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 13086654480) (lf 936849882931986440) (lf 155655)) (node (lf 2751766537) (lf 136352864600080) (lf 8117513249515194957880) (lf 2751766537)) (node (lf 131405532717255) (lf 900825490804703286) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 1004406080929234964) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143965709) (lf 837765199141748782) (lf 846753701665669132) (lf 42333143965709)) (node (lf 63225878470707) (lf 9150449837458353291292) (lf 63225878470707) (lf 63225878470707)) (node (lf 134705007206611) (lf 954868682440998976) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846119099) (lf 945860936248999974) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 1116998271643877440) (lf 9003056024455457079316) (lf 12282159239)) (node (lf 12416639145) (lf 7822284270745919422504) (lf 12416639145) (lf 12416639145)) (node (lf 123709890928797) (lf 15033401420) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326229) (lf 1004411581171810364) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 109961631989776) (lf 7748479278952925855782) (lf 1269911)) (node (lf 6778691661) (lf 981894681607225390) (lf 6778691661) (lf 6778691661)) (node (lf 108807751488355205487820840) (lf 111057050353672) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162443) (lf 1044957723190165586) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 119859854393360) (lf 1098992666072973320) (lf 1597587)) (node (lf 1044936279962468516) (lf 116556554731536) (lf 8117504244514963456060) (lf 1044936279962468516)) (node (lf 1513271052884099088) (lf 1008922876978036790) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 112434676543674628493180980) (lf 1098983322371915796) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892706439) (lf 107214061666350) (lf 9002947933666353479692) (lf 13892706439)) (node (lf 33538661834773) (lf 1008919576698273820) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 136352864600140) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105583) (lf 1004406082405629994) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 13423370364) (lf 7674647265562168016932) (lf 10537361547)) (node (lf 103916399648923) (lf 1080956277062467624) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890896033) (lf 9150566958536455831630) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326245) (lf 1044957721713770556) (lf 3326245) (lf 3326245))) (node (node (lf 1581217) (lf 92367298560016) (lf 6936777505910978658346) (lf 1581217)) (node (lf 118210990497927) (lf 1008926174976098350) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664621465768) (lf 134148203995144) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359063) (lf 1098999263142862940) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 864780749122306076) (lf 6936714439023520940044) (lf 1105927)) (node (lf 1548459) (lf 7084306414808068325404) (lf 8117504252211544850506) (lf 1548459)) (node (lf 12470404365078758055954) (lf 1080973874214862906) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577781975) (lf 909817291058266148) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 10939760692) (lf 9002749779680795328532) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 783718699239850024) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961242) (lf 1080981571735781462) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 891817741525762098) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127663780156267462668) (lf 123159128072270) (lf 8560136017098110894116) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 1080956277868068904) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 9150566962934502342742) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 1099000917913403462) (lf 3391797) (lf 3391797))) (node (node (lf 11342749829) (lf 5100699664) (lf 7453313365971596410930) (lf 11342749829)) (node (lf 1663051) (lf 109964048203828) (lf 1663051) (lf 1663051)) (node (lf 1966314) (lf 828739303625916428) (lf 1966314) (lf 1966314)) (node (lf 3309929) (lf 801722100888010760) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188972292932182020) (lf 878304193193394216) (lf 6936777489418304241676) (lf 1188972292932182020)) (node (lf 4362461225) (lf 85767007666204) (lf 9003056058540317540434) (lf 4362461225)) (node (lf 5973385299) (lf 954873085050912832) (lf 5973385299) (lf 5973385299)) (node (lf 136905641238713) (lf 1044957720103157796) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14295408787) (lf 954870335869190202) (lf 7748479269057321205780) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 92367298658344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 1117005965339246668) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 891813887665029176) (lf 3350935) (lf 3350935))) (node (node (lf 6936696433977169445004) (lf 117660831416406) (lf 1044925280483475492) (lf 6936696433977169445004)) (node (lf 1564859) (lf 7084387489496965791790) (lf 1564859) (lf 1564859)) (node (lf 7047274567) (lf 122604941836296) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 1004418179583852624) (lf 3440961) (lf 3440961))) (node (node (lf 8486322024707362447522) (lf 123157785034768) (lf 9003001997752602951730) (lf 8486322024707362447522)) (node (lf 5436448843) (lf 131948912148532) (lf 5436448843) (lf 5436448843)) (node (lf 16175194345) (lf 990896930777956364) (lf 16175194345) (lf 16175194345)) (node (lf 3416479) (lf 846767993437601800) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 107214866432016) (lf 1098979471933243400) (lf 1138821)) (node (lf 57727112224777) (lf 136347495530512) (lf 1098979471933505592) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 864791192335286326) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16309182643) (lf 936830092729516052) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797112474035109892) (lf 109964250431534) (lf 7453376395475658784780) (lf 9887797112474035109892)) (node (lf 133602945163411) (lf 123158725361692) (lf 133602945163411) (lf 133602945163411)) (node (lf 134155184283858) (lf 1008926176184057920) (lf 134155184283858) (lf 134155184283858)) (node (lf 14020102025499227619388) (lf 122606687289382) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12416458901) (lf 113263120769102) (lf 7674593222366639472676) (lf 12416458901)) (node (lf 136902151184553) (lf 864783495753891880) (lf 136902151184553) (lf 136902151184553)) (node (lf 123160135155868) (lf 7896161339924160348238) (lf 123160135155868) (lf 123160135155868)) (node (lf 3490077) (lf 1004417078730031164) (lf 3490077) (lf 3490077))) (node (node (lf 1237135) (lf 92362466721808) (lf 891803991590617126) (lf 1237135)) (node (lf 178127595274244) (lf 109962840735790) (lf 178127595274244) (lf 178127595274244)) (node (lf 13282196226605860028456) (lf 115455096930312) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342667) (lf 120959097602136) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 131954482479120) (lf 127550328864776) (lf 2483101701)) (node (lf 58827831894059) (lf 1117010363385823248) (lf 9002956967253887303740) (lf 58827831894059)) (node (lf 132506252353737) (lf 864793388137316410) (lf 132506252353737) (lf 132506252353737)) (node (lf 136355885498580) (lf 1004393987374891044) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 44531361882121) (lf 105564055535668) (lf 1098955282677694476) (lf 44531361882121)) (node (lf 64324987412501) (lf 8043744272225569259548) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 981897981886939214) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056431) (lf 936842187357421610) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 116561319460940) (lf 8560090981101837107236) (lf 14698111123)) (node (lf 138001260109979) (lf 927833890537193512) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564941984) (lf 123159127752782) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326247) (lf 1004413780866187334) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 109962840096784) (lf 828755795830571050) (lf 319523)) (node (lf 8486466157489772093634) (lf 9150666020136072118318) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 1004384090159480844) (lf 1925227) (lf 1925227)) (node (lf 3277145) (lf 738667307118723080) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617434119) (lf 963877533110681628) (lf 7748371178268217606156) (lf 2617434119)) (node (lf 1548429) (lf 1008898685977034780) (lf 990902974870650954) (lf 1548429)) (node (lf 133605092925651) (lf 1080966172667117626) (lf 133605092925651) (lf 133605092925651)) (node (lf 2039929) (lf 1004417077119418404) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 107214598144054) (lf 7748398204264028389396) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 9150368779262130241576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 1117012567778066522) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249018081) (lf 1004418177570586674) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230805) (lf 113262784905294) (lf 7674755351953225105444) (lf 121506572230805)) (node (lf 68723570810909) (lf 864786790262145070) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 123159664623702) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 1004418179181199434) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 136347495333904) (lf 7453331380370105925682) (lf 56628540203047)) (node (lf 12175328513094859710474) (lf 1080969471201902644) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7449731119) (lf 891789698409218060) (lf 7449731119) (lf 7449731119)) (node (lf 3277173) (lf 747687700647411720) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033517067) (lf 954870334661230632) (lf 7305739392490930634764) (lf 5033517067)) (node (lf 7583834159) (lf 85770228891676) (lf 9003056064037875679324) (lf 7583834159)) (node (lf 7852433491) (lf 1080973874617516096) (lf 7852433491) (lf 7852433491)) (node (lf 1153058410315284664) (lf 860280998456541222) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14295408773) (lf 1080966176089964602) (lf 9002902902068126203924) (lf 14295408773)) (node (lf 31339772813353) (lf 1008906383363850280) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294557) (lf 123159530078284) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260681) (lf 936853738202202168) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 119859854671962) (lf 9003056033251550101540) (lf 8117414155484147122316)) (node (lf 4362575929) (lf 837765196524503086) (lf 4362575929) (lf 4362575929)) (node (lf 16577798375) (lf 122606552645640) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 990906273606893648) (lf 3178821) (lf 3178821))) (node (node (lf 1384489) (lf 963875879145439248) (lf 846777890921480248) (lf 1384489)) (node (lf 6241787981) (lf 123159127375924) (lf 6241787981) (lf 6241787981)) (node (lf 16175145169) (lf 1044912086343999500) (lf 16175145169) (lf 16175145169)) (node (lf 3359103) (lf 990883183660941320) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 13423370256) (lf 1044938474622779400) (lf 1138823)) (node (lf 57728185999369) (lf 981897974504865808) (lf 7674737350748855124028) (lf 57728185999369)) (node (lf 8781650092016033906830) (lf 123158725574710) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 105013293285396) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771370446980) (lf 981880387217866798) (lf 7674755338759085572108) (lf 85771370446980)) (node (lf 1089971177395601554) (lf 954848888547278876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653364884) (lf 9150666030031676768320) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020102025498824769596) (lf 1044926379995160614) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12349259924) (lf 117661167542358) (lf 6936741473815424745508) (lf 12349259924)) (node (lf 1531963) (lf 963880282695057448) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 9150539936938691559502) (lf 778331) (lf 778331)) (node (lf 3440927) (lf 105015977639996) (lf 3440927) (lf 3440927))) (node (node (lf 1826959) (lf 109962437394448) (lf 9002947947960004640806) (lf 1826959)) (node (lf 1468229559387799623) (lf 1116988373153185838) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 136904835915977) (lf 14965997576) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490127) (lf 127550328922200) (lf 3490127) (lf 3490127)))) (node (node (node (lf 106501) (lf 13087244304) (lf 1099005860212703240) (lf 106501)) (node (lf 12550791339) (lf 136354475212816) (lf 8560280145480326545468) (lf 12550791339)) (node (lf 1080987069898670280) (lf 8855301948771138011194) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8121147447) (lf 1004400584444756004) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 113262784528436) (lf 6567779561946705330196) (lf 1204243)) (node (lf 31339638464533) (lf 1117015863360159772) (lf 31339638464533) (lf 31339638464533)) (node (lf 189121973370964) (lf 963886881912307796) (lf 189121973370964) (lf 189121973370964)) (node (lf 2023647) (lf 122606955724842) (lf 2023647) (lf 2023647))) (node (node (lf 8043618171440365453450) (lf 15033720908) (lf 7748461263454904713252) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 954855488301465640) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1008923978502946900) (lf 876645) (lf 876645)) (node (lf 3309867) (lf 108858027212870) (lf 3309867) (lf 3309867))) (node (node (lf 1368227) (lf 123156979630096) (lf 9002857878166480322602) (lf 1368227)) (node (lf 8486466157489704943750) (lf 954863182198259764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 860278797688422412) (lf 2056427) (lf 2056427)) (node (lf 3490139) (lf 846753699786227720) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11208417415) (lf 1116999920441557020) (lf 6789149493632830849036) (lf 11208417415)) (node (lf 96218744414351) (lf 7084333436405832597532) (lf 945870276863344720) (lf 96218744414351)) (node (lf 133605092909203) (lf 1008922877246472250) (lf 133605092909203) (lf 133605092909203)) (node (lf 66527500640313) (lf 105014367027236) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 7674647256766074994708) (lf 1220629)) (node (lf 101717107957911) (lf 864783491727261736) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 15034024060) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248821441) (lf 990889780932476978) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638229) (lf 1080980471888609364) (lf 8560199067492894195748) (lf 103914654638229)) (node (lf 12953559197) (lf 123156979679278) (lf 12953559197) (lf 12953559197)) (node (lf 1089999768120737954) (lf 1117015867520909402) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3359035) (lf 990902981514461258) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 100060658843664) (lf 8560136024794692288562) (lf 100617059377319)) (node (lf 120410416439435) (lf 116561655005236) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 1004413776973873164) (lf 16175194287) (lf 16175194287)) (node (lf 3408249) (lf 936838887815544840) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13624254603) (lf 123158389915688) (lf 828739303156154380) (lf 13624254603)) (node (lf 7583637521) (lf 8855274910680699322396) (lf 7583637521) (lf 7583637521)) (node (lf 64327672078421) (lf 1080969471202000960) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056315) (lf 860288695038050342) (lf 2056315) (lf 2056315))) (node (node (lf 3691175943) (lf 109964250579008) (lf 936830092259754004) (lf 3691175943)) (node (lf 66524279136297) (lf 900822191330246696) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 981902372551442508) (lf 68725718556749) (lf 68725718556749)) (node (lf 3195149) (lf 101161445818424) (lf 3195149) (lf 3195149))) (node (node (lf 221207) (lf 15033983100) (lf 7674647266661679644710) (lf 221207)) (node (lf 869299194305118368) (lf 7896071250339426730030) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911015) (lf 105015306240008) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 115461539430482) (lf 3293509) (lf 3293509))) (node (node (lf 57727112241189) (lf 105561438289936) (lf 7453376419664914595896) (lf 57727112241189)) (node (lf 44535523139655) (lf 1080980466318344244) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 1099000914021089292) (lf 1990771) (lf 1990771)) (node (lf 3539327) (lf 93464394285064) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 90117) (lf 95668450738192) (lf 1044932977064558600) (lf 90117)) (node (lf 57728185999399) (lf 119860189937680) (lf 936849883469054008) (lf 57728185999399)) (node (lf 114912858300559) (lf 136354475212852) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 860280997248581652) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 107213659013160) (lf 7453331359479384997900) (lf 13624500363)) (node (lf 1369155863667130384) (lf 7822284264148849655836) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 6241820693) (lf 9150512907644345892928) (lf 6241820693) (lf 6241820693)) (node (lf 16846315707) (lf 909832139229970470) (lf 16846315707) (lf 16846315707))) (node (node (lf 1761431) (lf 123158390112320) (lf 990873288056700948) (lf 1761431)) (node (lf 106115288719529) (lf 837761897989619752) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709890978005) (lf 1117012562409111628) (lf 123709890978005) (lf 123709890978005)) (node (lf 3227925) (lf 1098983324787834936) (lf 3227925) (lf 3227925))) (node (node (lf 1319055) (lf 756690501989793808) (lf 8560118003799113007142) (lf 1319055)) (node (lf 1630403) (lf 109962840342574) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 122608163454984) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 1004423677276291154) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 116561319460880) (lf 114355115524104) (lf 1335435)) (node (lf 101166412513444) (lf 123159530078224) (lf 8117477222917199183932) (lf 101166412513444)) (node (lf 62127843418129) (lf 1080963973643862070) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676557187077582389332) (lf 1044940126843371540) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222795) (lf 1116988376039227438) (lf 936825694213242892) (lf 11745222795)) (node (lf 31339638579221) (lf 7822347314543632957468) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 119860189937740) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138689183988937637950) (lf 1004400584847409194) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 131954818703472) (lf 6789203550022498926628) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 109962438082600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 963883578277150798) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 1004423675799896124) (lf 3227941) (lf 3227941))) (node (node (lf 1319069) (lf 123156576927760) (lf 1098969576328855590) (lf 1319069)) (node (lf 127007486189767) (lf 954858786836348974) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789159081) (lf 127550328922120) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162451) (lf 1044956066809110620) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11074117765) (lf 878301993364799516) (lf 8117234002149041668108) (lf 11074117765)) (node (lf 102816082649227) (lf 756690502795198492) (lf 9002920943954426413126) (lf 102816082649227)) (node (lf 63228026216531) (lf 963880283903017018) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 891817740586237988) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 131952334995508) (lf 7748371182666264117268) (lf 5570453523)) (node (lf 64325524299797) (lf 6715398561528040243240) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 116561655332948) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 860288695843356722) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 13087244364) (lf 7674692301558441803812) (lf 85835946946058649289785356)) (node (lf 68723839311931) (lf 1117015864165466152) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 123159530405972) (lf 942187) (lf 942187)) (node (lf 3162419) (lf 1044957722384859206) (lf 3162419) (lf 3162419))) (node (node (lf 10773348921001831055364) (lf 102258474123280) (lf 9003056036550084984874) (lf 10773348921001831055364)) (node (lf 15570903238) (lf 954865381221548084) (lf 15570903238) (lf 15570903238)) (node (lf 16846250155) (lf 860285394758287372) (lf 16846250155) (lf 16846250155)) (node (lf 3342691) (lf 1098955282677071880) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740061023700435124228) (lf 92369915904040) (lf 7674611223571009454092) (lf 9740061023700435124228)) (node (lf 1071961176664260750) (lf 837755296490618908) (lf 990907372917162066) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 1116994970491748410) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 1004423674189283364) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83418980840616371454885892) (lf 109964250529850) (lf 6936804515414115024916) (lf 83418980840616371454885892)) (node (lf 7010591510958326464662) (lf 123156577026088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 963883575726948428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 1098976173398679602) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 123159665205334) (lf 9002947946860493013028) (lf 121506572181645)) (node (lf 516151) (lf 819750794793762862) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 12818571352) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 1098989367538212938) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 109963645501456) (lf 9002947954557074407474) (lf 100617059360903)) (node (lf 1053955576127045770) (lf 13422788660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 105012756414476) (lf 16040714415) (lf 16040714415)) (node (lf 3219847) (lf 765703198936973320) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 100066497314832) (lf 101160975794184) (lf 155659)) (node (lf 7046766629) (lf 13422788624) (lf 9002956965054864048184) (lf 7046766629)) (node (lf 113813078204559) (lf 1008911881861595190) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 891794096455729172) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 864786796906020910) (lf 8117414146134136815628) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 864776898684125212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785941) (lf 8043744292016778559552) (lf 121510330785941) (lf 121510330785941)) (node (lf 1130536563082215610) (lf 1004418176765280294) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 14429642887) (lf 105564056027200) (lf 6789149506826970382372) (lf 14429642887)) (node (lf 136901614297257) (lf 1008911880922071080) (lf 136901614297257) (lf 136901614297257)) (node (lf 123160135155924) (lf 1117024657037197388) (lf 123160135155924) (lf 123160135155924)) (node (lf 3375389) (lf 909830485197799484) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 123155771523088) (lf 8117414160427787976742) (lf 1269903)) (node (lf 178127595274316) (lf 123158725509166) (lf 178127595274316) (lf 178127595274316)) (node (lf 13282160193960349040680) (lf 122609103093768) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195211) (lf 1098993770618060882) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 15033720848) (lf 990907372917112840) (lf 7158066364012550996100)) (node (lf 127555698237606) (lf 981902372551442448) (lf 8560226102284798001212) (lf 127555698237606)) (node (lf 123709085573321) (lf 8043744286519220420662) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905641320661) (lf 1098959680724262932) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892968591) (lf 107214597963828) (lf 945832893468000268) (lf 13892968591)) (node (lf 64325524299827) (lf 1008922875233206300) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951430) (lf 13422788684) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105567) (lf 1004411579963850794) (lf 2105567) (lf 2105567))) (node (node (lf 12550643867) (lf 113260637044812) (lf 7748434241857140441124) (lf 12550643867)) (node (lf 138001394393267) (lf 1116985074618302504) (lf 138001394393267) (lf 138001394393267)) (node (lf 141302345474209) (lf 981897976786665550) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162407) (lf 1098983325056270396) (lf 3162407) (lf 3162407))) (node (node (lf 1843361) (lf 95661001654288) (lf 9002812842170206535722) (lf 1843361)) (node (lf 127007083520135) (lf 1080987067549089838) (lf 127007083520135) (lf 127007083520135)) (node (lf 1080992019110232232) (lf 134155384815624) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3408215) (lf 1099000919389798492) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 109962102800412) (lf 7305649320498383061004) (lf 2617319431)) (node (lf 1400973) (lf 900812294920142876) (lf 8560226109981379395658) (lf 1400973)) (node (lf 12470512451469814947858) (lf 109963646042170) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577781943) (lf 1004413778584485924) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 13087244340) (lf 8560036929110215540756) (lf 14161191059)) (node (lf 1499191) (lf 7822203205952626606120) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 117661166960726) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034753) (lf 1004411580500721714) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736230924) (lf 123159128334414) (lf 9002857874867945439268) (lf 85837127663781805736230924)) (node (lf 35738221977629) (lf 1116985074887098408) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 981902374833176662) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 936859779543466058) (lf 3424565) (lf 3424565))) (node (node (lf 92370051022980) (lf 116553870114832) (lf 7674674294856513683506) (lf 92370051022980)) (node (lf 50033081294923) (lf 105558217064500) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 860290892316508172) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 81369766199304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 864783498371137576) (lf 7305712370893166362636) (lf 1138699)) (node (lf 3154452497) (lf 954848888547082268) (lf 1044956066809086040) (lf 3154452497)) (node (lf 64327403610195) (lf 963880284305670208) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956185273) (lf 1098983323445657636) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670547) (lf 963877535123947578) (lf 846758099712180244) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 7084369471799921393704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 113258019799116) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 1004411580903374904) (lf 3178761) (lf 3178761))) (node (node (lf 8117288054694580748428) (lf 123159933378650) (lf 1098968476817227812) (lf 8117288054694580748428)) (node (lf 1564855) (lf 837765193303277614) (lf 1564855) (lf 1564855)) (node (lf 7047274535) (lf 81370235961352) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 114362027802704) (lf 3506497) (lf 3506497))) (node (node (lf 8486285992611741450374) (lf 109964048203792) (lf 9003056040948131495986) (lf 8486285992611741450374)) (node (lf 6241755211) (lf 8322121780) (lf 6241755211) (lf 6241755211)) (node (lf 16175194321) (lf 990868890211549196) (lf 16175194321) (lf 16175194321)) (node (lf 3441021) (lf 909818389160312840) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 105564055535632) (lf 936852081955274760) (lf 1204357)) (node (lf 3825541129) (lf 8322121744) (lf 8560280143281303289912) (lf 3825541129)) (node (lf 8191291231262545068174) (lf 109963377213494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 945860935041040404) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797112474236461060) (lf 95668450983982) (lf 7674737324360576057356) (lf 9887797112474236461060)) (node (lf 133603213598867) (lf 1080973872201596956) (lf 133603213598867) (lf 133603213598867)) (node (lf 120960574963860) (lf 1080987068757049408) (lf 120960574963860) (lf 120960574963860)) (node (lf 114852675792889672658288700) (lf 990896932522786854) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101165808402580) (lf 113263121031246) (lf 747687704002871332) (lf 101165808402580)) (node (lf 16711688377) (lf 109962437689384) (lf 16711688377) (lf 16711688377)) (node (lf 121510666338460) (lf 8043735292514105196622) (lf 121510666338460) (lf 121510666338460)) (node (lf 3522845) (lf 945860937725395004) (lf 3522845) (lf 3522845))) (node (node (lf 1564823) (lf 819747494782369808) (lf 7674755353052736733222) (lf 1564823)) (node (lf 1459221260487196676) (lf 954858784151928878) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 136905372803303) (lf 122609640030216) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359055) (lf 120952655151192) (lf 3359055) (lf 3359055)))) (node (node (node (lf 73733) (lf 136350381572112) (lf 134148203937800) (lf 73733)) (node (lf 10994520702000933650442) (lf 117656066375696) (lf 990895278289256508) (lf 10994520702000933650442)) (node (lf 123159329751240) (lf 7822284280641524072506) (lf 123159329751240) (lf 123159329751240)) (node (lf 16443654356) (lf 860280998322323492) (lf 16443654356) (lf 16443654356))) (node (node (lf 2214731789) (lf 13423370292) (lf 8560280119092047478796) (lf 2214731789)) (node (lf 33538930286629) (lf 1008923974744850460) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 123159128375374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 945849386612178986) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 117660831105100) (lf 9002812838871671652388) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1008922876038512680) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9445746397716005126304) (lf 9150666037728258162766) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 936857580520210502) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 95662612267024) (lf 8117396148228301717546) (lf 352291)) (node (lf 7896134315035445444742) (lf 1080959576402952238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960491) (lf 860277698176778252) (lf 7449960491) (lf 7449960491)) (node (lf 3342681) (lf 747674506507681800) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4765048839) (lf 981891931620196380) (lf 738667310608580620) (lf 4765048839)) (node (lf 103365502861452) (lf 9150341751067296202780) (lf 1098989367538155594) (lf 103365502861452)) (node (lf 133605361361107) (lf 102262903504954) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528306077785) (lf 945860936114782244) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 963877534855512118) (lf 9002776801278559600660) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 783718702461075496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 119860190216282) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018049) (lf 105015306551346) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230797) (lf 963886881576763476) (lf 7748542328248197529636) (lf 121506572230797)) (node (lf 12953559227) (lf 109962840145966) (lf 12953559227) (lf 12953559227)) (node (lf 1925283) (lf 9150666042126304673878) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 111063492919370) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120685952419553314) (lf 8321925136) (lf 7674692309255023198258) (lf 88859811120685952419553314)) (node (lf 12175328519691929477130) (lf 1116998268757737524) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16175194347) (lf 1004411577950584844) (lf 16175194347) (lf 16175194347)) (node (lf 3309941) (lf 801730896981164040) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9597722763) (lf 963877533915988008) (lf 7453313345080875483148) (lf 9597722763)) (node (lf 7583686673) (lf 900819991501651996) (lf 7583686673) (lf 7583686673)) (node (lf 5704933397) (lf 1117002671636545600) (lf 5704933397) (lf 5704933397)) (node (lf 1121531563521933496) (lf 1004396186532397094) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 117108525670533) (lf 1116999922454822970) (lf 7748542319452104507412) (lf 117108525670533)) (node (lf 66524279136309) (lf 9150404808059149271080) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 1080980466318344268) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293449) (lf 936849883938816056) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 131956429054064) (lf 6789203551122010554406) (lf 8117414157133615890572)) (node (lf 96718788228421268288241696) (lf 900825490267832366) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 105014500835336) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 1004423677142073424) (lf 3195205) (lf 3195205))) (node (node (lf 2751782949) (lf 123158187737104) (lf 8117414170323392626744) (lf 2751782949)) (node (lf 5436448781) (lf 113258019799092) (lf 5436448781) (lf 5436448781)) (node (lf 17248952529) (lf 1044957718492545036) (lf 17248952529) (lf 17248952529)) (node (lf 3383707) (lf 1044926379994693640) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 10939367440) (lf 1098981670956531720) (lf 1204359)) (node (lf 101716168335525) (lf 123159127375888) (lf 8117459208518689669180) (lf 101716168335525)) (node (lf 1712209) (lf 1080973873946427446) (lf 1712209) (lf 1712209)) (node (lf 66528306044981) (lf 81370236518420) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1171471) (lf 123156980588590) (lf 7748542315054057996300) (lf 1171471)) (node (lf 1089973376418857106) (lf 963856087936237596) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134155184283796) (lf 1080969472007602240) (lf 134155184283796) (lf 134155184283796)) (node (lf 1056891) (lf 1044957720237375526) (lf 1056891) (lf 1056891))) (node (node (lf 12349341846) (lf 119860190535770) (lf 7305676355290286866468) (lf 12349341846)) (node (lf 33539064487979) (lf 981894681204572200) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 8043744299713359953998) (lf 778327) (lf 778327)) (node (lf 3490079) (lf 103360469073980) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627507527822) (lf 92364077334544) (lf 8117513239619590307878) (lf 8191210140627507527822)) (node (lf 1468220762757849094) (lf 95665833738286) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 136904835915945) (lf 120959097602056) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539279) (lf 127558314950744) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483200005) (lf 756694358065217564) (lf 7305577262904345001996) (lf 2483200005)) (node (lf 11745452171) (lf 15033401360) (lf 9003002003250161090620) (lf 11745452171)) (node (lf 131956429430984) (lf 9150449853951027707962) (lf 131956429430984) (lf 131956429430984)) (node (lf 7986667575) (lf 860288694903832612) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 116561319460916) (lf 6789140490831622602772) (lf 3422724115)) (node (lf 64325255864357) (lf 123155772309532) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549304248486510676) (lf 981901280421822548) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2023615) (lf 1004423674591936554) (lf 2023615) (lf 2023615))) (node (node (lf 1286173) (lf 15033983052) (lf 828752497295687716) (lf 1286173)) (node (lf 9224227823600260169882) (lf 1008923975550156840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 8855401042256591503444) (lf 942181) (lf 942181)) (node (lf 3326251) (lf 122608834773062) (lf 3326251) (lf 3326251))) (node (node (lf 1400995) (lf 1080959575597105168) (lf 7674737340853250474026) (lf 1400995)) (node (lf 128107132035271) (lf 963870381587218484) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925323) (lf 747674510333100044) (lf 1925323) (lf 1925323)) (node (lf 3277149) (lf 936825693675814920) (lf 3277149) (lf 3277149)))) (node (node (node (lf 13355901063) (lf 89620667662364) (lf 6936723446222775697420) (lf 13355901063)) (node (lf 131403384971431) (lf 900815593455075356) (lf 990906273405534288) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 954865383906115642) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 113643749955258445950943288) (lf 90166329540644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801187861) (lf 1116999922186387510) (lf 7748434233061047418900) (lf 46732801187861)) (node (lf 135802102669491) (lf 109962437492776) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 1117024662405972080) (lf 120410684874907) (lf 120410684874907)) (node (lf 1157561459784024256) (lf 1004423675128807474) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 121506840682645) (lf 1117009268907638868) (lf 9002920925262728740900) (lf 121506840682645)) (node (lf 105565801365660) (lf 1080959575597154350) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852597349) (lf 123159933059162) (lf 7852597349) (lf 7852597349)) (node (lf 3391803) (lf 990902975072010314) (lf 3391803) (lf 3391803))) (node (node (lf 96218610196615) (lf 954863182198259728) (lf 9002857882564526833714) (lf 96218610196615)) (node (lf 129206509461643) (lf 117661166649396) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 936825694683004940) (lf 16040943823) (lf 16040943823)) (node (lf 3424633) (lf 90165859352584) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11476787339) (lf 1080956280485314600) (lf 8117396131735627300876) (lf 11476787339)) (node (lf 7583834129) (lf 9150422815860589019164) (lf 7583834129) (lf 7583834129)) (node (lf 51133264076821) (lf 1116998268757835840) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615707) (lf 1004403883113906214) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 105564055633984) (lf 9002947938064399990804) (lf 5838921751)) (node (lf 35737953542185) (lf 837761894768394280) (lf 35737953542185) (lf 35737953542185)) (node (lf 51132995575837) (lf 123159664312396) (lf 51132995575837) (lf 51132995575837)) (node (lf 3244301) (lf 990896933730746424) (lf 3244301) (lf 3244301))) (node (node (lf 778267) (lf 1117024659922944112) (lf 9002812839971183280166) (lf 778267)) (node (lf 1153027620231151800) (lf 1008911881324724270) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 122607492284424) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 115455096979538) (lf 3342661) (lf 3342661))) (node (node (lf 3825541159) (lf 13422395408) (lf 891813887195267128) (lf 3825541159)) (node (lf 100949364644900102929465358) (lf 116556554731572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679251) (lf 860277698713649172) (lf 7852679251) (lf 7852679251)) (node (lf 89620666875920) (lf 1044928579017981960) (lf 89620666875920) (lf 89620666875920)))))) (node (node (node (node (node (lf 155653) (lf 107214061027344) (lf 1098976173398310920) (lf 155653)) (node (lf 57727112241161) (lf 15034023952) (lf 9002947957855609290808) (lf 57727112241161)) (node (lf 131405666967751) (lf 15033401396) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 1004400583371014164) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 95668450787374) (lf 7674692288364302270476) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1008911880116764700) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 1008922877649125440) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 909818390569893926) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 1080969474624847936) (lf 1098959680724205588) (lf 12282159251)) (node (lf 12953526455) (lf 900825489865179176) (lf 12953526455) (lf 12953526455)) (node (lf 123709890977949) (lf 131956428636236) (lf 123709890977949) (lf 123709890977949)) (node (lf 3277077) (lf 1099000916973879352) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 85765396856848) (lf 7305757421183091310630) (lf 1564833)) (node (lf 1663171) (lf 954873083842953262) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 108864469516296) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293511) (lf 1044950575089516626) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 117660831105040) (lf 990906273405468680) (lf 1597579)) (node (lf 1044936279962468516) (lf 1080980466318344208) (lf 8560199080687033729084) (lf 1044936279962468516)) (node (lf 1513271052884099148) (lf 100063880249398) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 112434676557187077582389300) (lf 1044916484390510612) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706443) (lf 1116999921649516590) (lf 8117504218126684389388) (lf 13892706443)) (node (lf 64325255864371) (lf 7896134290838605381660) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151126) (lf 15034024012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105595) (lf 860288695306485802) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 136352865214584) (lf 6936777502612443775012) (lf 6107389979)) (node (lf 94905178124558541550600218) (lf 954855485617045544) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 1008926177123582030) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 1044940129527726140) (lf 3260709) (lf 3260709))) (node (node (lf 12953329821) (lf 1080956277062172688) (lf 8560280133385698639910) (lf 12953329821)) (node (lf 113812943986823) (lf 1008923975952810030) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835670185) (lf 127558314950664) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195219) (lf 1044957723861254236) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11074183301) (lf 837759151358033948) (lf 9002677717688710758412) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 6715371533333206204444) (lf 8117504250012521594950) (lf 8633913991695749628042)) (node (lf 50033618214931) (lf 981894682412531770) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 891802892548751396) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 136350381572148) (lf 738671708655091732) (lf 10134659219)) (node (lf 64324987297813) (lf 7084333443002902364200) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961290) (lf 981902379933450326) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658067577) (lf 846774592856358962) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 963883583041880142) (lf 846766895805202468) (lf 85837127663781805736280084)) (node (lf 33539064504349) (lf 123156577615912) (lf 33539064504349) (lf 33539064504349)) (node (lf 13060808272824844976162) (lf 1008926177660452950) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3195187) (lf 1098987173548294214) (lf 3195187) (lf 3195187))) (node (node (lf 88255274414891845003001860) (lf 105557411659792) (lf 6936804531906789441586) (lf 88255274414891845003001860)) (node (lf 127557309112518) (lf 1080966172666970164) (lf 127557309112518) (lf 127557309112518)) (node (lf 15772246187) (lf 1004400582834143244) (lf 15772246187) (lf 15772246187)) (node (lf 3178857) (lf 738671705165299720) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1188972292462395396) (lf 819747502097350696) (lf 765688908372852748) (lf 1188972292462395396)) (node (lf 1071961176664227982) (lf 864776894657495068) (lf 1098993765584666706) (lf 1071961176664227982)) (node (lf 1744981) (lf 109964048302144) (lf 1744981) (lf 1744981)) (node (lf 141303956283625) (lf 1044940127917113380) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981059645553156100) (lf 102265520750650) (lf 9002839851673342902292) (lf 10182981059645553156100)) (node (lf 9076653869361651925158) (lf 1080956277062271016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 981897974504865868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 1099000916571226162) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730837) (lf 1080981571400237142) (lf 8117513238520078680100) (lf 121508719730837)) (node (lf 516143) (lf 1008906383766503470) (lf 516143) (lf 516143)) (node (lf 827429) (lf 105012755791880) (lf 827429) (lf 827429)) (node (lf 3375425) (lf 1099000918181838922) (lf 3375425) (lf 3375425))) (node (node (lf 127005875364007) (lf 102259682131984) (lf 9002956961756329164850) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 116553870311476) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 76972190007308) (lf 1974385) (lf 1974385)) (node (lf 3375485) (lf 801731996492808200) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 9518673074317735018500) (lf 107214597963792) (lf 990893079265738760) (lf 9518673074317735018500)) (node (lf 31338833158153) (lf 15033008144) (lf 990893079266000952) (lf 31338833158153)) (node (lf 131405532717199) (lf 8855301946572114755638) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315731) (lf 909808494965243924) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797105876965343236) (lf 878307492130979886) (lf 8560136003903971360780) (lf 9887797105876965343236)) (node (lf 92487031319405306755432466) (lf 109961632383004) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319253) (lf 1008923977160769600) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329235005) (lf 105014501244966) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 13423108172) (lf 6936723459416915230756) (lf 14429905047)) (node (lf 16711622839) (lf 8855301938875533361192) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 131949717749836) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3391773) (lf 1004413780195098684) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 85770228695056) (lf 8560136018197622521894) (lf 1564827)) (node (lf 178126521466884) (lf 1080973873409556526) (lf 178126521466884) (lf 178126521466884)) (node (lf 13282196222757368004648) (lf 114362027737096) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244363) (lf 1098993765584724050) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 15033982992) (lf 1098993765584617480) (lf 1089541)) (node (lf 127555698237604) (lf 123159664312336) (lf 9002947960054632546364) (lf 127555698237604)) (node (lf 132505178595529) (lf 1008923976489680950) (lf 132505178595529) (lf 132505178595529)) (node (lf 136355885498580) (lf 1099000914557960212) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 927837190347636870) (lf 102265520603188) (lf 9002956940865608237068) (lf 927837190347636870)) (node (lf 29140480991253) (lf 8855392004271011168284) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 954876384122667086) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105535) (lf 909820589593149482) (lf 2105535) (lf 2105535))) (node (node (lf 14698127515) (lf 113262784528460) (lf 801730899531415588) (lf 14698127515)) (node (lf 102816351084699) (lf 92367298854952) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564942032) (lf 1080987069696573518) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211559) (lf 1098981670956818492) (lf 3211559) (lf 3211559))) (node (node (lf 15101075617) (lf 819750793317302288) (lf 7305739408983605051434) (lf 15101075617)) (node (lf 127008023109831) (lf 1117015864568119342) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129196200) (lf 860268902083624972) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3178841) (lf 1099005865245966440) (lf 3178841) (lf 3178841)))) (node (node (node (lf 4764803079) (lf 109964250284060) (lf 7453223273088327909388) (lf 4764803079)) (node (lf 1548453) (lf 756690504405811228) (lf 945866978328461386) (lf 1548453)) (node (lf 12470512453668838203410) (lf 954865381221695546) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16577650871) (lf 936853736860024868) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 878304194132918326) (lf 9002758786880050085908) (lf 12013723795)) (node (lf 31339772796967) (lf 1008901985317273640) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 123159933681754) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969217) (lf 1004413779524010034) (lf 8657969217) (lf 8657969217))) (node (node (lf 86322065875085) (lf 1080977171206242382) (lf 7453376408669798318116) (lf 86322065875085)) (node (lf 68723839311925) (lf 819750793317351470) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 1080987070233444438) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 1004417079669555274) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 15032811536) (lf 7748461271151486107698) (lf 1368103)) (node (lf 58829979639883) (lf 954868679756480564) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 846753702135431180) (lf 7584211023) (lf 7584211023)) (node (lf 3482023) (lf 1044916484389896200) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2885787659) (lf 109962438402088) (lf 8117369110137863028748) (lf 2885787659)) (node (lf 7583686697) (lf 123155771719708) (lf 1098999263142838360) (lf 7583686697)) (node (lf 48933972369429) (lf 981894682815184960) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284712) (lf 1098968476817285156) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312389) (lf 981891933633462330) (lf 9002857866071852417044) (lf 10537312389)) (node (lf 1515577) (lf 900819992306958376) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 963886874261880908) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211529) (lf 909828286174543928) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939732) (lf 123159933640794) (lf 8560280132286187012132) (lf 8117414157133615939732)) (node (lf 1564847) (lf 7822257252446690033710) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 105014366601224) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 114355585351760) (lf 3522881) (lf 3522881))) (node (node (lf 8486322021408760414342) (lf 105558217064464) (lf 7453331383668640809016) (lf 8486322021408760414342)) (node (lf 5167996941) (lf 963883575726948404) (lf 5167996941) (lf 5167996941)) (node (lf 132507192074449) (lf 1004423672578670604) (lf 132507192074449) (lf 132507192074449)) (node (lf 3506557) (lf 936839987327189000) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 107215269134352) (lf 103359999082504) (lf 1335429)) (node (lf 7046897705) (lf 954876376337989648) (lf 9003056044246666379320) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 954873084379824182) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 945837291984273428) (lf 2007157) (lf 2007157))) (node (node (lf 10537246859) (lf 963865988708352046) (lf 891789697939456012) (lf 10537246859)) (node (lf 837769598262853778) (lf 1117002669220626460) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364884) (lf 1117015865776078912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020102025499227422780) (lf 1004423674323501094) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10738647188) (lf 116561655652436) (lf 8117315080136474017828) (lf 10738647188)) (node (lf 16711622825) (lf 927851485676027944) (lf 16711622825) (lf 16711622825)) (node (lf 123160135106716) (lf 1008922878588649550) (lf 123160135106716) (lf 123160135106716)) (node (lf 3359007) (lf 945859282216828988) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 837761893560287248) (lf 8560199068592405823526) (lf 1826967)) (node (lf 1630279) (lf 123156979875886) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 12818513928) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408207) (lf 122610311200856) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409392645) (lf 136352529055760) (lf 1044956066809085960) (lf 1409392645)) (node (lf 10994736874783047434250) (lf 123159932780560) (lf 1044938474623008828) (lf 10994736874783047434250)) (node (lf 131955422773448) (lf 8043645209526441345082) (lf 131955422773448) (lf 131955422773448)) (node (lf 16645005524) (lf 1004396186398179364) (lf 16645005524) (lf 16645005524))) (node (node (lf 5435957261) (lf 10939367476) (lf 9003001976861882023948) (lf 5435957261)) (node (lf 33538930286613) (lf 1008926173768138780) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882133) (lf 1080977173689270350) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056383) (lf 1004418177033715754) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 119857706909772) (lf 6936804524210208047140) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 8855392010868080934952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564843680) (lf 1080977168588996686) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195179) (lf 945864779774967878) (lf 3195179) (lf 3195179))) (node (node (lf 417827) (lf 954858784151683088) (lf 7674692304856976687146) (lf 417827)) (node (lf 8486430125394151096454) (lf 864791188308672564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 738667311078342668) (lf 7181262891) (lf 7181262891)) (node (lf 3359067) (lf 801717702841434120) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 123158389817372) (lf 8117306059743079727116) (lf 11208351879)) (node (lf 1433647) (lf 756690507627036700) (lf 8560280153176907939914) (lf 1433647)) (node (lf 120410819158163) (lf 7896134307331279798330) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306077753) (lf 945846088077295652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 981891933365026870) (lf 6936777493816350752788) (lf 14161436819)) (node (lf 93696104730988573316399126) (lf 819747494782468136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733373595) (lf 131956429357168) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248952545) (lf 97862910935090) (lf 17248952545) (lf 17248952545))) (node (node (lf 121508719730843) (lf 123159530725460) (lf 909817290588504100) (lf 121508719730843)) (node (lf 106115557187741) (lf 95662612316206) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 1080981566635507798) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 111057050468426) (lf 3506487) (lf 3506487))) (node (node (lf 88859811084653856798556166) (lf 864791188308672528) (lf 846774592386596914) (lf 88859811084653856798556166)) (node (lf 12175328519692063694858) (lf 105561438289972) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194343) (lf 909832137485139980) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 828752495148040200) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10403029131) (lf 981877088682983464) (lf 7674674273965792755724) (lf 10403029131)) (node (lf 4362412049) (lf 7084387479601361141788) (lf 4362412049) (lf 4362412049)) (node (lf 64327135158293) (lf 109964048695360) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315186360) (lf 860285396503117862) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 954848892909928580) (lf 107214866972730) (lf 909808494495481876) (lf 954848892909928580)) (node (lf 35737953558569) (lf 819747499480105000) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398229021) (lf 1117009263874179148) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326217) (lf 945857083193573432) (lf 3326217) (lf 3326217))) (node (node (lf 270363) (lf 131956429316208) (lf 6936777503711955402790) (lf 270363)) (node (lf 106115557171361) (lf 864786791067549742) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257831) (lf 122606686879752) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 1044949469739343952) (lf 3227973) (lf 3227973))) (node (node (lf 31338833174565) (lf 1080969471201902608) (lf 8560136028093227171896) (lf 31338833174565)) (node (lf 6241755149) (lf 981901273039798324) (lf 6241755149) (lf 6241755149)) (node (lf 141303419314385) (lf 1098983321835044876) (lf 141303419314385) (lf 141303419314385)) (node (lf 3408255) (lf 1098969576328445960) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 13086851088) (lf 936859778536783880) (lf 1335431)) (node (lf 128104447402149) (lf 1117005965339246608) (lf 7674755365147364638780) (lf 128104447402149)) (node (lf 62127843434573) (lf 1117002670965456950) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528305913909) (lf 122605479329812) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3154255887) (lf 123158389964846) (lf 909804096448970764) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 981870486714155036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 1116998269026631744) (lf 1761367) (lf 1761367)) (node (lf 1056863) (lf 1098983323579875366) (lf 1056863) (lf 1056863))) (node (node (lf 12349341844) (lf 119860190797914) (lf 7674611236765148987428) (lf 12349341844)) (node (lf 32439015923739) (lf 123158725460008) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 1008923978100293710) (lf 778319) (lf 778319)) (node (lf 3522847) (lf 122608163684412) (lf 3522847) (lf 3522847))) (node (node (lf 2214830097) (lf 927833887449874448) (lf 9002956955159259398182) (lf 2214830097)) (node (lf 1468229558850871302) (lf 8043708253324154880046) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 128108608430249) (lf 120952655151112) (lf 128108608430249) (lf 128108608430249)) (node (lf 3211601) (lf 134153237332056) (lf 3211601) (lf 3211601)))) (node (node (node (lf 172037) (lf 878294296783290396) (lf 7674512144379207122956) (lf 172037)) (node (lf 15772016811) (lf 1117024657037197328) (lf 9003056046445689634876) (lf 15772016811)) (node (lf 1728595) (lf 864793391358541882) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 828752497765449764) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 117660831105076) (lf 6936714443421567451156) (lf 5570207763)) (node (lf 64325255864341) (lf 1080949680798302236) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549304248486510676) (lf 123159531028564) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1958111) (lf 1044957720505810986) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 131952334995532) (lf 8560118002699601379364) (lf 33537050976269)) (node (lf 1548349) (lf 1008926174573445160) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1008926177526235220) (lf 876647) (lf 876647)) (node (lf 3178801) (lf 990900776048754758) (lf 3178801) (lf 3178801))) (node (node (lf 1466531) (lf 1116988373152940048) (lf 9002902914162754109482) (lf 1466531)) (node (lf 127557309112518) (lf 864793387331960884) (lf 127557309112518) (lf 127557309112518)) (node (lf 1925291) (lf 1004393985764278284) (lf 1925291) (lf 1925291)) (node (lf 3318163) (lf 76971719622664) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 107212853706780) (lf 7674593209172499939340) (lf 13356032135)) (node (lf 131403384938639) (lf 7822203199355556839452) (lf 1098992666073038928) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 8043744288718243676218) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 113643749955258445950812216) (lf 122606553071652) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182981046450943836164) (lf 107214598537270) (lf 801722103438393364) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 92364077432872) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 131954818121840) (lf 138003407855771) (lf 138003407855771)) (node (lf 3162371) (lf 1044940128856637490) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 116561319788628) (lf 936838888352776228) (lf 121506840682637)) (node (lf 1564735) (lf 1116988373152989230) (lf 1564735) (lf 1564735)) (node (lf 860261) (lf 105015306608690) (lf 860261) (lf 860261)) (node (lf 3440955) (lf 1004423676739420234) (lf 3440955) (lf 3440955))) (node (node (lf 127005338443943) (lf 123157516566544) (lf 7453376416366379712562) (lf 127005338443943)) (node (lf 129207314768011) (lf 15034023988) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943791) (lf 945860934504169484) (lf 16040943791) (lf 16040943791)) (node (lf 3449251) (lf 990882084149297160) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 1080971124227833896) (lf 8560117989505461846028) (lf 13624270987)) (node (lf 1369129474180055056) (lf 837755300919853084) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 7852466261) (lf 105561438388288) (lf 7852466261) (lf 7852466261)) (node (lf 8389615675) (lf 860290894061338662) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237139) (lf 927847087293972544) (lf 945837291514511380) (lf 1237139)) (node (lf 66524816023605) (lf 8043618178033072422952) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 1117010363385823308) (lf 68725718556701) (lf 68725718556701)) (node (lf 3260685) (lf 990893079467360312) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 1117024662070427760) (lf 6936804525309719674918) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 8855301942174068244526) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 105015708942344) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 122609640079442) (lf 3162439) (lf 3162439))) (node (node (lf 2751782921) (lf 113263120072720) (lf 7748542339243313807416) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 123159664312372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 738671709124853780) (lf 7852679219) (lf 7852679219)) (node (lf 107212852920336) (lf 828760191729549320) (lf 107212852920336) (lf 107212852920336)))))) (node (node (node (node (node (lf 90119) (lf 10939170832) (lf 846777889042399240) (lf 90119)) (node (lf 3825541157) (lf 131954818023440) (lf 945857082723811384) (lf 3825541157)) (node (lf 114912858267791) (lf 1117024657037197364) (lf 114912858267791) (lf 114912858267791)) (node (lf 16443662515) (lf 846758100181942292) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 819750800632234030) (lf 7748479264659274694668) (lf 1155085)) (node (lf 32439284441139) (lf 8855301932278463594524) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852433429) (lf 8855392024062220468288) (lf 7852433429) (lf 7852433429)) (node (lf 16846250171) (lf 1004413778718703654) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 1080971125838446656) (lf 9003001981259928535060) (lf 14429642899)) (node (lf 136902151184567) (lf 864783492532666408) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733455517) (lf 136354475212876) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293461) (lf 891817742196850748) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 864776894657298448) (lf 7453331373773036159014) (lf 1826977)) (node (lf 1728707) (lf 963880283097710638) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 122608834625544) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342663) (lf 1044950569250971730) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 119857706909712) (lf 1044949469739221000) (lf 1335443)) (node (lf 127554691580068) (lf 1117009263874179088) (lf 9002920938456868274236) (lf 127554691580068)) (node (lf 1513254010252525584) (lf 1008919578443104310) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 112434528969722038816768052) (lf 1044957719029415956) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745222791) (lf 95668451377198) (lf 8560226075896518934540) (lf 11745222791)) (node (lf 33538661834789) (lf 8043708243428550230044) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 131954818023500) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105591) (lf 860290894329774122) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 13423108220) (lf 7305712384087305895972) (lf 10537361555)) (node (lf 103916399648939) (lf 123156577222696) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345474257) (lf 8855419053356566134862) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309861) (lf 1044938474623066172) (lf 3309861) (lf 3309861))) (node (node (lf 15100813469) (lf 1116985074618007568) (lf 9003056034351061729318) (lf 15100813469)) (node (lf 127008023060679) (lf 8855401021365870575662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465800) (lf 134153237331976) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277139) (lf 1098999268176199772) (lf 3277139) (lf 3277139)))) (node (node (node (lf 90169886736517) (lf 878304192388087836) (lf 6789140486433576091660) (lf 90169886736517)) (node (lf 1400997) (lf 6862945485923151052828) (lf 936859779073704010) (lf 1400997)) (node (lf 12470512453668972429395) (lf 123158725607482) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16577880247) (lf 1004411579561197604) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 136352529055796) (lf 8560027921910960783380) (lf 10403094675)) (node (lf 93089501971846011145191444) (lf 900815594260381736) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 104575551798932480008470554) (lf 123159665246294) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067569) (lf 1004406082942500914) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 981897979403911246) (lf 8117414159328276348964) (lf 85837127663781805736280076)) (node (lf 68723570860085) (lf 9150666016837537234984) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 8855419057754612645974) (lf 1925351) (lf 1925351)) (node (lf 3227955) (lf 1098987168514957382) (lf 3227955) (lf 3227955))) (node (node (lf 10773348927598900822020) (lf 13422198800) (lf 7305739413381651562546) (lf 10773348927598900822020)) (node (lf 15570960585) (lf 102262903357492) (lf 15570960585) (lf 15570960585)) (node (lf 1974507) (lf 860288693293219852) (lf 1974507) (lf 1974507)) (node (lf 3211625) (lf 747678904554258440) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1188972292932182022) (lf 878301994170105896) (lf 6789203536828359393292) (lf 1188972292932182022)) (node (lf 8781505959233624260750) (lf 109961632186396) (lf 9003002015344788996178) (lf 8781505959233624260750)) (node (lf 51133264076883) (lf 927851487286640704) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283577) (lf 1044925280483532836) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537312403) (lf 927848738104918074) (lf 7674692292762348781588) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 1116985074618105896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 123159127375948) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326211) (lf 1004406083345154104) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730829) (lf 1117010368419266646) (lf 9002956954059747770404) (lf 121508719730829)) (node (lf 1581247) (lf 8855256906177794457646) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 76972189384712) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 945870277333106768) (lf 3408193) (lf 3408193))) (node (node (lf 6715398561535624495238) (lf 954865381221548048) (lf 1098976173398622258) (lf 6715398561535624495238)) (node (lf 8634058124478159274122) (lf 15033008180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584161873) (lf 122604942458892) (lf 7584161873) (lf 7584161873)) (node (lf 3391869) (lf 828753594659684360) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 102265520603152) (lf 1044936275599491080) (lf 1106053)) (node (lf 57728185999397) (lf 131948912148496) (lf 1044936275599753272) (lf 57728185999397)) (node (lf 131405532684431) (lf 9150449851752004452406) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 1004413777510744084) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474236461066) (lf 109962841055278) (lf 9002857861673805905932) (lf 9887797112474236461066)) (node (lf 133603213631667) (lf 981894680399265820) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 8855401031261475225664) (lf 134705007206549) (lf 134705007206549)) (node (lf 14020102025499227619420) (lf 91265841168422) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12416376981) (lf 13423370316) (lf 7453232293481722200100) (lf 12416376981)) (node (lf 12953526441) (lf 9150449844055423057960) (lf 12953526441) (lf 12953526441)) (node (lf 1008927827197329564) (lf 136347764326476) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3440925) (lf 936852082962071612) (lf 3440925) (lf 3440925))) (node (node (lf 1826971) (lf 783718697226534928) (lf 9002857875967457067046) (lf 1826971)) (node (lf 178127595208708) (lf 1117002670428586030) (lf 178127595208708) (lf 178127595208708)) (node (lf 13282196226605860044840) (lf 115461539381256) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260747) (lf 1099000918718709842) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 131952334995472) (lf 120952453791752) (lf 872488965)) (node (lf 1400875) (lf 1080981565829988368) (lf 945859281747066940) (lf 1400875)) (node (lf 132506252353743) (lf 900825491073138746) (lf 132506252353743) (lf 132506252353743)) (node (lf 16645005554) (lf 860278799299035172) (lf 16645005554) (lf 16645005554))) (node (node (lf 1140957193) (lf 107214866432052) (lf 990868890010189836) (lf 1140957193)) (node (lf 64324987412517) (lf 954848891231698972) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 963883583377424462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056439) (lf 1004413778987139114) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 116553870311459) (lf 8117369123332002562084) (lf 12550627475)) (node (lf 138001260109995) (lf 8043708250025619996712) (lf 138001260109995) (lf 138001260109995)) (node (lf 1013431976714698912) (lf 1117015866715603022) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227943) (lf 1099000917242314812) (lf 3227943) (lf 3227943))) (node (node (lf 303139) (lf 864786790262095888) (lf 7748461266753439596586) (lf 303139)) (node (lf 118211393151111) (lf 123156980269102) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621220008) (lf 666609717040283660) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3211609) (lf 1099005867393450088) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2617368583) (lf 954870333855924252) (lf 7674584201973245181964) (lf 2617368583)) (node (lf 1351821) (lf 7822176177757792567324) (lf 9002956974950468698186) (lf 1351821)) (node (lf 120410953392339) (lf 123157785182266) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150697582724241866934) (lf 936838888822538276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 7305676346494193844244) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 8855220874082240544808) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 1080983770759037018) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018097) (lf 936846585403932722) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386186389) (lf 1117005970372755534) (lf 9002902910864219226148) (lf 103914386186389)) (node (lf 68723839311901) (lf 837765192095268910) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 1117015867252473942) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 945866978798223434) (lf 3359031) (lf 3359031))) (node (node (lf 30239724216359) (lf 131948911951888) (lf 9002839868166017318962) (lf 30239724216359)) (node (lf 12175256455500821782538) (lf 123158187737140) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7584210991) (lf 1004406080392364044) (lf 7584210991) (lf 7584210991)) (node (lf 3178869) (lf 1098959680723648520) (lf 3178869) (lf 3178869)))) (node (node (node (lf 5033271307) (lf 109964250382376) (lf 9002812825677532119052) (lf 5033271307)) (node (lf 4362461201) (lf 1080949679992504348) (lf 1099005860212703320) (lf 4362461201)) (node (lf 6241820755) (lf 123158725656640) (lf 6241820755) (lf 6241820755)) (node (lf 9445854497302812360888) (lf 1099000915631702052) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14295474325) (lf 123158390063162) (lf 7453376399873705295892) (lf 14295474325)) (node (lf 35737953558581) (lf 819747496258879528) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 981901273039798348) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227913) (lf 1004413779926663224) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939724) (lf 1117012567442522202) (lf 9003001990056021557284) (lf 8117414157133615939724)) (node (lf 1581121) (lf 1008908582789791790) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 90166329114632) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 122609505861712) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 954868679756480528) (lf 7674692312553558081592) (lf 8486322024707295297670)) (node (lf 51132458688525) (lf 981897974504865844) (lf 51132458688525) (lf 51132458688525)) (node (lf 17248952553) (lf 1044940126306500620) (lf 17248952553) (lf 17248952553)) (node (lf 3539325) (lf 91265370996744) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 13423108112) (lf 990895278289027080) (lf 1597573)) (node (lf 7046766601) (lf 963883575726948368) (lf 7453376421863937851452) (lf 7046766601)) (node (lf 8781650092566125265038) (lf 963880283634581558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867093) (lf 1004418175557320724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246853) (lf 963877534318641198) (lf 9002902897670079692812) (lf 10537246853)) (node (lf 1089973376620322978) (lf 109961632776220) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134154714497172) (lf 123158188228672) (lf 134154714497172) (lf 134154714497172)) (node (lf 14020088513050675216444) (lf 1044940128051331110) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101165808402580) (lf 116561655914580) (lf 8560036937906308562980) (lf 101165808402580)) (node (lf 1116998273120780456) (lf 954873083440300072) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1826911) (lf 8855392031758801862734) (lf 1826911) (lf 1826911)) (node (lf 3408159) (lf 1004418178241675324) (lf 3408159) (lf 3408159))) (node (node (lf 1564815) (lf 864783491727163408) (lf 936839987864404006) (lf 1564815)) (node (lf 47834057990151) (lf 1080959575597350958) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789404841) (lf 6376062984) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457359) (lf 127556167467096) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483134469) (lf 10939760656) (lf 1098999263142838280) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 131956428636176) (lf 1098981670956761148) (lf 10994736881380117200906)) (node (lf 131956429430990) (lf 1008911882130030650) (lf 131956429430990) (lf 131956429430990)) (node (lf 8121147479) (lf 860285396368900132) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 13086851124) (lf 9003056020057410568204) (lf 5435957257)) (node (lf 64325524332597) (lf 981870488995971100) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248486510676) (lf 1117005970708299854) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2023663) (lf 105014769680426) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 119859854393420) (lf 7674674287159932289060) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 9150539916047970631720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 8043744303011894837332) (lf 843877) (lf 843877)) (node (lf 3244331) (lf 108864469663814) (lf 3244331) (lf 3244331))) (node (node (lf 1351843) (lf 963865983540641808) (lf 8117414162626811232298) (lf 1351843)) (node (lf 8486466154191170060422) (lf 109963377033268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958123) (lf 1004392886252634124) (lf 1958123) (lf 1958123)) (node (lf 3391835) (lf 828739301008310280) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 1116982328255512604) (lf 9002749775282748817420) (lf 13355835527)) (node (lf 3154468903) (lf 783712100559470620) (lf 9003056054142271029322) (lf 3154468903)) (node (lf 133605361377491) (lf 1008919578711539770) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528305946681) (lf 1004418176631062564) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7748434236364146507923) (lf 123158390030390) (lf 7305712375291212873748) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 837761893560385576) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139035) (lf 136354475868280) (lf 138003542139035) (lf 138003542139035)) (node (lf 17248952513) (lf 122607492595762) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 123159530987604) (lf 8117477209723059650596) (lf 88521223348365)) (node (lf 12685107357) (lf 954858784151732270) (lf 12685107357) (lf 12685107357)) (node (lf 1990819) (lf 1080987070501879898) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 122609103208522) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120682653817520134) (lf 109963377033232) (lf 8117414167024857743410) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 13422395444) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 909804096918732812) (lf 16175194319) (lf 16175194319)) (node (lf 3375481) (lf 846766893925957640) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11476770955) (lf 123156577935400) (lf 7748461250260765179916) (lf 11476770955)) (node (lf 7583834153) (lf 900822190524940316) (lf 7583834153) (lf 7583834153)) (node (lf 6241853525) (lf 123158187835456) (lf 6241853525) (lf 6241853525)) (node (lf 1153058410180968632) (lf 1004400584578973734) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1237015) (lf 109964049014848) (lf 9002920916466635718676) (lf 1237015)) (node (lf 66524816023607) (lf 7084387486198430908456) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 116556554731596) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178765) (lf 105015709204536) (lf 3178765) (lf 3178765))) (node (node (lf 778273) (lf 136354475827320) (lf 7305712385186817523750) (lf 778273)) (node (lf 141300197728441) (lf 7822284274044454305838) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 105014769303560) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 1098992666073096272) (lf 3260741) (lf 3260741))) (node (node (lf 22542605918217) (lf 1116998268757737488) (lf 9002857885863061717048) (lf 22542605918217)) (node (lf 1695823) (lf 123159530078260) (lf 1695823) (lf 1695823)) (node (lf 1153054011731804368) (lf 1098955282677751820) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3473791) (lf 936842186350477320) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597575) (lf 113260637044752) (lf 111056580591624) (lf 1597575)) (node (lf 128105521160359) (lf 113258019799056) (lf 7748542341442337062972) (lf 128105521160359)) (node (lf 44535523155985) (lf 954863182198439990) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727329300533) (lf 990873288258060308) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5301739535) (lf 1080959579020197934) (lf 8117477196528920117260) (lf 5301739535)) (node (lf 33538930286643) (lf 123155771916316) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 113263120072780) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007735) (lf 1098969576328912934) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 15034024099) (lf 7748398213060121411620) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 1080973873006903336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843423) (lf 8855401038958056620110) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 990896933999181884) (lf 3178789) (lf 3178789))) (node (node (lf 4362346525) (lf 954855485616750608) (lf 990883183661350950) (lf 4362346525)) (node (lf 1468229559387742214) (lf 1008919577906233390) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 136905372803273) (lf 122610311200776) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244369) (lf 134148203995224) (lf 3244369) (lf 3244369)))) (node (node (node (lf 303109) (lf 783715955829489692) (lf 7748299120674179547148) (lf 303109)) (node (lf 12550758539) (lf 131949717749776) (lf 7674755370644922777670) (lf 12550758539)) (node (lf 50033618231379) (lf 109963645648954) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 860290893927120932) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 119857706909748) (lf 7305649324896429572116) (lf 5570224147)) (node (lf 33538661720085) (lf 1116978477817331740) (lf 33538661720085) (lf 33538661720085)) (node (lf 189124053770326) (lf 1080980472224153684) (lf 189124053770326) (lf 189124053770326)) (node (lf 1958079) (lf 1098971775352168490) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 131954482479180) (lf 9002839860469435924516) (lf 51129237020685)) (node (lf 35738222026805) (lf 9150566937645734903848) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 9150566961834990714964) (lf 942183) (lf 942183)) (node (lf 3211569) (lf 1004423676470984774) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 95665833492496) (lf 9002956957358282653738) (lf 1351717)) (node (lf 13960290502) (lf 109963645501492) (lf 13960290502) (lf 13960290502)) (node (lf 16040943819) (lf 860280996711710732) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 990868890009567240) (lf 3514795) (lf 3514795)))) (node (node (node (lf 891803995751956615) (lf 783718705078321192) (lf 747674509863337996) (lf 891803995751956615)) (node (lf 855780147877691534) (lf 1008901984511967260) (lf 8560280156475442823248) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 1008923976758116410) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775554793) (lf 990896932388569124) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182981059645553156114) (lf 864793393975787578) (lf 8560090972305744085012) (lf 10182981059645553156114)) (node (lf 135802102669479) (lf 927833887449972776) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407790235) (lf 136352864632952) (lf 138003407790235) (lf 138003407790235)) (node (lf 3187075) (lf 1044957721042681906) (lf 3187075) (lf 3187075))) (node (node (lf 121508719763613) (lf 981902379597906006) (lf 8117504231320823922724) (lf 121508719763613)) (node (lf 532543) (lf 95665833541678) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 122608163479612) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 1044946171204460618) (lf 3506491) (lf 3506491))) (node (node (lf 100616656707719) (lf 1080963973643681808) (lf 9002902918560800620594) (lf 100616656707719)) (node (lf 1053962173398212802) (lf 131954818023476) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 945832893937762316) (lf 16040911055) (lf 16040911055)) (node (lf 3539321) (lf 1044925280483049480) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11476885643) (lf 1116999921246863400) (lf 9002839847275296391180) (lf 11476885643)) (node (lf 1369155863667130408) (lf 900825489059872796) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 5973385237) (lf 8043708263219759530048) (lf 5973385237) (lf 5973385237)) (node (lf 8255135803) (lf 1004406082137194534) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237127) (lf 981890282822516800) (lf 8117513229723985657876) (lf 1237127)) (node (lf 66524279119913) (lf 1008908582387138600) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 117656066375756) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293453) (lf 1044940129259290680) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 131952335093872) (lf 828753596807315494) (lf 1319067)) (node (lf 1153027620231151776) (lf 9150449847353957941294) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15503777959) (lf 105015977410568) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 990907379560972370) (lf 3211591) (lf 3211591))) (node (node (lf 7046766631) (lf 116561655005200) (lf 909828285704781880) (lf 7046766631)) (node (lf 114912858300615) (lf 123159932780596) (lf 114912858300615) (lf 114912858300615)) (node (lf 7718199347) (lf 1004392886789505044) (lf 7718199347) (lf 7718199347)) (node (lf 92369915805712) (lf 846774590507466760) (lf 92369915805712) (lf 92369915805712)))))))
set_option maxRecDepth 524288 in
private def p31273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd9c1bc45318a3e14c2274c52109d1139629084e489c7148427144e78a42139a943c385250d14be28f852e8a5b147c29645338a3e14ca9c5c38327154e161869384a6c30e1c9b052bb8a464aea976c1bd25d94b2e1b592caa55b06e495653af8a3e4ebc4e853b18bb217da9d7c53504f2301a131c1e703da15e413153ada52a07b42ba83c28e2f1c5c0be53ab8196031499a9310a75300f41c853a78a9218ba9d2c10302291d4e3ee8752a74701540cd53a184720cca9cfc1a302294e7609581688397079c00781ca8fa7189c1c887790fa54e6e0d2837ea73309d44e8539783520dfa9cac055271207aa9c9c57d0aea19ba9c8c1ab02354e3e02e83c2a71b1b0412e819aa71701742bf83b8a713029c051802aa70f152c00f81eaa70b0dac321810105cd49fe099927ea1fb11f4238848721f94e0e081936ca703067c1a0937f82420512389c76f0e254df6092867f087e132259dc4b516754dee2ba85aca6f317542e9855885c70dac08082e28fb71f743ed5377a0323f0409e8fcca6eb15d42d45373a20e11cc9335329807a03849948390a6e30e1c24b536f825202540b4536d8a4619241d384b0a6d70e142e28558866f0da419b536982fe044e0c48112a6cf06ac298473b8ec61cea9b2cfe91f8e04f47d95363819611829b0c5210a46116a9afc57d0af21b029aec23906690a2e0da828a96ff09cc5bf445f870e032c22f535b870e117a9acc569009a4d5e2c680650f931f24379c7bd0de54d5608082e8a6a706e42ba81e886730da419c5351825605ba9a7c6c50c321a4a132c36d04c94d361b381a506f14d2e2ae858ca69306cc0368232a68f09849a2c5e10bba156225ec49f09794d0e0d9806d046d14d621886d50a694d061e383c3080a0ee21c0c6d907014cfe2ae8390a67b2e3c639826f14114cee05a80b71f6d4ce635786a50ce9418610b81fd20c14cde3638692a66b040c257533386d2180c303833aa66305fc0c48114a65f0da4301860706694cb60d98071046d1de63de8778a65705fc0c4811aa58702f401d82c508ea1b9495e47078f7a1c1a071c3f5027e4b0c07193298ef61c263b18708a64f151c2a4868aa52b15fc94a532581b60512991c3670db206b41be53218db206b41bf531f8d920dca98ec09524f60154015466b8706149429183b8823b1b6408e46638cc619ac360531b80e208d23a1c7e10e854c660db8045039526be1368277135d047628f81ad0a69046608c818102394c5e06a846285a30d8c16853158dda1dca989c033071d4c461c1805701560ee2987c2d725290a46015810505220b9a986c07907c14c2e29192990056049c0cd470d8fd21c32984c103023507ae0dc81eaa60f01e41f1529583724a52982c3670da60c1c1c0530386ce0e02980c1230995105629280ab08294bfe03c83e4a5fb1a0422984e4a5f704040d4830502354be633f812506454bde1b486870ba61b0297ac51f0a1214c2979c52106d21a2436052f18396011424d52ef835a0e02976c61101aa0a620b9c6010ab218fc318417182e205fc0b940e38562121c05d80e2a5d7157c0e252e98ada014c1cf52e783ee4b9694292e380c64b8639086ed8fc61bb296fc04101314b7600c8098a5b710f4248467784e6162a339c6770d4e19ca96cc04125af058c04c52d584224a12969c6df0ee14b4609d80e2a59f06bc16081c6a593068c08b4733a5921cca966c20b25094b2e326810d05cd1e263c492c98fc21dc2963c5e508694b1609f8090838700e40d9856503854b0e2b0803d090e0e4a960c5ef0bd21b0295fc60f0d120a6a95ec563058a071a95dc64d021a12ba382c7cb0e091b9639286e50e0a038295cc17d0f6e1fa438b52b78f121f8437b465f8cbe199436052b58306060413286b705d14ace2ec8264a563061c0c084af0d8211442e18558a55f147c29a47c5870a1f12956c575043e0b7402c81eca5570444954c10f03351f162e2808307c5031e3438334818b031c062819a8e571f1439544158bc61052953c36d04c54a9629285e3083149ee0a68157012a066c06281b9013200ac0a6815724f54a360de928c8e63149420a46e98dd21cc23c2c7bd0f091df63f087888dbf1b7c3be52a3836e072a950c77d0f8b1f843e2529f8fc21cca3e3c10303351e9e37287a68eff1634371c6e30f8d1d16371877e8e5b1cb43f1874484bf0db412f529d8e5a1f8c39a529b8fc21caa3a3c7470e6f1f5439b5299820e042c015410582120414015529781fe03f4015437f86ce0dfa94ac05d03d94a4e0648298a5231ab4354823b04c5303e60782fd05de0bec5794c0fa522303c1788b0ea5230bcc17f8aeaa51f11dc2379206a51b03243038298a4030fd41f69200a517068c944c10102354a1e094812d07c94a160d781c2a50706e42a4828f03dd0a9648382a52505472e8e59285053e0acc8945285a3a60a848a15069a0d24124157908e854b0a948a582a123b549fe35686a5047e0ce2483d285056e0a7c1599132911b1ab4352812b066d0a9615282bb2249205693f8907102a09cc446527fa4fe22841378830a5074a0c942d28505560b048915285a27e0a9c8e75283a26a471415791f6a5033354652841d1965472e8e59137054e47ba93fc27104f6201293ec05524f701640cd527984e209ec4de5277808203d293ac46908ee43fa939c47f0719) (ReplayFast.packedGroup 6 0xa52a1fc10d096150f69c48264a8770e1c1c284e2a87302ac13254378c760b42a1ac11b023203c494b479b8e321e6aa19c6a50d52139ca18c18b0e61509618193030d4e1aa4a12542f8e26051aa16c7110ebd4f26090867d2792051aa15c23b254d50a6081931ca84f062c273542383b2098412f86b7284550960ec8265284706441745421889e4aeaa09c3532825507e11c938d81564e32a0ec08d28371c043bd54198dc61dca299c1a70a654ffe1b493fea78748dc24390eaa73315ec1db4c07825a14140b74c03a52e046a5f0c54f0c612f4e1d083bc96bb051c573c7110ed527469e683908fab1f545e989d127864e6413d826f15ce301c5ae85d918061b542fb85a317c1505e84280af2025505636a92aea7e3068c0b447d58faa4fc2a09d3e704720dfc0bf818327c5504635893d2a7bb04849ee540f824e04a4015540d820612c29eec34927b9502e3db8794a813068c077933102d14f0e4e887d518064c845e9827b2786301aa03c67d06861a52a02c21d2631500e32286c0a8030f2c2e883faa7ff1a0c19b93fd8c161b029fdc1a527f31b5c1bf53f78dc61c829fad28708314fce3548264a7cb04ac9f253f1a642300a9f7c68706714fb60d1811aa7d7180431853e98dae4e5a9f3c2390d4a1aa419c818b27a54f9611c93e3a7a61ac419c53dd8cfa0c92299c6d50a651f1e29187c6a7b31b5c2fb47d5a7b21f5460186d5034e4f7495753e18d2a4f7e3e88766a7bb4f0c9ec53db81da039c0155369a6d205aa9ecc9d1180e1f5413d835917a54f5e36c88c6a7ab113c99a53cd8e521dea9e5c67f0796132a082c10505d14d1e36b88c6a59f1a2427448c783524f2a3eac7d51805231608082e68fab4f3436a851f268e231c46287d517a60d6c4e8826f16ba17649e981830bb24f4c0c8818b047209840ee85c70ab21a0c967860b06754f46341812f05260cea3ead34706ce0c3c3ea53cd980e4f3436c93d0a7a708e495353cd980e4f349e8cbd304f627429e7c6c709fe048c33d83cb0d2a4eec26553cda68e06b49e5c30f26054f2634a87138e261fba9e3c183032204529a3d34718054f162ba81eaa78710c45f053c1834e4aba9a3d34717c14efe09684e6a77b15fc1db53bb8ec61fb29dcc7090f654ede0d180ef02d54ed609b868909cd4ece192822f254d4ebe06c8114a75b040418b53ab8202045a9d0c1a70a614e562ec92a6a71b178c953537d8cfa1a529aec7a70eed4d560778114a68f4d1c573438186ce0e029a3c1ab275d4c7e2b087d2a63b0e8425847e18cf61f8298dc5d904c14c0606a861105354bc6007801b01e94bbe3e88698a56306ec95852eb86da4eaa973c04126394b3e1b6938c85230dac14842638372098a966c1b927594b0e1b59354a57b0db49a352b580624b9a939c1b725e126be0dc93948ff30da49d047f78a324df23fac033267d1fce1b6935c8fe309e44d747e986be4c7a3f3c1af2585038e01e80e28fc716d498d47e18a324c023eec18525691f5636a92ee8f9b00ec95e47bf8ac64b3a3dec1af25d51ee62af92cc846f06cc11b4235836608d2169c36305a5075e0d881d683a706c40e941d58362075216ac36305a90b3e1b182ce86430d8419041c5835e07120e0c1af038108ce0d98232838f06bc0e3428d836a0a321b9c35f06e51dbe01e9272898f146426344cb8a32132a1fdc51d07f5131628c84c48e331dbc38c476d8ede1db23b0c76f0ec11d5e3b7875682fb1efc0be47118f7e1c423ccc7bf0f311d8e3df87b8801b1d8c00647298ec61ca2380c7630e011bd63b186f48dff1ef437f47978f9a1e5a3a5c7dd0e951f463f487e68f6f1fa43db475b8fd21d6a3a4c7e90e911c763f9871c8dcf1fcc37347b58fe61ed23d4c7f30f511e4e3f987928eb31fcc3ac474f8fe61d3a3e5c7cb0fa11eee3e587ba8f631f2c3d8479f8faa1e7a3c6c7d50f191d063ea87408df71f5437d47af8fc61eba3cec7e30f391cfe3f1873e8a8b1f842a246dd8fc21b723d1c7e10f451a8e3fb86a28f871fe435147c18fea1a8a38ec7f10d4515163e085448e371f0c2a2417d8e3605f238cc71d02f91c5638c817c8dcf1c540be400d8dce0032370c6e100191b7636e800c863f0d8418f432386c20c8a192c3610649132628c84c8894b146c25243fd8a3a0ff293ac47f24e914d628f8534870306b41c053678a3e4d9a99ac52326694dae0dd936aa6c70e1c9b1530f8afe4c3a996c5b526594c361c2930ca62f184498b52ff870a4bfa97ac1a725e94afe0de92bea5f30d8497c5307870a4c1a97ec52125f94ace1b692b2818f0da4063426186da0982133c36d04cd1066292841889c3148427043e7870a0f9a1f0c38507c10f7e1c283dea52706f494944138a4a104a208c5250821105e292841685cb0dac17242e986d60ba2175c36b05d5116e1c3845a86770da419d433586d20cd2199c369066507b60dc81ec83d306e40f441ef837207ba14ac1bd05290a660de829888c70e1c231445d870e11720f3c1b903cd0ede1c183b68967148c25944b18a4612c2257c523095d0b9e1b582e6a523028c948429d837a0a7214bc1bd052d0a6e0de829a848b06ec12243b987060ee21dac38307690ec61c183b087670e0c1d943e3870a0f8a1f2c38507c911861c384608957148c25544ad8a4612b21bdc36706f50df61b3837c86f3)) (q (ReplayFast.packedGroup 6 0xa7c6fd8e3f06b604ec0b281610492397c6d98e3307ea00e41c78ea5a83616c2701c03f1d8635e415382ad05423b747d38f070492094494287270dfe1de470194e11af9380e1b4836706b604ec701816529c23bec7528dc707ea16c2701cdad1c0602bc036808aa9c33c4ca60c46507213c4e1b5836d0c6618d42a4831503d13c1e01f92ff1e0e3c646bf94e90722119423486330c0a3c4a7d3cedd007e4bfc1b483671e8a3cac7148da7009a53841c7835b02ca05847d383f51be93b761b5836d03e207a42a48edd1f5a08446d34edd86d20d9c1058f251c4653043194d79a9ea4bfc77094f11dba53f41088d78a9fb00fc9428ec98e4e1c843bc86e307222d3423286510c693b0e01f94f525fe185415782bb1d863b2476e94fb03e24a1439387210ef21b8c1c8861d169953ee1b58367297d53e64e881c4a9ef013403254f586d20dac1b694f3852e0a542a4801b03dd53c61b4836b1d92270c7a254ef80ee0912a76c06d011952a6a54838ea9d753841c754e98062539e02694e0a9cb0da41b694e38b8a020c12254e18ef6537e37a80648f7b00c415787bca7ef4fdc2c554dd8062536e9709284a6b300c49ac54d3832606141b5836d29a64d4aa6cc27b04e62dd2a6bc21b263153564f689b304e2283aa69c21f023553461b4836b13854b869708064a99f4b8494252c78ab6194c9ac43f787ee4b1aa64ccb3083e281297fc36b06da3bde2bf805d03dd3a7674e8ef71f3a19547cb4ef78cb2195c7d64e9d9dee3bfc3298f029d2f167c3364e93803207ba744c5bb25fd39f61ff87c49ceb27440e34e718ad20e62717c4cd25fd380603780909b7318143164d7386d20dac06a861105392f1e2dd85c88e8f000c00282370e8e0a3223cc4791c0238bc1278db9005e35ca23cc47929852f065e8826f16b5270e30382968df30d045e3447988f23a741b58369288239d47008e2f06da0d9c37c8e71049a39f4155831b177a2d3c13789c28df338041238e2e8b6301b404844799c0238bc23c824f1b7216c41fa8e93091e18d4319854f0b92168435686bb062a19d22d8ce011c5e093c6dc82471ce201b42d8808d015e35ca2d8ce011c5e0dac1b494411cea1bdc37c929f0dc63a2473e8247049e39c46dc831b268614e429e85b11d2e0da41b38c5317820d346184e979c0238bc1278db908f207c41fa8e93091e18d42e486510bca16842c48e969d1b058c03c80989d1338041268e2e9d071bec3914e0188f207c46b980311c021c9c2b292849c0335cc0188e8d0ef215941c8838f08ca11fc234847708fa38047448e931d3a032c3029363099a3a0c1f68db9297b058c93b4a718c0a18ca532ca6514c60d0c53854bb8ca61f52a5bc569009a0e7a73cc03b15d52d362b4934a95d71b940e2447986d20daca5e8e2f08f239d414b92ed2882181c7448e010fce3a72561c7cb0e4911e6a5e8e2f296e11e41b5836d06ce2d341508e79062e35cc01894bb15d62b0ca649284969b0dac23c8367176a2b541b68b4ca9970da41b5829500264a8aa5fd4b9062d52dea5e85651c5d2d361348b4c8c4b0364a614479a97a38bc6b9820906d60da40c28367298e064c08a94411cea52fc6b994cb1d2e19a474e85fd297a38bc2b180311d1a1944a5b8ad715b2071439287cb0c4e189423c83431d2639f4a66c16506b5532ea5e8e2f00620d9ca5b836d04221ef456c8ac129931c9c379826f00d1531e0c98185023553163029362a987064c0c28114a97f52dc1b583670faa0c5c73c82f705f22b62a5cc6ad0d7619b2a5bd4b9296e39d41b58367297a38bc15082ad054e39e47008e7d062e35cca5d94bea98303bc1ad54bf86d21ab41b3835b02ca4e8457f54bd8326061498c8114a96f0da41b594b6a97708441578e970cd23a72a5cc36906d60a1c73a94b7852e0a54a208607002638049518e9d058a38baa0ac42f282952d61a687e8a9670d8433e871ca96352c45e48343177d52c61a3834d185d52be1a180fb0c760a1c17782d10fd252b63a78764a957299c5f18349177d52a69e69284a94f06ec0dc8260a7fb183c9fe54a58c720a1c17982cea9470bf430c9204a85700ac9c4942aa94302240ce8146a93f4a9c132823d03ba1562a4ec1ab020614c435384b0a937060c39854998b7a1722a4bc18909d123865de88e114ea30f61a88c3c91c3068c247833d11be2384998811502d24dbc04b9296a92b06a41bc5493806208342b182bb2923019497081c4a91f012c0198065262a0e32a46c1370d121392a45c6d10ce1522628494878da24e82a42c1210cfa0c8aa41c6d1086a4abaa40c35906fd0b4e31d80fb05a551ee188947aa8ff1d4c3ae53c989fe4f22a3ec565072151ee3699302a7930d249e45479a8f2085c104913ca8f3403c1058fd4a8ef4a642585475821a12ca069c6370cb9033e06980cf033551ce22a8510a8e3069c284852ea8df0da4095819aa8db04ac19c546b8d061a1c2ac54698bc602ac20b543781f650daa33d441054951963ad8766a8c70bbc4f05461824613c4992545f814e078c132545d81d203c4015545b889e12baa2cc24b0671075e02581d6a8af09449db54398bc650e2a2ac3052525514e36c853082db03bc0b6545186b24c82a27c67b0d295136a168144a8970d4c99054498d5e4afc1735447850e4be2a22d08f288702bc80d54418192) (ReplayFast.packedGroup 6 0x36da6d6c58b1b5a018aa85cdd3271636f2a84c5210a4a541e2dd83deaa0b147c290850aaa0715742918525169a374c9c58dbd0ad61632a80c689026e0ce2a7fc537072153f60d48313260553c60dc81b704494ef602e93bca9df1b3c33a54e986120ba2a70d4190b15534e02981d4a99715d47294f0780de0fbc7834fc99f920abc1588fc49f933f241628fd28f2317c42e485470b7216dc3318d948dfb1c1437e473b8b6a01b41e987910e761c043948235011a09ac9425475887a13aca3a54938ca612da214c0b5085151d627084c307de33ba97fc4c319dd4b4621685c89f5b16ec1f14fa78b8a0f92789c50b025a145273ac50b0a2a39ae09684e89cbf15a4026839c9ca70b5c0f641d78ad6075a721c2d7053138de08184ac9bd31934a3a4ddd80320f8a6eac03f038d370e11f8133066511d606182a7051a11d40e34bb983aa0a043a0872e93a3159401f8dc317720a9c6e58e331bd227446f14dbf8aca00fc94249d193a2159401f8aeb053d274623b89d097732ee42328dfa97eb00fc73a4bb99b7e372c7198de917ea37545dc84771bc52fd66f486b5031a0f2427394c51bba11bc5fa4e3386d20d9ca664dbf8aca00fc0e3871f0e4e1d0c3bc8dbf1bf6378c2348a711bb9384e26693629bf700fc2b28e749bdf00fca3e4dbf88ca123424783931bba37a42ff80c307d60a3418d8dd48e5b0d2431444758e861c7a145c4750e3e071429d853705161cb40e94475a5361d0c23a4bb98aca00fc5dc428981860a225dcc1c703a21c7a144c5ff0899074614f81b106d20dac1b68bb917862d5c14481d09b5b09cc0ea47df8eda1f7a5b6c29d1c6e36cc6d68b6d1bf638fc154829f06d20db47898e331acb0c6c6df4b6d853a36cc6d68e3f1c6e37bc5b6831b1e2638ca5b6ce3f055639ac72c8d6506d21ab40c28b6d091e14c40778c6106d20d9c1a6835114e92db61b4836d06ce2db4619826f13cd3596020846508d211dc7298e5f019635926f7c3691b5a38fc14e8e371b663c4c719831b053e0db46dfc257169d2fd62618bf49b5b09446d94d6582c603d2383c6e90ef511d60e9853f05150a7614e84750e0e36ca4e1c1fb1f4d1c1e1b4836b052a510414b80210c0e09441b4854f06da09147198e6b1bf60a7c71f82c304ae0da41b68367169e2d441a18b5e88eb534414e8475046235cc14f8247049e37746df84710e0e371ca6581f1044235946f7804b0fea15ac12b87710e4b4a6c0ea4707849a36b415e82471b7e0a7c1b683671b96095c1b88b5088eb39ac1278df4853b1594118829d1f5a08c414e8dad1ae6377401f86e508e90a76709829f1386194414e872503e61c1a392c2bf29a2094479547079ae64bfc7218e78853b00fc1b4836b090e0b1437281c50e4e1c9438387cb0c4e17e414e80b925a252e2575c1f32509270e6b989c308e6121ca688f8a938700fca4986e513860b140e287270e0e2bac09d80e495d70da41b594b90529270e372803f1c86270c57554b98026008404c49c386d20dac15c89c2a9270dac1b39493062e390ca68803f053e07c46d3804b250a0a7c0d8836906d61c7c39386dd0e0e01ac06e813b052a004c04c549386d60d9c18b82c5007e07c4a7c4e139ae6384ca688e2908e200fc14f81f32923274494252ff88fe11cc7bc4e438172390a7d6d4d11be9270e4e18f0288eb0b1423a81c48dcb07cc14f447588ea02f4372423186d20daca2041d183a208c42a24fa784ae0dc413e4f9784ae09fa7c2c04b00c93d1632a86269e830e443bd87290f713c4e1b4836d0b7a53ba783c4c307a53b762b48edc9df7018c3e4858a9dbb179c2c54dd59b7e53946ea4ec98ad2162a752c60526b511e60e293cd071d0a7e23c94d3053d390e05e836906d635cc14e86071f15388e0198391262a018a6d0c2530b7a09126cac5f10b4d0a7e23c829f1b2a086ca634d9583720dac1b681ca9b0b4a7c11b429f853e15742b28e64853f0a7c23c4d798a8e17226bbc62d177f153c2e4462584f609cc5bb42a38b764c1a14fc29f0d5a1aec3128bbf1aee19d40c98185054604526bbc29f0faa3994a7a8e371aee37ec1518e3b0cb239626bbc0bb2652119423986310c0a394a5dfce651cd652e43ea86531cb1189614f92ff0d5a1aec3128bbf1e823d1433692ff0faa194c79b4bbf86d60db41b38bbf1f5a52e46bb81f103ce0c5c0248da129263bfa6bbc03f038a1c9c3bc839108fa3e5a5dfc6ad0d762efc336803f06d60d9c3ea831703e2071439386f329ee369c3298d94977f1ab435d866f1d3a1f52312c625053e4bfc5df8d771af2388c0c986bb09620f0c7cb8bdb093e3b0c7c24d79809a00fc10894909aef00fc14f92ff1e8208440e287270ef21fd423294e106d60db4319822d0a9207a25dfd2ff1b42361430a8d7925fe0da41b5836d1c8607c476e81e703d200642a38245078635dc18d8bbe9c8700fc76481c49c07153c317429fa9ea380c71b8d6d00660a7c73582b1055637ec71f836906ce0d6c09d816502c2092472f8db31c6612041fa8ea507210a7e97f8e031c8653d471b829f1c7635b40268033036a0da41b382a31bf602ec1548e3f06b604ec12482511c6636cc03680af0dba1bdc0454ec38c0a032c246935a8547396497f8e431ada01340198e650ad253847898771091a1b7c729849f073d0a7e1b483670546))) (q (q (ReplayFast.packedGroup 6 0x4d2a144c55d1c9638e472081b50a8a16d41248e348283003423385230a423d747d5855b02820a24232839707da0e4c3b986e308863e0c1c393171db63e542fe865326961f4c0f882af24e6398a221c00d25b60a221e9c51f0a4a0f462c585e5086d0a261448397805e367a144cfab2a263e0c2fd84670ab63d74037828908e20fb429185210a4a33b46778ce1072611141e683970ee10a260d781b31cc6091c75d41418a4614942b585691d2a4e2c79f400d801a0a240a083d2872f1df41cb83d087a70fb401c84670aba4d847c1806f0a461484292844b19da33bc670892f0726110c22283cd0ee20e5e36e854500920e5c1e9444ba6c23e0c2348f9482830a24359844b02824d8423b8f7c82830fbc0a0444b88de51d2144d3611ea23d741fa846f0283147c678400d88ce11940068e211c1e0fbc037855d0072546c3bd87010e5202440a08e09049a1ee46ff41c389860a2205fc6e30b0d00362338465091a02fc3a4806d0366070c7ca8f831eba16d42ae803907da0e4c3b8877b253e1e8c3e68da51db6030c2ff844b001a151424f804907a7159c3358f3e8387119c232848d017e1d2403681b3010e063c0cc80850d661aac35c8dd51ea23d5c2ae803907ea0e4c3b8877b0f461ca46f085431be63b343038da5067209343178e4b0cea070c17681f907a537ce2468f511eae1194061844b001a127c0248f310cd60e0c2a6945c9bc31e8c94f806d03661f346d28ecd018617fc225800d0a8a127c02485670cd63cc26eac5b507de157401c83930ee21dec94f877d0e523c1c3e68da51da237543dc8e569bab093478b831b265936963038d5f81920a6a3e6c31926851d263598523031e14947578eb51d723aec2ae803909862adc3b887730efa1e8c3718f07051214f42a18ea3088e181c064829b093e0ce4755824d0c5e4e2c71a86511ce61cee0fc934a817f12342328467017e091c7318e571c96157401c83f52a36130c03787710ef61e8c38082891c72181c064829b064e3904226c141012102fe233824908ca123401b855f072200dc2af87710ef61df43d187010e523754942820f03f2084422683ed00de02443a48f231e2e130c05f444d9e1a0a9c1e940bf8c2a0a2405f83d39d0e3bbc76680c185ae4a3205fc28907da01bc1e7809107a602342a1819d013e113405f80c10e761d260a08d9e8e77145c6af82c90e921c5a381c5651ba90e76029856d0739121609d851088cf3e6c0ca8187022a121423384650e0637cca848f611bc2148c292848f091a3e941278f8907d639a424f8f432716523c74d44858e0637cc28f8521090a3e947c28faf0ac2119c23287031be6148c2908e270e761f341c393171dbe02ec99447cd892e119a39dc2c52a31121627584670e0637cca848f610a3e0fac1278e6917ce3ebc1578edf2a3a1242233c5230a42119c7c48387262e544c22e93611dbe389c05c8faf056254147d284850ac24ca2233d5091ec2147c29095051f4a130c7cd84671a791c0ea848f610a421c0c39d8fa507de1f349b08f89098611bc67747cd807254247b0873b1f4a0fbc291852108ca1f347c48387262e123476f8e27017604fc06e870518c31ddc1c647cd8e76119401c95091ec23e941f78de1032a148c35c852509861f347cd849f1e864e2c1c687710f460a2476f928d0c0e0ba4186862e8f9b10f4249473ba99e1cde28f8521091e142a381d5091ec201bc7d787031f4a533c39b95131f121f3423880390ac22adc3b8873b1f352ade1f683928f9b544c7c48de10882111428f85211a791cdea678faf2a123d840378de108ca122c7c48f9b07da00e42b083930ee21cec22287368e7714942918de1093e3d0c9c58e9b03621b740258da48e071c0c75e80392a123d841f78faf00de1584240951b0ef61c04048814104923ca239bc51f0a423402381d5091ec23ebc55b81b32a123d8439b87030e461f34713824d0e7600dc7344ab7845e13ac7d780870d66147c0c3818f0a423ca419c816f02821a346308ab70636130c76f951d1f111cee1f79529049a3e2473484c30ac61cea3e6c035027e121407287cd058639a41268f288e6f16d41f7806f0a46148439b86fb0f1a4cb47838f89070e4c5c76f831b1e5254a47138035258954a62918521070e4c5c76f9513049a119473480390ac20abca93c393279a37522e2c5210a4a020c2e283e6aa4b181c14d552381b2533aa90c51f0a421442a8fd3df0d21547629185212a1d523ea478da4aa370fd41c9548f83ee523aa8cc24f1cd154560ca81870235543625c94e78f5e1dca6f0c51f0a4614842928d1d1a8a378467d54cf832a061c08a4f8582c614426f0c3cb2a123d826e2c02f015e36c6a67806881c3148c2928df30aba379c0708db11b8a37841c8877b0dea35a4a738dd327163e146de550384ae07526f0c0331ad1371623284692a2637826d8cdf303e24c64a8647098196118a070cde71be61aac35c8db101c237e433686530faa0b0c162951b1b9d03866d88df31bce11fc0708651007a15741c887730dc6540c10b8d6881c336c401e855d1bce11fc1c8877b0e1236c4a8a80e12a32373c31786071b8a0ab4a8dc24d1b6d54666d882a91b8a545e303862eaa2b148c29080b9017a02ec6f08dc50c22118aa89c5230a4254429b0c60526c15446065845caa1f0e1c98b550d8416) (ReplayFast.packedGroup 6 0x2b8636994fc95bf047c0c593b28f0b0b141588e388e8f4c347ab46e984364a8a2c6c0010721110e9d7800c83a71e1439341af835e070c2c186e88387148c2928442835f1ef42c383cd0062157c2c1858d0cd6070c16282bb0a8206bc0e9458d8f7a161c1e682110abe06d439086e30e8e16323dec58301c3548c07047478ca60e7238dc0c901e91ba60ca8187275e1f2a0dac195030e046c0ca8187275e160c0da45418a4614942a0466b842207122b4c1630a191506765938b1ced0f3629185251b0e4e2c6ba41d38a461494775938b1cf5070e10887bc836b06bc07094cf0f96003423385210ace150429b856b0ad2074c2c381b51d120f340e18e811cee19ac024820b1aea00c43de871f0e4e1de41258e7300e21b740618e8b2982544a0e1c4670a4614949c5824b0ad23b2c15785211d120f3429f853d1d5601c41288f09063608dc3a3929f0e3e1efa0dac5230a4a542a0d7c00d08ce148c29281af0ad615a4a858467035e15ac07085690b0e159c0e194cf049609442af86b3031e0ce4a2082d71d0239fc33582c10092082c6ba81c100624b820d7c4670386533c070800d036a37e40d78ea103f2157c6d580310bf3012ca6d45458e424a120d7c5211d123d94233855f035e073416b824b0b0e4a4c76085f90b6a15146d586eb042200c4a7b41b58386038435586b9036a19b4a6782d728821494291938b0d66063c374833904a200342338d690e36374a374d4cf05ae510429285232716003423383270496374c374871b842200c49638de6836b070c07087cb001a119c35586b90cda1c6c0da4737a5361baa374cd990dd2360a38dc24b0e3506d62af8dbd1bce35a40fc865303691c6e0cc86bd04ce119c2908e8904a2082c113871b15be0b0439b4adf9d523c7412b865315a11cde290852515ba1f545708adf0ca60f2c7ab471b9cfe3a44374c2c12975111601f94f88387533ca8e80e10f9600342338db71cde395c2ad85fb0385074e29185250889070e2908e891c961acc0c7825104960ce471a9441036616d416582d71c6215ac0ff82570e361ba40e940e1a99e1f2c00684670d66063c2908bb901c2395c6db8e890e6e392c731855d07d611bc1c587710f46070c71c8da504a25162070d4cf08ce038439b803f17723e0c2af8f9508d23d02070c4670abe533c00680e1186200fc2378f409863148474484eb08ce157c5dc8c31007e0e3c3bd87291772119c3a48d92836b00c40da4d3f8dea1e1a681c46f07d64bfa618cf8307d63d425dcc48d2a251f4e10584668f97003412780e0801b542400647b989124d823cdc2571771162602592b4801b00342c4950508ce119401b855f07221dec3948629806e1ee22c4c039001a533c69f85890a3e149431483f307da1cb621b8f4c8c5318a4233855b0c46395c725847100de1e6c1c987d31ca118a6233855b0d7a1acc0cc86ab030e063c126824706fe4a9c19c872d0f960e4c314877b0e021e6c04680b51e211f2e311847108fa3df2314c4670ab6188c1c9877b0eee1c043e5808d0c5202d42fd879b1ed11cb6037806d1d5d18a604680910e5a18a41a78c3904e62da2314c72d0c520d2c618472d868a1cb22c4c00d0bca34fca6784671a060fb472580450c463d4423883cd0ab63d5c951865303e21624a0c83909a0700342338d3f0ab6350472582471d5e01b46814d41801a119c69f855b00de340a69fd4cf001a119c39b8f6500de15741f68d038a3e1484285851108ca04ec497c393283602423e9c0b5283902fe05f87728f9b15ac025820503a91e6e28f8525086d1d262af92d48e13157c942468d8eee1ec425e450f82ca147c290848f0a1d188e2459512888b15ac2b484439c624e2c72343f98c0e0f4a1f7c3ed071d0f4e24786328283506c1c7400d801a05047108e0f07de38b423386ab0a3e1ae470e866d0ca6341a1e6c5230a4a15ac2b48e8727163cc2144c79b07f506d6025935682831ae400686ab0cda0504233851f0a4a157401c86232a361dc43b986df0dc606d41448653079a15ac6cc820500960f4c71180b108663dba1e9c4670aba0f4c1e343cd88ce148c2928e9127160f0c1ce8f571b32397c1fc8f6f072f147c2928432851300e42ae86232a361dcc371839705110e7629185251d224e2c79d41b588ce06d42b585690b0d06d62338fa100721574311951b0ee21df47b284430ee61b8c3bd86f50dbe1ae4355866d0a46148414486591e0a1a3422285490e120e1c98b8ee5036a15141ce8ea129ae39bc6d5821129ed0e761ca851f0a420e741e683c319991c2694d84670b0e3d2433580491b5608146d6468d8a3e14842488f8f098634f2311c48108ee3e821cbc55d0a3e14fc2b585690b0e188c24083968c4700e429185210a4a0e1c98b951308ca546c3bb87cb0c46189c346870927163c24765824d055e391a384ce7f1cee09341578e308b0f148c2928ea127163d22144c3f500721574291852105123d947d084772a361dc43be84430b0e0e1c98b8ee5036a1514681851f0a4a0f3469745878a4212447c784c31a7d111629185210e11110e29185210a8617e478387091f1d0a2601c855d0a3e1204a8d87710eee1f2c144839789223502144c4810aba148c2908387262e032c23185f90c46189c3468397051206bc15785451d9a3b1c2da82491d450e5e02292a303e2)) (q (ReplayFast.packedGroup 6 0x3fe412b8feea0bf417c12b9064ab0b402c0579078ab070d1c53b5581971609bc50252dd801e4b72abfcb8d04de31c2a7ec6b10d6e53f2abec287289955ee3628c96a8a71afc35e80cd28a555e611f80848d9b1b341b955778d960dcaabad1e3054e458a8e9d14323a60abc9165573a1120fb4910445588aa13a2ab8c6070531115627384550a29558602692e580624b928c8c0592ac130e6026804b232129be5378c38aadf15dc1d84c3999362a1c1a48c38a8ef47dc87182b123890a460ef8290a68354f4a3b4a7d867e0d2c1a68a7ca4b3517408a524785fa30727cac6cb0d9a336a681d24724b2340c92d4bc598d631cc25a8c6897774d042bb83c295cf13fc27b8d00957b18dc5dd4a79869a3e520a1c19f06965564573814294df29e45378341178929e61a5833f14f1298655e827106960d345304abd86960d3455e556b8d7e1ac435e86a92ad5558635f86b10d7a1aa4ab0556d8b7e0f8aab5c22d044e0c24ab055698d7e1af4ab3c07500e6066a194c0d106520a52ab2c0570769558e1439436aac34d7c0f7555f8bae10caaaec4930936181431747178fa21c5aaadd47f063d1c4e33d84f702461c4a973c1210c3a036c6ea92e7028555162839544a9831aa435b8e96a2233fb41049110a95352a410b94c0aab3067c1a58372aaaf06e40db8222aaab115c309555384123fbaaa4c51d1e8219fcaa44713828a1c4c9a75551830212ba084c2e705ca04240f5554f88a212baa74c4fd29d155360dc81bd05c9552e98092baaa931edc3e0544d9e520d24090944c8adf15bc2d35533874254ca6e9c5df1ba5197636286170cb9551e0d6947aaa8b114c74a554381b60224822553b862a54eaaa0d53d0ab154fe9c583c4aa7b0e1c1c184aa821b043417592bb284b06f41c386110ab11f76181942503b21f72a9dc6a90d6e389e2d286748297389c0a5512d856244b2a9cc67f024a1322a54d4a9298154de1428612aa6b114499a553388a212aa76fc55908a24aea734ce691dbd54c60d58534aa5f0c240f7552d862a53baa95c5eb255d54a630b8692aa4f02b40cd551b8c3a186459c50c78962431c255551999be330c30e8be2aa27343c30e8beaaa173d04a05d40b1e9153f62748189096553e633d812329d31a4ca70c7130289536e1e5921ca9a718843ea54c58fa21e52a60cfdb041640c2a5dc20b03e63fcaa54c20922d1527e10b81fd0412445aa2cc6c50c2e5162a47c021003602b2a42c1651c6952060d68534a8f30434175513188360f1a252c0fb0949389e10b82091c4e44c48b84e359c6a458c86082b122514bfe02694b71a7e018a0a5c14b25fd44c615882c5226151d60bf84e4a18f041c2305027a04e085c1058fd88ddb062417546e180c61bb43705027a2c2082481347d98fa21f62713ce27218d516627c8698a8a703440cd52efa5de1d9a6d8c0311b61513e09b812f08c1437e86f9284a87f00c43a4804d25c51c96392871ea85700fca5450dfa1be1c7aa0dc56d29a5151639f8544a833067c1a787e89f9300dca768e83250905d6091942f289d052e0df8fc91f9e0ab48024149829205d40a5403b80764a12a00c41b255d4f963f28690a797122ca5e53b3a7164c4412f53af93aa0bcc4e253a980b207b29b0d361201e07fc7f35361842e07f48c15357842607ec7e853558a0635029a5c13706754d0e02e81eaa6533f440ff8fdea62f4c5403442dd80b20b72889cfdb03fa444a395c2170ad61f34395858aa5ff3f247f052e78e961c3a970c2871d454b6e35486b70ce94b56956819aa53b413c0578fd883ab4a740ea42dd85ba07b2169c7690ea60b4a963c435258b06ac95752b589124cd21cfc7710dbe0e7a939c0b71c45469e85b80af2071437e94f87e28f931f2403150a3819e118a7d7c6a90d6e19b2049c1d91e61023e0498003011d3e960198063262a4c4a7cdd1a703fa40e27cac61905fa47da7c4c03300961f3439b80629f0b53841c74dad80961dc43bd877325361bd43718dac9f07049c06b45ff83724b9a23ac5ff08e93df6a53942a9e8b4d14a4f42918aaa0a424e8c55b1e890a7614e89d0889b01b42264f698aba11127b2c03907dd37161048dc49ec311f476d4e778ade39da6fcc0d11bf12ee62b28bb88cd7157c3354ab780722ada7a8c55d27513d2605094009e870d5c9f24f41824a4f2a0e5c1b703953bfe2b28efe9e7f12245384f3b8dae4c0a0efc10903bd1d26018874883af08140eb4f31820253a2794c3492909301e0d38c069e4706ac98447e383661f8a788c0d90f953c1e24694c49dff00fc1c74eef8aba4c4a775c56509062ee276fd479040e08547ef4edb8ac20e42766c4cd07c93b060228ebd82ca03d275ac0c501e93abe326943e9d5715bc2b886c09d530694a404e9b8a0e3a6a751c63905a13a861ab82392a013a6e2278e95825a1392745c1a70a5d3a1e0d193549cf71adc358861326f139de2db85589ce715dc1da42e980ae066a0efc1df05d139a610994789ca3394405b80b51f79394681180af214538d671a82ad058a478a71ad0fb055e4362713ce2723d60b1486f4e27855e0ab48844e21853e07e40fa8efe9c1f4d7c93e81ec9bf3063c0c68df3a7fa0a6a6f0c51b1a9d375614382c89ba7176c2ac4dbd8d621cc26b4c09f084217341fe4d41835a514a618c08109aa0f925dcc03f2a4d) (ReplayFast.packedGroup 6 0x52ee0d594b38da24abaa51c5a11cf31b3c2fb40e58aca11cc05e8e7881bf039400280dea93f2fe45e6827b139550962a385b90cc616a2928c18325652bde1c1925094932924588834915ed3d962ae8f64a79b1914aa74f6180663d82335c0310cd54d0e3409544a6531914a9a52b18afe4d0a816c18525610a2628e8288977727cc5dd4c1da05a335a17ad32905ea0be41808c0885eb307417a8c729ce7101473952518aee1562857d0af07da4942816d02d19794eee87e847f08d2440299dc18909c942661f59098a66713d469e44798aca00fc23c504fa09e0fa48264fc59f8a41225d0c26904ee2e8257ec12302422bf22bcc57903d14ca65828b2105ee2bb298bc55f1b614be61f6942aa5df2c2c57882f71685038e0718fdca5c711b423d92669fa70c6c23a4fc587da4502071cfe11f623f140718fd2a447095c7c45191a93e52ec99451218fc6448288bcacb161209c459a4fd18ac245c20fcc703279a3bfa0fad11703ea3f7c7e882031fa907d60fc820f03ea3fca0fcc1f9201d445e8c882190402083488b5191a322442c102913ca32308440fb9182a1ff15e40f541f983f23f9a854c033263d3e261028f88838b07dc0e25075a0ea40647eb81f91fd141d683a9149040a443283ac1f704224632816c4b5198d0716025803125c60712798c46908fa40b2649d31300664c5a5c0c6111701318e66d82f718353116091812118892ece067845c974f11c487f4b9f8aca50aa55fc639059d29ee1f883e9244527ce1c183c28d7f0e0c1df4695847204ac1ab833888ab13cc5d343fb8cfa04841e4d4e10d290d860658612868304c422a429185220d0c1a78a7a85232afc1a08c6283bf2f241378b52813b02740d586a92a564eba04ec5b70d52231c0ef86b720ea17542eb85e90bd60d844f98309118a5534142942507f6297cac3957b0d7e02749bc8607051e0a44abf8619079202d405b8fc287931864a518c81186e19f41a383c927c9297e0e4822c93e70d8483a86a9118e077c1fd89f32afe0bccab549f38bae1aa446385cb2b0e5634abd86bf2afe55ac9bc86190c7227cc640851d14be2ecc61b4a5f8bae1aa44638c8118ee107c2f58c93150a0674aa48351011227e40ba90a90492324409b933293e71aa4463957f0d7e175c2e5826f034252d45cf8b950eca14745b394b314be324c5b7498b88a614521b0d0750bd617a42eb85d50b6e1adc502836106123cc44629425257654fa1b0c3fb20ea175c35488c70b9627044e6957b1476286c4f98a0d13ba18641a6851d16ce262c649836113d12d9e1a68b672ab1324e0d185e90d620d5c095946d048e464411643fb8d52231c64943c98d62172c3ac879325f20fec1e48c90a5131d2c6ea43c9879204d42744ea3aa6a55025d9c34706c319f41b04a618532155494b49dfa0fe02bc80847c3831206440429296880316fc20083de8ec32754530835113bd1d5e0d5830925110d861b0863905e60a1c3e187570ec205e67518179064527565d9827b13a9421606c8118a0eb1aa44638b7a9e8314149d04ba78d920d0c7a093bb26f92d9e27f92ee96c34cec83a80af201127e6044841f210926b60dd81b704a51f064fc835113891d6e14387c10eb63ca235fcc9704de2eba2b7cb611359077e0ef8b6703461afc2b785eb049e14cc11681532321077e5b381a3012a025c35488c70d7e175c2b786b10b96324cac3958d03be17ac128824b049e51b41169191024e04b40158ba72b12089c02e83c083bf0404184956903bd2a2e1a283471515564628293beab1f0d341a38c3aab1b20ac480826f1135562e1438c5eab0f20b444e826f12052e9eabd89f3143628ec50689dd146a27a41af8ba6aaff2f3c1378b58aaf71b2cabd409d813e02745cf556b981609bc5b2471386a21c4aaa4cc7709fe325a5d3c63909e6552240ac41f1a591afe2b786a9118e20545bd8b67012a025c3548ba70d7e06dc94b40d38c321b140d082fd296a1f7c0694ba783562e9c9b35463857e43ea312c625190e09bc5d0527b93de289413889b498232f541798c10986b19ec61a5191861217548c882268d7f068c04b86bf0d7a55ac113801f01fe015493d8114a747093c1164bb393aa09bc5d949bf937e27e25b3c56f049e4b74ab54b6196c209ec5b341df8d6e077c46280ad28a600aa8c8c6bf0d7a46449d181ee8adf15bc2d193af8b6e172264dc62f14f130360809390970303542304b6196c230322b7c5e90add27064e093af13ed27065c082fd05ee27025c0d4630fa929664e38a791415277e543827314b1275664d8273170126b64ea89ad13bd2d861398b60931b186430e8a28930b26341a6834f130926364c6834b13a549e6417827110252d9e1378b66935b09c44d64c8f991e26aa5e0cbc104f609cc5a84c8f939e09c44e24a3f972e09bc63c49bf937e09c451f4ba782c604525bcc42b258928beac3957e93e327ac93c8a06936f28bc4f889b6945f28bc139826f191d28be5bc827b174d27c64f88271145d5626637826f1715324e51c8bad04de32525bdd58916f6324c1378baa96f709ec5bd5589ab1628da93cc27113612dfeac48b7f193209bc5d84b7fa4f22dfaac4d58914792dee1398b7aab1726e413889f2ab1349e44fb55338d6e54cc6e9558784f609cc5b950658196124282fc015004602627fcd05f015e)))) (q (q (q (ReplayFast.packedGroup 6 0x146408e8c7f0a6a349c13d8a18a6db4db495786a9270615242a3851d0a32146c68d8463074600841f28410a6db147428c851b0302060c9b68d1b0746177c20b55a59aae569c20d811d0a32569428e8519196231b450185d70e623e9c137938d17115696ad28cceab4f106c0c192af2a671b5428c95332b4b328c2118a02aa6714646674d578a32333428c896b0a3a349428d8d45070e106cad68d571a7a54cc20895a3882e01f493dc5bb07c9355e28c841b017a340493d8d57084628d293dc51d0a32349428d8d450bae49ec6ac861d17fd524e20884130d6e50c60c884b2a84f28b42118cfaa59f104420986b1284d3c5627084e30d6250c2715c137259d33a628e851b19d134ee1f48f5e944328842118d3a9bfb33f467f861719d90f5628e851907a93486a7e84108d031a04342855899d71b3c83685f699d3344469086171a452fd62b08e2a97a7146c6634a339466185c518479d81020f923c5c6b7081212ca3bac5710c8a1562212cceb0c2e33a21eacd290c2e34aa1e7c6531a310e2e2dd8558800702f42ad800307aa0e2c1f983f1079e093c03c84250eea121c2ad800307aa093c03c84250eea11f42dd8f9325b2568a3bac251049e1e2c73087751e411e2e12785bb1c5e3c5472a877585822fd2212c55b1c5600b401f803d1cc24b5c6fe43cf80060f5420d8deb079e377c23884270f4a1ebca498de4879f156c2c184cd1bca11f4ad28bd3007a122c6d7438b817a000c1ea85bb0ab6569c1e7803f00720e2c1278de48717156c28e8db50bce10943ce8773071656a42388e2f1ca90f3e05e855b0a3a0f3a001c55b0a3a0fa400183cf871e1dd43b9400387d2147428c8003079e1e2c3bac5e70f3a1092214c0392b3e1e241c743d58ab610a46eb83f300720f543ba838e8853156c1278e49007e56947aa43d58a3a179c21440718a3a146403885b507a956b628e85190a3635141d08d248017002c04555ab8da2552aa49c51b2925569628d847d0ca656941c855a99dfe0e2c2408e60ab4f146c23e865307165696a7384b69e2b09447858e2f1e29567e28e85192b3d568e7068e2f1c294d7623e84811f252f4e28e85190a3632ec6898bd31a6d3e7e24593629c27122c7094e2b88e238aa7c6d35d072138ae1c8935d084f146428d85fb088d02f67cf84271c56146428d803d07e60fc41f48df71f523d8c2dd8e2f1f1a02f423984490f4e1ddc1c885651cdb093c73655a1897201343d686df073511b628d846d09723cb43d187ac9ce3147428d8e709f3f3e7c2138e2b0a3611fca86876eab3f01bc1e74fd3a6ba3cb628c851b017a1122771c6d50a593a7e32093348f4301341cd44278a3a146c3d08e6d0aca36a42138f47009a0e6c36f877126260fcc1f883e91bee3ea47b18e8d80823a32213c7a11cda36a474f80b7084d3a7e3d08e6d1b52567c74f805d070606e401f856507e60fc41f48df71f523d8c02080791d1200ac2668251049603247c68f2d1d7e3f4c77144278a3a3bfc3ba84268f431e841278df68f4336a401c83f30a3a02c421387a10e02091ca768ebeab3f159405b8588a6930c6c12b9348ab3b11bc5dc4aeb8aca2baaacdc02f00c5565e3689366aa332efc31754c9a9923292a69c36b0c861b02a51c5c70ab1526e2ec94a29f4f020c7d353dd80ba4f72a16d49b0a5d49f60d5852ea0db164c2ac4e0fa4fa07ba13fc6d7118e09fa141d055055e41b213fc5d90dae565c2fb8381264210c4141827f035a147c1b3941304920984953818b014e0c4c1828e0f03da4c9c9aa915aa7bb15fc1da52d58c9212c292bd3fd052d470e0f682df0d81469e09093dd285a52828add5190e7e2f6430c8cc0a24344844ae89810c3a232a890c73f12b6186445d50b7a5aa4aca67ac0a703d91cfe30b94d28e6b048ca5046098c1a182436046298c8a1b0430684b28a8b33dc5f2861919e90a0e1b386d70a3e1764acc83810c5e18cc3308d410d82140c2dc94130d1509fe99085d904aa1b5c2f2836f2b2e17dc217824d1eca0944314827f216e082c2af803f0a8909fe36b82552b2e17642fb842f264209347b2862904a217941b7827f24ae179412a827f0492470c3f187350e7e469c1414629a64209448b8915b20ae18a49904f659f5a1f1405192a68c533d943b8929f0492448213fc62904161c8c3a0827e8a8b151413f479f8aea07b23bac79f0ee9566630186010d81565e2f8811cab2b09241305593843e4deaa32c6690c6903ce07580f3271149664b1896124b10c86a328320ab1b18fc31e8558844b0764a11824704495626628827913c9561e9038471242155a618692c2aa971904336527b8c823bc61d0931d0322105a6e3c42f0bae1b542fb4b0d87b21062567c02307c901a677883f31b8d019e32084b0800301a4000806684e309c456789a504de2c32312c62524f5546e2bd86c0991f546cab44bc1a962552a517d33102d527c651789f0958b2f046474271958a09ec138898e958b2b141398996aadf4ef413285e32add55ee3688530aad703b4073836d2712066c09493daaad31f5459b86211695559658789a704f62d1aaa7c309251530ce1a3834d18653a0e74185b0aa9731d419f8c4aaa9313bc21f9266aa8b1524ab24a61837a03f40808a60aa830edc02b8730aa7f17041ef5535aa964b2aa95c6a50d5e19b2a70c10105d5) (ReplayFast.packedGroup 6 0xe84666438b88a6103c05e800308360e2c78a92cf0c0a113c2538955081a1094398440d8bb62bda1c5c453081e02f400185170716062c0cb840d2b321094357864912c213921c5c453081e000c20d838b0f161ac430184170742247c1334961889e2554133478b8a2e000c229878b08360e2c20780bd04ce25844aa478b8c0a13940c4818d0f1656624b0c4530006145c22784e5031206343c5959908a6106c20b83a107160f5c1c2840f27c1114e207851b12c2114a5f8c51b284d258661380bd081e146c69c85191a8a000c20d8bf11566258c4b085d7268604b462b862f0b2617da62bc6810ab20f5c2734bf18836000c2eb840f0a3625844b1813b17e218bc2fb85932945309e05e840f0a3634e428c8d450a0e35445598c2706a22ff2613c003081e02f428d8d390a3235142838ab319f6354427586150d4205ec34e86930fda1c44a508a2c97e3146c5598d510a32351428b86012b322ff4979836706a20d6c6b047db8fd61f6c32e4a1f8c06181474a40bd817a19442328a1d8c6a000a05ec0bd00061854350817b02ee1a7428d840f143a2acc5fe80db143e0cf4a748d50943f103c28d80bd143a2acc5fe80db1bc211940018a1f1c0e2fc49c280c924ee28b46c080b11b992fc628c851b1a8a30b49468ec5050e317c519c1370d120cda518c31306f5287e1a88d50943b119400186330c06146c20780bd1bc2000c23285170a3235144b18961143a18cc3039385185a2ff47358cfb07ae05cc50f8d4d0bae5664979958b1ab9287e28d8423145928765388002881f106c96240bd883602f40c18191081e287495785191ab23334320931c943b103c05e819108ca000c28c8651143a33349f5931c943b02f40c19400881f02f40c1841b255e02f420784250c82065c28b80032b321194318800291ef0fc47c9488f994a28142118cd488a31abc2538d26884b065c0c8851708361b042128383075a0e8448f8680884b12cc26c8410881f02f40c886b7081e12c21c5c5df075a105a05ec003017a0e2c35b84250c0a4cd2212c6b72a7a10946e9438b817a000c28b841b0e62105c1ee83ad0715109628c841b258a25aa1c5c3850b762b3a133c385071502f60018517083602f43988417070a0f5c1d083ad07ba15649b581b904ce106c48f811d111e23dc137881687bb56643028601032612ba1d1c1ab282902f62eb93ae80070e8c20d92c5083611441d183dd0d4e28c400186d50a3a02f468b8ce10846285205ec51d017a0e8c3688003084a1b5450e8d350c2e34ca50ec00307461b4405e851d0846287c30b8a1c9463140ca2d81810a5d288635486a71de1115e2a4854d075a5542001c3a30daa2f1c20d80bd000611441ee86a907461b4436a8457285a104428183a1075a169c69d8ca088af2fc420883a1075a169ca4b43dd8746146c1ee84570da21b546a98cfd084628c222bc41b258a0e8a1eec3a308a202f428e851b0836115c510861707ba4abc0c18d2317e21cc21eec0bd1442185c1d1851b0daa0f7467f4a2188360e8c228851d0a36288468885030a5a1b5468f8a170846338a510c3a308a2106c51085030a5a50cc36a8bc694430e8c20d851b19da4b1436a8a2088af19441d18451017a146c20d86a90a5a140c6fe8ce90bae28841eec6510c2e28cc2118d548747146c1ee8457184e0e841d180bd17fa18846a84453a84e35321d1c3dd08ae114428d841b08a6309c1c183a1074a0e8c4b08d390d02124424b8d2709d6141c06c8d511566315c1ec851b12c2517262bc51b12c205dc715873118be1adc6e995372899309e20d83bf08ad114e22b841b077e0e1c1ee845708a2146c20d83a1074a0e8c4b08d3908a6374c2ac83d70e62060c0c880a524b104c6098802a97e311f423884811ef613347c943dd8a3a115c20d83bf078e15cc22880bd07ba3454698862117e10f7628e894912961a0428d8d1d02ee50842278491092e3a6c61384eb01b22aa469883dd1c56315ca26828717e10f7628e8d311292252c340851b1a3a3a6c55480d909d65084613844f02ee1f1426a83dd07c6153cad3801317e20a6419d957d18ad569e28e894b1292146c68e9299095e19045f886191a5d0f7628e89491296146c68e83dd2b4b4ca42ac549788fa3e6222bc51d1966114405e85170836525c1c38bd3089e115c48f8cbd1ba6554425383ad0d0215641eb8731032e1b0450295a519aa108c65255a58d9e336430b8cd6aaa3374c208841707ae064496a8558a92f525c5e94dbd831206446de84e8a92f114420d936d2aa21adc3588409292e12baaa8c10308364db41d6838308a212bc35786451a4e1cc41eb93e1923e1562693c18b081613a2228c51d0a32146c20d84511a4e3514692936d2b5a33329b6c4ad0956064435b84169a8f146428d8d450d6e4cd2693cd47128f146c28c8d270a32146c4a38cc4a05b52cc32095509a8f11446a393349aaf4f841b94d4788361a9c9624acf959e1562228c51b08a214646ab841b2b4a251c36a8d47023a322c13d8a2a9a4f1b546a38cf9084628aa4a3c51b0a3214745bc8d1a88a3106cad280bd0a3a14641df83a108a2344c695862117dd114628e95a508360efc1d0851919ca1474ad2841b1aae4db41df83a10a32047463f95a71432060c2288947094e0e1c2118d270daa4de4137902d272a2e72ad3c51d0742)) (q (ReplayFast.packedGroup 6 0x1ad40c683f5038e567477587271ef2386437f8f07089a139ca728eb683a307447ce4bb98be217220e8ce590fce3b4c157829f06d20db4a6181d11bc6092c75b82511aca3c620e8c36906ce07442408f911772533478c4bb983a211c47bc80cb08ca1f9c769803f06d20db43df871f0e4e4a7c37f8bb91d6e538c2de82451ea6004403583ed01ea04ec0484bb9a6920a7a0e8c7e71da60abc01f85651a9e3c643df8bb90e3e0fb41fa8f531f22539475b831b03a211d42458f789a9f0da41b38bb907ea53347c847e79ae63de4a688f9d06d20daca2087e71c3135362668f069a970da41b3835a9a8f153c2304d3b81c2566269ac523280534ce15287d48f17048418f41a5834a1e2a698c4a907711a7e14f81fd1ad90c8e34f83229a5b1b5c1bd4d278aba388a692c5490c6534861a381788a8b151439f95129a3f0fcc1f691508b37166c2ac429d853a36ca68bc371179133fe35784b2811f0fcc0474cfd8aba3f42675c46908fa42b2674cce90b9105062ae856124dd023e0a0808e99d3151c2d44ce58a9616a2670c54d0b51322e2a985c8990315442e44c5d8a8e169a616d2bb252930ae17e834d0c320b22613c64305cd298e154813d14c500d601a813d01212bde080836b0d820bac1988df88fa71b5c2d745c5836601b436e444b8fa6398c6cf80332a123d741278ded07da112c1c685c50ef5112ea848f5d0fa6398c1278ded00de0fb457b85611f56119422545c58fa6398c1278ded1b3e1c0405785c495ef1f4c731824f1bda367c01980af17e11f4e57b85651b3e30b43e98c2b184e17c47b947d3985a17946cf856508ce1f4c0da8c57a7ee1d22616caf70a3e14946168c27086e3dca616cd9f0aca30ae104942a984f148429283e9261a3d722e2c08d29da01bc75d85c51eb92bde57b8d9e97e350749894af79bda0824a848f5d0aca4be2510ca2121c211c486d4a21890e11cc8f24a1d886609fc21a472580da075639285390a6e075411a4725a50a1c9438f853d8a7a4a7c11a496b8abe08449ac47258e4a4a120bcc2f3050e19f4362861902f24f924b0c1ab022905e63a7875902f125561438f2901b64a243ae494789de1fda48fc64109551eae3db87aa91ef18ac2ac445386da178436044259f6a3f0c1578fb088134de42fb40bd8ae60ec2001c41b0812047405e80030c2a1a8428e851902f605dc34e851b084a346c63f8cb108a634ac47b92af296614d435392b51aee000a47bc1a7154e2864275834f032e176e0448ce488a7106c93e8408884b106c204800308a6180c30285db0a0610922edd4bb0c69114e20d8409000606ac29794b30a0618b2204c0bd0006147428d8d1d08a62aa42ed88f707520e9c2048103123e12bc30086410c61247e28d851d017a3474001845311ee176c1d38aa90752102430286310a3a02f447b891f0b3e34b450d842319cd102628e85191a4a252c4a486810a36347435081770d3a113c4a589490c2a040c99a86411a5e251c27284eb091e045408c8d3103520bb42048c80928f04d4a2e9330923f44c447b4131826a04c247bc0bd0a3a32ca2edc51d017a32cc20d83be88a7114c2a485da88a7114c28e80bd1296252428d8d1d00061564302860126691e2e1ac93f888a702f428e85191a4a114c28380030c0f153c31945db8a3a02f400185191a4a114c283863288af040c9cf4451825a1142229c003017a147428c8d25143e04b44a589490836103c2a385c90c5e4de46754451834605aa207c68104ce139a1bbc6df0731065ea178692817b02f4228841b1442103c44780bd0d4e11441bb819700064f54367862c88a302f4207851b032e2fc46a686cf0c5e000a207c377017a1b5420d840f0a0650cc1eb85c8881f02f43688a1c88130d3c2064377817a146428d841b06ee35145108ccc86ef251c20d80bd144254ca0cbc0bd032e1b6436883770006181c35386150d4214640bb869d0a36106c2048d4b1916352493e84eb081e103417682f7118a30aa207c5190a360cf41a783431562223462e440d8d264f7cabb419786ee146420d80bd0d4e1aa400186050a363514206819686ef000c30280bd0d4a1a9c28d840f291a139474a817f03120ddc2288453095e23dc69c8ab309f611a47c0445388a202f435280030c0a103c27281890d4e146c2578cfa88a302f420d86a500061814207842589ca05fc2974377883614bc00186070d4e146c9e68d5119f62acc5fe8c5f09fe0d4476c8f21050e0d6c616837705cd103e00184eb081e140c283862b26521a840bd81770a36354467d8ab317fa353c1a8934f0fda1c441f98146881f02f40018bbf0d9e18d2204c0bd000618141c5c6a72669065ea188416817b000c20d840f08a602f43028601032e0e2c6de84ae8717000c30285171a8e0f720cbc003017a1814229851708360f74204936c817b106c229838b084a103c05e8517032e2554227936d0742247a212c387070a0e0c69041979ba6115caa886810ab20f5c398819708a21b021c5c38b08a6103c05e80030a32106c69e8489081a4db21c5c453081e000c28c8517071625ac21285db075a10241ee82668bb7114c001841b0bb618149b645db88361464207838b12da25ac2298dd3082e064421292d504cd10962078519071625ac4b684530006106c2129493082218146e944258716103c28c8453081b) (ReplayFast.packedGroup 6 0x155431783630dce05f438587550ebe204447a88af06a24c940a288e901b24dc2408c8111196260417992e090231fbc79482870faa1b147c2471986c6504c0ce871901ee03ec4118ae1102222f44758d2112cd208e7ae896890432b8407d80f726420cf440888bd11d605e44b3481187060e1c256480d870a0e1c4718e2b12391ff64169321067a0e04176827f10621b6443088211d52504c3fe8811101220e441488230c422554182880c9053140c40e93cf10512b7e47c8adf1a8220b256fc8f915be06946404adf91f2009400b809915bd3f0e35284e09f6b1a941bf4283850642d256fcfb51f863204a0985d904fe3f4419e8adf10a93f4636b85d928260db42aa801f0aa2152c9fc8d2d02fe060c0c3943b25661a2c8e14adf91de21844a58089033a0e144bc84ff036219f484f870b07961d644b68adf28753f0e640827f12753ed69a38c809f57215427b896c920742d4057903691f3240c640953111f106c604481b09f3b036c31094e89f2f141479b4f918b4a27ca7c2c34926f921862f18383070a02ac20c480590c209d4134880490c3200413788609ef315543194f738c8254f27b5d26308e249b27aec383070e38da7acc38724c611cc8814f538bae104279bc12d28753c6605592a4911b22349cd4f1587da24c2183c30706f53bc6183864305ce06049824eeb861a4eaa76fd29528713b660d1946e94fb0d3c02846f980a229f437c4ed383521b5c18293029d8b283413a8c769d7748148b182b324590c8633e83208c9b19345944eb79d6e0b041404eb79d6e432415590b89d6f0aa416191329d370fb49124e838d82136472c4b7584da26c2532c3ff1f5927b65328b7504d627b2731c3f313f5396630484609c472c141378ac69b7b36f44cd4e198daa4e82566cacd04de2c2a6f0c35727392d066f08b409c0f2c7c1398ac694ab0c141714a47826655e2522ca4714aa34845224dfd95f234845914df9a4ba121c87c4ded899e1a2a6f1c3f507da3d6224cc4d9093137864d182731599374e2db85b90d8136f6583826f15912b4e569826f162136ce43587ff04de217a6cfd5672a4d360656c899104de2b026b6c565190d19362f28a7504f6266a086c3a70c9a0432616ca8b11c12f466b68bd1185a273a6b9d105218a0abc86e4d6d9ada271413c8ad89adb09dc13d89909acb1a9c98149ef84ee27ba6b1d3450ab216f49534d61882a16c26aec1631d15354ea1c956d1aa5356613b8275141d29d64f68a75160d355635492a69aa71f141304d4b8da24f0269fc60508c132661ac934c990f00fca484c2d84ea2b924fbc9f72ac92cd60d1956b022d27de59a827904ee27da59aca3d04ea3262512ca25185a2cd263cd3c308fe11f48764c2d84ea321a5f9c27904f62c225dacad104e6269a51fca3f141d2e8667590ab08e242c25bec3f300720e3a5bbc25704692dc65d08b7704da321a4dac9b504d609a44f749b596ee09d44da4b69a8e614521a0c3410a210236037808c93eb27d410581f3232927d68ac81ff221d1b762a786dc93770e0c1d38ede8fe31fc44fa89ba969f0e0c1d395a494eb09e463c4a6584ea09a44d949f584d609a44fa49bb937609d45be4a31a2fe095c8d8410787060e9c0838a3094c715842ae9214946312bc22c85588e0300e42ae856b1f091bde89e8653227d02762ec809c811f157405a808e8a731a9c35b85f6888b15942224235807201b404686f70e024a7c3bd82350a720e3a17cc2f917691f9e08093a88e871934a3c472383524eaa36ec23d257916ce1a38287288e51fca1b4201809608022d8cc2d2715150e1848ef684030804032428d89120a3223ac5c109a60f92226c3ff27b90fbe03e840307c10d7669f94f6863b134ca9f431b83da4d4c02a92a6859b0ffc1da428d8c0a1334230428b855e0b0416290d485030a0415682bf23b50a0687682a721c108ce321956883a30c3ca4a41c786a2186434c41b182420d240a3417589ee05d205dc5d7075e105a048c6d3146101ae108943e80a3299453e8a8b14e9013e1a48bbc806b014470c804f010e00d40c2818d049a3c640b4806b027a3b4ca688d731f3a125c87e82c314d501ae01a824d1e32091c75b831b00a23864027808706d206140c68f1902d2298a028c035048e3adc14f836906da0d9c12682311e323b4c18d8257169e2da41a68b70809f00d41278de2806b00d402782511bc5013e01a82491d6e39643f38ed3007e0a7c1b48367009e0ab41ad8e19027605947c88aeb07ea3a0a027c03504923adc72c803f0aca071c39386ff009e3e441fa85b10276352a027ce59006a092475b8565007e071c39187410e4e1de438f929f00da1f9c769829f036238cc70c80bb0dba014c028804f1e6e0fbc7198e190176092475b806d067a358c14f835d1ea616ec2e485e503e6095c7cb8281046a0a2c11981a1016a16cc166831d0dce3dac144876507fe1fa45f9403583a239643f38ed3007e15941b4836d1e320a9c6a9844d038e1c9c37f8779051a3adca7185bd048a3d4c008806b00422adc1f68465006a024470c813b01e90a3615381c70e3e1d0c94f806d063608dc23a932d0a863de47a9828d0c0a122426680b908c1354e72c87e71da63c640e8803f0aca378ca61824b1d6e0c6c23a8f791a9f18142468632889b3e4472c87e71da60a9c0e8803f0aca))) (q (q (ReplayFast.packedGroup 6 0x1ce64b3885911b6067ca1b874f0eca52d44c043938aaa007c2a5836f061e0c1418980f710fe07b494988db12ce229456f81cf04123f920a3c06f05da15549b8862f07264e140a383130d2723e42da895f12e22354a1b874f0eca50644b6850910a5051e03793710c2a15543178393270a19a4176833d003e152c189831511f207b4349873312d2051ca1b473389d6187c3f587ef0ea61db4a1b941912c61424428469389d6237430f88d70fde14243b694191085051e27583850eaa1d4438887d10c3e25e4284894310ba048c0cf814707da27d4441461f8cf61b2434945b5870a0e1c715850706b50e4e9b885550c5e00a4446406f92b2253c2aa8029070a0e1c75e861f05320a6c715806f12ce190c1c98eeb035614421c9c48f29161442037c55500520a6c193831907063594496873300de16d439c839320e20ae481d473987060e1487782b923f116d68d682b9219d08de2b28ab680df0e0c1c290bf229a446c825803d00de0fb42da82370e721de41c64733870a0e1c24f87331dfe430c8a99051223e0fb4643876e9dff0e141c382b9207e43cc1c990d09acb1554014829b064e0c641c283871aca361424f924f215a459c1c991be9b0b0e0c1c29243212e453c8de839380de0fb401b85650b6a36141c94d6587060e147ac8eff0ac60aec8fc90711aca46b26c2cd850ee13bfe1c18385229a446c77f904a9eb30e141c3849f0e660aec8a99051223e3bfe2b08d65956e321e3b8929f26591cce1c2838723fa44e483b91af00de0fb42da82370e663bfa30fc95907060e1c30f8d6515be123c34682bb190d1a361c1838723ca127c8ef461f92b23af44b38f59091e4e14469894f07060e141c3896915c223e417791cf20ce47248e391cd0c3e1a3455b4f59a70a234c42893710c2a25a4499881d0d920bbc5b34ebd92b215540b2815f0a124dc43178ebd1aca258a75ec55500523bac14c4d6587060e1c5308adf0572321e8e3849f23992b7e1c183872256127c8934a6187060e1c86d849f21ad25664a789591eba22f24acc5550052009400b8959053229844598adf2722230256fc383061a0c241e18ce52a6223024acc38712b2127c6fd912a94fb040408b81ab12ad25661c1838523ba41ac1f688b6929f11940148017070e253c75e93ba929f11947bc493f831e1b02496c48f10dd23d62b281c085cb190c17248ed82560cca473c0ef0925238e04888f88df329f437c481d95c223e238bc81d1ee624cc36881ab2a622de4775893f125a234499b809f06c603ec38b48cdab2e18ba45cc555114318bca448632911b0c3414c486f8052005c75e4829804a005c96b4725806e1c92408c025002e026235fc91308660f2c7cb891c80c71afc03180f711f2224440c88cd04e621bc9a3892280c71afc487881111c607c403186bf125220a4450880d123a0d0c79b84eb1119228635f89291052204447181f100c613cc446834d116522361c28387228a488491792330aca22340b18c8708e643aa414c8110d7e009400b8385109a0d3c91080991119204635f890f0d7e20444268063070a228445c90af105245541f6905291730fac1fa909c9053159435f8811109a238c0f88c8702ca15542328633105122861c3816102ce124c48b88b91eb120460128017070a04ec473881101322282473c13b11c607c403186bf0aaa009400b83871032026405790530aca321c23286331741238e35f886f04ea2062466c27504d603dc44840638d7e005c951824d00c6074445988f9069a24a2450d01f07da3ef2408c6bf121d018e1268017254607c44088385202a4884019804d1142018c37786fb049e4224446808c9143093480a80af049e4222408c383070a490435f824f102242521bdc6d306f5200610e81ec8d7f20040f880170d7e03dc9c392a31063444c0f995528d7f1afc1c183c3100222842f8827710612286400838307861afc13a827904d603dc2f888a091730e141c383eb08de4932455c273106922361f6908890030e0c1e188010b46320243ed2d3072121c635786a50ce1200635f83830786200421888789003339443e8ae111f209ec400486982020c349c84829870e43f4411d10508e64992410c247044520461f6890e8ebf059424b44a189421322373c383070a175c217841085173eac4bc417990e225642c2895a81ef23e407b81790dce1d7c145945111810a2e145945128260d6475486d310220744441481192ee34840e888688ffb0d54446428b803e0b2c2a581f103da005c9518ea90da61ff2140c28b05011d7e37382cb003e152c3af81ed107a005c9518ae10ffb33948c8475f861e0e0442a46e7834a09fc42a417981ee23e40bc86e719311c6616f81ec8dcf51440bec30511ad05e62aa80291086504c14d817c81ef23e456f94130ffa218407b809f12a2239c5708179117234844a740f7a8261ff427580f702f30674275855500522b8414d817902fa236c46e88ab119a1b1430c867d0692065c04488d082fb06a418281011aca0b9a0bcc029070a0e1c08f8123024223b446684e9060a0404a2440f790c205e4a09801f0a960e141c382cb01ee047c091812111da13a435286b1118e4e5c0f6959482f30e0c1c3851b0a3a38dc4a240f7a826067438c8ae102fa03dc07d86e710462b84410834912ee05e446046e787060e1c25688ea82fb) (ReplayFast.packedGroup 6 0x15442da83c90c2a123c38b890e879313ac4a18503126e19ec0cf86c902460e1c24b80d9079116d645b89430aaa326c4a045518d920bb418a89410c321032260c1ab002e1b641be830f2545128e0a384a312860d4445b44a3828e06ac2a885c90dce54c440c93f90f6a23e41a7895082f313042da84a30e721d5449884c702760e141c3895d0a260d240bc4755849a014a39cc5b500a609340a344a38b6a014c39c81470b6a12d42aa8755106a2504044862d09451d5609d80530052005c95180f502f91ce62aa8029070e3b0440445b59eba1ce2260c4c11eba258a260c0530aaa18cc4ab84b512ee24840148387277627cc760859f0b4a02444ba8879036309dc47c417d862a0462029c0530eaa06c40be8957096a25dc142938511ae0e141c3850b1c5623bc14388c082fb06c40298385070e203424b80ef1182130464085111c5616d447781a90dae4c0c143817c898306c41c3880d092e1d5446080ef10aa130402984c7054e0aac4299056901b2034640855507060a24317480d8362248239fc35f06ca03dc44e45cf8b9a173c4a588611139130649d81b18726243c40c81b112262184373889104e6248a0d8c4eb0e7e13042818f97109a0674044880d122e24a41a4867d0362128c38886150fda1a5a39fc7550aaa0e1c3da81470e7e245c4268165101318cc9dd47b581121ed41e5891c8f6b0e0c1c283872122127c84d47559eba0c623a7c9170e7f1424426473992321a3ea988965107a2092346c9690d8a0cf427585090a062144499895f0cf6048c412819d0112065c30c88bc890b0fb4913439f9c561442029cf5d00a60c6648c839312c50286234923080a7014c05081471276014c0508147070a0e1c263839f08ca12d4285897712f238ac048831911dd0e7e02980a1028e131c42a8693090a25741cf895a890b014c050814710aa155434780530142051c2638855090a232c07781a3012205a447c812b068622ba242c5550052121414c80ef03463baa242cadf090a0b04247868c8d7f25dc4bc88c1069a238a349c5550ca2255c347c0ef0a690c661a188f88513167c1e14147851221740d3814712510a26144868f096a213c18c89168d1f1a3c0d58147121d1a3e14485550d1e256c31684a308d21cfc39c468f898e0a242758385070e1a3c28980911c5623e41a188468d1f131c7cb8d4b0632247433d8c810dce0e7c21f86bf098a02443da847d11f21f94364868e873f024447c834d11750c660d38146851314241cf40a185121d5425a80a1122e0c644948351116502861448755096a014c05084c712620c66144875500a6131c18c86510aaa140c4a1884301b2123c3a788b711f2186499194550d19028618c82890eaa12d4328805301421a4c45b80891011028609d834b06a203dc47c9323023a106c21588390142250a41cc5550052005c07a8631060a0a6475b40a189d6140c454883912a225c40ce81230141186e30d84c10a21214e044882c9087155429a47559eba014c4b18969104a1d544b2883d84e609ec07b88968eab1d54499870f8dce25144fc843112310a267ae8053070a0c6414489670e1e254c281893312d2257c3aa87e1128a0f2c841808910491f8643086e7112e209413989648eab0d4445e470f82761c3c471834b11791ce61c283870e670fb492744a3870e33aa242ca61057e2b7a144c2890632014c24280f711f206b404888a527f222ac4be428986323d74029828909460fb439c85031282250c49b87550c2a123c45b8091035623e477588d105de1cca3aac503070e125c06c88e30e9f24dc09189430cf613ac0cf86c907911ce609d870f1e2a0a22387c029002e0e1c232847f08d203d487443199eba258c18c80530c351a4e1c38693093e37ec8284693870637ec825461b870a0e1c4b68e2b11de24ec4bc8349098f0a241f684a387060e1c840849f210d12161a7834b11950c66260848485130e0c1c28387242e127c90f40a187960d947a485d101421e5414487b70946131a037c3cb0fc1014e7ae8959129e1554014805310de254c037895b0c660c6414c830d14f90c665308adf058a1a320bcce2b11d101be4a7805312a6194448b8957224254c42aa863100520e1c346829905361d5c18c832719ca05e46c2849f24d1014e2aa806f0ca2014c29ac62f26e1014e0b2805310aa0e7e42683938356051e29a8c8080a72564014848f00de253c2aa801f0a96051c1b780f725f607bc14c8053061e0e4c346913322f607cc43943938aaa25640148299003e152c1b780f703de01bc4a783830c3618644b48adf007e0e443bd86f5072607cc44143939fca45dc11bc20929ed014e2aa802905320e0c1c283870726195c8b990672392471c8e6912300a615b411b849f073d0e4e2aa80290532473c34682f311a5051e06c833d09d623e417e86cb033e0dcc3b4876b0e961c44615874f0b6a25c2037c959067a13ac1c2838700de0bb40a380d902ca0e4c47c8693061a2164387876b0e224e043a788f31c5625ba387d41913011a4e0b2839311f20364176833d09d6155400f854b25261ce418a81ed0d2621cc42887550e1e1d2c42182c68eab0e141c393810e9e23ac715895e8d27007c2a581ed15be1a4ca1b884310cd1a4e00f854b03da23e419e84eb0eaa1c44349874f107a210e10481f31fc91d3e0cf81230289)) (q (ReplayFast.packedGroup 6 0x17223a7c0031e1d1cfe1c9890b0e7e1d5446f473f935a1a5c82f46ed87261bb439f890b11be1d3c3aac34711611d3e1c9886b036e06e43a7910d04123fa23a7c025036e06ec12b81f322311cfe01282690726009412a8db28e7304b428393b682db04b40d1816c8ddb1bb44408025072609a448546ed837a06ec199812b07261bb439c8849069a210239cc393037a06ec199812b0dda1ce41a7802504d6204a39cc86b069e20ea376c393004a1bb439c81cf0e7d1bb63768025119e09a44324739837206dc88681bd22ea1bb41c9873f0e720bc4157917d231e0c5c33490748e7f06f40dd833302560f24435887510761b240cf86988e7306f40dd83330256210400b81b9037606f4199812b03160cd435883c9072600942ab85530a9a1ce48c5826911fe23ec2e48511159e461c1e588fd085e1cc239cc3c909fe13dc49a46ed837a06e40dd833506661abc376439383a21ce41c981b70372024467091908e7704847ce4739872600943ff827310f51c5e0de81b914a90e4e36b8ea907251c3e43b802504d620aa033c10300cd1b9e0db81b923211b0e2ab88a08d7f22c4464834311591a4e20e8423103d08ce3d587f682f318ec0bc4025804a06e40dd931b19150096012888b036e06ec349883f033e08cc45386c9069e094c34c80871132224c1e493c911111a660db81bb04a6021c0ba42338d26229c41f8025110a0d6c11983c911311a4e349889b0d3213ac70c46998d2e222445388851006009444586c903421a643b387d1280d132691d9147055e475a119c0251116067c34c87670fa21dac3b187110ed21d4c35f834f0372048c27b867b0d364d3c0a284c911460ac421e82331d3e221ca1b88948d7f009444581b905fa0bbc4518233110d1a6e27b861e8d330094445834d037a06e43f482ed05de0b8c4434697837a06ec1ab88ec8d27227c012888b04f6200a012c1bd0372009452a8886804b2b84012432399c207d2012c8a3004a22244428d21114d0b4619182d086fb0ccc0bf8fb5066900960de81bb004a0d4c199833502fe1a941be88a70d2620fc44283510aae06dc0dc8091061e18bc42f918f229607dc80d4693910a186418988a2879304dc1e4468f862618d2346c6990d361a5a326c07925bd186e2f585f32b31173e59d8b328b6b336454884f7199915562b5873a8aa332ec6208cc3197216cc60a454ba1fa4eec4114535979231ac6048c6d18ea16cc61744c7a5be4e92260c34d1541129600b86830d0e41b2251c5d71cf112864708c2d087f0d245ea43c9837a06ec344833a8727417c4d642718fe209c21c3c387069a0d2c557438797f60d3c5354385944a2fcc4f7899e870729d46ac864c80a70c4402943558d9e3a5a014c63b00510c662d2822a85171b447134289806653aa114d20120f506c63ed945882f300a43d5894680c71adc2594029887e1292012c35511d9007e1a4937e802f018c7ae8025070e007c0d8959710aa005c24884930c2a0364460897906a200a4145896d02f21c443f6861f103905e60918145033a20b2014c0250362565c0bc8975002e25e400f885511820d441c3849301b2124430a855500520e1471584e111de0a6c9c288d7050e3ca43ae874b1baa0bb417893390b4221e20bcc0250362565c4bc88c10e7e007c42a82290a3615540148385070e173c36381791c561384477829b0cf24e1446b863b0eb505e601281b12b2e005c4bc86c70b9e007c42a88c106a20e1c24886150e7e08a428d828b12da048c33d93370fda1f943b184a10e39005e00b801f005200940d8959702f2255a0d8c289004a15541c38383045212d40d884c08513007c014801712ee0c644ad80f505110e0e3178490845308a44a9896306330e1c01284910aaa2332114c01f10a200942aa8385070e11944b18d41035614c447c957b0d861a940cf896709c225a4316895f069e13f430b92e329f105e607a8025070e49d200fc229004a521c00f896281ef0c34945401f804a521c79b8179004a005c1c3896d1182248421f8f9110f24a8c00f830d04664e1c07b82fb251e482200fc879004a007c2a5838703da11dc8b2919b03ee40aa0bcc179004a521c4ab422984520c62144c555070e18b49dd422982f213040128f370aaa0e1c31881b1096a25bc4c091212a9106c61c9895682f300941c388e6804b128c012892082cf0c54029c5a104510096251805302ce3d740bc8975036225dc25a8957004a005c1e4809883633e4443c8ae10361059e0298025002e0264144816702c6054c0ae93f911f23a1c4f994c3023206540c885a3216e2012144c4a312ae128c7ae8179070612d4144897689473204a98805319021b9c7ae8179004a005c414809902763e5c48e890f0e9e128c48944c1924a12d448b44a3870a0e1c21f83cb08fe43ca0bcc17912c50f262aa81630a6905e602983871022058c28488b92776254a0a3c47d08d2482a089c1a3022605a2029c179028e24ec0bc81471eba258c2328053049a131c1e488550d261afa1e4c179028e3d744b18053049a04ec30d414780a614240a383c91eba13044288969126623e41a788250e1e09ec4b243c9828e014c00b8f5d0d1a4a8c4b3868f29760c543f08119086a24b42d08672828f014c126850300a6051c25184c7098223e40cf89430a0624dc33d81230a3613ac00b92a3116e) (q (ReplayFast.packedGroup 6 0x147c2908d011a1213bc67845538886147c2908d091a0213dc54f45339f1e0b1472b452d8a5a38b46ff82af1c0914b63c28ee5055a39ba221c51f0a4a110ca8483eb07e21cb2221c53307d61494290852d07be17940ca81871b16154c2218dd88aa7119c10b81b50a4a14841ef824f1c96157c62b453387d61494290852d07be0fc42f88f4c8a5b151c2a7855310c9132e31f863d10c912662698498877b10242cb886484073884101406f8246146404f92b900dd0c8e30c8754823f0d9c36b860880a74ac47574023814a02a4428401d8046009400e826b100d008e011802500a609bc139801d11864d1c4584053803a201a011c863003b00740db81b900a6175c08f832300460ef444485f7232210bc43b43bd80a6047ca98870e8047047c02986d700450c8e08f8ae10047009412a8022823f047c415801d0746014a08fc053268e00741d1811f00490a0e3ec868c82cf1904338405382ce014c19182830ffd0c8e191816700a620cc1c986970606202c1a988371a42203a191c16700a6555c0db81b906461ffa0b3c167004a1a5c139871711b1059e0298393004a1a5c139897b06a625fc69088f080a72b8434b401d82ce014c00e83bd02ce00742658167003a14b4a9889108a5b107ca98890c899724e420f8948877b253420f893c82cf014c417882b2a62205a029c01d0d26206c210892a803b00742f2805302ce20ac40788370d2e00940d688070e2e202c690883328f609b43ff428399c21b9a0b3c02504e60072029c01d0bca0e4c1a98696803b014c00e802502ce09ac1378877268e24020b3c01d1055047e137890080a725cc00ec025003a20bc4bf869704d60e04029887b06220c0c478897b11b23484461405386a60e4a011c0231b6609a4409401d8a660072011c02504aa09ac6d9401d804a06dc0dc801d100e047c011805304d6218a011c0230049047e403811f004a008c9a3886311121b9a08fc691290222c2011c26f1161007636a8557003a1534011862f0c66047c218859f0a5a122481683b90779047e2ab80230c5e52ec2ab862f036e06e40b381b70aa606e44368bb92321008e0de81b7004638d4218905f023e205c4868927109613fc0448282823f06dc0de80231c6a10c482f811f102e2454486892710961884aa1411f837a06dc71a85290aae009c24b8503274a118a011c6d50a3e009c00a80f5035654c429884eb0a061b0c4868025003a008c12a80ad12220e4c19e802512363d24a8587950e1a1edc3e8811f0e6a216a08fc3cb07260cf40de81bb0cf601bc265934f108a047c42b836906764aa443846c3804a206c3fd881f106e209ca05806e8a671b0c44b886b100e14cc218881690d70e4c3618359036e154c0dc8691116221ac2998bb9044d14ce1c981bd036e5214299486b804a09ac435489787260d6434b4895907e0452174c05b05d1224e8a582b122492246054802a8e7719f439d416d8a0e05b2446d2b1082a4f723e4c20b0abe00c402680b70f923b72445c221263118c624686050cd218c20e0c5630576083c4e88ac3038122262a685ac910f1adc354866e910b122c22f48838a0614c40c0945a8b2315d40dc86650cbe56642e1855886bb00cc1ae94b68b1f164429b858e8aef15dca8d4233846600a200bc0171669220600b8d6290ff005ca1e46dd802e1b722cdc0170b3521e600b88f6881f005c2074681802e1a023bac0170ee904c600b81308813005c20440f3802e03ca43ac017281d21ce00b958c90df005cab54105802e0412433c01720d9219600b94a290c3005c60147c3802e1f0a42fc0171cf5217600b8e7690b3005c7be4855802e3d12429c01727b5214600b945c909f005c9a2484d802e51aa424c0172869211e00b89ae9087005c95e45ff802e17fa420c017261505ce00b8172907f005c94b483d802e4a62015c0170055156600b855885a31da43b287530eb20b4241dc60d099e118a41cc0170cbe170c47b4203853e39941018e3a906b1ac42fb482d831a24fa34dc34f0d3501be279806e8df30dbc37c4829867a3ada412c29f1a7510a61f6842887bb148c1ee4823807e2baa183c6d3060d1b962bd8d308d3f1b9434f40bb815202ea40ec56519f91c8e18287229033000c708481180063dd2406c0031ee120260018ece900b000c779480380063ac23fbc0031c9d1fc60018dda8fcb000c7a547e180063d9a3edc0031eed1ed60018f328f57000c7b6475d802e095401293888eb70bcc97343fb86920fea3aac6c916cd1cfe27d93328ddb0cfc54546bf8b4254b234cd38d27651a5e012869904de1a5a34cd27900491a5e13989048d2309bc01243c98daa4b121c9c73f0dda06dc0dc822307260094137883687270e4c1e486970d220d3435f4691879200943ad86910d320a1c137830910151a6634b802504de203a348c02504de201a1e4c6c905da26b404387ab0eba067c34c8691117e0f2445693c911691a463ad81b7037600940dc8691055e446412b910c8d2350643b387d10d922d9c3aa86908ebb1eac18a8841004a155c0dc81bb0c5e1d7442b47ab869a0d3c4204755837a06ec33c867d066a239239fc6ed0e7e1d5418a87aa8eab1d543d542e586160b923d5c3931162242c0128557037206ec484862f0ebb18648c7825723711d6e01281bd037206ec8d4825722e91d562a994f10b42) (ReplayFast.packedGroup 6 0x1112348c48b2a2114b601983f30a5919ae10b856b1b59198e286814d0335197e24794bc8c7b18f42378481220118f65d391068c5301fc0cd44e587c60f842e084e4823f303c56a87d505ee2b62006c00d023d0ba600682e88b2300342c84577801a15da30dc00d0c35188e00688388c13003492b45ff801a367a2fec00d1ba517e60068e828b53003472c4587801a3b6200bc00d002d114e00684528ac7003457b4555801a2eca2a9c00d0c5115060068df28a6700344374525801a559a291c00d0c11148600695988a3f00347074517801a5092287c00d29a514360068eb48987003475544bd801a1e42235c00d27f9119e006946e819f0034067444b801a4ffa221c00d25d50f46006935e873b00342ff4397801a198a193c00d0cbd0c9600692c0846f003497b41c5801a4aaa0dac00d2551031600680c4835f0034360419b801a066a0ccc6c52a51061e0d19368824b003430490a281c3003417483b4801b03840c381991ede36642998e5d001a15941df8395073a07dc0e28479016204946f341999b3214cc72e851f0a4a066423385f1086d06662b2800d0a3e14940da82110cd61c8437183d0832b1c843718ec8830f0e5c28f852529923dba092c5210a4a0fa43a340e1aa2a06640928dab064a19a40704125832a061c08a81af024a112c3118d9308d608da0d7c1951d0e1c3a0ccd515033206bc192c533001a04942258195030e1f5408a8325046e123c6fd8e6e864b003428f8523038712d45fe41af8c2a0c940ca8187022a070c0d7800d03e211120d7c00d2a2a06bc0cc87d50ca60c9c23341c3824a112c31180d90a661cb40e14327801a147c57185330a46149419385a90be20efc9c584c2864f14cc2ba84c2846f003428f8bf6838704942258e570c4637fa0ccc651038619a411b8199064b0494225847f08fa38b423486231f1d08de299800d024a112c73783252a4637fc3118e5708d642a20e1c6ab0d72119c3de866c833300340cc41af801a147c5ee419984121112006c195030e5454006863d0229063e0ff86e6801b1434221850f0f7211940d7800d031e39bc72b8d710ac200cc1c887710eee1b7c3d885530e19063e232850f007e15941c887770f62063c7c7849f0971063e2328565007e06540c3811507221ddc3d887710dbe1a44a8a86bd0332063c6c985fd097a0b5c32994412526119c1938549043e4a9c0f4418f88ca159401f83910ef61bd411b400d8f7206bc1ca84650a1a110c287800d1dca38e4349818f2a1a3d820d7c7b908ca1434287800d0386145c0d786930e2e150228bcdab0e2e161a1e6c03103ee17e20d7c56308ca545401f83910ee61b8c28b83cd0e2e06bc23386970e6a3a021e6c3cd1b0e1a5c23386530aa9145e232803f07221dec39486f5009200fc28b820900c9145e41183cc8387143428785230a4a39bc7238d71038600cc9c58f6100961dec37a85168f730494a82844a8a1b1a44092844b0a3e148472e87cb1c3a05942868d9908ca1ee41ce871780621c5ca3e47b988ca3664018800d1dae1a44a8a85210a4a51f43b8877b253e1bd4a7b87b903e20844748846705ae1cd4a20929326a60064193854f04aa3ae41f387e31ead1f2e2878fa1058a397238bd3150f71143e34881250896143ca6746918e2e03843484717832a061c08a86912a2a19a4092856908951a4629987170d2239bc7d08dab0f9611a46b647cb8d2214cc1048e6e8d231a4478e86911b063d843bd86f50a66390401885230a4a1ee473f938b046e3c223dcc031009607dc032478580720e4239ac21f29951a4616085330e2e110c348872d9ae23d843bb87b10ef61bd401984710e6a1c3638684b88e2f14cc2218e571f1e0b0478b4443824a112c21e87b90c46110a373cdad0fe914cea8a863d299d00363738195030e14cc15582a9054e1c5c006811a8e2f38b4737872d1e2100360068195030e1c5c44581148e2f00343348125089637fc2b4c48f0c690036092844b0a3e14843e594cf001a123c2b48db68a67548c14285330e2e533a39ac1cd0096145e28b80648e5b3c144458e6e8e2f049422581650e1f0494a90844a8a671b9c7738e090e1e14cc720888b0f951c3e70486e71dce0494225848f28ca3824092844b091e147c290800d0ad2373a386ce57093e070a373c2ed2a291a5e29185250d2d1b0e2ba88008d6707f493946978ae60ee2299c5331e5e0a9c77246939b560abc6bd467f8aea16aa31ec88b1e2117f66cc8d751b26154e24f92e88a670abc1608ec68a5b02c45f84517898635c40f98d74898707f41048e3088871484291852d2a1e14cc70b43258bf617f472b951d1c71063e768849f1d95049609285530c7a13ac0c79456824b147c221832518ee2f9c28b8c4f067e04942908d010a4a3c5c26195071e19145e28f84430a2e2e541928c7704de283228bc6b30d2a154a092c51f0886049463b83258d563aa42a941258a3e110ca8e86c3189e2f9c2918cfb06be1a5c19f86e71a0e18dc36581250eca1a4c1b941258a3e148468081250cfe149467381990a2e1d6438e83250b9a17441178d05272a2e52373d51d0d2e110c28f86c3189e2f9c684851f0a4234042918cfb0b664e1461046c38d66063c19b83570aa51a5e22181950a3e1ae417682e718420bbc5f3469383422832348cf1d1cba0b047d0463d8886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x469a4f6c1a3145d145e2db8516846b02d411a496f92de2aaa4dac9ed1b790afe15f82c121c90a4e097829291e711dc479498f84ae263a479c47d11e5128637c84a100a1267e4da899e94ab125c24d850708c5267e4cf8b08949348b424390e6933f267c1378aca8e6b1cd4135827516e5276e13a8c64935f26bc4ed834d069e29b2514c2c1055644ba4fcc6f913f1289e344835a944b0e4c42993f093f352c463a49f5a286082c91549f391be49241f690a491bf0fc446f49efa012082489b490d8d9e06f42f4890c93cf35b489b49db979e0d4454249af9576325c1a58c04935b32241a88a82931b4704819926f2446468a442c8d3192d1036362840c8e1f13a4442870e820b5534082486b90d60bbc923498b8a4612ba4c0c23f06750a4e1c98293067125fe068819a92fb07ec14f497b853e07f46be4979a00e07f48be481390264a8a4bbca4b16460d3c58249758d9e19ba4b9c5c70ffd154e081940d0d76154a4b8cbd7195230fc6558d21182525764ae8a6692df13ec27f8d4292db2bc45a28ae31686348457f495d92ba2a524b4c34d12cf1b246ab47e98d92547c3f44965975e2d945d68b591a422dba32dc6c50c32196a456c8ad19b1258e5718b4506a22942309c6810c250a4e1208293066d257e26b8510887f10fc5de46ed8dda30f24a8c951202d1ef629187bc92bb29dc54b8d2114e5041e03f8244804f009c083495b86ce0c5a41dc83b0935013e1a8804e92b3299c5e4834f17c5255e37c8a4892a7145426784968aa315445ec4951a472451c4b5921a929f033c2d4494d841245b246fc3f311bd22c645881ae9297514c14a4949928a3f540fe910a928f17642bc494583e608241038fe6928702041f048fd91fa3fc40f98fdc92830cac2a048db825a236a49fd00b041244ea180c6c11132158a17dc2fb06021f5246dc18d105a04ac46d493d853e35fc0fb8e3e927744ec105920e8bf307340f483d1853e0f422e0c577119912660d785f90a4612642e0405380a61d0a49bc3c5123a045249ac5b512651d1e0c687469267451c80b8211247124c619c812f0e2e0cd214ec29d298524b61f490a089e3340467884f1153d24ae59e84f514a124a6290862c924f13fc5284919962624645c145538aa64b542ac49258c9216023afc5110ebe142a491cd1f209d24861b4819a823f303c08f491d80b6040c1dc480b818a033c24b4205840a202a48dc08102620f9a47cc8f9291924660e78c128b83170434549178ac2324a084c36b0ab22264235810892272b6c58282ef15d9244600c81e685f31d0c9ee8eae843345a410c8fda823f047c3ea830105f120ee41d8496921f15c4327490d88d6219a485c1a91e75231644c88c4921306449568264920b028c4244901894e06ba47fc8ef044523f610481fd222923ee4c5851091f34bb434448f7909a0cea479c47f220d23c603c841891df15d428f48eb8a42148c24b48e984b6088a473c6b70d5219c2472c6830d0e166a459c57325a908de1b481af046e22ca471c68306752386439866c91bf0fa484f48dd819a1c5a344c6892695236e2fe868a86ab21cc1aa48d98c3618ca46bc5210c5d174e2e988792981235617483b891a72f3c30c8c94915b311c60c88ad17b923465708b20906b1a9441a48cfaa6a4e2a466c2e9076d02b601080ac8b9f173c5a148cb82064e94292885124ed232602c81e685d71abc19582ea91870f4428f48c1913206ba45bc36d04c24a9c02a88b6917f01540f648bd814e214408a48bba52a0f0a1a0c341005522e63e8868c804b176412a802506da1b3c43981ae916f0f440f6445588aa280a31ec4830c7922d631e848726e522ce3418558916334d432485588e1b35cc386912d22d522be24390b089df13bc64848ad9a42335a455ca291396289c4ed8d2113cd22a61e183c7085a4e2a453d2a7114b06440c1811a91470db42bb931091431a04aaa489f819e4d6a44ed0790ca641f244dc5770769226632586470ab1225e12a80250bc2177443c8fae912717040d748898cc2199c0d7487ba5da38da43bc5bd0ab1109605a80b7084921be4c689ca90db0e8421b486b98120bcc63944a980b612a2431c07b015921164228863247a195c91a48638caa196491b485b9afe3a9c9118f2490af21cc337484ba3da0fa48f74845a3ee47d432991f090831a9419b47198afa1c620aec15d108120e60e6829f08d60b842fe8558906f4e2c1e14833a3da0fac8f9482fa71a10da415c1a30f8d0b168fb82c521c5207e53d881e904f032438b458f9ec2194c2c7877285270a4c2ac472d8e5a48b240fd22907d6487240dc419086d205e05b8fb89027004c38b480f85ae3bda405c04b0ad63bea15ec2bd2295201e36792db0bed20061e881ee8fff21cca7747fb90ea066a0cbc1230cf6065a3ecc83f25911f2e042802a8f7b1a0427047b98272066a3c8c26b04ea2d423a3c6b509cd0236500826f18d500de01b808c8e6b26c44f5826913311cb616290e68e2f11ac14c44dd89ba20b2387c68109cd1c366b982c5055a479a373c133025e00aa2c7c6e30b1d12a625493988d830dac080819a8d7b0c2ca1146b9862a3032140c281112642f2121c24302664f8a355c209041640e234bc47709711a4e25384cf09a206bc1748e728c23040c08b405980b201540cd40d581aa184472144458422) (ReplayFast.packedGroup 6 0x17cc380804f0456242c03b8119298e2294959857111ae227437b958513451bde98c89870dee194c2b28dc5202120ce380804f0456242c03b8539258620cc1e382f4906708ac5b083c713311c06027822b121600749b0811f8b8e29e408f464da0321c047f44077809e2fcc03b801d121608ac2e3864d14f24bbc0d586d50a611936125931b04a2013c115890b17e601dc2f289b5130a046432692df1066255c9da927f26ce24aa03bc04f023208ac42585eb0be6242c5f9825125be01dca5c94c7126254c45194931849e1454288848f2a02255c2a088451a65212e027822b078e28ca40bcdf5015e369a3efcd7f015e372a372d4b924ed0906225824116cd15c656889a680d3323c6c0404f8be2242c03485a30ae221ac372824d10962d840348119009e03bc31a85a3121627ac52c8a08809f01a404e86e50ae2212c2cb85a31216160c3ef824d13820074148804f06d221342f7824712611f7e4858b610f8226244eb89eb1412271c505819f0c721b2c3ef837281c30ba40cd80e1014a00aa409c2e9033601ec0154291a82e02d440b404f86e20144148804f182101a648580690ae2047a034c84b0dca242c5b085710bd217bc12680692632204c46b81130f8225e4a3b89909097093c372c90b128a088c2b8811f10962d84034899b134e26442f485ef11ae26a430c86e48ae3007496186470ae22192425c223128a242c00e8119008217a42f785c704a2092c98d89b51b02212c04a80e701de29ac31a8c8f054a3c0c38b484b9216007496f864d00ea212c4ab8b670b2a1cd253cc8992585265e4d4899714f2269a5dbc18b082d1f6604b80950fb121ae4358bb68c5301ec3144bb78faa2edc17b8bc896cf112c5b34bf1819215021d8c3b10766151c6ee46e5a40a0fcc83f40bd817a0edc00c80a924f61cc2034cb610dca01a44cd423384662be25c1c9fb18ca09bc5c1423395da2c641198b1a8807100c0cd45c3865e170a478c07311e12f2e45780af1f96121c81948af915e4102519c251049634b498d8734930f403c89e8bf120fa02bc2b292e48107020c51949859796460412b91b28f8326143e0898692b320a44ac4bf3849e07d25f8d00f0096460a5f5c07d03352f5e1d3884d11612f2e909900d23022f062ae872a8fbf1f7c32d405f8316017a587c52501311cd639a8b0e9317051cac34775916615643ba898a977b288c51684b514712ed62ec8a72976748dc238922e848309042ac4b0f9c462662568cb0f04de2b425d8c20704263f625d7c6890a212eb62ec887e85f70bec5828adb05fa2c825d3d5410179070e3ea81c317ed26b65cf913a85230a444d64b5b80362d6a332c48f0cc92e5e4cc8b0504f62c7a2e1c5c30d152dc62f883c896df22d414c4b4d824a1242544c91d078512a625484188c4706ec311481b8776206a17fc57311990bee17d8c7305fe2f22311c6230cc925263cf8944927f24fc5448213127d25164a4894526ad24ee44c8236843302c44cc420f927608641078b4c96cf4fbc2ac431b8aea0c6a5b2c1af0aee193a5adc019027201625acd2cb2529227644e907e96a30b048f74b4d841a40c259ecd69166119963328b3b8a4218ca59ac14f00b12c2695d9295095612b42be93a89513081c7ed4a818ae616aa162c2c5226929be45a829a92ff108c4e6458592ae29bc4bf8585135b2a2461d834919390e1e1c389ad179920a65408c7506a229fa333c6670a4220a257bd48d15ed2a061a6834b152d29a658483b693e752c45e08be292ff255c53785850521237e16094628e5b1cb48a1481588462052444c8df12fe27ca39fc73f155513062608bcb14d20d3c5f548298d162222140c829050113062608c7d06a22a02260c34b098124b61f9892c95130a445444b09a64e15da57fc5c90db617f24bfc3f521311cee0c4873a82bf057c0aa819a826304c4274494f9ac24ac245ac0cd12fd1d065768dfd164118f631e88b48c87190c336427d8e8209f2196cda1065a094a114d20104520fac8394921841635b226ec4dd129d034606880cd12420a5a2dfc5bf07c91ee61b3837506a61ee2517cbbf145d2bde74a835a95e32e7c8ae4893840e2e7a2dfc5bf11251176266845c95d72e7c8b14ae585560b0489444e789ce492a56fc6070b91273e4e78ac195ca26441398ac0939f273c135827916b5273e4e7826d13552b561b586430bf9237633388dc959f2a542e44acb8bfa1722460c36b118128ce6a98a3289cf0fb485343418262139c042834095873b7ca344aafa0ba0fb48c94a6d847a29b254ac5470b552a2e5b891169507283467384211a0928ce7d38a3329c529f6237926494f752641294a77a5422d3251eca77147a09b413c89bc947b2ec41358a3c94ef2ed45a34a7584d609e45cb4a73a8be2162536c1e50ab129ae44c8104945f126c24b850308c525f6958857f0d3102fe2ae80bf072125564aa83eb07da41524aad04d07ea455a46ec6610bfa21e2325c6470c96219239dc18102d11ace02586b2868f0d1c39d4881803a22022eac62112a914ce0d185328ba717542e9419383262372047c039011d21fea53887e92f713fc5174855803a2152421c01d10851b964be897a8487028c121405b80b61b921e8c1cd07a1299e0198bf094c30d447ce4955869225523adc3450eb504360868eae838f1b140e34a2f8692)) (q (ReplayFast.packedGroup 6 0x35c43689591af2094412792dd13ea07bc18481ea90db35e41e383c3271e21b44be86992a5d2bfe12192de9507089c1e3882f905e09c227dd3bd25763bda278c4fb09e1150e2a1822693eb09549c68437083a0a8c4fa9143236a404c915921d0062157c86f455ba11e3ee4846905b0ab600cc0c7441391322d9a208c413082202a487f40e38416085c071491b84f209d46384897a71a4f74421954504bd0d8602294d706c1216e42d90d90586478a42dc2a9055643ea20ec41d15050cd61c38051066a18f236dc1d9044d0d06383829f0fbe216a0b4c18b030605a2131c89704c1035e1a09331278e2bfc12693f101ae098c18a821b0c6a097c36d8051070e0cd42a546db98f21892131d3c72662530c951800f17f2098c18682d70c6a0ccc0288c790709035e1a08aff049a322c36d830903920c5410d80a313e2322caae8bc70f862da499893f112362cd406b46db86822bfc64593c729864a8c00786db04c6303a36dd4c3061a1b6c5a68c0f814609c25a6c2df15952bfe1a08253169a2bfc1848315044e2f0431a93c7271a076c9538c0f08ae2eec21b915b2502307492e4c0f8d621adc31a933106b60cec97693350a962eec65e4bf984be09c25a6c341008e094c6458aff06120c541138b4d16d227c49e39331271a4a9c358833b06b6068c4f685072a0e2e4a5b4d51725da125a5a6c3c7078620bc77b4b35878e0f0c5b484368f97462c80b91b7244648e21a0cc8b06822cd412680452632086c18483150c6a0d8431a86db177e172494980c7169a039c3e589f0969b145402889850c490d86130884304be1adc358875d01920d8259acaff0612089c5e08aff044e094c6458341062a0c2408781db0a660d6c9c68635177e20bc28a9293078e1a248ad92810b6a498257fcaff04e1291e0e681e7053e291a57fd38d15fe20bc1e34aff972e10e49409026948f2cd497846ab8d563f8410b9170868303a407880ef06820c5498c825306b62bfc4f883c7078610dc01183a507fe291c4284aff912e2ae63ae92a6868303a40788341061210144f8891b8db61f2e1e383c3177e4ebc2e484370b720e843e5818d16c9101607480f101de04441b6938d01461d7410d81db254e06d412988510b6e246c523835a86831b6c077810f02220c5c1b5931904a60d6c0f18aff23220bac07880ef177e2ae431783c7078610dc1ff840517f2008c1d083a506822d3257fc31706d60b7c57f41e381d203c4051875d03c61b040998850917b4cd435d899680fb01f47d640a384be060c0c880a311792f0677b8331878627c216cc2d905b60cc4416819a94fb370c428493d91ba18ba3c2d4ab0f0a560c54b478586a20d14625470786ce0da402846f9927a29f2376cbc11ada45248868fd703ae1c1c3c2443f885620da028c43f00a21be43764c0da562079c2bc80550831300e58e895920e910fe37c843f00a12c461a88b1093774a544dd938a98033f1483483ed090a0abc8e84815808e2e4a20ec8151436107451b4b6996d21f2a5fcc3a501d203bc42880f10f9604d42884891814a22424afce870a22257c4a9811103352fce02a8416978335b48244b938f8604525c0cc65194e09ec4fd481d903a260a5b3d4e1062d25566b68954924b0eb449244039862100a5abc8af095d2c960ad81148e672e84234847d0e652c168f083ed20dd1216242908e91bf237c8e9415b82b605440cd4ae58e86132626492ba95a718346f64ab99c0e2662556cf9f099e24044c341f983f23f7a53ecd6d1c7d29be23e8f2a8f970e9420383ff0f9528a623e84691f152616514898494c75104949860f28d929766b691428663066c1988a6e94b315145cf914a949f25bc49949878a46117a499c9331ada451a39fc73f130d161652c8a290b0a11dc5274a59930a1614935847d24e1293e240926e946730cc644833f18b51cfe240847714f913c639f84f0945311dc240923693973a7c95d8316932f040c25789738d4e25ca19ad50117020cd24c3cf6b08fa11a49334985a46611f491d4335866a0ccc306944e92ff42cc1f6925489f713c427684fb156925e609684e289df13bc64b496f92de33c24b9c6af0d6e22c24abc16f0252214a498d293053203f408a44c989922e020c9d29303260452264d50126010a9e15384c8903b26a41a489948f0b20743c245178a2e1722495c49725da0a0246fcae52ae90a9e514916f054e47a2457c6af0d6e1aec458479d8b761e72068c0d10531227645783ed21ea121c929484b972633cc1368b2490672ab452e826d149d1f665ab8bf904e6272a396c5770ab11bde37b8be68c97192c3964701985234e462c85b31a791bde4bf8c008c97237c8b182c3218115c651c80891571057e0af851483eb151c2a48d5f1189047e3ec8112809f047c027801d12e5047e02786cf003a164c2f485c710ca21cc33894c70a4101de34084e8809f013c115890b023e01dc485804f0456046407380ed01de15c431a92a303ea2eb46c08c8f20fe404489f8a631b8915c603b811901de242c027822b0bca058c0b0936104964c6c31a89b5130a267c6c084f915a6265a03bc04f0c9608ac485857100ee54c417a464b803a192c96140778ae254c4027822b121601dc2f293611626292c5828999011241f47db905904de2f022b8c5711216013c115811f803a047a2b8c8330bd6) (ReplayFast.packedGroup 6 0x454189868f22b61aaa08ac999163e2c8c5258af9162e1b1c0ce8346803f026c04893d7060a4c841a9824d28a24c8419e81ad0db20bb418983c316f24d9c1ca92951af213ac8c8891d022a03641d283fd003e4d5457e83fb033a051438587110f261fb420281c715e655f45804405967a2d221fdc99d135226944cd93cf1341007e1d283fd191e0fec0ce84050d1a1fb4388801f0292022457d4405833a2cb457a8b4b16062ce4044875a87fb291452943fb935222ac4c989830baa26521d2c7d51322290c5748ad70d8a06741fd438ba9e6182412e894a86eb35042818d79086a4e345ad81ee8123026c187830501220dd4124824d06ce0e2c20d913125022c749c69191256223242bc8bb68717026c1878091049a0e2c58e843b204d0e2e04d830f060a0244126838b117646421c5c09b061e0c14189809106a625b2164c75d04bd0ac643786191ff22e8a153c405173e3f72149c1db005507e60ff82171fe9031e063821704163f72063c94d03f102461c9809b06ce024421d888f060a07446bc8bbf127a0aac063931905264a8c14b800f005a216c0f682a6818f223c21d80c72526237a155c9c717be09e456d42a7a45a292415890e6818f223c21d864b018d078e44b92b0818f10ec37b902715b5024604d830503a235e45df809128260a4c0f4919103a22d02048c09b060a2efc14b93970d4a1a9c1c98367127a06a40e883c3078e4a5421b943907fe101c1d294290122031c07782c8818f2efc1c9889f1cd6142c39f87d9018e093c04a88530501031e1c9895713d9024604d93970d4a0e4c1b3893d035207441828091054e031c12783fd021e149442840c781360d9c048830503a206a49cb86a5054e2efc14b8393127a0e2c1fe8247018e2c9c53a8a0c818f0aac51e865303c6031c4b141e383c62072155c2ab139d0e2e1c9931910a206d403f8252854f2efc14b8393127a227c28a84e10e7e13c445587d91066212c1538089049e4c641c590428b0b21d4285816e88c327245f4827316a9110e3e28252880b02bc82a892121650ac61588edb0ac245d48ec866b1ffd0aae28682ab05860ac48ea42aba1ba0aac87543fda32224ac56043d394720df651d89dd1a4227a2149c247072621341be829305310e2e48182c30562475a198cc4f1a423422164c80b14a9078e4dc826d146d035e85280af2049031e13c826b1755026e06b809b018e322c61440c781ae026c1c980c6831b025c44a40c7927a2efc35694c307a64d9a04dc09b13e2026c13b80d70136031c124938d086a2efc00e824d044e076c6008309049209440d5810f080a4a4c2978533144e144a04dc0d7018e09341e1809b0a8609c2051ca530112269a04dc1ab078635e41e3842b123a04545df801d0492093419e8699075214cc1ad818d0136028c0f192cc813735e448e81150d32272c065836d01b20e5420d8bbf05da513c23087c70d12026c1428299261e0c3413091910b960e0c5e889f7070a323c164874d0e961e643f583fd28b22cc20c6c35b049209440d58309080a24c4344851326c60e2c9b340a188fa028209cc6532ae5031e09c8331018e093c1138270818f04e4138813913e20cc411381c9048e0c5418481390726035c0d583c7088610ac0878bbf0b922f1c94980c70e321aec0c686ad068200d40b78f4125ea3e7c99a85848e3306ac5628b7f0e323a1c02887430ca61f04a6a86192889194e24286531d3642323a1d2372ae61cce30c87c08e332b14312861d015a301c9b1850d19d611a47988733237e46740578b768a1b42c481980af131902b6978850d015a03d22c2cb7f136e12d4312444383562f1c5c9443f8a462ab2198c139087e4ac4198443f82720c245e0413994b204e421f824f049646445cb825f014e09841c98faf1776028c5728316887f04e4615813914b2035c0d5825304722cd41e18443062e040408a8d79177e357c21f44438da23ebc336952b04ca1904451443f862e2d9c3a186b72622099209cca5906da0e4c06b813904ee4e3c465413994b2035c13b839303560f1c9c783c3259a10fc21587190afe16c448e830d274a110c98c853304a6096411c823b0d82214409c84d10b0a0e1252cc39314b21b742e44a5986da0e4c06b81db14b2092c9c688cb086a2dbc600d2c5278e35525b7c1ab021e01046ae8b0e919706ac21f89f52972232a52cc1db04362efc18a830903e20db41c980d70356094c12c823904762dbc52c89711802011c44a4c0193e60e4c4288853021e03148ad8ba1033604e424284d5130929661c981ab07860f1c21f8e7d274a2144429805114b255cc600848508fa527a615c24706c24f1c12f4c29977e24f456f862f06d252241ad47c193aa284a3b0cac50ec21f0260cc3e92281304e36888e0982305bc9a88106981f149c5654c0398f20a045ec443f887e0f1a48dc7332ae509de5cb891b140e09dc4f54bf9a71a3e9c78c4ba198d232fc13d89fe81af526406b4b699e26289428a4b4d97420fb4057901e9507025404b8b4c90db2f7c5e4827b138d035e06b886d012e02541288393049e2a0c1139191172e0f1c1e18437074a2d360d1885311292a0e06b8a8310d92cd68c88b96950709441c989f5839a0a7c04b809503462254073839c90db035c127825110da089c60180d7049e21b4541493d977e35e449e8ade90db))) (q (q (ReplayFast.packedGroup 6 0x13262d185c714be08b412384c881c72d7c1378bd4818f0a0442c851504a62b8c3e280e312fe031a0a0d02f24d649b4881919f0282121c0c744c98b46013c1e187eb271e15fc38384c9004e1872062c385018920de057908a870b00741aa886f070a20dc438c01f023120de2d29318870b21bc2d28599177e20549d7838504a6007c1bd8837008221c407594b890e32ae4138486f803e19ca1c2c01d070a0d562e38354870b007c1c248638c1a219242ccbf7180a13e45f34837857a2f421c2c11910b20074437837b106e19cc438859926322efc5e3881504a61b949df93630e7e0e1242cc01d10de216212cc25910c521be2e3859f10b721cc4ba4859823220dc5df8d79102a4c6412981630dc9213ea80833303160492425c00900c920e690683f520f120de2d2867290674914812915f12d6497a276c4ed09f2356a0c7c033031d20be3838ea29043519c15e480f8d4a203a385c6490e1520762ef8924903716e456946dd803a1b7240ac1bb10ed1c3e340870e832f13dc0cb41bd837a20e2331c0410cc5063e2b5818e80df0674037480f8d6225023f5c83704551f661979300878316741e0857f044d1f0e05b80b51f7d1e4ea6187928f83007442e881a8f7b087c1e34793a6620f0c9d288d48e9b1e745f5927a8e87357c94981010b0d107639d939e858b213c95340c5803e031208fc83f1d0d0316062801d058a093c1238bc70346047c3a19318858b2efc062801d058a4c8c3a6841d023d1d3699181a3054a0af46af80c9252603b409587570d8210de3ae8270858b03145df82c50f264d3420ecbd101ce088c53d839d839a0a7c1ce42c58346007415282bd1abe032494980ed02561b044488437083a0a6a15fcb9f227d0af615f874d058a0af485e42c5856e0ad486442bf858a0afc89f82c321751e6611d88608f27007408f47078d4e22ba14dc7071d760adc15d9142818b007ca4a801f018a1d1c00f829b02311d6e734937512891c1e75d8b51226d0a6e0628271018a007c5e882a501922efc3838aff05350316062801f114a2dec5df88548e9b0ae415982bb21d90a4e11d8292887f122c21f40c5818a33a46bc801f03560f1c215837f9512046a062c1ab018a1b641bf40c58eae06ac5df801d003e046445294c702364cac06282990e9a1a9419b80510eb6093c12381c90ec32f1c3e1475b914a531c08c80c5177e0a6499582a50faa211442a88fe8e9b2efc3ab8d791e46193ca638aca8e8f4c6408c474383921f0c08d4733a846076441044c989924b2a38cc8b5052904360868eaf101e014a329cae70ca51c2e1d384aa8e0f4c6453d46f98a921d1c3de46f7942631f413d8d0c873f0e7c1ad46ab8b9235e45df86dd19ea2202147c2d7051e210a347d2951e323032208c4152562104232dc253013252e493f829a8047008c20b462583b6216230ec85903dd127e8c2849f231115be18b862f0c8e2d9a209c413062d14ae1b594be8a2f020c129440586d20a521fdc23b05910e966b6915c872f0d2c5884375912e3bda180c63915790ac610f867e85572d6c0f541ad96fe2b1430c81ac85070c0418b41ad93aa26fa0d3d56f014e02ac1d9419390864f44164414b8c3a0ac20a2d03503fa469200fc01f03260aac00f85c9275e16e42de81a70556052ca28801d028a0944126801f0b9233a410f86dd035a1424077955c835b007461485c90b722f1cac88bbf05063a2c9d083bb0d4e431c22d81ac850700742e485bd06e9051600f85c90b7a16e49d782ab028a069e36885a5072e2b5445b8282828b052c00f85c90b7216f41558bc72b222efc00e8ce9043e1b74701822104a6025c04a801d034e51441d292f528e214240a286a7077612449a08462874b18941d2801d11290e960b193630e7d052e0a5801f03271724567831518b9052e00f83a5003e052c2d281930a2e0a0e1b382708327007c2d283fa8297007c1558ce9043e00742e486dd029652e45e38251264208840f88283080a14ac5bf8761158a29746b681930e66452a295d321080a0eec3128ac5145e3abc49544058ec231e2141c22125be01d4039868d0389064e6b68c188297007c674830f0296007c1558ce9043e00742e48bbf178e1b740c9828309361894479868e85070d6c9da8283077649f2141c283028a1244a4e846285074d8c0d64193803e0aac674821f003a172436e8bc7177e052c12482210b06064c293852b09d60cf40f882ed06b61014232830916fe2b142b786390d561f0430c82830cb51aae6b68922880b144c34483091261064e15592c5003e0aac0a5824919d200749d78bc704420eec2948193102a122c1ad8369061238dc2024193977e064c289468f913a2f2ca6a419386b60c240c986888297007c0a58ce88d1b1c1c01a8a6f0df1194e68484f51ab50aae1558367003e194c28b466b9062268a329c30f0555192e05b80b5173e3ec22e5d02903fa4662278c1fd03e63f62202cbbf121e2b2a155c01f05560ff613883fb86da145a1d2c6692a310dd60d18bc702ca2052155c01d003e087c2e486dd16f506b639f86248297088453d4145a0ca126a08acd6d16d9026e124882e803f026c182801e8123464416b814a803f007c04d809128a24c84126824906a64f5c1558115028a46440d6836706ea04720a2cb2315f22bb469088d0822b4c841a9824d28a2) (ReplayFast.packedGroup 6 0x7c016c02d004e007402781cd053e01fc43286010c06186c19283c680ff16542bf83c2805b00b418a807e82e7168c4548226827315740c7407f804e01fc01685a3003a0f1c31786030c0218d424793a70be617ac218861b046e20b41b392fd01de01440628f1e80ff00b403f85a3078d01fe01680270be617ac18a94c311ad00b62e38027003a00b46a79319017e04e431a86331a4a05cc3678603078e17ac21888d9085a2094416803500fe073403b850b23222c9c59984ed08d23dfa09cc01d004e171c01680bf2632353c1e380c710f203bc38583c70862123c232801d27d20c3445483c323224a341d58a7d0271047e4aa82a6818f031c317402d8b8e009c00e80bf005a047c31a8d250d9e04342fb85d7034624da08fc01d004e171c05f802d27f6047c33086cf0c56174c46d81a327e24dbc0c6416d979e09d44e6411fa74e545c20982dd1d0d02fe334862f0bde17a430180bf11ad00b60168027078e0436a6188d8805b54c401685c7004e007408f88790ba60c4c9e3938311524644132810c8273014459381391265047e2e38027003a18bc1e380c78c0617cc2f5861b017f23044ad402d878e047c01392a3005a004c123824f068211942e385e5003a17cc2f5842d0c36235c43286510ace0f0c24989bb074e118c1319501062601444da80bf018e04e64938b44818f031c3e5411f804e4a8c0168247049e0d0423285c70bca00742889501078e0f0c2f985eb085a186c4dd88d710ca098c32885670626128405f810d959a268a05fc0bf021340640fe918c818b194c54f8abb09e62ad203fd307088501f62b3858a804f03149f4811f00fa03142e38385003a009c12592dd297201fc08c933129864f1c9ca81090b2a17bc2f493c5048215042094109878e03142e3807f00fa04641c2831702020074086407f823e031401392dd0496093ca98807d0b8e0e1400e92df00ea01cc9ca807f0b2a17bc2f493c5048204240888282821304244a2882115c501fe03f852b038901fea988138804f0314a98811f00fa009c2e38385003a01fc08c94c3062e22640b685950bde17a4432846b0a46052c24a41c38be623020b6c3c700fa0e1403f8119062e040400e80c50b8e0436a9880270be617ac46093c7298604644af955c80ff047c03e8027018a171c1c2801d01e24c64074825302da0c5c088810f06d622645da807f021a16542f785e9064a219411b868108d60aac209410d821a0f1203fc31706d6094c40992b100fe0cb4209410d818a171c03e8385062e009c07880e9176a043400e8899021e04442f985eb06d60f0c4548563102505b603e9319018a54c408f8385003a531c09c85950be217bc2f48865038611ac15289cc827339a409c8a5116860e5c42241398faa290c56c8ae9069e211208fc139012a025c013801d023d04e6a048026824b06bc2c0868080fb03142d183c7018a168c0f880270b8e0e1400e85f30bd610c4216812507862d3c9c587eb044e0c24123824f068201f4aae849711d614442678b6480fb4e2c98d83410bd617cc23285c70bca007407481110e2e01f42488523109e21942318b6500a2159c26c816d0272156c32680af06fa284203ec3410a22540403e813918ee0a3c506413980a204e451c8c95051f09bc4b2416d8faa04e45f3407d986201f40e24125818a17ac2f9802701de05b40d18457092e530c9e3812481d703ac1ce42698f22360212cc991138a09a44d541c3935e0a420a5c51111f6184a06bc7c301ad031e41b9016804f03149f480272a62031c123824f25464c64007801126624f1c5128b69272a0cd463c899e818f009c0629531070a00740e194c3018e0f1c2ca85ef0bd22194291846b0a960a045fb40c7870a031401381c3278e4cc400e85c7016654c42f985eb0be210b49cb83c3062e0b2c36088c103461454063824b066a31e452740c78a2a094c06387d90295070e00e85c70166044408793f9062e0dac44c81c3078e0efc2ca85ef0bd21dd419288650d02261c235874d129e104a0e1c01d0b8e02cc08893f9062e22641b5810f0be617ac2f8842d11820f0c0de85b116ce0a0c2b18bf100ae0cbc14785ff04a506f64c3860d270621920a5c5b10e7e46441c386ec8167531c02780b3078e0efc2ca85ef0bd24a540a0c1bd118902ce02785f30bd617c421683c311524a545eb88ce815b039c1ce4027818a168c1e3801d018a17ac21684c90b460f0c05693c7004e093c12593950a85009e99893470b4607c4a9885c70bca4fc428a8027048e086c19a8c7912de48ec91c90170b1e0502013c5a30786089c02388a905261c1c01340ad803a03142f5842d099217cc2d185c7022202cc37292f1029607241238361068202b20a5c5a3003a089c129868d11520964383933509ba1f1a059c0c50b460074059824f13ea089a059c0ed01ce007406285eb085a132408781110b460f0c18482ed0be64d1ca9885c7070a0a4c123821b06c2298c05993830e0e0ea443288a10b0902ce476814b130e02cc39f816f025a2fdc3808d42829700d45de81c30fbe205c23e8a328167142c78984eb11da261c0ad82e900fa0ee473585670cf221640a58bbd0a1a28cc6a1855b0166510c4b388d28a1b33ac0578f30829714342a2814b2ae6563c5198b4d148121660e18bf7139a14345a685448527089c12982930a85)) (q (ReplayFast.packedGroup 6 0x4c5a000c00120de401405780f5226608242b28dbf0e4e1bcc37f877900622df48f1803723be01741664037809a566a018d06f01ea44cc8f08b05006d000612890050002478c2f880f5226608246df87270de600c415883bb29ee477a158d1db0aea03d42d382b106f6473c1528d16800303d489982091b7e1c9c37980b7000108162af8211032a1d2201dc55f032a00ea07ac24d01ea093c83740f5a00a476c10291cf048e46ac057821300da0ad40e4827d22f608748f580f5009a477c1e992cb001a0dd207ac06d005e566c37586ef0dea1bec3bd808b027604f487087f50b8a119405c80f484fb0dc4109804b1386095c13e853d0e790ad610291cf2632438415a8990840b401424a91eb042e093c837802f015e157424d821b22f6110c102449b801a266224ac24f20de4014057801f0be2003473191e288c741bc8f48e8d23c1115611092a28887179400f43f787ee397a0fcc1f91f3510fe0738f82877308841dc4431a6f6013a212c51b0a3233e2210c19109510b6616c80d080f707c413b94392566029c98d807b0322007421094c90b5a22cc2128c1d10a24f1a212d19703fa408a210c6d5023a4abc9288734880b307408188b30b590ff6087873a87c714bc29886d508690f4e00693bc859b15cc1dd82cc878f17d42f6843e819f033c14643c58a06113c44185310d5e51d21e0c35b0a2638ac3e28688877f168c2d08b7118390ee610e804e87573bdc5f981ee8753329c4fd8421193d0e9e1b683670e690e961d684b0873b141c993408d811a2e1a1cbcb1315f2292c4cc897b16450e1e54b831b15190e1678c84190316060c0c88cff11850dfe1b1835f18110df65fc891107c90da640e868086c30eb441743558936206c24b434193fa278c4f58a0b08aa27ea19ac2df03d10cbe96f92d927410426084821703fe3fa2196c1af05be200218dc4ff09e62a3a13ed50304ae09f439743199bf20e9217bc46b0b8606ba175c04d0dc106d60a781b48557214c9e342a789e2444214ec0cb0cbd0a0e319867281031064040828310590a4e6348c1505ee3302147c1b900ba00aa141c4df07c909a638384b284c71bf406e425998463484628413189aa250a02fc4e900be04c20e7c26904b106f64f089bd039e269a0a2c145042e07fc7f841ad9d5e21ea0c7c4050e2d05ce7b285bb1d260f8a05fc5fd0e5902169ca88bf04c1009e8598fbf04224152006c085017e0034013824d0b4a007c116415f98ee28341378b94823f24b42734085810a02fca8c4085823e05cc05f800d03e2009c1288249049a007445283bf078202140af864b031e06b415f89c10e6653520d6c01d035a151495386990bba20ba0c7c18f0445057e5788aeb037a195c3ea82bb253a245c7ec408584460efc02e83c1298e22949958119177e4ebc5e3888111121cc40428263123a21443ab815e837b0afc23e89e682e7009c006824d017e007c11181cd053e4cac452822d0b3a05cc3ab81ab177e220428f4173817e007c0b9418f839a0a7c99588a5118e06a497d822d0d524a9c4774173977e0034013824d114a08b45e387c0823f007c05fc00d004e09342d180bf045904365d7835a817f00342d18027049a089c3de800d0b46009c1268227039a0a7c2e3801d0be617ac05f9383132e218c45840bf801a009c126817281674c9c0f7407f8a36147468e402d828229e2006c02d00fe16642cf800d177e2b84452888104e1026e5d889ee80ff0034016801d19d2171c059402d878e0034016807f035610ac6bc837e80ff00b4013809b004e00341268e69004e00341c0835315c24bec4b6402d801a171c00e80b2801b009c016800d06b20ff4013800d06b200b4124801d0b8e16542f8859f0bde17a4432831706d622642358523266a2d9c4be83be801b007c016801d0b8e02fc00e802d0b2a21942f485ef0b3e17c4a9885c7004e0944124824d021a0d9c1a98305001a11ac4cb831b263601fc08f818f0a2a173c39f896f11f9063e2cf85f12a62009c128824d08ca0f4c212929d1ada13c42e582af22f1047e571818f139904361ad893b062d031ea6188ea80ff3944335402d803e009c0168251049a54c40de807f02ca0f1c077842d11b218cc14e869f143e2c9ca838de280ff06f42e38027005a068c124801d018e043469286350d9e01fc2fb410d823e1b3c3158408818f06f42e38027005a0d5c128801d0be617ac063810d0cc218ac46d93b70a0e530c33341bd878e00742e38027005a0d641aa831711320dac1ab85f30bd606bc14180ef17e206f445e88a908250a0e00e8027005a0d641aa8317048304049cf402d803e00b41e3411f8c6a4e9ca8b83c5169e25f42b781a927b201fe2eb8936805b009c01685c704a2093400e85f30bd610b406383130cc20d6c9798369046e541c46c84652a620314288807f2322047c4d1402d803a0d541e385eb0be6171c013801d005a0d6c18b81011132230411b807f05d5063e1358964805b009c1a983052a6209341e19295232225b2013c027005a063c12082832a321694a9d88a5045a091c9534283823254642d2831926724cac1168247067236949c28ef70785098e1118ef7077d09061318241005a009c1478adf01de03c4141428f831e0462141c01d177e35e42e495190d56205456a865b2709098e016818f292a09c2120c747031f) (ReplayFast.packedGroup 6 0x5721dec3d321990eae1ff82a2874f17c44384389849e091c10e824d208a434c86690ed015e01b413e436b8b7613347668401004216a42f98bc686d353f473584190d5e50c219accd909fe2a42192c3691161038e07189d2853f3ebc73c41bf864a09bc52d41bd8c8a22820c2cfbb07da407208ad4d529b228fa01ac087006a093c5b64035806a06f408a86ad030a14c40df8203145106fe0df869f1ad9080e06593ca837b0d9c1b68b7b053e073401681bd049e089a0dec02d022a093ca7d82030d5a0a7c1b586bb06da0d9c3368e9d15a206f208ac24f02290a76a5c865e822b04541b68367001a1cd208ac08703e20a7c5b681150aca00d423b8469079a363c14e8d9a864b2a1c542953114fd0c6601c892e86271b549d842d98346520a153c01d15050a9667b8cef189a307c2d98cec831b007404a818c85130a249cf80ff034600745418de085130a24110810f01da039c09585870eba03bc1ab82a5066e1a0c319952a854b0c341898315034624c4946860b0cda1b3c138428984420996016801e847f092c9a8422184424a2c1ab817e8443068c076823f03ef0074430417f8256298c19941739a4a4e4a09ad011055e3ff2089c46b05b1041e1c986e7089502f62a584971981020e22d9363274901ee35786a707a20cd202fd4110fe500b62f883c902e6017c2f485f100f6168c2cb8135017a044ca6483d9010617bc0fb801d077a14842358523005a088410f817f09224d0c96c81070a2d05fe65e873f25b214540b2851682e717a42f781f70be201ec00e83bd0a42148c2d1854b11d632f2089c0830bd207dc2f785f100f600741de846b0b46165c09a805f017a1484291802d0442087c0f88173022623ac1df831882e7165c00e868109223a5439f83bf12de496a089ce8d0a2e0594083c30f0219017e03d802d043e020c2f485ef03ee17c400e83bd0a4604d411085970b462e9c7a994c9020e044c34080771cea062402f80f12661044e288850b0a42148c475875f02c6094a083c5e90bde07dc2f8807b003a0ef42908523026a124415240838bd217bc0fb85f100f600741de852108d6148c2e38135005a087c2cb85a30492092c0418ba71ea62dc4a64810702261244144410780ee062c1328e2b020d044e28594090a2100b603d81f70be217bc2f4801d0b8e0ef42918521022612444cb85ef0be201ec00e83bd0bd2044c016859702fe0ee40fb85231dc6168ca64822302e60a9637c8289877e340a0bfc5e90be201ec1dc802d0b2e168c0bf41138bd217c403d83b9005a165c2d18135022605fe0bf8222822701ec2cb85e902260ee40168173044505fe9de9469075504d62e385e90bde07dc2f8807b003a0ef42918996822717c403d85970b4617a40fb85ef003a0ef4291852108d60ee40898251054a0f245ee4113803a0f24089868100ee39d40bf81351091044e288850b0ebe03bc08940bd817a568ca83418f85c2088a016c18f00f6165c2f785e9003a171c016418f861201ee006807a829725cc255407b83ee17c42f785e9003a171c19286af00f615cc43286810a464cd405e407b8be217a400e83c9051201ec57093e9054e4c649bd825129920e24011840480f70a242f883c903ee17bc2f4873528d2532403d80ef01ce03b498c8a7310fe2ae43ae818f0aea4dec3f38591049208e40ad88df13e626145ec407b8e6a17c41e481f70b8e0c942f4807b0b2624340a593850492021203dc73526f601ec58e414b8d5e17c42f785e9003a164c2528867121a1a044fc8521029616d491442898bde00742f485c70aa617c41e481f7064a04649e3841729920a9c39a92b312124a9c9e9937b051216449cf8247049227e4486801b1076300a153c5f115c24fa49bd8b1d049a0a9a1c4ce5110622662192c5ef003a0c9426188730b590a262ba8e530f3e4e14ac941f7801a0e9c0f885f1053e0a246c6804b077207dc7264289803a165c43285a10b4607c42f885ef030a4abc2f483b9006a0a7c1b6836717060fcc08a8b6d08ca11f41c48c1d07ba0f346d341f78aca53720f9c21d0cfd039610682b901c905761048db081eb10c42d74001800245ec802804b01ea44cc0fb81f302ba478c2b28289016e3e92144c15d23c60fc41f483f308c507ce80281f308864784000917b009603d489981f721c205748f18a2109060a248f483f3099a3a248374443800245ec02580f5226607dc0ae91e307d20a262b2828883e705748f1800122f603d489985650d6640120aec00122f605740f98257049646aa0f9c00122f6110c2f880f52266208c38f929b03e6506c8ef83bb1502007c111444381ea44cc000917b23d640141e9c56b10461c84371871f253615940f987cd0cee1622158c2730409057683780f5226615946e29004806316ec5dc40018062000483780af2009000600091eb02ba179c8f185e501ea092c0068251087610d48ed801f07024e344838ac482bb00c407a9133000247ac105855f007e36fc393877902ba478c05a906f12420e3c1f883e923d2478474685bb1c5e28820aec00123d603d4899855f041636fc39086e31d92477c02e857f0e4e1de401881b91dc2401405787f51dde41bc232800d27ba0edc226840723c20fac8f482b1003e10bc28a8097012a05721bad2b1056b092c44b42b1845a2d62018d00501ea44cc00091eb0416)))) (q (q (q (ReplayFast.packedGroup 6 0xb120a2c43306da1062005c1f1001504961bd808f93b627ea005c21904f22dd2003d191049a098c8c8800b042a4d840ff855d000e10c42118087036e07c498c801f048e4a8c9b285c71fc60044047806d1fda0c642f985eb07da0fd47f5814514ca49ec23a812511820426439808b80aa0c5a005c0070846021c8c881f11fe607ec9b081fd02124c6400f82471f9a4ddc98d8ffb04ae002c16182a903f2022c801400b8016295a045d2a30026004400f85c7048e55c404595172a020c1c1f289b507da40820fec24d2321001e2119191049a085c0fe80af087e432c01c8109027a001c8d04431a32207c4218821703fa110c98c90ca888711fc8d04431a32210c421f8fcd08fe40c221fc1f1263110c68c881f103fe10c498c8fc6886311fc7f744238846464421881ff049e3eca218c4232322093c7e04423a322093c830441f825e064c0ee884c8673098c01685c9001a4ebc6bc85b9064e169a05ac4810169064e11c819286672174443405f84720ccc0c5805e825f0e4c11c82430672094c09781c90056076c164436daabe10ea1b3c4eb16262c545638b1716462b6c5768af92a16175458d85051495098e1b68367039f00340a441698b7a037601685c881174a8c0099524801705a40058bd1139e4fcc754400b834a4acc0e7400788fe002c03080070012098c045400b8de21bbc38286fb0016037201bc0af03fa107c39b803688432c244be441f809a15b40fe9502882f0034219440598d22c5c13a89fe8803121c479848324d90fa609384db1a8e4a1a1ecc02d1cf10b1e1778287058d0a760b1829c83d30f64a5c8d3f1d4a133c0f481830a5210ec21985d7120210621ecc5270a290f3601687fe806b00d433142318462209a100c033040106f62ab81bc838f38cc0e343cb86de052207ec0fd087d0e9635b8420871719241d240a5814a2c32099c13313010d9635a880e858b07b42a481b9058a079a1b1c1f10eb507d6a7a838a83bf15340fa41bd8a9206f20e3c6650ad106fe0dd8a6c832f108c20f8cb4829302340a4819704de2e420cbca0b0293052404640db805a17da046cc6f18ea1cd44f8801d074e052499e86c513e22e0c06d8c6d09e619ec28c86d516e60d9496283a30836319c2e88f4907961e543cb87b706c61a8c2628c090c6e10f495d808c8293077c39a89f1003a0d34ac086d5170605240e3819704de06841f48b85171213e430f87ef0eda0e9ca5a82fd2679065e0ef89f12b021b540a481c717060d344d889ff09f20f3499e82fd258a0e8c20d89fd032e067c4c48f411406187ca628f48832f4cf45c189ff09f210340df867b140505264f8958117061b540ef834d0d924bd40e3814904de06841f48a5b171202240cb41c78e6a27c400e86150c324cf426585a10cd905264f88735003a0f641d38a0881b71cd44f8801d074e27c436a8f41267a27c44f581df17061b544148a7f09fe02241ee8c6901b6052438887ed038d0fa61378b5304de27c439a801d07d20e9c5c743e984de2e444f8826f17061b5430c8f4107d2296a0dfc9f10daa3d045c185e5267a100413781bf170a2e4430b83e916a5100699e89f10daa3d045c189ff1312282c30b89c707d30bf43aa43d993e2560436a83d914060f76281936687b3077c30c834d05fa27c4ac08b830daa19ec279840d033e4bd44c443d18cf610321e6c73513e20efe00e83a789961afa1c4c2ef13ad077e0ef89c686c70d8c36286390d450a6618a867283d3040c29284c680ab00b402a934715c24fa4769800d06a602063a08ada80f7175c00694c880ab4fa412686d71da64d1c8c889470bee4fa494a890b03520d9c14c81e703d2232403d85f90032006c02a80ff0a8e152446d87b9001a135c0408d4108650a6636b8ed3268e46444a385f727d20034124938d14390786941855903c20a621bdc37b27d20e221bdc35306f60e26652801f07010dee5708ed312e10de625784ad0af60ed2135c5650aba458210cca07171a09ac58f421384e2007c1bc420ba87215fca3440b58416084c0068219221202d400f90e5220a19cc32c822d1641086610590c90aca084c7e783a7079a43ea109c20b219208247e7420b816a007c7e780b521ca084c1058219049e41140578389048e093486990ed00da0dc413e90cd26ea0dec5834219843202d41f68bc721ed082e7e790e5042600cc884824f048e411486980af036601b4911820b02a643341f683f521ee441c1df90f1009a4bfc1758d27093a02e4220846508ba44021dfc00d0899054e2ae8152841702d487d85e7001a281a0a9cfa5000e299a05ac0b51f9e085c1df40b5841641147e7802d049e003486480b502a62e7a1e6c0b71b610866127904484173f3c2f280af041643340258219005a089c88482470ad61e6c869421984163f3c05783cd048e08621e6d0cd21a64c6c4c7420b9f9e02bc006820b133108668648219077f00b488442199f9e02bc4cd800d0b0608640a9c15321f5082e7e780af005a442410590c90abe3712105c00d049a086c8768d2d21ca0dc44f54195807e157c10581950e110ef62ae82171cbe4a847644153a21217941028749077a43c43938779221238a43fa8465001a11349ee93bd21ee101c21783ed07d64114883851502a620aa0aec20d29b902d60ae904507e602d44fd415d849e43242b28fcf016e) (ReplayFast.packedGroup 6 0x23643592108053142428284ad28a2023422b811905da4e7c0808c6918d631d46368c09005205e431d87a9185e1f5c144865d18e5023625694510a0a14240d1808d081a4a2c17983331a960de2199c1a30a0a12b4a288509011a103408d80ff05e64a2c293833302e60de631a8c6910d6561a199c52703461414a2881510a12023420684af251622940b2801d086a0de45df83330c9e11aa1bcc5490bbe10647d3817f06f218fc4358534895f4ef41cf804f1af1023607380ed0346043c24b875d28a20232256d45109590f6e0d1801d021e039c076815102b622441d9c2e907650de61ed81ae85e71a449e382f28107068c1bc8082895b141425684af020612c471b84570c8a3e7a257c4af05da14142848bc5051221a429a44ad8a0a14240d184ad178a1b44144846101fe015c24b44ad8a0a0de6081801d03464e7c24b80e701da054402b889101c20de42a48f9e8107040c25684b10c8a020a1edc43f07b61a2a257c1190a1210345e294bb10d20a243688505003a068c07681f7003211849f68191095705cc254c43506672b7c5df8333178e10620b9c191003a013c0b981ef272a16f41e644a596f20eec3c944a1883e2382206c1a326110a961a6840c84c70a945f241e984c607a21b5c26306d50c9613183248937098c314449984c624a20a5c26302950f1e13183c68227098c08940cf84c6033a1c2c26307090cb6131832c836b098c0da42f784c60bda24bc263164912561318718817f098c05f449184c61d32243c263161d11ae1318c0e82b7098c0ad440384c6100a231c26317e1038613180e088c3098c534445b84c62d92225c2630ccd0bfe13182fe8887098c311443f84c616fa218c2631015108e13188dc883f098c46c43fb84c622c21f2c2630b810ee61318498873f098c466438384c6235a1b1c26311350d1613188c88677098c415433184c61a4a02cc26300b10ba613182e8864f098c2bb431f84c6186a18cc2630c110c0e13185a885e7098c2aa42bf84c61502155c2630a4509fe131852084b7098c28f424584c61f1a0fac2630979076e1318326838b098c0e241af84c606ba0cdc2630335064ea2d844f26750496131825b0b2102d624180b4822b098c3148244820f55fc4e640f381e64e7a07ec0110042057a047c27f020e04540c98125011e007412b92b3014e0aaa047c263022a04942ec8193011e00740ee821b0346076c161886503ea148c07e815f01da011e04b804683b7045400e8193011e076c9488853024a4e7c15393c707fa09249ca42578022095a136c35700bd064e0628125803e041a062c2f30be609fc04781070606045411c82f30d4a17649e9818b06764bb49c693e703260afc01681250daa545c0068f65112e5324715839f018a2f9c93088330c3209b2181c2f30daa09fc15f8d0718420cc45f342f3811e045413f82bf001a25c4161c5c70bb2007411c93d32636062c0ee8559046e182c47b42bf811e045418a82a984c6007426585a10d9e1764337852110ca0774115426d84da2a820c9c21b0392064a136c12505520afc13684c118fa314c687819f2aee1da43a986f7022a08e4047801d26364e540e681d903ba062c6128abf050a23da15fc2ed020d0aa60838315011d09b6092808f04da343c18a810684db31f40cf834502421b2c17e83730ed21d943a9875904da309413fc08f0612041a136c115050e529418f81cd045e4c6c37b4125811e0c3c083410583b2508c11d8104820f023c0928107005a08b212cc26303461fea083c00d04c609640478115024a0ee411581dd003a041c26588650c3625d2083c259024a023c0e483b9022a00742ec822b03ba07640ed85f3049a2194083897084b3023c08a8125077208ac0ec801d2936093c00681c9049a107c4b8425780420fea092c125001a2e0210cc1ab1091057e312887e824b023c9eb8ae11a0e023c9eb8be7022a023c09288c7252206a4570801d0432057c42485448433088c047415f811e04540ed8119022a023c09288c725224f5c57087dd03e200744288635057e0bcc6104125918e4a440d4801d03922182047c26d164e057c0478383022a504c09286512b12096412b8d2104321c8c98c836284db057c04783810705057e047838302be023c0928115060a504c10c825704b23484ac44259942609e4686425797d209e44e44219984609e44ec415f811e049408a8383060a504c5968aef15f6348456e408f80aa023c5938ec5011f003408a827f011e2c4a092c12502be00b41c1415f95c22cac508827904ea342c02a8c7a824b04540928b2b142209e413a8d0b18f609fc6834125824a2c9c131821902be04542ec86cf29122cec0fe4219824a2cb40af811504322c1c4cd81a10b8e009433c801d0d9e29341a78b2710e6304c33a861505da1fa210cc11504fe2c9a092c00d0249057e5708382822b045402a811502be283c53a8b291a1a1184682954707024c84685830306a609620afc15f1736057c4d9827915920454230821916d60d4c0e84219972a551c1c08b99060634845b1415f822a09cc136899b02be0d4c4f28461142608641888303142234844ec4219870228320afc27304da266c0e8811582be04520ffc6d507b9057e0af9531029107f62e386cf005a007447041fb8bae036a0dcc3ff0761042613181b9118204240d741f98d82)) (q (ReplayFast.packedGroup 6 0x7d46b68e4883eb01b4126821d1e16362474280af04f904e60018061027216ec2de8dd71b823794038877d0ee23d846b341399772000c09e8df1027216ec2de8dd71b8201c43be877103a71fd46b341398b92000c6f880691b92018432a85c7001a17cc00e88570a3a32dc2178cd680fb29dc7384069827a000c030801f011e17942e3800d00d2036c2f585f10be601f46f58df107d6375c6b3851d077a04e46e8844d1b7501f62f2801d011e15841fa80391f462fd476d8f810ee60aac3718d9d0ab2085c03e40db8fe20fd44064069803e00342e3808f0006018403487f107da00e43f280db099a2fd43f040db8a320f7c2eb80db0daa3332034c4eb003e00342e382ed027a0184350851902ee146c2f885f300d2074c0fa820917fd07d628e85191b8e07ec5f741d38be2000c6f885f30bd60074030851d03a6371c6098503079e37920e9c01d0a3610cc663816787f60c942698681099e07d2034c13d003e171c2f585f10be6059c04782ed07da02bc04481d300d236220e9c4eb00c21a8428c81770a36074c0fd82098a22356c6a281a512d2552c44241fb803a018428e85191b8e304c69586191a51074e28e81d31b8e140c2828aa283a713ac350817703a6350c5558969034a32120e9c0610a36141c55d8ab30c32552c2b84167803a147428d816703a6288c5168a1b089e0fec19284d30d0207d62bf822883a7371c2818a1482cf147428c8a351b8e286209ec00300c24d7423e8de508e211f43d58465011e0fb47aa836b1ef5041e76d80dfa5a639c2043c6570a3604f425d93b901bd01a62dd800d003a147428d801f03ea17ac2f9806907f62ff42178bec80d3146418e84d31b8e2ffa001c251049e01a412580030a36007c04388030fee0a6c381871f0efa01c45e387e4810f007c0068251049e10ec21a9321271a09c44db93a3044615d42d386d102cd01a61258107001a01a4219938d011e17cc2f885eb010e05dc34e851b04a2171c0e9950103f628b462f8d51174a4f241378ab3034a32320fdc01d07f61c1c19286810afe052447893f9034a06040c194b925be12cc1dc841883a7146451a8ba904de01546484069820e17cc2f885eb003a018428e85190a3610bc12885c7264201a450c8d1b18fe56ac1fd826f04ea0f545ce8b2f1a2603f4161832f06a901a62e38251049e041c217808f0be6092c04380610a3a05dc34e851b2a023d040348aa518aa4f246914069a64217cc2f885eb003a0f14ad583fb0e0e1a04034857f281901a62f885eb000e09841138068820f041c36a824b1006018412782510fee1d3c01f87bf0e3e1df403887e503f60a8a083c24b1006018412782510fee1d3c01f82c10f7e1c7c3be80710fca0a8c2eb938d005a4f64083406180c237dc1258ebf1cda1f6c0308df71b52159410481d31b7e3d1c38f83ab0efa01c47b14061811e098c7b1800d0fb60fd47d480611e8e29941ff801908660c74293836280c336a4017804d04661e1c37a80af00c1098e1f6808e8467147428d87a083a700fc28e851b0412013494281d3073508a66f4838482f34cd4a0681ab0da2565c19894ba82e719f461a416f825a068c08182450806101c1b44163876e102c122414794662f345e1834317f504ce31a915b13e6121208dc491111100a60068028817b068c00e936f1129020e00e875d0476020a046d3ad12c100a60149597017a034c6a08e1903460f8c93e83ff0a621a94ac889ed01de09dcaa7886b0c6a03b42038bbf003e4d8c3a18f2303ee08a404681470266098a069c1a3003a0a9c04a809705d2053444a40bd805202f49cf89ed01fe0a9a05ec029293a068c1f185310d521a94acb8e191a82007407780e701da18d44488419017a3a5439f8491293a02f474a80ef01da565c0d1801d0312043c41f88f102de35e412685a7045a2fe454540bd81da00740738891083203bc0d1951107d20294041c83f033500a62848505010600a41b7817902360c5405e83a304ed02f60bc82890236068c43480bd273e0c54a5d80d30a12141417982d90a960bb420d86691a4a181c22582dd0bb2001c1b340bd82f20a24014836f023627cc18a8233297621a406980bd0346142428282f3003a039c076816302ca054408783db092e1d7444883ef068a0b6424f8919083e246a08dc179297621a414486d103461424282801d114a046c07f817308c212a2119c17910d20a24014850509d6305c6628c4304660bbc5ed423399960d0c33d8a010342259a0bcc0d3017a00a41b785050a1213ac0d1915b0466553c08082fb273e125c0bc80e701da1d7425a8b8704de2802119c36f22b621ac0bc84b5199628045ed8cc503420d341e841798faa33445048cdf069a0684364837327be187a069c02906de141428484eb198632e44ff8cbb034219ec0698cc102f20a4c8ad82a517b105e61b7954f0809034e014850913fe0684661828910d2310460a94af17b102f60d185090a0a0bcc275817902324e7c1768101017a0a2418a85510466152c3348d2505ba001a05ec1790346142428282f3005218d42a580bd198632e44ff80d317b105e601481a301ce03b40bc82ff021e125c3ae83ca85ff00a41b7850903460074452811b251603fc04686d1095652ea046d15b0c6a02320bcc15100520dbc28481a3003a0f6c1cf82ff2516151c6928c1322b6) (ReplayFast.packedGroup 6 0x345e9407782ca0e4c79f8077075a0da203fc0690186018410a93b5189e05e467880d900061854350817b02ee1a74684807f00060374302817908be032c034851d19ce24e4061812d02dd085600180dd0c0a05e422f80cb00d2147467389390186134428a816f867603b444840dd81b2018403480c302f233c410a851d19ce03740108e750a2a1a140b742159c56313c00186150d4205ec0bb869d12f2342403fc07f153d05e6061806900c2000c28d848f091a08a427084e30d5e0624a2d8cfa8187003428c8ccd00d3012428e85190052030c0348a190bb62a9a034c00d0006018410f80690c0a05e422f40698006018410f80c301b208540bc8068842b38ac01484e1042a1abc99a421f891e12347e183dc81870184001821f04ce123c2468229018505e631a864102f1099e010842f15be000a10fc021085e00a40d5804900063c1c10f8e9f266a1a9c298848f1aed030e270814b0d4a030a114c04907da0fd47ad421580061854350851d02f605dc34e851b1a222a94691807f18a9064e01492f082970f14353819281870f74212406180c2008400185bb043a030c2468bc7001a007410a8b57029606041ff85310865085628d8cc70042012428e851b085e4e8410a421d8be61722061c021000616ec20f85c880c3008406180610186008428c851b043a35141eb92d1198d087601080c307fe000c6a68e368187000c6a680c31c6e01a2061c0c301b7105c01040c3804204c418e85290a4e0ba4006836280ff0d24a7440698042012428e85190a36346c03f8505043a32ba010c00300422064034848f0c6a146c06d87e10a32099c0018021103201a41fc8809018611243d287af0ca212ec3d540db804201a406d83930006206424786051e0e09bc6dc84cf04522042133c4690f55036e0018819091e1854350817b02ee1a7428d833d1a9e15a40b28e9f2976354455994e91a7101a606d808e8043000c13387e10c0a012428d827d0912008431687e50ca20fb4acf87ab0f1e11fc034427d809200e428c80db101a120c09f85010f763182137c55d0006012401084290fc900862dd8ecd00420a32133c049007211cc79687a70eee023c1f687e5178e00b499f881083b717249d785b903b63172114c85d03b5064e3528192843f146428d8ab1084a0224515421d8a3a146c2158215954a338c0448a16841b14642818a8f1946022450142018296247c5f041d3ab3e4adc70041c788f6021a0e0c38119a902fe73882331b45019629b83770f5901266f280491bd611dc28d86970f661ec437a87771bde36d403281d31be101960e08daf280a222c6b38dbb04023722024c20d1ba200746f285190a3601246f8855d00ca1eb43d8877d0f461ddc05f8ddf08d20e440028448817f07046d787f100063b0c3028f07094e384c2678dd700e2370405f85f32931019600181c11b5e123c6f2851b097212fc23486511b72377a024c20d1ba237940e08daf0fe2146c1dd857300921ecc25c84bf08d219446ef83c70b4d01261068dd10ae61fc41dd8003038236bc6b380490b5a16ac33483c70bda013c2218420809300cc39486f50fe20eec0e08daf000607c40328049009639cc6dd81c7043a087c6e68db51b920acc47a420d9ace37940e08daf0006146c01982330f0e1e0c37a87b129ee12e40f884692632377c6da820d042237243188df0838307046f287770f6208a46f5851b0d2d07061148deb0a3607043d886971bc9070610a8dd70f0608a401e81c108ca0364001851d0a364cfc2498df10c0a0e446f785371b6a0e640db82670ae63742114c03d038211941148002842b00f40e08465000608546f58229867212246f88ddf0aba3e34796421587d6023a104c55d040f54341c841fb81be3d420fac5b903b507060018de508da29c46ef413d806600f46b5407d8a3a146c25c87ad0f621b7c3bb807c8273147403f844f1a29041e28c851b19f6113c68040dd8a3633ea043c51d0a36568203ec58d073501a63d884ba80c310bc5e340038006018409e807d0fe2158404387e50b7601a406e881080d301f409e80030fe201842b080870fca16ec01c8069100a146428d85830caa041c3da808f01b604e43f084cd07be19cc6a483a119a104e62fd822903820adc3fb824d0e9d021e1f6959f0f122ada03ec069027a018409c81f5007207ec04783ed00fa3d7c7768f0b042a195415b85611db64c7c3b9853f0efd01f6104813900c204f40fd803903ea01a428d85bb010e01f479386551e3612dca738eda810f3c040838ee907fe0f7c2668bf51de901f61048061027a04e42b081f506e20adc03e80871f0e109c2fd87a30f9e189c32b8f98810f0adc1b5848b1f32021c712407d8b760824030813d03ea01a428c82150caa01f410382291e6a1334006867319a108a621385fb0f461f3c4e8420787fe0f7c3398206841304e4030813d03f6023c1f683f5072607d40348f211f463bf47ad8371042a19542dd807d1e7a0ffc1ef820710b61722103c51d1a3234bc9aa8c8283f709340fa8069027a07ec71e89211e0107ee12681f5027a07ec73382071ad907ee09c808f07da0fd412681f500d204f4030851d042a195403e81fb1c92398472285bb07fe0f7c3398d190a0634ba0fdc21505763da20facbb90be204f40068a9503e2023c2de85bb027201a41f68eed1d5a))) (q (q (ReplayFast.packedGroup 6 0x1fe016822680fb1b745354079835e1a0421f4077a2b630545ec8c4100eb0a1c000407383720b341ff800f0036042c21981310a520382038c2db031d01a60778c1c8033003c00c81f68007000c38a406580061c72030c3c30291015e076825880972224047404982b206d2021c05903d900fe4798401016a440a01eccd9152213f465e4035821e044401a4031805a00f40188806807b00c40fe86cf003a19a4006824b04a24ec4204932f094618ac1518149264206941bd85150f0a207a018c3bf03fa0c7c018800d083e092c1288055061a00f401f809701d602f201fd2dd058a01cc96f93c6807b210c0a4403993e623b44ac4031803a00862e383cc801300b414f400582260a02001c0050672000a002c031000a3ce401887ab007200f400480310042000c01f8f991df2396c7bd80e51c36018401084eb008601e41ff932b09c9010e10880330a32146c021846f0fea1dc43bd87a30dea212c22440439dea3d3c1f58892807f00240188e5b000600e40048031041e012401c80311df200c40108003008611e415c82a10566386c76a8f1b0082123401f4043806200841f583ab1ea900e601e8009006200840018f991cb6010c7bd80391c36012c2378060809708446b640438062008400180431c36032c24680d324ed010e01880030086120c024cf3f1f25010e01887f5088a1dc4156929b1daa4bb406a82cb03ae3a3a01fc1610e3500f60188d96807311cc7e987f48063008428d8031007a11fc01f804900ae00e46d18e6700861ba400384b91d321ecc02594de8073015c01080390086115201cc00300ae19a401c857300921fdc1dd8d9480af42140184049806211fc024403f806211fc01e851b041100e6002803108fe01240048e448063008400180310c0a00e4246845f007e06ac02b80210082000c246801d0196064c015405780e601d4122403f8042000c24680cb00ae00fc0ab927680af0084001801d01963c1c020800500e62244015813900ae11dc96c8f3c807f0084020803f00ea053404c403f80061234302824508bd00e600680051c16206401880210006147428c8119007e00e46598ccd07fe113c65e80db08ae07a201cc119007e001470588190062147428c80391962113c65680db0a52149c19840398072206201fc8190a3a146c6638caf007310bc00f40318062385409e80388063019401f8031000600e419c8f868093146c02440398a3611a401c40658a36002472a84691ade00cc01cc4b90a32146c3d687b10f461ddc01c84468063146c0188d9108d200246b78049aa1a37ba018c55d0a3600cc1038021000611a423b829d1f01001628d8005006201947bd8d911f0e01241ae8e1503e2084498c8e5480cb000c30280650c6604f401880bf0dbe1dc4001846509120e442ae8f991c4a368c0e38fa280cb032c0018f070c0a123422f83950042503400e864924ee080c0a6840e8093147428d847f0972019403e4031800600c43028021001a00b412883931af221742d381f50ab100c60028d9104661e043c687e10042092c759807100623d3a004c24f0041001628e85190a36012423480690892111c002800880d3147428d87a50f4e1d143bb8399073614dc2c640498042000c024847308de386c030c29d1f25012603087710dbe0122030c5190a3601a42248447000a00e629d83908043018406e80c3004200e470d84731e5a01a63d28745009308cc6cb40398042037406180490072147428c851b08d201a422484470013002429d887d073501a606e80c3004211a402480390a3a146c3d287a70e8a1ddca7f8398804303740618003004201a403f80770a52033c0308e151ef611fc0438d9081bb0084034807f00ee14a4293806107fe04c418e82e9064e12941b140c381863ce2067c4cd07de033a061c0611c1611fc0068077004201fc29380490a32030c65d92f50419030e03b807f00d2000c28d8503099a24541008cb880ff01fc024806101ba387c1fa800d0a32328a03fc06101ba01a4010807f0062389203fc04900c2037470f83f5001a01fc03480770042147428d80c31942382c0a583ff195d0376006807f00d201dc010851d01ba16ec10e80df1f4607ec79e83ff0762541c1e28cac81bf01dc01080690b7608749d0807f0092146428d83f5027e2a6454e814b153503760348031004101fe03f80dd09063e4a06ec07f00c2386a061c55d009200e406f838e80ff018406d406980c201fc061806901b711fc23b8e1e80d3012403f822900d2567c3be877100720e32034c0c300fe08a403080490a323d6c7068069027e14043dd87770edd030e7aa8263009101fe024826300ee01a403f85030a3a00346568077004200340308529085e007c23583a5022d01fe01080770006146428d807f018634dc20f8d770c8211aa061c04900ee0034284820c80ff012401c807f00d20fb40e9406980c201a4706407f82761194289407780ee0084024807f018610b406e80db15210376010804900ee030c2168a0481b70124044808e818714745548ce70112286a03fc021001a10ea03bc02100c201dc001817101b6003421d801d0bae0c7c2f985c710ca0d5c319862f0c7e06bc3458493020e13641144077801a146466680030042141c20f8ade80d311fc7aa4061804201a420b817900d2018403f822900063c4c28a80c300ee) (ReplayFast.packedGroup 6 0x840068041007a00e402280851cd2266417d8b60810b003401c80f4807b003401c8025002a040401e82e305ce15f4323886504ed00f6006803904ee009402280410026013c170803d0bd617cc06792f300db0bdc129403d809e00e40128015001e077c6af81eb0a9e183c2ec81c280730114111822d0aea00e42d2806c80730114116802d044615d401285a70d720104022800f0022004c00a8025044608b42ba802d0b4e00f412980ed0072153c2db85bb010a0d6c05785110a2a04dca10870e815f00e40208045045a00b404785bb0876222201cc041008a003c0088013002a0094111822d0aea00b42d3803d04a603b42cd803906b64ebc042403983b20054009800f03c200e4471403d83b209242de8da111ca078419b80398312309a012c025002a00e418a83a7016d00e601280450072088c116857500d900e60068265004a0114113803927ae01ac0ee81ab01e203b402080150022007c432809d0daa505404783e304620b0c1558fad078204ca01cc041007203b4078800d007a456c31a8a050a2a240a035cef700c100e601c8315004900e60068045004a08b401c80b1044500e60128045045a00b400782230aea07bc02080150072239405a812e80730114012822d0b4a00b400782230aea07bc01c928117ba4e34092806b104100e60098295004a0114116802d0b4a003c111857503de09540f88041002202f4117938d112e10e40618b61253a034c05790930aca00e2069cdbf0e3e4a7c3f18fad2039030e21c80d30186400480482a11399030e06190930aca5582061c5650185034e89489e313ae0a1c4e340c39f9255841f68fad247d02f60228025045a1694016800f044615d40f781f1008202f49c68897087244748318ff7237615940579560817b00940228169045901ae022822d002a08f4439822311d203b42ba835b0da601aa012c00f004a030c02280bd0702003458e40c3804a030602a801e817b25247344025817a0034012831700a20522012c0bd001a0114020800f009e1e7c0f681e71cd21524949802513322b6c489862f01a502f600682768177007c64c40b5803e092405a40b984e208b4111857503dd02dea4c80b5801e011411682230aea07bc9d788a6816315d405a40858da60c1c778850f0656118a03dc1bb00f6015497d8bbf252501ee3fe92f10e361b9c420939680e71524141406b835e4ce4221867080d3106c4478f532991018e2ec85d7291d014e00e80f110a203a4042404d907a00ac44883af00c6106201cc04d02b9002600f802d24fa0444087800d106a015400481f1062a0c2401c80ef22b618d4029806913e608fca364069a45a48f480d923b0aba02dc1f88c9280a7039c0768111036a1d740a4403992b2281401b80d7052216d41ad824911f100de0208486801349f40068b1d003e01540048d4f13964c64016927d0222043c00680072952030401b83d9270a01442bc40379a9e015441a863500d228140788959006e094457b80c301ad00de24382908013007c02a802d24fa04440068009062e2c7400382d7006e0cf44d789f3047e00e201bc01f00aa002418b802d001a49f458e800705ae4c64a5490270a720074088810f00f600dc25882f90176272c029888d0afe4e34299816309b6092449a4037803a30749de8023299100ce5048cdb04f631ca017d00b006e00cc907802d005e00340ed402fa42200bc89d893f1ada12044c581190406483201bc24f005f00cc907802d006e44ec83c9585127e01cc8d8802f001a16acaab80b124061594ab08fc900d647ea058c03700e646c489d80bd20f101b600680b4805f41e403991b100da00dc49f913b005e00cc90785730aea30e48bf8a3103a901ce0198169241d00de83c8033241e00b401b920307e6091c00691b103e628c411a40378066483c01681b720f2091c00691b103e645fc01b91fb011e01ae2b9907910720fb403991fe806700cc90180d522fe160c006806b20f2093c125913b045a1f240f191fa80d700cc90180b1001a398a019c0d522fe01ac019800d048e093c8d890792b0a085c0d9806d02a60fb441c91ff089a47ec02692ff05d6349c24e80b90882119422e920680d7160c107913b01aa45fc0068749135a1c7c36f806b23fe11348fd83f7040901ae89d87490e3e4a7c2c1800d01aa45fc1f69079049608b41ba91b123f61f8c158806a81ab07341e9913b048e093c51895851f11034e06989df015e419c157904681a704d47ea40cf835e0cac15f4005800a0af2061c0c3070e13dc27a8caa8187328c18d8cd2816b00b42d3408589362ae2028c02d004b1b3c2ec8085004a176400e86cf00a219cc13f88810157060c4824051804a1764367801d0846190c18a80b4804b030c367936700aa00942ec8e790ca20034219943901564e342bf93d30492091c0288951066a3292061c6cf003a151c1e6831500aa238431f84530bb239e479f848f001a272c0d380c308964f1c9e940c387ba134c78c8432804b1b3c01885d9003a030c06788e1004a21cc13f887911b60a241ce93b6819f030c00e85470a9e22040c880f281871b3c2ec80858186151c2de8ad5010a0c542ec80c30c0e19ca061c01d1cf21b3c25040bfa6064c143e940bd80da159429640b58d9e02142de887911c1021e1be868e80b70c54a5d8435051616949c8805b0785)) (q (ReplayFast.packedGroup 6 0x1542f985eb086600a40d593c726624e9408986c10766012c0ff808f05da052402892b3254e4f4c124808d0706086c1a0895d000a02240ce8c4517c600945e4404b80c2014495992a712b2023424c821b0492300a022c5d70b8e0074186803110e6014495881cb010e02949798da0807b068c20a85bb250e0ba40b1403780fe011c147402383164fd2004c01d00aa00242f58149001e014401185f30032043c0888959070600dc04582df03ca517c539823700a6032c1ad803d080900de02a814900a20e0c00c8959001e0c240af82c3046203a4065835b007a01da011cbad04c203242de8413048e01fa004c3c902220064087803700aa008c4ac8a05001201fc126829080130c2400483c902220064087803700aa0a44124800f021a4a4c19480c90a92071402c861d04ba096a011c3c9004600b402540238032015498c8009079200b400e8515091e122c0fe89cb062e2c749de82d710be008ca6490268083010418c4043808602ac9e940438bba239c2f0887880830a540318494807b02845d94039a84608ec03e4035860a0e02000c01903460634000402780324e7a000c029192e000400c81a3007a13ac01a80410c2200e40148289190a2f3c3108027067a00640d18c8d1dd630dc5e78c0b2ac622e43a8404180522f3c00c80f718160bc40be8b0a806b00a45e78001004e00640d18c9506ae00d461b403d807a00060148039190a009c19e801903462f3c64b8621000205ac2288127025632442778173186e0104021830d192a06643f687632a7210f431e4043809a2f3a020cc9705da18d41868041181500060148039004e068c0aa80010c6a3494a32830d062a2c2c02180068083324469f8040800300a45e78c97004e000418a8309192a302c6908044800300641208029007232145e78c970c4200646058317051230dc143800125da152a026cc0b065201d2022c357186d00e60148c970e72324401c82ed004e00640d18357186e2f3c0268c951dd60114605404d8052009c1ab8c37179e006469082411815012600c89ec808b16cc9d28c8c80833a7c2d98c8c807b00640c340398032046201acd212756302a013c0190839009627f9419069e2d7200cc1a300320d649fc80ba803300340d180ed01ce006401a8045004e00f401c8029004a01242e3804d008209240418bb5025a1e74a20808700d210cc8e5809b15b501360d180ed01ce006401a8045004e01340c5875d108e077c1a240498032039c076843701da009c0d1801d00921e64022804d815a00e412980190346053c02c81f880930114056803d0072006407781a30082094c0a786c1148d01061248040804f00340228025021e02b401e80290346009c0cd812d0922051408d808e804f00f407380ed005200740134045807a039c0768029003a00340268045009e0124013c0270011011600c80ed008a039c1648270809b011400c80e701da068c02682c904250136006802d003200a4025c0071639011601e80e701da00a40d18045010608ec0a6812d001a2eb4a1c83e10872012a022c249007a068c020c24b0b7a304201ec039006a039c07780ed034652f40a88165007a01042de8083022a03fc1fe8101009e02e2020c0ef02ca039ca5e803904a500f60d1801901da0544077816501ce52f401c801d00b2214c1298083093604041a2403980324c6201ac039006a073a01cc0ed04420d5c077830500f605fa01ac3570256039c07681a30eba1a543fc86c10d06034200cc01901da039c01c810f061e056c3ae81ce8033006401c830f021e0c5407380ef01da00a40d1801d001a007c31a80090be617ac2198891038a00d42338129025a1e74181804d0e7e023c60e81472ae5006612680e701da00e4024875d061e0c2400c806b044d00e664c8039003200f407680e725b6057a01ec0390512006407781a3053201cc6d2938504564cac12d4039807a00640d19309078600e201ec1a326120064aa7822b01ce03b49c58ef70bc6057a01cc0ef00523074aa7886b005d00969de81030049009e4488432804b039c076801d00ba4f7444880568033003400c802d003e229200cc027004a039c07681c5034607dc04a949500321b040a4825701061b0c1294027804a03b401680e70052068c00e835902c2092401387610335009e3ae8b7a804b04a4076802d0346007400f886080430244734401596962d0c00a802900aa269c5298b47033a1b1c3ea835100422cdc1a3944b160100863638b430052294c4d3819d002a1b641ee8b2b167e028c0ba401593ee2d0ca988b208027171c9ec809d06220f32008c9c7071227aa007c00d004200940228041002a004c0138039010a17ac2e385f3113206bc007807f00222d9c1b292bf00d90046012830d0041003e01c8149001e0144042400f804e02142f580150b8e009444c85f3011e00e40208011001e079403c823701da03c41ad8132801f008401280390612003c01e4085803e008201ed3c525620182013c021004a0c1401e80270042007c0128045005a052436d8b1c807b008400f811d005a0c4c0a440278042007c1e48021011e007c2e38041004a01140078039005a4644813814903ca0fc4a6483f3082a51a401381111862058a01cc0c10043011401e8e690042003401c8381163900f6010800d007200940d480be8043003401c8277002a) (q (ReplayFast.packedGroup 6 0x4c604837f13d60524010819d02420044001828717910046005800f13d6008400d8c2f045e004463a4003912e4e340338c6718d6027c31d80fb00060b5200dc00f0016052413b941f00b631ba00cc00b0292003ca1c8c6f0016016c13b4013801609dc01f81488017008c0058013006a2c72009cae10046002c009899904e62b1ca0980808017004c570800b04f20064a098024803300f4009827907022812009c00f18e2008c58f8ae10016504c6248cdd0382336c5ef8d21060a306a008c97b011d003e1b7827707960074436800f002600c400c8239112e1af44eb801114160d34a5a87690ed61d4c3888289062a010c033802117422804a30943714060a1400f4019802600c4503800f06de21b413b83cb13c60cfc00c88970d7a275c00886cd0ed21d4cab180671401006600989e3045e006c4eb80190063067c5028029131100661b7886d002600c45054013801e09ec00c801280630a1c177833f064252d2007c01b001e004a00dc36f04ee0f2c00e81d9007a00da007c00f01b20dbc13b83cb10da21ac00d803904f619e435889d702be032401d836f006618e413d8f9507960d7caac87690eca1d2c03280310b9a278ca0f89fc80733e541b78033001e03641e5886d10d6006c13d89d700720a1406494410eba08e434a825f00420734aac94ad157d00e64eb836f10d621b41e5803900772624136802480733e541b780330796067caac87690e9600c44f1801f14061c4c50540318696067c01d82c680370dbc43680330796281c60d801b008200c401c8d2119b9006e503800f0796006c064944115261d747a14019801e0dbc4368a0704ee0f2c00c80c90eba057c35b8045288200c47a1834b00410116185810480330dbc13b83cb00320764172401986de281c1e5886d008200c401c8c1b050e0062020c33d067e017c624401986de09dc18a836f10da306c17791c500820064549404186de281c018813b06b500ee143812106960bbc1b7827703e20f2c12a80331f2a18e4abb81430ed21d9416887530eb203e416787250f15006e142827b18c6306c7ca836f00660f2c00e886d25da0d2caac80310ed200e414b82950ea60484ab185490a9e006c066803b19920ed4134403f803a0764184803781260b8c01b807080630dbc13b827b03420f2c11c88970062008401f86bd18360104667801f10da4bb41428cdd05de1b241b987690ea650dc48f8cc880830dbc0188021007e09dc13d81a107960074091886d19ba1b2433d8a6117420c54021403184f60f2ca0f8cb506ae1a5475082430d0e0f9c667808f086a00c4a6d403f84f62f7c7ca836f00660f2c11c889704ee09ec17e95590ed21d9c3a987d1000a508c60d8cdd05fa186434d8ccf003e0a140d69437199100f6182830904ed000e3a98002807750e49c681cd045e556c55f4039985e09ec62440378392076401c402b804605242ec802d006e371c7b2801d000a0aa4112886b0056023c07e802914be08641ad8099026500de0118149000a0aa4016822510d622b4015c08f02920b0c9f385f306ae00ea013cbc9181234846394023a68e008a012c9d71412271c4f18d211415008e9eb81d115c2008c66a8a0504e62e2a011c3530fba22b2010ca93131209ec53f401f84721a22009c005023100261699418800b0014012801e800b001400c803d003e0034002801d0042004c01183ff0012093c1258097012a4e3401b802b00fe13ec2bf93bd08b22192004c013007a008c2038005003a0084004873b004d00f600682510079008e00f85c7000a175c01193f1001a007c00281a50496012a009c00d002500de054801b0bae00dc20c403d8026001400f803d083e00842f985c70492093400c938d06ae0cf40d2802d1b8e175c00e82ed03fa0c240d180490082142c0b38c1d0e1a1f545fb808f060206c4071403d84924e340028357049a007c00985f30bae0024010807f065a0c2439c80b28027001400f80130bae00b49ec8148804f006412c81c9008d004e105803d28d1002600280ff004d001600f800d00120014010801f001a0bb400e802d018a004c01dc02d0292526c1898a9117ba31bc66c832319ad0016002831500410016002955d003e17cc2f58383000a031c01d8021061e003400f802d278e4cc49d28855086220ec1f280608077007c00e886500420c2418785eb0be600340168181030606ac42a84330a2201841c5895308b50016006801f004200b418a8635000a371c28a803f001a32f2018c1970751008600f802d0042371c012c00d0009008600f8265004a00ec003800d0be610cc1b680210b8e0424357800d00120154018830d252a1a3c0438045014a11d422892f306b500861328025001a10cc02a8009007601341b685f30706022c010816c809b0034123804ba71a052201dc00d00750096132804b001a001425180550b8e0074012800708220524a34938d034e2b0c98781bf06c23e9c31a81bc804b012c00680250009012e02a800d00960464452801902924a9c9e9822f048e39a41cb404b8bb2052201dc005005a00966e38b1c800b00b400493c700aa00141e494c90bca05242ec93b1254e091c0a48f6504aa023c813826b0076248c0c28dc5004a40f201dc149056a052412893e713e648ac8a1819524310096135811f12461cac01d8dc5155e4f7484940058012) (ReplayFast.packedGroup 3 0x1a000402a800500020524015801d00064acc98d8191014e08bc11c8009000e005c1cb4009805a0002001c00b000205242ec802b005a01440e6801d0daa371c01485c7011e4f742a9800906fe0bd4001802f13d631d46338a7f18d630245e280fb03fe01bc636400983ca0502001c00100560bd4001800f141626240048a00801f09d40d0801512ee2c641699576801700040158c6f163a09d45024003800200ac576827513ad0006007800b18de0004005801310d6001400781490006507c01780111e462f12008c01d04324a449634003985e009c63a40018016003c000800b001e006c6178019039a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31273 : (runProg 6 (evenMask 217) (s31273,get4 s31273 0) p31273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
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
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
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
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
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
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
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
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h48 h68 h72 h76 h86 h88 h90 h98 h102 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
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
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s31273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3984 u72 72),(R Z6811 u68 68),(R u1 Z3 1)⟩,⟨Z978,(R (R Z4862 u36 36) u72 72),Z7663,Z978⟩,⟨Z2006,(R (R Z5581 u48 48) u90 90),Z2006,Z2006⟩,⟨(R u113 Z2940 113),Z6106,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4250 u126 126),Z6983,(R u65 Z238 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5139 u102 102),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u34 Z2153 34),(R Z5728 u48 48),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u127 Z3162 127),Z6260,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4538 u48 48),Z7162,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1412,Z5256,Z1412,Z1412⟩,⟨(R Z2370 u48 48),(R (R Z5807 u48 48) u102 102),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3380,Z6483,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),(R Z4732 u126 126),Z7339,(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),(R Z5463 u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2645,(R Z5987 u68 68),Z2645,Z2645⟩,⟨Z3645,Z6659,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4020 u72 72),(R Z6860 u68 68),(R u65 Z28 65)⟩,⟨Z1011,(R Z4883 u72 72),(R Z7707 u108 108),Z1011⟩,⟨Z2040,(R (R Z5621 u48 48) u102 102),Z2040,Z2040⟩,⟨Z2984,Z6156,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z320 15),Z4360,Z7013,(R u15 Z320 15)⟩,⟨Z1290,(R (R Z5164 u102 102) u126 126),Z1290,Z1290⟩,⟨Z2192,(R (R Z5754 u36 36) u102 102),Z2192,Z2192⟩,⟨(R u63 Z3239 63),Z6292,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4576 u36 36) u48 48),Z7201,(R u15 Z621 15)⟩,⟨Z1469,(R Z5275 u36 36),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5826,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3489,Z6519,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z766 15),(R Z4779 u72 72),(R Z7389 u108 108),(R u15 Z766 15)⟩,⟨Z1796,Z5491,Z1796,Z1796⟩,⟨Z2691,(R Z6018 u68 68),Z2691,Z2691⟩,⟨Z3696,(R Z6688 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4134 u90 90),(R Z6896 u108 108),(R u65 Z66 65)⟩,⟨(R u86 Z1058 86),(R (R Z4903 u72 72) u126 126),(R Z7771 u108 108),(R u86 Z1058 86)⟩,⟨Z2087,(R Z5665 u36 36),Z2087,Z2087⟩,⟨(R u127 Z3050 127),Z6192,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4408 u48 48) u90 90),Z7046,(R u1 Z424 1)⟩,⟨Z1306,(R Z5208 u90 90),Z1306,Z1306⟩,⟨Z2295,(R Z5772 u36 36),Z2295,Z2295⟩,⟨(R u127 Z3263 127),Z6348,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,(R Z4616 u102 102),Z7240,Z691⟩,⟨Z1503,(R Z5307 u48 48),Z1503,Z1503⟩,⟨(R u49 Z2517 49),(R Z5848 u48 48),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3547,Z6590,Z3547,Z3547⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4813 u72 72) u90 90),(R Z7482 u108 108),(R Z886 u22 22)⟩,⟨(R (R Z1867 u68 68) u98 98),(R (R Z5523 u90 90) u102 102),(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2743 113),Z6043,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3765,(R Z6728 u68 68),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4196,Z6929,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1177 u88 88),(R Z5101 u126 126),Z7829,(R Z1177 u88 88)⟩,⟨Z2134,(R (R Z5704 u48 48) u126 126),Z2134,Z2134⟩,⟨Z3101,Z6219,Z3101,Z3101⟩⟩,⟨⟨(R Z483 u12 12),Z4472,Z7106,(R Z483 u12 12)⟩,⟨Z1382,(R Z5230 u90 90),Z1382,Z1382⟩,⟨Z2342,(R Z5789 u102 102),Z2342,Z2342⟩,⟨Z3319,Z6446,Z3319,Z3319⟩⟩,⟨⟨Z714,(R Z4678 u48 48),Z7275,Z714⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5432,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5911,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3596,Z6620,Z3596,Z3596⟩⟩,⟨⟨Z952,(R Z4836 u72 72),Z7611,Z952⟩,⟨(R Z1919 u102 102),(R (R Z5549 u36 36) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z6080,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3866,(R Z6763 u68 68),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3996 u72 72) u90 90),(R Z6822 u68 68),(R u1 Z9 1)⟩,⟨(R u24 Z982 24),(R (R Z4866 u36 36) u72 72),Z7674,(R u24 Z982 24)⟩,⟨Z2015,(R Z5598 u36 36),Z2015,Z2015⟩,⟨(R u113 Z2952 113),Z6128,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z262,Z4322,(R Z6987 u108 108),Z262⟩,⟨Z1248,Z5146,Z1248,Z1248⟩,⟨Z2168,(R Z5737 u126 126),Z2168,Z2168⟩,⟨(R u127 Z3166 127),Z6270,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4546,Z7171,(R u79 Z555 79)⟩,⟨(R u76 Z1428 76),Z5261,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2387,(R (R (R Z5813 u48 48) u102 102) u126 126),Z2387,Z2387⟩,⟨Z3420,Z6500,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4758 u36 36) u72 72),Z7347,(R u79 Z747 79)⟩,⟨(R u34 Z1729 34),(R Z5468 u36 36),(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨Z2669,(R Z5999 u68 68),Z2669,Z2669⟩,⟨Z3661,Z6664,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4032 u72 72),(R Z6868 u68 68),(R u65 Z32 65)⟩,⟨(R Z1020 u68 68),(R (R Z4888 u72 72) u126 126),Z7714,(R Z1020 u68 68)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5634 u48 48),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨Z2990,Z6166,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z344 79),(R Z4368 u126 126),Z7021,(R u79 Z344 79)⟩,⟨Z1294,(R Z5168 u48 48),Z1294,Z1294⟩,⟨Z2235,(R (R Z5759 u36 36) u102 102),Z2235,Z2235⟩,⟨(R u127 Z3250 127),Z6308,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4588 u36 36) u126 126),Z7220,(R u79 Z646 79)⟩,⟨Z1479,(R Z5282 u102 102),Z1479,Z1479⟩,⟨Z2495,Z5830,Z2495,Z2495⟩,⟨Z3496,Z6524,Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4783 u72 72) u126 126),Z7412,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1800,(R Z5499 u48 48),Z1800,Z1800⟩,⟨(R Z2695 u114 114),(R Z6027 u68 68),(R Z2695 u114 114),(R Z2695 u114 114)⟩,⟨Z3716,Z6699,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,Z4146,Z6906,Z88⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5062,Z7799,(R u118 (R u86 Z1111 86) 118)⟩,⟨(R Z2105 u33 33),(R Z5669 u36 36),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u127 Z3061 127),Z6203,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4418 u90 90) u126 126),Z7052,(R u65 Z440 65)⟩,⟨Z1311,(R Z5213 u102 102),Z1311,Z1311⟩,⟨Z2318,(R Z5776 u36 36),Z2318,Z2318⟩,⟨(R u63 Z3268 63),Z6414,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z696,(R Z4634 u48 48),Z7245,Z696⟩,⟨Z1510,(R Z5311 u126 126),Z1510,Z1510⟩,⟨(R u113 Z2531 113),Z5855,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3564,Z6600,Z3564,Z3564⟩⟩,⟨⟨(R u86 Z902 86),(R (R (R Z4817 u72 72) u90 90) u102 102),Z7570,(R u86 Z902 86)⟩,⟨Z1871,(R (R Z5532 u36 36) u90 90),Z1871,Z1871⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),Z6055,(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩,⟨Z3799,(R Z6735 u68 68),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4208,Z6960,(R (R Z167 u12 12) u36 36)⟩,⟨(R u24 Z1187 24),(R (R Z5106 u90 90) u102 102),Z7841,(R u24 Z1187 24)⟩,⟨(R u34 Z2138 34),(R Z5710 u36 36),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3112,Z6224,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z489 76),Z4488,Z7122,(R u76 Z489 76)⟩,⟨Z1392,(R (R Z5234 u90 90) u126 126),Z1392,Z1392⟩,⟨Z2347,(R Z5794 u102 102),Z2347,Z2347⟩,⟨Z3328,Z6459,Z3328,Z3328⟩⟩,⟨⟨Z718,(R Z4692 u126 126),(R Z7284 u108 108),Z718⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5443,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2597 49),(R Z5956 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,Z6632,Z3616,Z3616⟩⟩,⟨⟨Z965,(R (R Z4845 u48 48) u72 72),Z7629,Z965⟩,⟨(R u34 Z1925 34),(R (R Z5556 u90 90) u102 102),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u118 Z2886 118),Z6086,(R u118 Z2886 118),(R u118 Z2886 118)⟩,⟨Z3875,(R Z6768 u68 68),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4004 u72 72),(R Z6828 u68 68),(R u65 Z20 65)⟩,⟨Z986,(R (R Z4874 u72 72) u102 102),(R Z7681 u108 108),Z986⟩,⟨Z2024,(R Z5607 u126 126),Z2024,Z2024⟩,⟨(R u113 Z2958 113),Z6143,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4332 u36 36),Z7001,(R Z272 u22 22)⟩,⟨Z1277,(R (R Z5153 u36 36) u48 48),Z1277,Z1277⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z5743 u48 48),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R Z3199 u54 54),(R Z6276 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4558 u36 36),Z7181,(R u76 Z603 76)⟩,⟨Z1438,(R Z5267 u126 126),Z1438,Z1438⟩,⟨(R (R Z2398 u102 102) u126 126),Z5817,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨Z3456,Z6508,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4770 u72 72) u90 90),(R Z7365 u108 108),(R u79 Z751 79)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R Z5472 u36 36) u126 126),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R Z2673 u36 36),(R Z6007 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3670,(R Z6674 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4040 u72 72),(R (R Z6875 u68 68) u108 108),(R u1 Z38 1)⟩,⟨Z1038,(R Z4892 u72 72),Z7722,Z1038⟩,⟨Z2073,(R Z5654 u102 102),Z2073,Z2073⟩,⟨(R (R Z3015 u90 90) u114 114),Z6172,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨Z366,(R Z4378 u90 90),(R Z7030 u108 108),Z366⟩,⟨Z1298,Z5178,Z1298,Z1298⟩,⟨(R Z2240 u108 108),(R Z5763 u36 36),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3254 127),Z6323,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4596 u102 102),Z7224,(R u79 Z657 79)⟩,⟨Z1492,(R Z5291 u126 126),Z1492,Z1492⟩,⟨(R Z2503 u108 108),(R (R Z5834 u48 48) u126 126),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3506,Z6572,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4803 u36 36) u72 72),(R Z7429 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,Z5506,Z1812,Z1812⟩,⟨Z2700,Z6032,Z2700,Z2700⟩,⟨Z3729,(R Z6714 u68 68),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4168,Z6911,(R u1 Z102 1)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5069 u48 48),(R Z7808 u108 108),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2112,(R Z5677 u102 102),Z2112,Z2112⟩,⟨Z3071,Z6208,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R Z4436 u102 102),Z7076,(R u65 Z449 65)⟩,⟨Z1364,Z5220,Z1364,Z1364⟩,⟨Z2328,(R Z5781 u36 36),Z2328,Z2328⟩,⟨(R u127 Z3296 127),Z6428,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z704,(R Z4648 u126 126),Z7265,Z704⟩,⟨Z1519,(R Z5420 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2535 113),(R (R Z5859 u48 48) u126 126),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3574,Z6608,Z3574,Z3574⟩⟩,⟨⟨Z935,(R (R Z4824 u72 72) u90 90),Z7580,Z935⟩,⟨(R Z1894 u33 33),(R Z5539 u90 90),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u63 Z2826 63),Z6067,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3847,(R Z6748 u68 68),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4228,Z6973,(R u1 Z213 1)⟩,⟨(R u24 Z1191 24),(R (R Z5114 u90 90) u126 126),Z7850,(R u24 Z1191 24)⟩,⟨(R u34 Z2144 34),(R Z5714 u36 36),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3120 u108 108),Z6234,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z500 76),Z4502,Z7144,(R u76 Z500 76)⟩,⟨Z1396,(R Z5243 u48 48),Z1396,Z1396⟩,⟨Z2355,(R (R Z5798 u48 48) u102 102),Z2355,Z2355⟩,⟨Z3355,Z6466,Z3355,Z3355⟩⟩,⟨⟨Z722,(R Z4708 u126 126),Z7291,Z722⟩,⟨(R u24 Z1617 24),(R Z5453 u126 126),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2622 113),(R Z5964 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3632,Z6639,Z3632,Z3632⟩⟩,⟨⟨Z970,(R Z4853 u72 72),(R Z7638 u108 108),Z970⟩,⟨(R u34 Z1935 34),(R (R Z5562 u48 48) u90 90),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u118 Z2897 118),Z6091,(R u118 Z2897 118),(R u118 Z2897 118)⟩,⟨Z3880,(R Z6775 u68 68),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4012 u36 36) u72 72),(R Z6836 u68 68),(R u65 Z24 65)⟩,⟨Z990,(R Z4878 u72 72),Z7698,Z990⟩,⟨Z2029,(R (R Z5613 u36 36) u48 48),Z2029,Z2029⟩,⟨Z2978,(R Z6150 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4350,Z7009,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1285 u90 90),(R Z5158 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2187 u98 98),Z5750,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3203 u54 54),Z6283,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4568 u36 36),Z7191,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1447,(R Z5271 u36 36),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5821,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3463,(R Z6514 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4774 u36 36) u72 72),Z7382,(R u79 Z755 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5479 u102 102),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2681,(R (R Z6012 u68 68) u108 108),Z2681,Z2681⟩,⟨Z3686,(R Z6679 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R Z4048 u72 72) u126 126),(R Z6882 u68 68),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u86 Z1051 86),(R (R Z4899 u48 48) u72 72),Z7727,(R u86 Z1051 86)⟩,⟨(R Z2081 u72 72),Z5660,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u63 Z3025 63),Z6184,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,(R Z4392 u90 90),Z7040,Z406⟩,⟨Z1302,(R Z5188 u48 48),Z1302,Z1302⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z5768 u36 36),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3258 127),(R Z6332 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z669,(R (R Z4606 u48 48) u102 102),Z7232,Z669⟩,⟨Z1497,(R Z5297 u126 126),Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z5839 u48 48),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3524,(R Z6583 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4809 u48 48) u72 72),Z7443,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5514 u90 90),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6038,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3739,(R Z6720 u68 68),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4184,Z6920,(R u65 Z128 65)⟩,⟨Z1167,Z5091,(R Z7818 u108 108),Z1167⟩,⟨Z2125,(R Z5689 u48 48),Z2125,Z2125⟩,⟨Z3091,(R Z6214 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z459,Z4458,Z7100,Z459⟩,⟨Z1370,(R Z5224 u90 90),Z1370,Z1370⟩,⟨Z2338,(R (R (R Z5785 u36 36) u48 48) u126 126),Z2338,Z2338⟩,⟨(R u127 Z3300 127),Z6435,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z709,Z4664,Z7269,Z709⟩,⟨(R u86 Z1540 86),(R (R Z5427 u48 48) u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z5864 u48 48),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3589,Z6614,Z3589,Z3589⟩⟩,⟨⟨Z948,(R (R Z4829 u72 72) u102 102),Z7585,Z948⟩,⟨Z1912,(R (R Z5544 u36 36) u90 90),Z1912,Z1912⟩,⟨(R u127 Z2841 127),Z6072,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3859,(R Z6757 u68 68),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4240 u48 48),(R Z6977 u108 108),(R u65 Z227 65)⟩,⟨(R u24 Z1201 24),Z5135,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2148,(R Z5722 u102 102),Z2148,Z2148⟩,⟨Z3124,Z6246,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z529 15),(R Z4516 u36 36),(R Z7153 u108 108),(R u15 Z529 15)⟩,⟨Z1403,(R Z5248 u36 36),Z1403,Z1403⟩,⟨Z2365,(R Z5802 u102 102),Z2365,Z2365⟩,⟨Z3373,(R Z6475 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4720 u48 48) u126 126),Z7325,(R u15 Z731 15)⟩,⟨(R Z1653 u88 88),Z5458,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2633 113),(R Z5978 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R Z6654 u108 108),Z3639,Z3639⟩⟩,⟨⟨Z974,(R (R Z4858 u72 72) u126 126),Z7652,Z974⟩,⟨Z1978,(R Z5569 u90 90),Z1978,Z1978⟩,⟨Z2912,Z6100,Z2912,Z2912⟩,⟨Z3886,(R (R Z6788 u68 68) u108 108),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3990 u72 72),(R Z6815 u68 68),(R u1 Z4 1)⟩,⟨Z979,(R (R Z4863 u36 36) u72 72),(R Z7668 u108 108),Z979⟩,⟨Z2007,(R (R Z5582 u48 48) u90 90),Z2007,Z2007⟩,⟨(R u113 Z2943 113),Z6110,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4252 u126 126),Z6984,(R u65 Z239 65)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z5141,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R u34 Z2154 34),Z5730,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u127 Z3163 127),Z6262,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4540 u48 48),(R Z7163 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1425,(R Z5257 u126 126),Z1425,Z1425⟩,⟨Z2375,(R Z5809 u102 102),Z2375,Z2375⟩,⟨Z3415,Z6490,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z744 79),(R Z4751 u72 72),Z7340,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5464 u36 36) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z5988 u68 68),Z2647,Z2647⟩,⟨Z3647,Z6660,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4024 u72 72),(R (R Z6864 u68 68) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z4885 u48 48) u72 72),Z7708,(R (R Z1017 u68 68) u88 88)⟩,⟨Z2046,(R Z5622 u102 102),Z2046,Z2046⟩,⟨Z2986,Z6158,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z340 79),Z4362,(R Z7017 u108 108),(R u79 Z340 79)⟩,⟨Z1291,Z5165,Z1291,Z1291⟩,⟨Z2193,(R (R Z5756 u36 36) u102 102),Z2193,Z2193⟩,⟨(R u63 Z3247 63),Z6300,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4580 u36 36),Z7215,(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5276 u36 36) u126 126),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5827 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3491,Z6520,Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4780 u48 48) u72 72),(R Z7391 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1797,(R Z5493 u126 126),Z1797,Z1797⟩,⟨Z2692,(R Z6019 u68 68),Z2692,Z2692⟩,⟨Z3697,Z6691,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4140,Z6897,(R u65 Z67 65)⟩,⟨Z1063,(R Z5059 u90 90),Z7775,Z1063⟩,⟨Z2095,(R Z5666 u36 36),Z2095,Z2095⟩,⟨(R u127 Z3051 127),Z6198,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4410 u90 90),Z7047,(R u1 Z426 1)⟩,⟨Z1307,Z5209,Z1307,Z1307⟩,⟨Z2300,(R (R Z5773 u36 36) u126 126),Z2300,Z2300⟩,⟨Z3264,Z6402,Z3264,Z3264⟩⟩,⟨⟨Z692,(R (R Z4620 u102 102) u126 126),Z7241,Z692⟩,⟨Z1504,(R Z5308 u48 48),Z1504,Z1504⟩,⟨(R u49 Z2518 49),(R (R Z5849 u48 48) u126 126),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3553,Z6592,Z3553,Z3553⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4814 u72 72) u90 90),Z7487,(R Z887 u22 22)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5525 u90 90),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2744 113),Z6050,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3774,(R Z6730 u68 68),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4198 u90 90),Z6939,(R Z164 u36 36)⟩,⟨(R Z1179 u88 88),(R Z5103 u90 90),(R Z7833 u108 108),(R Z1179 u88 88)⟩,⟨Z2135,(R Z5707 u126 126),Z2135,Z2135⟩,⟨Z3106,Z6220,Z3106,Z3106⟩⟩,⟨⟨Z484,(R Z4476 u36 36),Z7107,Z484⟩,⟨Z1388,(R (R Z5231 u48 48) u90 90),Z1388,Z1388⟩,⟨Z2343,(R Z5790 u102 102),Z2343,Z2343⟩,⟨Z3320,Z6447,Z3320,Z3320⟩⟩,⟨⟨Z715,(R Z4680 u48 48),Z7277,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5434 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z5935 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3613,Z6627,Z3613,Z3613⟩⟩,⟨⟨Z960,(R (R Z4839 u36 36) u72 72),Z7617,Z960⟩,⟨(R Z1920 u102 102),(R (R (R Z5550 u36 36) u90 90) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6082 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3868,(R Z6764 u68 68),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3998 u72 72),(R (R Z6824 u68 68) u108 108),(R u1 Z12 1)⟩,⟨(R u24 Z983 24),(R (R (R Z4867 u36 36) u72 72) u126 126),Z7677,(R u24 Z983 24)⟩,⟨Z2016,(R Z5604 u48 48),Z2016,Z2016⟩,⟨(R u113 Z2953 113),Z6135,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4326,Z6988,(R Z268 u22 22)⟩,⟨Z1259,(R Z5147 u126 126),Z1259,Z1259⟩,⟨Z2169,Z5738,Z2169,Z2169⟩,⟨(R Z3175 u126 126),Z6272,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4550 u126 126),Z7176,(R u79 Z556 79)⟩,⟨Z1429,(R Z5264 u48 48),Z1429,Z1429⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5814 u102 102),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3451,Z6503,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4764 u48 48) u72 72),Z7349,(R u79 Z748 79)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R Z5469 u36 36) u48 48),(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨(R Z2670 u36 36),(R Z6000 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3663,Z6670,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4034 u48 48) u72 72),(R Z6870 u68 68),(R u65 Z34 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4889 u72 72),Z7715,(R (R Z1021 u68 68) u88 88)⟩,⟨Z2061,Z5638,Z2061,Z2061⟩,⟨Z2994,Z6167,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z346 79),(R Z4372 u90 90),(R Z7022 u108 108),(R u79 Z346 79)⟩,⟨Z1295,(R Z5174 u48 48),Z1295,Z1295⟩,⟨(R Z2236 u108 108),(R (R (R Z5760 u36 36) u102 102) u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3251 127),Z6316,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4590 u102 102),Z7221,(R u79 Z647 79)⟩,⟨Z1480,(R Z5283 u102 102),Z1480,Z1480⟩,⟨Z2496,(R Z5831 u126 126),Z2496,Z2496⟩,⟨Z3498,Z6530,Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4799 u72 72) u90 90),Z7422,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1801,(R Z5503 u48 48),Z1801,Z1801⟩,⟨(R Z2696 u114 114),(R Z6028 u68 68),(R Z2696 u114 114),(R Z2696 u114 114)⟩,⟨Z3718,Z6700,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4150 u36 36),Z6908,(R u1 Z91 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5063 u36 36),Z7800,(R u118 (R u86 Z1112 86) 118)⟩,⟨(R Z2107 u33 33),(R (R Z5671 u36 36) u126 126),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z3062 127),Z6204,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4420 u90 90) u126 126),Z7065,(R u65 Z441 65)⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨Z2319,(R (R Z5778 u36 36) u126 126),Z2319,Z2319⟩,⟨(R u63 Z3271 63),Z6416,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z697,(R Z4636 u48 48),Z7247,Z697⟩,⟨Z1512,(R Z5312 u126 126),Z1512,Z1512⟩,⟨(R u113 Z2532 113),(R Z5856 u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3566,Z6603,Z3566,Z3566⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z4819 u72 72) u90 90),Z7571,(R (R Z914 u90 90) u114 114)⟩,⟨Z1873,(R (R Z5533 u90 90) u102 102),Z1873,Z1873⟩,⟨Z2806,Z6058,Z2806,Z2806⟩,⟨Z3823,(R (R Z6743 u68 68) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,Z4210,Z6962,Z194⟩,⟨(R u24 Z1188 24),(R Z5108 u90 90),(R Z7843 u108 108),(R u24 Z1188 24)⟩,⟨Z2139,(R Z5711 u36 36),Z2139,Z2139⟩,⟨Z3115,Z6230,Z3115,Z3115⟩⟩,⟨⟨Z492,Z4492,(R Z7123 u108 108),Z492⟩,⟨Z1393,Z5236,Z1393,Z1393⟩,⟨Z2348,(R (R Z5795 u102 102) u126 126),Z2348,Z2348⟩,⟨Z3351,Z6460,Z3351,Z3351⟩⟩,⟨⟨Z719,(R Z4694 u48 48),(R Z7286 u108 108),Z719⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5445 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2598 49),(R Z5959 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3618,(R Z6634 u108 108),Z3618,Z3618⟩⟩,⟨⟨Z966,(R (R Z4849 u36 36) u72 72),Z7631,Z966⟩,⟨(R u34 Z1929 34),(R (R (R Z5558 u90 90) u102 102) u126 126),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u118 Z2888 118),Z6087,(R u118 Z2888 118),(R u118 Z2888 118)⟩,⟨Z3876,(R Z6771 u68 68),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4006 u72 72),(R Z6832 u68 68),(R u65 Z21 65)⟩,⟨(R u24 Z987 24),(R (R (R Z4875 u72 72) u102 102) u126 126),Z7682,(R u24 Z987 24)⟩,⟨Z2025,(R (R Z5608 u36 36) u102 102),Z2025,Z2025⟩,⟨Z2961,Z6146,Z2961,Z2961⟩⟩,⟨⟨(R Z273 u22 22),(R Z4334 u102 102),Z7002,(R Z273 u22 22)⟩,⟨Z1280,(R Z5154 u36 36),Z1280,Z1280⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5747 u48 48),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3200,Z6278,Z3200,Z3200⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4560 u36 36),(R Z7183 u108 108),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u76 Z1439 76),(R (R Z5268 u36 36) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2399 u102 102) u126 126),Z5818,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨Z3458,Z6510,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z752 79),(R Z4771 u72 72),Z7370,(R u79 Z752 79)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5474 u102 102),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2678,(R Z6008 u68 68),Z2678,Z2678⟩,⟨Z3680,(R Z6675 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4042 u72 72),(R (R Z6877 u68 68) u108 108),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1044 u22 22),(R (R Z4893 u72 72) u126 126),(R Z7723 u108 108),(R Z1044 u22 22)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5656,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),Z6174,(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4384 u36 36) u90 90),Z7031,(R u24 Z367 24)⟩,⟨Z1299,(R Z5179 u48 48),Z1299,Z1299⟩,⟨Z2241,(R (R Z5764 u36 36) u48 48),Z2241,Z2241⟩,⟨(R u127 Z3255 127),Z6327,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4600 u102 102),Z7226,(R u79 Z658 79)⟩,⟨Z1494,(R Z5294 u48 48),Z1494,Z1494⟩,⟨Z2504,Z5835,Z2504,Z2504⟩,⟨Z3517,Z6575,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4804 u72 72) u102 102),Z7430,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,(R Z5507 u126 126),Z1813,Z1813⟩,⟨(R u49 Z2713 49),Z6034,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3732,(R Z6715 u68 68),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4172,(R Z6912 u108 108),(R u1 Z104 1)⟩,⟨(R (R u86 Z1123 86) u88 88),Z5071,(R Z7811 u108 108),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2115,(R (R Z5679 u102 102) u126 126),Z2115,Z2115⟩,⟨Z3085,Z6210,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),Z4448,Z7081,(R u65 Z450 65)⟩,⟨Z1366,(R Z5221 u126 126),Z1366,Z1366⟩,⟨Z2329,(R (R Z5782 u36 36) u126 126),Z2329,Z2329⟩,⟨(R u127 Z3297 127),(R Z6430 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z706,Z4652,Z7266,Z706⟩,⟨(R u86 Z1528 86),(R (R Z5421 u36 36) u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2536 113),Z5860,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3575,(R Z6610 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z939,(R (R (R Z4825 u72 72) u90 90) u126 126),Z7581,Z939⟩,⟨(R Z1896 u33 33),(R Z5540 u90 90),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u127 Z2834 127),Z6068,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3848,(R Z6751 u68 68),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4232,Z6974,(R u65 Z221 65)⟩,⟨(R u24 Z1192 24),(R Z5117 u36 36),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u34 Z2145 34),(R Z5715 u36 36),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z3121 u108 108),Z6236,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z503,Z4508,Z7146,Z503⟩,⟨Z1398,Z5245,Z1398,Z1398⟩,⟨Z2356,(R Z5799 u102 102),Z2356,Z2356⟩,⟨Z3357,Z6467,Z3357,Z3357⟩⟩,⟨⟨Z723,(R Z4710 u48 48),Z7320,Z723⟩,⟨Z1629,(R Z5454 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2623 113),(R Z5966 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3633,Z6640,Z3633,Z3633⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4855 u48 48) u72 72),Z7639,(R u24 Z971 24)⟩,⟨(R u34 Z1937 34),(R (R Z5565 u90 90) u126 126),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2899 118),Z6092,(R u118 Z2899 118),(R u118 Z2899 118)⟩,⟨Z3881,(R Z6776 u68 68),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4014 u72 72) u102 102),(R Z6838 u68 68),(R u65 Z25 65)⟩,⟨Z998,(R (R Z4879 u48 48) u72 72),Z7701,Z998⟩,⟨Z2030,(R Z5614 u36 36),Z2030,Z2030⟩,⟨Z2980,(R Z6151 u108 108),Z2980,Z2980⟩⟩,⟨⟨Z300,(R Z4354 u48 48),Z7010,Z300⟩,⟨(R Z1286 u90 90),(R Z5159 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5751 u126 126),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u63 Z3232 63),Z6284,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4570 u36 36),Z7193,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1452,(R Z5272 u36 36),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5823,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3465,(R Z6515 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4775 u72 72) u102 102),Z7384,(R u79 Z757 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5480 u102 102) u126 126),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2682,(R Z6014 u68 68),Z2682,Z2682⟩,⟨Z3688,(R Z6680 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4122,Z6892,(R u1 Z43 1)⟩,⟨(R u86 Z1052 86),(R (R (R Z4900 u48 48) u72 72) u126 126),Z7729,(R u86 Z1052 86)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5661,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u63 Z3037 63),Z6186,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4396 u90 90),Z7041,(R u1 Z414 1)⟩,⟨Z1303,(R (R Z5189 u48 48) u126 126),Z1303,Z1303⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z5769 u36 36),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u127 Z3259 127),Z6336,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z671,(R (R Z4608 u48 48) u102 102),(R Z7233 u108 108),Z671⟩,⟨Z1499,(R Z5299 u48 48),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z5840,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3525,(R Z6584 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4810 u72 72),Z7454,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1850,(R Z5515 u90 90),Z1850,Z1850⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6039,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3746,(R Z6724 u68 68),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4186 u126 126),Z6921,(R u65 Z129 65)⟩,⟨Z1168,(R Z5092 u36 36),(R Z7823 u108 108),Z1168⟩,⟨Z2130,(R Z5692 u126 126),Z2130,Z2130⟩,⟨Z3093,(R Z6215 u108 108),Z3093,Z3093⟩⟩,⟨⟨Z478,Z4464,Z7101,Z478⟩,⟨Z1371,(R (R Z5225 u36 36) u90 90),Z1371,Z1371⟩,⟨Z2339,(R Z5786 u36 36),Z2339,Z2339⟩,⟨(R Z3316 u126 126),Z6436,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨Z710,Z4668,Z7271,Z710⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5428 u90 90),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2543 49),(R (R Z5865 u48 48) u126 126),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3591,Z6615,Z3591,Z3591⟩⟩,⟨⟨Z949,(R Z4831 u72 72),Z7587,Z949⟩,⟨Z1913,(R (R Z5545 u36 36) u90 90),Z1913,Z1913⟩,⟨(R u127 Z2846 127),Z6075,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3860,(R (R Z6759 u68 68) u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4242,Z6978,(R u65 Z232 65)⟩,⟨(R u24 Z1202 24),Z5136,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2149,(R Z5723 u102 102),Z2149,Z2149⟩,⟨(R u63 Z3127 63),Z6248,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4518 u102 102),Z7157,(R u15 Z531 15)⟩,⟨Z1405,(R Z5249 u102 102),Z1405,Z1405⟩,⟨Z2366,(R (R Z5803 u48 48) u102 102),Z2366,Z2366⟩,⟨Z3375,Z6478,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z734 15),Z4722,Z7331,(R u15 Z734 15)⟩,⟨(R Z1654 u88 88),(R Z5460 u48 48),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2634 113),(R Z5980 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,(R Z6655 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u24 Z975 24),(R (R (R Z4859 u36 36) u72 72) u102 102),(R Z7655 u108 108),(R u24 Z975 24)⟩,⟨Z2001,(R (R Z5571 u90 90) u126 126),Z2001,Z2001⟩,⟨(R u49 Z2920 49),Z6102,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z3978 u72 72),(R Z6790 u68 68),(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3992 u72 72),(R Z6817 u68 68),(R u1 Z5 1)⟩,⟨Z980,(R (R (R Z4864 u36 36) u48 48) u72 72),Z7672,Z980⟩,⟨Z2009,(R (R (R Z5583 u48 48) u90 90) u126 126),Z2009,Z2009⟩,⟨(R u113 Z2946 113),Z6120,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,(R Z4314 u90 90),Z6985,Z244⟩,⟨Z1235,(R Z5144 u48 48),Z1235,Z1235⟩,⟨Z2155,(R Z5734 u48 48),Z2155,Z2155⟩,⟨(R u127 Z3164 127),Z6263,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4542,(R Z7166 u108 108),(R u79 Z550 79)⟩,⟨(R u76 Z1426 76),(R Z5258 u36 36),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2378,(R (R Z5811 u48 48) u102 102),Z2378,Z2378⟩,⟨Z3417,Z6492,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4754 u72 72) u90 90),Z7344,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5466 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,(R Z5994 u68 68),Z2665,Z2665⟩,⟨Z3649,Z6662,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4028 u72 72),(R Z6865 u68 68),(R u65 Z30 65)⟩,⟨(R Z1018 u88 88),(R Z4886 u72 72),Z7709,(R Z1018 u88 88)⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R Z5624 u102 102) u126 126),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨Z2987,Z6159,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z341 79),Z4364,Z7018,(R u79 Z341 79)⟩,⟨Z1292,Z5166,Z1292,Z1292⟩,⟨Z2212,(R (R (R Z5757 u36 36) u48 48) u102 102),Z2212,Z2212⟩,⟨(R u127 Z3248 127),Z6302,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4584 u36 36),Z7216,(R u15 Z634 15)⟩,⟨Z1471,(R Z5278 u102 102),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5828 u48 48),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3493,Z6522,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z787 79),(R Z4781 u72 72),Z7392,(R u79 Z787 79)⟩,⟨Z1798,(R Z5495 u48 48),Z1798,Z1798⟩,⟨Z2693,(R Z6020 u68 68),Z2693,Z2693⟩,⟨Z3699,Z6692,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,Z6900,(R u65 Z69 65)⟩,⟨Z1075,Z5060,Z7778,Z1075⟩,⟨Z2096,(R Z5667 u36 36),Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z6199,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4414 u90 90),(R Z7048 u108 108),(R u65 Z434 65)⟩,⟨Z1308,Z5211,Z1308,Z1308⟩,⟨Z2316,(R Z5774 u36 36),Z2316,Z2316⟩,⟨(R u63 Z3265 63),Z6407,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,Z4628,(R Z7243 u108 108),Z694⟩,⟨Z1506,(R (R Z5309 u48 48) u126 126),Z1506,Z1506⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z5853 u48 48),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3555,Z6598,Z3555,Z3555⟩⟩,⟨⟨Z888,(R (R Z4815 u72 72) u90 90),Z7567,Z888⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5529 u90 90),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2745 113),Z6052,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3793,(R Z6731 u68 68),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4202,(R Z6941 u108 108),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1180 u88 88),(R Z5104 u90 90),(R Z7836 u108 108),(R Z1180 u88 88)⟩,⟨Z2136,(R (R Z5708 u36 36) u102 102),Z2136,Z2136⟩,⟨Z3108,Z6222,Z3108,Z3108⟩⟩,⟨⟨(R Z485 u12 12),(R Z4478 u102 102),Z7117,(R Z485 u12 12)⟩,⟨Z1389,(R Z5232 u90 90),Z1389,Z1389⟩,⟨Z2344,(R Z5791 u102 102),Z2344,Z2344⟩,⟨Z3324,Z6448,Z3324,Z3324⟩⟩,⟨⟨Z716,Z4684,Z7279,Z716⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5439 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z5954 u68 68),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3614,Z6628,Z3614,Z3614⟩⟩,⟨⟨Z961,(R (R Z4840 u72 72) u102 102),Z7622,Z961⟩,⟨(R Z1922 u102 102),(R (R Z5552 u90 90) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,(R Z6083 u108 108),Z2859,Z2859⟩,⟨Z3873,(R Z6766 u68 68),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4000 u72 72),(R Z6825 u68 68),(R (R u1 Z18 1) u33 33)⟩,⟨Z984,(R (R (R Z4872 u48 48) u72 72) u102 102),(R Z7678 u108 108),Z984⟩,⟨Z2019,Z5605,Z2019,Z2019⟩,⟨(R u113 Z2955 113),Z6139,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u22 22),Z4328,Z6989,(R Z270 u22 22)⟩,⟨Z1260,(R (R Z5148 u36 36) u102 102),Z1260,Z1260⟩,⟨Z2172,(R Z5739 u48 48),Z2172,Z2172⟩,⟨Z3196,(R Z6274 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4554 u36 36) u102 102),Z7177,(R u79 Z557 79)⟩,⟨(R u76 Z1430 76),Z5265,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2396 u102 102),(R (R Z5815 u102 102) u126 126),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3452,Z6504,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4767 u72 72) u126 126),Z7350,(R u79 Z749 79)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R Z5470 u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R Z2671 u36 36),(R Z6002 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3665,Z6671,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4036 u48 48) u72 72),(R Z6873 u68 68),Z35⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z4890 u48 48) u72 72),Z7717,(R (R Z1022 u68 68) u88 88)⟩,⟨Z2062,(R Z5639 u48 48),Z2062,Z2062⟩,⟨(R (R Z3012 u114 114) u126 126),Z6168,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4374 u90 90),Z7026,(R Z349 u72 72)⟩,⟨Z1296,Z5175,Z1296,Z1296⟩,⟨(R Z2237 u108 108),(R Z5761 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3252 127),Z6319,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4592 u102 102),(R Z7222 u108 108),(R u79 Z648 79)⟩,⟨Z1490,(R (R Z5284 u102 102) u126 126),Z1490,Z1490⟩,⟨(R Z2501 u108 108),(R Z5832 u48 48),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3500,Z6531,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z794 79),(R Z4800 u72 72),Z7425,(R u79 Z794 79)⟩,⟨Z1808,(R Z5504 u48 48),Z1808,Z1808⟩,⟨(R Z2697 u114 114),Z6030,(R Z2697 u114 114),(R Z2697 u114 114)⟩,⟨Z3725,Z6706,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4152 u36 36),Z6909,(R u1 Z92 1)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R Z5064 u102 102),(R Z7803 u108 108),(R u118 (R u86 Z1120 86) 118)⟩,⟨(R Z2108 u33 33),(R Z5673 u102 102),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z3063 127),Z6206,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4424,Z7067,(R u65 Z446 65)⟩,⟨Z1343,(R Z5218 u48 48),Z1343,Z1343⟩,⟨Z2326,(R (R Z5779 u36 36) u48 48),Z2326,Z2326⟩,⟨(R u63 Z3273 63),Z6420,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z702,Z4638,Z7257,Z702⟩,⟨Z1513,(R Z5418 u90 90),Z1513,Z1513⟩,⟨(R u113 Z2533 113),(R Z5857 u48 48),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3569,Z6604,Z3569,Z3569⟩⟩,⟨⟨Z917,(R (R (R Z4822 u48 48) u72 72) u90 90),Z7572,Z917⟩,⟨Z1885,(R Z5535 u90 90),Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6059,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3830,(R Z6745 u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4214 u36 36),Z6967,(R u1 Z200 1)⟩,⟨(R u24 Z1189 24),(R (R Z5111 u48 48) u90 90),(R Z7845 u108 108),(R u24 Z1189 24)⟩,⟨Z2140,(R Z5712 u36 36),Z2140,Z2140⟩,⟨(R Z3118 u108 108),Z6231,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),Z4496,Z7127,(R u76 Z496 76)⟩,⟨Z1394,(R Z5237 u36 36),Z1394,Z1394⟩,⟨Z2353,(R Z5796 u102 102),Z2353,Z2353⟩,⟨Z3352,Z6463,Z3352,Z3352⟩⟩,⟨⟨Z720,(R Z4696 u48 48),Z7287,Z720⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5447,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z5962 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R Z6635 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z967,(R (R Z4850 u72 72) u102 102),Z7635,Z967⟩,⟨(R u34 Z1931 34),(R Z5560 u90 90),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2891,Z6088,Z2891,Z2891⟩,⟨Z3878,(R Z6772 u68 68),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4008 u72 72),(R (R Z6834 u68 68) u108 108),(R u65 Z22 65)⟩,⟨(R u24 Z988 24),(R Z4876 u72 72),Z7686,(R u24 Z988 24)⟩,⟨Z2027,(R Z5610 u36 36),Z2027,Z2027⟩,⟨Z2965,Z6147,Z2965,Z2965⟩⟩,⟨⟨(R u86 Z281 86),Z4346,(R Z7004 u108 108),(R u86 Z281 86)⟩,⟨(R Z1282 u90 90),(R Z5155 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2185 u108 108),(R Z5748 u48 48),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3201 u54 54),Z6280,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4562 u36 36),Z7184,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u76 Z1440 76),(R Z5269 u36 36),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z5819 u48 48),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨Z3460,Z6511,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),(R Z4772 u72 72),Z7374,(R u79 Z753 79)⟩,⟨Z1765,(R (R Z5477 u48 48) u102 102),Z1765,Z1765⟩,⟨Z2679,(R (R Z6010 u68 68) u108 108),Z2679,Z2679⟩,⟨Z3682,(R Z6676 u108 108),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4044 u72 72),(R Z6878 u68 68),(R u1 Z40 1)⟩,⟨(R Z1046 u22 22),(R (R Z4894 u48 48) u72 72),(R Z7724 u108 108),(R Z1046 u22 22)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5658,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),Z6176,(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4386 u90 90) u102 102),Z7033,(R u24 Z369 24)⟩,⟨Z1300,(R Z5183 u48 48),Z1300,Z1300⟩,⟨Z2245,(R Z5765 u36 36),Z2245,Z2245⟩,⟨(R u127 Z3256 127),Z6328,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4602 u102 102),Z7227,(R u79 Z659 79)⟩,⟨Z1495,Z5295,Z1495,Z1495⟩,⟨(R Z2505 u108 108),(R Z5836 u126 126),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3519,Z6579,Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4806 u72 72),Z7437,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R Z5510 u90 90),Z1814,Z1814⟩,⟨(R u49 Z2719 49),Z6035,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3733,(R Z6718 u68 68),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4176 u48 48),Z6913,(R u65 Z126 65)⟩,⟨Z1129,(R Z5072 u126 126),Z7812,Z1129⟩,⟨Z2116,Z5681,Z2116,Z2116⟩,⟨Z3086,Z6211,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4452,Z7096,(R u65 Z452 65)⟩,⟨Z1367,(R Z5222 u90 90),Z1367,Z1367⟩,⟨Z2330,(R (R Z5783 u36 36) u48 48),Z2330,Z2330⟩,⟨(R u127 Z3298 127),(R Z6431 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z707,(R Z4658 u48 48),(R Z7267 u108 108),Z707⟩,⟨Z1529,(R (R Z5422 u90 90) u102 102),Z1529,Z1529⟩,⟨(R u113 Z2537 113),(R Z5861 u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,(R Z6611 u108 108),Z3578,Z3578⟩⟩,⟨⟨Z940,(R Z4827 u72 72),(R Z7583 u108 108),Z940⟩,⟨(R Z1897 u33 33),(R (R Z5541 u90 90) u126 126),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2837 127),Z6070,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3854,(R Z6752 u68 68),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4234,Z6975,(R u65 Z225 65)⟩,⟨(R u24 Z1199 24),Z5127,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2146,(R (R Z5716 u36 36) u126 126),Z2146,Z2146⟩,⟨(R Z3122 u108 108),Z6242,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4512 u126 126),(R Z7147 u108 108),(R Z510 u90 90)⟩,⟨Z1399,(R Z5246 u126 126),Z1399,Z1399⟩,⟨Z2357,(R Z5800 u102 102),Z2357,Z2357⟩,⟨Z3359,Z6471,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z726 15),(R Z4712 u48 48),Z7321,(R u15 Z726 15)⟩,⟨Z1644,(R Z5455 u102 102),Z1644,Z1644⟩,⟨(R u113 Z2624 113),(R Z5968 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3635,Z6643,Z3635,Z3635⟩⟩,⟨⟨Z972,(R Z4856 u72 72),Z7640,Z972⟩,⟨(R u34 Z1942 34),(R Z5567 u90 90),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2902,Z6098,Z2902,Z2902⟩,⟨Z3882,(R Z6778 u68 68),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4016 u72 72) u102 102),(R Z6856 u68 68),(R u65 Z26 65)⟩,⟨Z1000,(R Z4881 u72 72),Z7705,Z1000⟩,⟨Z2033,(R Z5615 u36 36),Z2033,Z2033⟩,⟨Z2981,(R Z6152 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z308 15),(R Z4356 u48 48),(R Z7011 u108 108),(R u15 Z308 15)⟩,⟨Z1287,(R Z5160 u102 102),Z1287,Z1287⟩,⟨Z2189,(R Z5752 u126 126),Z2189,Z2189⟩,⟨(R u63 Z3235 63),Z6290,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4572 u36 36),Z7195,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1464,(R (R Z5273 u36 36) u48 48),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5824 u48 48),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3467,(R Z6516 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z760 15),(R Z4776 u72 72),Z7387,(R u15 Z760 15)⟩,⟨(R (R Z1788 u33 33) u36 36),Z5483,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2683,(R Z6015 u68 68),Z2683,Z2683⟩,⟨Z3690,(R Z6686 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4124,Z6894,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u86 Z1053 86),(R Z4901 u72 72),Z7731,(R u86 Z1053 86)⟩,⟨Z2083,(R Z5662 u126 126),Z2083,Z2083⟩,⟨(R u127 Z3045 127),Z6187,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4400 u90 90),Z7042,(R u1 Z415 1)⟩,⟨Z1304,(R Z5191 u126 126),Z1304,Z1304⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z5770 u36 36) u48 48),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3260 127),Z6340,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,(R Z4610 u102 102),Z7235,Z688⟩,⟨Z1500,(R Z5303 u48 48),Z1500,Z1500⟩,⟨(R u49 Z2514 49),(R Z5843 u48 48),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3545,Z6587,Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4811 u72 72),Z7460,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5521 u90 90),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6040,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3756,(R (R Z6726 u68 68) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4188 u126 126),Z6925,(R u65 Z130 65)⟩,⟨Z1174,Z5095,(R Z7826 u108 108),Z1174⟩,⟨Z2131,Z5693,Z2131,Z2131⟩,⟨Z3094,(R Z6216 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R Z481 u12 12),(R Z4468 u126 126),(R Z7102 u108 108),(R Z481 u12 12)⟩,⟨Z1375,(R (R Z5226 u90 90) u102 102),Z1375,Z1375⟩,⟨Z2340,(R (R Z5787 u36 36) u126 126),Z2340,Z2340⟩,⟨Z3317,Z6438,Z3317,Z3317⟩⟩,⟨⟨Z712,(R Z4672 u126 126),(R Z7273 u108 108),Z712⟩,⟨Z1553,(R Z5429 u90 90),Z1553,Z1553⟩,⟨(R u49 (R u34 Z2544 34) 49),Z5903,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3593,Z6616,Z3593,Z3593⟩⟩,⟨⟨Z950,(R (R Z4834 u48 48) u72 72),Z7597,Z950⟩,⟨Z1917,(R (R (R Z5547 u36 36) u48 48) u90 90),Z1917,Z1917⟩,⟨(R u127 Z2847 127),Z6078,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3861,(R Z6760 u68 68),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4244,Z6979,(R u65 Z233 65)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5137 u126 126),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u34 Z2150 34),(R (R Z5724 u102 102) u126 126),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u63 Z3128 63),Z6250,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4522,(R Z7158 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1407,Z5253,Z1407,Z1407⟩,⟨Z2367,(R Z5805 u102 102),Z2367,Z2367⟩,⟨Z3376,Z6479,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),Z4724,Z7332,(R u15 Z741 15)⟩,⟨Z1655,Z5461,Z1655,Z1655⟩,⟨(R u113 Z2635 113),(R Z5982 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,(R Z6656 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4860 u36 36) u72 72),Z7661,(R u24 Z976 24)⟩,⟨Z2002,(R (R Z5573 u48 48) u90 90),Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z6103,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z3980 u72 72),(R Z6806 u68 68),(R Z3980 u72 72),(R Z3980 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3994 u72 72) u90 90),(R Z6818 u68 68),(R u1 Z8 1)⟩,⟨(R u24 Z981 24),(R (R Z4865 u36 36) u72 72),(R Z7673 u108 108),(R u24 Z981 24)⟩,⟨Z2010,(R Z5584 u90 90),Z2010,Z2010⟩,⟨(R u113 Z2947 113),Z6127,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z4318,Z6986,Z247⟩,⟨Z1236,Z5145,Z1236,Z1236⟩,⟨(R u34 Z2156 34),Z5735,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u127 Z3165 127),Z6264,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4544,Z7169,(R u79 Z551 79)⟩,⟨Z1427,(R Z5259 u102 102),Z1427,Z1427⟩,⟨Z2381,(R (R Z5812 u48 48) u102 102),Z2381,Z2381⟩,⟨Z3418,Z6498,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R Z4757 u72 72),Z7345,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5467 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),(R Z5996 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3651,Z6663,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4030 u72 72),(R Z6866 u68 68),(R u65 Z31 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4887 u72 72),Z7711,(R (R Z1019 u68 68) u88 88)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5628 u48 48),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨Z2989,Z6160,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z343 79),(R Z4366 u126 126),Z7019,(R u79 Z343 79)⟩,⟨Z1293,Z5167,Z1293,Z1293⟩,⟨Z2229,(R (R Z5758 u36 36) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3249 127),Z6306,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4586 u36 36) u126 126),Z7218,(R u79 Z645 79)⟩,⟨Z1478,(R (R Z5281 u48 48) u102 102),Z1478,Z1478⟩,⟨Z2494,Z5829,Z2494,Z2494⟩,⟨Z3495,Z6523,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z788 79),(R Z4782 u72 72),Z7396,(R u79 Z788 79)⟩,⟨Z1799,Z5496,Z1799,Z1799⟩,⟨(R Z2694 u114 114),(R Z6026 u68 68),(R Z2694 u114 114),(R Z2694 u114 114)⟩,⟨Z3703,Z6698,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z4144,Z6905,(R (R Z87 u68 68) u98 98)⟩,⟨(R u118 (R u86 Z1109 86) 118),Z5061,(R Z7798 u108 108),(R u118 (R u86 Z1109 86) 118)⟩,⟨(R Z2104 u33 33),(R (R Z5668 u36 36) u48 48),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u127 Z3057 127),Z6200,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4416 u90 90),Z7050,(R u65 Z437 65)⟩,⟨Z1309,(R Z5212 u36 36),Z1309,Z1309⟩,⟨Z2317,(R (R Z5775 u36 36) u48 48),Z2317,Z2317⟩,⟨(R u63 Z3266 63),Z6408,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,Z4630,Z7244,Z695⟩,⟨Z1507,Z5310,Z1507,Z1507⟩,⟨(R u113 Z2530 113),Z5854,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3557,Z6599,Z3557,Z3557⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z4816 u36 36) u72 72) u90 90),Z7569,(R Z889 u22 22)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R Z5531 u90 90) u126 126),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6054,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3794,(R Z6732 u68 68),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4204,Z6959,(R (R Z166 u12 12) u36 36)⟩,⟨Z1181,(R (R Z5105 u36 36) u90 90),Z7839,Z1181⟩,⟨Z2137,(R Z5709 u36 36),Z2137,Z2137⟩,⟨Z3110,Z6223,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z486 76),Z4484,Z7121,(R u76 Z486 76)⟩,⟨Z1390,(R Z5233 u90 90),Z1390,Z1390⟩,⟨Z2345,(R (R Z5792 u48 48) u102 102),Z2345,Z2345⟩,⟨Z3327,Z6452,Z3327,Z3327⟩⟩,⟨⟨Z717,Z4688,Z7282,Z717⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5440,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R Z5955 u68 68),Z2594,Z2594⟩,⟨Z3615,Z6631,Z3615,Z3615⟩⟩,⟨⟨Z964,(R Z4842 u72 72),(R Z7626 u108 108),Z964⟩,⟨Z1923,(R (R (R Z5555 u48 48) u90 90) u102 102),Z1923,Z1923⟩,⟨(R u24 Z2878 24),(R Z6084 u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3874,(R Z6767 u68 68),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4002 u72 72),(R Z6826 u68 68),(R u65 Z19 65)⟩,⟨Z985,(R (R Z4873 u72 72) u102 102),(R Z7679 u108 108),Z985⟩,⟨Z2022,Z5606,Z2022,Z2022⟩,⟨(R u113 Z2956 113),Z6140,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4330 u36 36),Z6991,(R Z271 u22 22)⟩,⟨Z1274,(R Z5152 u36 36),Z1274,Z1274⟩,⟨Z2181,Z5740,Z2181,Z2181⟩,⟨(R Z3198 u54 54),(R Z6275 u108 108),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4556 u36 36) u102 102),Z7180,(R u76 Z594 76)⟩,⟨(R u76 Z1437 76),Z5266,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2397 u126 126),(R (R Z5816 u102 102) u126 126),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3454,Z6507,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z750 79),(R Z4769 u72 72),Z7352,(R u79 Z750 79)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R Z5471 u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R Z2672 u36 36),(R Z6006 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3666,Z6672,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4038 u72 72),(R (R Z6874 u68 68) u108 108),(R u1 Z36 1)⟩,⟨Z1023,(R Z4891 u72 72),(R Z7718 u108 108),Z1023⟩,⟨Z2064,(R Z5653 u36 36),Z2064,Z2064⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z6170,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4376 u90 90),(R Z7027 u108 108),(R u24 Z365 24)⟩,⟨Z1297,(R Z5177 u126 126),Z1297,Z1297⟩,⟨(R Z2238 u108 108),(R Z5762 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3253 127),Z6320,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4593 u102 102),Z7223,(R u79 Z656 79)⟩,⟨Z1491,Z5287,Z1491,Z1491⟩,⟨(R Z2502 u108 108),(R Z5833 u48 48),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3501,Z6532,Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4802 u72 72),Z7428,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R (R Z5505 u48 48) u126 126),Z1809,Z1809⟩,⟨(R Z2699 u114 114),Z6031,(R Z2699 u114 114),(R Z2699 u114 114)⟩,⟨Z3726,Z6708,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4164,Z6910,(R u1 Z100 1)⟩,⟨(R u118 (R u86 Z1121 86) 118),Z5066,Z7807,(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2110,(R (R Z5676 u48 48) u102 102),Z2110,Z2110⟩,⟨Z3068,Z6207,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),Z4426,Z7073,(R u65 Z447 65)⟩,⟨Z1363,Z5219,Z1363,Z1363⟩,⟨Z2327,(R Z5780 u36 36),Z2327,Z2327⟩,⟨(R u127 Z3295 127),Z6423,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z703,Z4644,Z7264,Z703⟩,⟨Z1516,(R Z5419 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R Z5858 u48 48),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,Z6607,Z3572,Z3572⟩⟩,⟨⟨Z922,(R (R Z4823 u72 72) u90 90),Z7577,Z922⟩,⟨(R Z1893 u33 33),(R (R Z5538 u48 48) u90 90),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u63 Z2815 63),Z6060,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3842,(R Z6747 u68 68),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4216 u36 36),Z6970,(R u1 Z201 1)⟩,⟨(R u24 Z1190 24),(R Z5112 u90 90),(R Z7847 u108 108),(R u24 Z1190 24)⟩,⟨(R u34 Z2141 34),(R (R Z5713 u36 36) u48 48),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3119,Z6232,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z498 76),(R Z4500 u48 48),Z7137,(R u76 Z498 76)⟩,⟨Z1395,(R Z5238 u102 102),Z1395,Z1395⟩,⟨Z2354,(R Z5797 u102 102),Z2354,Z2354⟩,⟨Z3353,Z6464,Z3353,Z3353⟩⟩,⟨⟨Z721,Z4704,Z7289,Z721⟩,⟨Z1606,(R Z5450 u48 48),Z1606,Z1606⟩,⟨(R u113 Z2621 113),(R Z5963 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3620,(R Z6636 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z969,(R Z4852 u72 72),Z7636,Z969⟩,⟨Z1933,(R Z5561 u90 90),Z1933,Z1933⟩,⟨(R u118 Z2896 118),Z6090,(R u118 Z2896 118),(R u118 Z2896 118)⟩,⟨Z3879,(R (R Z6774 u68 68) u108 108),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4010 u36 36) u72 72),(R Z6835 u68 68),(R u65 Z23 65)⟩,⟨(R u24 Z989 24),(R Z4877 u72 72),Z7697,(R u24 Z989 24)⟩,⟨Z2028,(R Z5611 u36 36),Z2028,Z2028⟩,⟨Z2977,Z6148,Z2977,Z2977⟩⟩,⟨⟨(R u86 Z290 86),Z4348,Z7008,(R u86 Z290 86)⟩,⟨(R Z1283 u90 90),(R (R Z5156 u36 36) u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2186 u98 98) u108 108),(R (R Z5749 u48 48) u126 126),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z3202 u54 54),Z6282,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4564 u36 36),Z7185,(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1442 u90 90),(R Z5270 u36 36),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2401,Z5820,Z2401,Z2401⟩,⟨Z3462,Z6512,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z754 79),(R Z4773 u72 72),(R Z7378 u108 108),(R u79 Z754 79)⟩,⟨Z1783,(R Z5478 u102 102),Z1783,Z1783⟩,⟨Z2680,(R (R Z6011 u68 68) u108 108),Z2680,Z2680⟩,⟨Z3684,(R Z6678 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4046 u72 72) u126 126),(R Z6880 u68 68),(R u1 Z41 1)⟩,⟨(R Z1048 u22 22),(R (R Z4898 u48 48) u72 72),(R Z7726 u108 108),(R Z1048 u22 22)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5659 u48 48),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u63 Z3024 63),Z6182,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4388 u90 90) u102 102),Z7035,(R u24 Z372 24)⟩,⟨Z1301,(R Z5186 u126 126),Z1301,Z1301⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5766 u36 36),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3257 127),(R Z6330 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4604 u102 102),Z7231,(R u79 Z660 79)⟩,⟨Z1496,Z5296,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z5838,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3521,(R Z6582 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4807 u72 72),Z7440,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,(R (R Z5511 u36 36) u90 90),Z1815,Z1815⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6036,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3735,(R Z6719 u68 68),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4182,Z6916,(R u65 Z127 65)⟩,⟨(R u24 Z1130 24),(R Z5088 u90 90),Z7816,(R u24 Z1130 24)⟩,⟨Z2121,(R Z5683 u48 48),Z2121,Z2121⟩,⟨Z3087,Z6212,Z3087,Z3087⟩⟩,⟨⟨Z455,(R Z4456 u48 48),Z7098,Z455⟩,⟨Z1369,(R Z5223 u90 90),Z1369,Z1369⟩,⟨Z2331,(R (R Z5784 u36 36) u48 48),Z2331,Z2331⟩,⟨(R u127 Z3299 127),(R Z6432 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z708,(R Z4660 u48 48),Z7268,Z708⟩,⟨(R u86 Z1534 86),(R Z5424 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2538 113),(R Z5863 u48 48),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3579,(R Z6612 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z941,(R (R Z4828 u36 36) u72 72),Z7584,Z941⟩,⟨Z1911,(R (R (R Z5542 u36 36) u90 90) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2840 127),Z6071,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3858,(R Z6753 u68 68),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4238 u48 48),Z6976,(R u65 Z226 65)⟩,⟨(R u24 Z1200 24),(R Z5128 u36 36),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u34 Z2147 34),(R (R Z5721 u48 48) u102 102),(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R Z3123 u108 108),Z6244,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z512,(R Z4514 u36 36),Z7151,Z512⟩,⟨Z1401,Z5247,Z1401,Z1401⟩,⟨Z2358,(R (R Z5801 u102 102) u126 126),Z2358,Z2358⟩,⟨Z3372,(R Z6474 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z730 15),(R Z4716 u48 48),Z7323,(R u15 Z730 15)⟩,⟨Z1645,Z5457,Z1645,Z1645⟩,⟨(R u113 Z2632 113),(R Z5970 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,Z6651,Z3637,Z3637⟩⟩,⟨⟨Z973,(R Z4857 u72 72),Z7642,Z973⟩,⟨Z1977,(R (R Z5568 u48 48) u90 90),Z1977,Z1977⟩,⟨(R Z2910 u88 88),Z6099,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3884,(R Z6786 u68 68),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4018 u72 72),(R (R Z6858 u68 68) u108 108),(R u65 Z27 65)⟩,⟨Z1005,(R (R Z4882 u72 72) u126 126),Z7706,Z1005⟩,⟨Z2034,(R Z5618 u102 102),Z2034,Z2034⟩,⟨Z2983,Z6155,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z309 15),Z4358,Z7012,(R u15 Z309 15)⟩,⟨Z1289,(R (R Z5161 u48 48) u102 102),Z1289,Z1289⟩,⟨Z2191,(R (R Z5753 u36 36) u102 102),Z2191,Z2191⟩,⟨(R u63 Z3237 63),Z6291,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R (R Z4574 u36 36) u48 48),Z7196,Z618⟩,⟨Z1468,(R Z5274 u36 36),Z1468,Z1468⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5825,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3488,Z6518,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z761 15),(R Z4777 u72 72),(R Z7388 u108 108),(R u15 Z761 15)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5484 u48 48),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2690,(R Z6016 u68 68),Z2690,Z2690⟩,⟨Z3691,(R Z6687 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4130,Z6895,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u86 Z1057 86),(R (R Z4902 u72 72) u126 126),Z7769,(R u86 Z1057 86)⟩,⟨Z2084,(R (R Z5663 u36 36) u102 102),Z2084,Z2084⟩,⟨(R u127 Z3049 127),Z6190,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4402 u90 90),Z7044,(R u1 Z421 1)⟩,⟨Z1305,(R Z5192 u126 126),Z1305,Z1305⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R Z5771 u36 36),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R u127 Z3261 127),Z6347,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R Z4612 u102 102),Z7237,Z689⟩,⟨Z1501,Z5305,Z1501,Z1501⟩,⟨(R u49 Z2515 49),Z5845,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3546,Z6588,Z3546,Z3546⟩⟩,⟨⟨Z864,(R (R Z4812 u72 72) u126 126),Z7478,Z864⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R Z5522 u36 36) u90 90),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2738 113),Z6042,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3763,(R Z6727 u68 68),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4194,(R Z6927 u108 108),(R Z139 u68 68)⟩,⟨(R Z1176 u88 88),(R Z5098 u48 48),Z7827,(R Z1176 u88 88)⟩,⟨Z2133,(R Z5694 u48 48),Z2133,Z2133⟩,⟨Z3099,Z6218,Z3099,Z3099⟩⟩,⟨⟨(R Z482 u12 12),Z4470,Z7104,(R Z482 u12 12)⟩,⟨Z1376,(R Z5227 u90 90),Z1376,Z1376⟩,⟨Z2341,(R (R Z5788 u36 36) u126 126),Z2341,Z2341⟩,⟨Z3318,Z6440,Z3318,Z3318⟩⟩,⟨⟨Z713,Z4676,Z7274,Z713⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5430 u90 90) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),Z5910,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3595,Z6619,Z3595,Z3595⟩⟩,⟨⟨Z951,(R Z4835 u72 72),Z7604,Z951⟩,⟨(R Z1918 u102 102),(R (R Z5548 u36 36) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z6079,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3864,(R Z6761 u68 68),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4248,Z6981,(R u65 Z237 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5138 u36 36),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u34 Z2151 34),Z5727,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u63 Z3140 63),Z6252,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4534,Z7159,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1409,(R Z5254 u48 48),Z1409,Z1409⟩,⟨Z2368,(R (R Z5806 u102 102) u126 126),Z2368,Z2368⟩,⟨Z3378,Z6482,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),(R Z4726 u126 126),(R Z7338 u108 108),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),Z5462,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2636 113),(R Z5986 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,Z6658,Z3644,Z3644⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z4861 u36 36) u72 72),(R Z7662 u108 108),(R u24 Z977 24)⟩,⟨Z2004,(R (R Z5577 u48 48) u90 90),Z2004,Z2004⟩,⟨(R u49 Z2932 49),Z6104,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z3982 u72 72),(R Z6807 u68 68),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31273 ok31273)
