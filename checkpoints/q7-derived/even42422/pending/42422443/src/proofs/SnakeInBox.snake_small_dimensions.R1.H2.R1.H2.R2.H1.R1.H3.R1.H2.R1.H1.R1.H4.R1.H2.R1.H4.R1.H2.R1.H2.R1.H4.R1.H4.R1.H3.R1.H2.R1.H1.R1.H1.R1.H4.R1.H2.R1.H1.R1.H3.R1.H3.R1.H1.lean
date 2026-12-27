import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s32107 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 7046766631) (lf 116560447045686) (lf 7046766631) (lf 7046766631)) (node (lf 6241787917) (lf 103363488743436) (lf 6241787917) (lf 6241787917)) (node (lf 8389533805) (lf 909828287046959160) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476787339) (lf 14362632278) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 9150566955237920948296) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361361107) (lf 7305793440084505690132) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872528070709319761976) (lf 114362363281476) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 14429642899) (lf 981901273039798288) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 11006631972) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357895706) (lf 882795692824231972) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8657969249)) (node (node (lf 188431) (lf 7896107275837910876200) (lf 188431) (lf 188431)) (node (lf 125908377182341) (lf 122610311331932) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564942032) (lf 6936804527508742930474) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195205))) (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 96218878664843) (lf 8855419042361449857082) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858300559) (lf 909804096448970764) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 12348915768) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 774704907278172292) (lf 1008919577168183374) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583637521) (lf 8855446078252865290324) (lf 7583637521) (lf 7583637521)) (node (lf 51132995624981) (lf 115458653700116) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 108858631192646) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959644171) (lf 94568469331996) (lf 3959644171) (lf 3959644171)) (node (lf 102816351084699) (lf 12819251250) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555816989) (lf 945846087607533604) (lf 53332555816989) (lf 53332555816989)) (lf 3490065)) (node (node (lf 8191210140627507527822) (lf 9298122875837170237480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023109831) (lf 7453151215494289850380) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 93465736970282) (lf 1892515) (lf 1892515)) (lf 3440975))) (node (node (node (lf 10000375941) (lf 927831143905607708) (lf 10000375941) (lf 10000375941)) (node (lf 33538124898341) (lf 117661971955796) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434569) (lf 990868890815528972) (lf 62127843434569) (lf 62127843434569)) (node (lf 7718199347) (lf 111063291478076) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 1080956277062172688) (lf 3422724115) (lf 3422724115)) (node (lf 3825623061) (lf 9298240000213807661152) (lf 3825623061) (lf 3825623061)) (node (lf 117112082825364) (lf 747687705345048612) (lf 117112082825364) (lf 117112082825364)) (node (lf 1153060609606779068) (lf 120959835799626) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569869) (lf 9298059818845317169180) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094009373) (lf 122608700719172) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 7231952430489609371686) (lf 8389369885) (lf 8389369885)) (lf 3178789)) (node (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 738667310608580620) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 108863597101106) (lf 1892455) (lf 1892455)) (lf 3293529))) (node (node (node (lf 13355901063) (lf 1008913530458210348) (lf 13355901063) (lf 13355901063)) (node (lf 103915460059301) (lf 136354475212896) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178595529) (lf 747678907909849108) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712130743) (lf 7674737355146901635140) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046450943836164) (lf 14227767312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 105013293416468) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882133) (lf 7453313358275015016484) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056431) (lf 120953527566424) (lf 2056431) (lf 2056431))) (node (node (lf 121508719763613) (lf 7896026211044618059816) (lf 121508719763613) (lf 121508719763613)) (node (lf 516143) (lf 14966931530) (lf 516143) (lf 516143)) (node (lf 794719) (lf 909818391173873702) (lf 794719) (lf 794719)) (lf 3506485)) (node (node (lf 96218610196615) (lf 9150666019036560490540) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173196812426) (lf 6936804511016068513804) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807751488355205487820872) (lf 7453367412465659838520) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178857)))) (node (node (node (node (lf 90119) (lf 3506553) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 131953610063926) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315431437) (lf 882782498684698636) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 936849884811231288) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 15033720928) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 9150666034429723279432) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953375891) (lf 882786897804951572) (lf 120410953375891) (lf 120410953375891)) (node (lf 140754200477880) (lf 107759388000324) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237141) (lf 1135023662652096528) (lf 1237141) (lf 1237141)) (node (lf 136351858475176) (lf 14966636582) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003542139083) (lf 107763145932836) (lf 138003542139083) (lf 138003542139083)) (lf 17249018097)) (node (node (lf 1319063) (lf 9298059825442386935848) (lf 1319063) (lf 1319063)) (node (lf 8412670170696942895236) (lf 12818677864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564843680) (lf 103365502009386) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 1597456) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 119860189937736) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813078204559) (lf 111060070252556) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 882808886963765308) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 1008926176385433690) (lf 5301739535) (lf 5301739535)) (node (lf 3959873587) (lf 9298276022413756923988) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 990873289130475540) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072701) (lf 13288439878) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 100066027552796) (lf 12550643867) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 105015709368376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369947) (lf 90167201955876) (lf 8389369947) (lf 8389369947)) (lf 3277077)) (node (node (lf 6509830161) (lf 9150666016837537234984) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 666609717644263436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 101167015591986) (lf 1990851) (lf 1990851)) (lf 3162451))) (node (node (node (lf 13221666949) (lf 1008913529384468508) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 136353669906516) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434513) (lf 9396092940) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 114361826410556) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 927836086473162768) (lf 10403094675) (lf 10403094675)) (node (lf 4094107685) (lf 1004410478438940684) (lf 4094107685) (lf 4094107685)) (node (lf 48934106587207) (lf 7231889378995314442276) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056887) (lf 114356189331536) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663780156267462668) (lf 9150593952646429409308) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399599773) (lf 108864469663814) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053766869) (lf 828753597881057318) (lf 139103053766869) (lf 139103053766869)) (lf 3309861)) (node (node (lf 125905424130181) (lf 7600959372857044434988) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614661) (lf 6789149493632830849036) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 115460666966066) (lf 6912794663) (lf 6912794663)) (lf 3490139))) (node (node (node (lf 1384581) (lf 1080959579020197934) (lf 1384581) (lf 1384581)) (node (lf 846771849111306380) (lf 138555109113976) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131955422773448) (lf 765693307761541140) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577781943) (lf 108864805060676) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 16107044880) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 14966489108) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 828752498637864996) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023647) (lf 884824) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730829) (lf 7896044225443127574568) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 14966980688) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 936839989206581286) (lf 1843423) (lf 1843423)) (lf 3424567)) (node (node (lf 100617059360903) (lf 113261375242286) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529803) (lf 8117396131735627300876) (lf 7315529803) (lf 7315529803)) (node (lf 108807751488355205487591464) (lf 882806689014251576) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 1204357) (lf 1204357)) (node (lf 12416524455) (lf 113262180548666) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 107761535320076) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 101162049798200) (lf 16175194343) (lf 16175194343))) (node (node (lf 3020038157) (lf 16107044931) (lf 3020038157) (lf 3020038157)) (node (lf 3154485265) (lf 8265105228598277226574) (lf 3154485265) (lf 3154485265)) (node (lf 8043744303020015894674) (lf 891794097059708948) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615675) (lf 120959433146436) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416458901) (lf 1008926169741606928) (lf 12416458901) (lf 12416458901)) (node (lf 94905178124558541550665770) (lf 105014769811498) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191345281055680184474) (lf 108862657576996) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162371)) (node (node (lf 1269911) (lf 9150512894450206359592) (lf 1269911) (lf 1269911)) (node (lf 56630151028807) (lf 1564780) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 882798992701292586) (lf 1892581) (lf 1892581)) (lf 3424585))) (node (node (node (lf 4630618117) (lf 123156241842192) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 138551887888456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125265038) (lf 936825695555420172) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991999184976) (lf 891816086218522684) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222791) (lf 10469212176) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 8855446079352376918102) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544200349672429731860) (lf 9932996628) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 14020102025499227422780) (lf 936859780147445834) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627467) (lf 117658213859356) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 105015977771068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057749) (lf 120957285662756) (lf 68725987057749) (lf 68725987057749)) (lf 3391773)) (node (node (lf 303139) (lf 95669054717996) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 6272631652368769122316) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 7674692309255023198258) (lf 7315726437) (lf 7315726437)) (lf 3424597))) (node (node (node (lf 9666409167489918418951) (lf 13087604776) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 7315234853) (lf 131955757547606) (lf 7315234853) (lf 7315234853)) (node (lf 7584096337) (lf 7674584206371291693076) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 103361341489212) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1116987273641295888) (lf 14161207443) (lf 14161207443)) (node (lf 1387141674337452068) (lf 12818939916) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 135804116066455) (lf 765702103854563364) (lf 135804116066455) (lf 135804116066455)) (node (lf 974959) (lf 120960238452816) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 94569274638376) (lf 121506572230805) (lf 121506572230805)) (node (lf 103916332482716) (lf 14966898758) (lf 103916332482716) (lf 103916332482716)) (node (lf 123709890928797) (lf 7305793449980110340134) (lf 123709890928797) (lf 123709890928797)) (lf 3309863)) (node (node (lf 1026913085091496068) (lf 9150485875051465343020) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114362699792580) (lf 91268860657676) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577781927) (lf 11946229810) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 109962438164612) (lf 13087752250) (lf 109962438164612) (lf 109962438164612)) (node (lf 846771849111306380) (lf 8265096218100487585864) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 801722103438393364) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 8117477227315245695044) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1237015) (lf 1080973869248479248) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 882810541331480612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048137830297584173128) (lf 846766895805202468) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1827007) (lf 884840) (lf 1827007) (lf 1827007))) (node (node (lf 8117414155484147122316) (lf 116559507521576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 14966997074) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 11140792358) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 123156980039726) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5033730061) (lf 7231970430594467725324) (lf 5033730061) (lf 5033730061)) (node (lf 7315742763) (lf 7674737348549831868472) (lf 7315742763) (lf 7315742763)) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 32438747504683) (lf 123157785346106) (lf 32438747504683) (lf 32438747504683)) (node (lf 100949364644900102929465358) (lf 891789699281633292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 990893080339775544) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907278172292) (lf 16912769148) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583686673) (lf 9150666037728258162766) (lf 7583686673) (lf 7583686673)) (node (lf 1744981) (lf 111060607123476) (lf 1744981) (lf 1744981)) (node (lf 16980599003) (lf 936857580050448454) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 1117024657037197328) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 846774592856358962) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 936838888352776228) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 1237135) (lf 9150539916047970631720) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 6124985642184786214924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 936842188229836842) (lf 1876131) (lf 1876131)) (lf 3391821))) (node (node (node (lf 1155205) (lf 10940022812) (lf 1155205) (lf 1155205)) (node (lf 3020251173) (lf 123159127523406) (lf 3020251173) (lf 3020251173)) (node (lf 6510223439) (lf 990868890010189836) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541456) (lf 7674755365147364638780) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5435957263) (lf 900812289282998288) (lf 5435957263) (lf 5435957263)) (node (lf 1089973376418857106) (lf 9298167939321234718810) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112149942421) (lf 7305658340891777351716) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224522429) (lf 990902974870650954) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 8389107771) (lf 1004413780731969604) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057693) (lf 765703203366191142) (lf 68725987057693) (lf 68725987057693)) (lf 3522845)) (node (node (lf 1351843) (lf 113261241024556) (lf 1351843) (lf 1351843)) (node (lf 57730333745223) (lf 7305649320498383061004) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 103366038880306) (lf 7315693605) (lf 7315693605)) (lf 3490135))) (node (node (node (lf 1630343) (lf 900814494413422636) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 131956025983066) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750363153) (lf 738671709997269012) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 103361341620284) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 12214255632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1004410478975811604) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 97867541135396) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 14093582418) (lf 2105583) (lf 2105583))) (node (node (lf 88521223348365) (lf 8264925063722461151272) (lf 88521223348365) (lf 88521223348365)) (node (lf 1135011022429847708) (lf 111063493050442) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1008927827197329564) (lf 882796793678037030) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3244337)) (node (node (lf 88859811120685952419553314) (lf 9150548925446248644652) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120410416439435) (lf 765688909715030028) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642313) (lf 846777891995222072) (lf 66528037642313) (lf 66528037642313)) (lf 3514795))) (node (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (node (lf 7449468967) (lf 8855401035659521736776) (lf 7449468967) (lf 7449468967)) (node (lf 102158438020455122562727954) (lf 101165002326036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 936856480538820676) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237127) (lf 1008919572671741968) (lf 1237127) (lf 1237127)) (node (lf 3825655849) (lf 105014367158308) (lf 3825655849) (lf 3825655849)) (node (lf 51133398278219) (lf 7305793448880598712356) (lf 51133398278219) (lf 51133398278219)) (lf 8658067569)) (node (node (lf 270351) (lf 131952670539816) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 778328) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095471648) (lf 11140923430) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3522875)) (node (node (lf 2751782949) (lf 9150512897748741242926) (lf 2751782949) (lf 2751782949)) (node (lf 6241787973) (lf 846753701665669132) (lf 6241787973) (lf 6241787973)) (node (lf 16846250187) (lf 108863999754296) (lf 16846250187) (lf 16846250187)) (lf 3424627))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 117659958689846) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315529741) (lf 7305793435686459179020) (lf 7315529741) (lf 7315529741)) (node (lf 68727060930605) (lf 111063023042616) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 14362894422) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 8855446071655795523656) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410819158163) (lf 7453367392674450538516) (lf 120410819158163) (lf 120410819158163)) (node (lf 17181909238) (lf 115461874925636) (lf 17181909238) (lf 17181909238))) (node (node (lf 12282159239) (lf 1008922871206674448) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 14966620196) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733439179) (lf 8117450188125295378468) (lf 121510733439179) (lf 121510733439179)) (lf 17249050873)) (node (node (lf 778263) (lf 8265042157312772997160) (lf 778263) (lf 778263)) (node (lf 1026937276696404162) (lf 14765514844) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1013431976714698912) (lf 7231952432688632627242) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260741))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 113263120072776) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967751) (lf 8117477196528920117260) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 7305793462074738245692) (lf 1974385) (lf 1974385))) (node (node (lf 94568470126724) (lf 1080977171206242382) (lf 94568470126724) (lf 94568470126724)) (node (lf 1369155862459154472) (lf 9150593983432754987092) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 46734814781461) (lf 990873288056700948) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 13288276038) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 9150359765465805717532) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109995) (lf 11946156082) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869909) (lf 945846088949710884) (lf 6241869909) (lf 6241869909)) (lf 3522833)) (node (node (lf 1318945) (lf 8855446054063609479208) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093634) (lf 7674512144379207122956) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 11409391658) (lf 1990891) (lf 1990891)) (lf 3457359))) (node (node (node (lf 11074117765) (lf 927848736091652124) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 119860995244116) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523123217) (lf 990868891083964428) (lf 44535523123217) (lf 44535523123217)) (node (lf 13651140118578511626290) (lf 8117504244514963456060) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 5570207763) (lf 1116985074618007568) (lf 5570207763) (lf 5570207763)) (node (lf 4094058533) (lf 9298276029010826690656) (lf 4094058533) (lf 4094058533)) (node (lf 990909030104334484) (lf 91270471270436) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104999932092) (lf 111057923014730) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 85835946946058649289785356) (lf 8265105201110486532124) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 13154902084) (lf 8389107757) (lf 8389107757)) (node (lf 123709890978005) (lf 7305739406784581795878) (lf 123709890978005) (lf 123709890978005)) (lf 3195173)) (node (node (lf 88255274378863047984037892) (lf 131952938975276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 738667311682322444) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 8117477217419641045042) (lf 7449944167) (lf 7449944167)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 1116987276527599660) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 138553498501216) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 747678908983590932) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880279) (lf 891820484265033796) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 14362001424) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957911) (lf 122605479493652) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 7674674287159932289060) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056415) (lf 14764703832) (lf 2056415) (lf 2056415))) (node (node (lf 103914386137229) (lf 8264961092519480180776) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564859) (lf 122609505992784) (lf 1564859) (lf 1564859)) (node (lf 778331) (lf 909818391442309158) (lf 778331) (lf 778331)) (lf 3522869)) (node (node (lf 127005338443943) (lf 100067235512366) (lf 127005338443943) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 7231952416195958210572) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820840) (lf 7674728341350577111096) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3211625)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 136351656640566) (lf 7046897705) (lf 7046897705)) (node (lf 7315628045) (lf 8117450174931155845132) (lf 7315628045) (lf 7315628045)) (node (lf 7584211023) (lf 114361557975096) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 15033172035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 9298276015816687157320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605092909203) (lf 882786898073387028) (lf 133605092909203) (lf 133605092909203)) (node (lf 17181909176) (lf 13154058308) (lf 17181909176) (lf 17181909176))) (node (node (lf 12416376981) (lf 1008923970718318608) (lf 12416376981) (lf 12416376981)) (node (lf 33539064487979) (lf 860285396771553322) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733373595) (lf 891802892078989348) (lf 121510733373595) (lf 121510733373595)) (lf 17249018081)) (node (node (lf 1319055) (lf 8043708250025619996712) (lf 1319055) (lf 1319055)) (node (lf 1026937276495052932) (lf 14966161512) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843877) (lf 7453367404769078444074) (lf 843877) (lf 843877)) (lf 3260743))) (node (node (node (lf 1089541) (lf 109962102112272) (lf 1089541) (lf 1089541)) (node (lf 129204361715851) (lf 123158724870216) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092566125297862) (lf 936825694213242892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194665) (lf 882808888037507132) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 1080987066810892384) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 8265123247394833252438) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 120956211920916) (lf 51132995510293) (lf 51132995510293)) (node (lf 68726792364093) (lf 7748569370736682729546) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 102265050841116) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 12819300408) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869853) (lf 11006574628) (lf 6241869853) (lf 6241869853)) (lf 3293461)) (node (node (lf 1319069) (lf 9298239969427482083368) (lf 1319069) (lf 1319069)) (node (lf 8486466157489704943750) (lf 666609717912698892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 7231970451485188653106) (lf 1990819) (lf 1990819)) (lf 3277139))) (node (node (node (lf 13221798021) (lf 1116982328255512604) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 138552693194836) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223433) (lf 9396125708) (lf 6510223433) (lf 6510223433)) (node (lf 16846315699) (lf 115461338054716) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 963864884028997648) (lf 12013707411) (lf 12013707411)) (node (lf 4094107669) (lf 105012756545548) (lf 4094107669) (lf 4094107669)) (node (lf 103367511432038939215151174) (lf 7674611236765148987428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1056879) (lf 114356457766992) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736230924) (lf 9298167905236374257692) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 122608834904134) (lf 139100906021037) (lf 139100906021037)) (node (lf 121510733455517) (lf 828753598149492774) (lf 121510733455517) (lf 121510733455517)) (lf 3326245)) (node (node (lf 125905692565637) (lf 7896107278036934131756) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 7231871351402665394188) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 11946098738) (lf 16040911047) (lf 16040911047)) (lf 3539291))) (node (node (node (lf 1646725) (lf 12215148598) (lf 1646725) (lf 1646725)) (node (lf 103365704237220) (lf 8265069196502723313736) (lf 103365704237220) (lf 103365704237220)) (node (lf 131956429430990) (lf 93468420816916) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577650871) (lf 7674755369545411149892) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 16643981328) (lf 14295474325) (lf 14295474325)) (node (lf 135801968418983) (lf 860280998322323492) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769429) (lf 101166076067876) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023615) (lf 120953527664732) (lf 2023615) (lf 2023615))) (node (node (lf 6936696433977169445004) (lf 8264979106917989695528) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 122609640210514) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 114360350015526) (lf 1827035) (lf 1827035)) (lf 3473719)) (node (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432397) (lf 828739304229896204) (lf 5436432397) (lf 5436432397)) (node (lf 108807751488355205353373736) (lf 882806689282687032) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 116560715481146) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139655) (lf 7453376395475658784780) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 101162318233656) (lf 16175194319) (lf 16175194319))) (node (node (lf 3020136461) (lf 16107724912) (lf 3020136461) (lf 3020136461)) (node (lf 7583686701) (lf 8855401038958056620110) (lf 7583686701) (lf 7583686701)) (node (lf 8929188018558074372242) (lf 108861583835156) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255135803) (lf 107759388131396) (lf 8255135803) (lf 8255135803))) (node (node (lf 1515669) (lf 1135026961187029008) (lf 1515669) (lf 1515669)) (node (lf 94905178124558541550665754) (lf 12819185706) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 8117477209723059650596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3187075)) (node (node (lf 1269903) (lf 7896161319033439420456) (lf 1269903) (lf 1269903)) (node (lf 43435608825863) (lf 884831) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925349) (lf 107763548586026) (lf 1925349) (lf 1925349)) (lf 3457353))) (node (node (node (lf 2483200005) (lf 131952334995472) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 116562057658446) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 114358605185036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541456) (lf 891816087292264508) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892706439) (lf 1116978477548142608) (lf 13892706439) (lf 13892706439)) (node (lf 837769598262853778) (lf 9150593984532266614870) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544200349672429617172) (lf 6789149506826970382372) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 114852675792889672121417788) (lf 936859780415881290) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 119857237147676) (lf 14698111115) (lf 14698111115)) (node (lf 1548349) (lf 12819333180) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 90167202086948) (lf 53332555767837) (lf 53332555767837)) (lf 3440925)) (node (node (lf 319523) (lf 100067101294636) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 6789140486433576091660) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 846774592386596914) (lf 7047258181) (lf 7047258181)) (lf 3490133))) (node (node (node (lf 1171591) (lf 1080956280485314600) (lf 1171591) (lf 1171591)) (node (lf 4094009357) (lf 136353804124246) (lf 4094009357) (lf 4094009357)) (node (lf 6510223377) (lf 7748371182666264117268) (lf 6510223377) (lf 6510223377)) (node (lf 8121147507) (lf 12617187388) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 11677319184) (lf 12013756563) (lf 12013756563)) (node (lf 1387141674337452052) (lf 9396019212) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 1108007568553951430) (lf 801730899531415588) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138689183988937637950) (lf 114356457898064) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186381) (lf 8855211866882985787432) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198956) (lf 1004417079669555274) (lf 138551150198956) (lf 138551150198956)) (node (lf 139103322218653) (lf 7453367402570055188518) (lf 139103322218653) (lf 139103322218653)) (lf 3162411)) (node (node (lf 1026915284114751620) (lf 8265069181109560524844) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 6936741460621285212172) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 11946262578) (lf 15503777959) (lf 15503777959)) (lf 3440993))) (node (node (node (lf 1138699) (lf 13423108168) (lf 1138699) (lf 1138699)) (node (lf 103365704188044) (lf 8855392028460266979400) (lf 103365704188044) (lf 103365704188044)) (node (lf 50033618231379) (lf 801722104512135188) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440164409) (lf 909834883848290372) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 3691175955) (lf 1117002666804314128) (lf 3691175955) (lf 3691175955)) (node (lf 9076653869361651826838) (lf 909832139095752740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438565960) (lf 846766896878944292) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 9445859000902036996286)) (node (node (lf 8117414157133615890572) (lf 117659019165736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 14966128728) (lf 1630403) (lf 1630403)) (node (lf 106390194929471084095537232) (lf 990883184466690086) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3391803)) (node (node (lf 8486322021408760414342) (lf 131953073193006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315628107) (lf 7305757406889440149516) (lf 7315628107) (lf 7315628107)) (node (lf 7181262891) (lf 891813887195267128) (lf 7181262891) (lf 7181262891)) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 131953878499386) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 108861046964236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 120958627840056) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771370446980) (lf 16913031292) (lf 85771370446980) (lf 85771370446980)) (node (lf 3020234769) (lf 8265105231896812109908) (lf 3020234769) (lf 3020234769)) (node (lf 48933972369477) (lf 936830093333495828) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980598971) (lf 936857581124190278) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 92369446043676) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 105015306682418) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555817045) (lf 936838889426518052) (lf 53332555817045) (lf 53332555817045)) (lf 3457287)) (node (node (lf 1564823) (lf 8265105207707556298792) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 6567707499954620760076) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 114360618450986) (lf 1925351) (lf 1925351)) (lf 3457357))) (node (node (node (lf 1220741) (lf 10469531676) (lf 1220741) (lf 1220741)) (node (lf 4094009387) (lf 131955220676686) (lf 4094009387) (lf 4094009387)) (node (lf 7583965263) (lf 76972793987084) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541456) (lf 909830484728037436) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5435957261) (lf 927833887449874448) (lf 5435957261) (lf 5435957261)) (node (lf 8929061901273685835922) (lf 9298239996915272777818) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 7674593222366639472676) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754468946140) (lf 111057922883658) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 33537050976269) (lf 138548935098396) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 122608700555332) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369941) (lf 7674647266661679644710) (lf 8389369941) (lf 8389369941)) (lf 3359007)) (node (node (lf 1368227) (lf 116559775957036) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 7453223273088327909388) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 882803390479368242) (lf 6778560549) (lf 6778560549)) (lf 3178841))) (node (node (node (lf 11208351879) (lf 900827139401121836) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723173) (lf 136354072559706) (lf 59927477723173) (lf 59927477723173)) (node (lf 62127843385361) (lf 90169885884436) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130803) (lf 12617318460) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 12482723856) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 1004413777510744084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 6936804524210208047140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 120960372670546) (lf 2105567) (lf 2105567))) (node (node (lf 121506840682645) (lf 8855220874082240544808) (lf 121506840682645) (lf 121506840682645)) (node (lf 138551150084252) (lf 122609103339594) (lf 138551150084252) (lf 138551150084252)) (node (lf 1135030266232520860) (lf 107763280150566) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3375413)) (node (node (lf 88859811084653856798556166) (lf 9150566939844758159404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 6789203536828359393292) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642281) (lf 846777892263657528) (lf 66528037642281) (lf 66528037642281)) (lf 3539297))) (node (node (node (lf 10403029131) (lf 13826023502) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 9150548940839411433544) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410953392339) (lf 846758099712180244) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259286072) (lf 8117504248913009967172) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1499287) (lf 1080977167783411728) (lf 1499287) (lf 1499287)) (node (lf 8120639543) (lf 105014367191076) (lf 8120639543) (lf 8120639543)) (node (lf 67626072629275) (lf 7453367401470543560740) (lf 67626072629275) (lf 67626072629275)) (lf 8658067553)) (node (node (lf 221207) (lf 136350717116456) (lf 221207) (lf 221207)) (node (lf 5704851525) (lf 1826904) (lf 5704851525) (lf 5704851525)) (node (lf 106390194929471083827036192) (lf 11140956198) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3350935)) (node (node (lf 31338833174565) (lf 102266795671606) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315529797) (lf 8117414146134136815628) (lf 7315529797) (lf 7315529797)) (node (lf 16846250155) (lf 7674755362948341383224) (lf 16846250155) (lf 16846250155)) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 3825541157) (lf 119858981978166) (lf 3825541157) (lf 3825541157)) (node (lf 7315628101) (lf 7453367388276404027404) (lf 7315628101) (lf 7315628101)) (node (lf 8389500973) (lf 936849883469054008) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 14631067738) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 9150593976835685220424) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133604958691475) (lf 882786896731209748) (lf 133604958691475) (lf 133604958691475)) (node (lf 140754200477880) (lf 990899676335767620) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14429642887) (lf 1080980466318344208) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 12819152934) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 882795693897973796) (lf 138003542139091) (lf 138003542139091)) (lf 17249050865)) (node (node (lf 86441664369572614215221262) (lf 8855337967672552390696) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 954873085387358340) (lf 14764728412) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1153045214564941984) (lf 101166478721066) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293509))) (node (node (node (lf 1335443) (lf 89620666875920) (lf 1335443) (lf 1335443)) (node (lf 102815948431499) (lf 116561655005256) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858267791) (lf 909804097522712588) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 7453367414664683094076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 981902377450422358) (lf 1171471) (lf 1171471)) (node (lf 11216124825265393434640) (lf 9298167936022699835476) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 51133264076869) (lf 81370840498196) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846119099) (lf 108858899759174) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 95667980976156) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 14966734898) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605909) (lf 115459727441956) (lf 68725718605909) (lf 68725718605909)) (lf 3178773)) (node (node (lf 2214830097) (lf 9150593959243499175976) (lf 2214830097) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 7748299120674179547148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925315) (lf 7674674294856513683506) (lf 1925315) (lf 1925315)) (lf 3490127))) (node (node (node (lf 13221601413) (lf 963877533110681628) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 123159530176596) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 120955675049996) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 936852083566051388) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 11543085072) (lf 5570453523) (lf 5570453523)) (node (lf 4094058517) (lf 1004384090159480844) (lf 4094058517) (lf 4094058517)) (node (lf 120960574849172) (lf 6789167521225479897124) (lf 120960574849172) (lf 120960574849172)) (node (lf 140754468700348) (lf 13556842570) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 85837127663781805736280084) (lf 8265123215508996046876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 13154115652) (lf 8389107741) (lf 8389107741)) (node (lf 139103322218715) (lf 7453313359374526644262) (lf 139103322218715) (lf 139103322218715)) (lf 3227941)) (node (node (lf 95119098552453) (lf 136350985551916) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532535098593321030) (lf 738667311950757900) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7047274567) (lf 111062620389426) (lf 7047274567) (lf 7047274567)) (lf 3391835))) (node (node (node (lf 1384583) (lf 11678277678) (lf 1384583) (lf 1384583)) (node (lf 103915460059277) (lf 136355548954736) (lf 103915460059277) (lf 103915460059277)) (node (lf 132506252353737) (lf 91269397528596) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880247) (lf 8117459212916736180292) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 14630469648) (lf 14295408787) (lf 14295408787)) (node (lf 135802102669491) (lf 12819005460) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769431) (lf 8117396144929766834212) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056383) (lf 7248609368) (lf 2056383) (lf 2056383))) (node (node (lf 121506572181645) (lf 102265856147496) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564855) (lf 122609506025552) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 936839987864404006) (lf 778327) (lf 778327)) (lf 3359031)) (node (node (lf 100616656707719) (lf 102266258800686) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436432453) (lf 7453313345080875483148) (lf 5436432453) (lf 5436432453)) (node (lf 108807456308923179341512744) (lf 882806687940509752) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3260777)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (node (lf 101716168335525) (lf 138550679928886) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249052440094292082700) (lf 882782499758440460) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7449731119) (lf 945857084065988664) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 8265096221399022469198) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361344659) (lf 107762072190996) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615731) (lf 990899677141106756) (lf 8389615731) (lf 8389615731))) (node (node (lf 1515671) (lf 1080981565829988368) (lf 1515671) (lf 1515671)) (node (lf 67623924883483) (lf 1004400584847409194) (lf 67623924883483) (lf 67623924883483)) (node (lf 120410684874907) (lf 891802893152731172) (lf 120410684874907) (lf 120410684874907)) (lf 17248952545)) (node (node (lf 1564833) (lf 8265069178910537269288) (lf 1564833) (lf 1564833)) (node (lf 1630279) (lf 1564776) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 7674728333653995716650) (lf 942183) (lf 942183)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 113260637044752) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 131954818023496) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191291231262545068174) (lf 8117504218126684389388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194641) (lf 882808888305942588) (lf 7584194641) (lf 7584194641))) (node (node (lf 11745222795) (lf 1117015865977405536) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 8855419057754612645974) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544200349672429731908) (lf 81371109064724) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 14020102025499227553884) (lf 936859779073704010) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550627475) (lf 109961632350236) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 14966784056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 990882084955062308) (lf 68725718605853) (lf 68725718605853)) (lf 3326229)) (node (node (lf 15100813469) (lf 6715398563727063498796) (lf 15100813469) (lf 15100813469)) (node (lf 1646665) (lf 81373255860236) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 7305757427780161077298) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293523))) (node (node (node (lf 1105927) (lf 1134996726765027356) (lf 1105927) (lf 1105927)) (node (lf 4094009381) (lf 119861129461846) (lf 4094009381) (lf 4094009381)) (node (lf 7583965257) (lf 7231862348601457147924) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 990895278289256508) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 1008900880973791248) (lf 14161191059) (lf 14161191059)) (node (lf 3825508373) (lf 122604942589964) (lf 3825508373) (lf 3825508373)) (node (lf 103367511432038939215151126) (lf 765702102512386084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007735) (lf 13959364688) (lf 1007735) (lf 1007735))) (node (node (lf 86322065875085) (lf 9150666010240467468316) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100906021021) (lf 13289119814) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053766813) (lf 846767996390572070) (lf 139103053766813) (lf 139103053766813)) (lf 3162407)) (node (node (lf 774711505958748292) (lf 8265042159511796252716) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027399367) (lf 747674510937079820) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 120958225186866) (lf 16040911015) (lf 16040911015)) (lf 3318163))) (node (node (node (lf 13490266245) (lf 13087719478) (lf 13490266245) (lf 13490266245)) (node (lf 95119165653132) (lf 8855365006862502707272) (lf 95119165653132) (lf 95119165653132)) (node (lf 1080987069898670280) (lf 7231925398996240449556) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9150697582724241866934) (lf 7748542345840383574084) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408773) (lf 16912449552) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 860285396368900132) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426865737) (lf 7231970443788607258660) (lf 66526426865737) (lf 66526426865737)) (node (lf 1958111) (lf 14764802140) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 109962437656616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 14094426194) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 91266445148198) (lf 1827031) (lf 1827031)) (lf 3506487)) (node (node (lf 6715398561535624495238) (lf 117659421818926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241738821) (lf 828739304498331660) (lf 6241738821) (lf 6241738821)) (node (lf 7449976939) (lf 107764488110136) (lf 7449976939) (lf 7449976939)) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 101166412513444) (lf 117660227125306) (lf 101166412513444) (lf 101166412513444)) (node (lf 61028197556295) (lf 891789697939456012) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 12348751928) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049483) (lf 16644333688) (lf 95118293049483) (lf 95118293049483)) (node (lf 3154452497) (lf 8855446074954330406990) (lf 3154452497) (lf 3154452497)) (node (lf 8929206032956583854226) (lf 8117477200926966628372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980599027) (lf 13154189380) (lf 16980599027) (lf 16980599027))) (node (node (lf 1515681) (lf 1080987063388209168) (lf 1515681) (lf 1515681)) (node (lf 94905178124558541550600218) (lf 11409285162) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 909817291930681380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195139)) (node (node (lf 1564827) (lf 8265096200508301541416) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 1826924) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 909820590465564714) (lf 1990885) (lf 1990885)) (lf 3490121))) (node (node (node (lf 4630683653) (lf 138549404860432) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 117661569302606) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1712209) (lf 945832894810177548) (lf 1712209) (lf 1712209)) (node (lf 17181843694) (lf 891816087560699964) (lf 17181843694) (lf 17181843694))) (node (node (lf 13892968591) (lf 774711497837576208) (lf 13892968591) (lf 13892968591)) (node (lf 1089973376620322978) (lf 9298167937122211463254) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785989) (lf 6936723459416915230756) (lf 121510330785989) (lf 121510330785989)) (node (lf 14020102025498287898684) (lf 114362765934666) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 14698373275) (lf 123155772080156) (lf 14698373275) (lf 14698373275)) (node (lf 4094124077) (lf 12617244732) (lf 4094124077) (lf 4094124077)) (node (lf 8389402717) (lf 11006705700) (lf 8389402717) (lf 8389402717)) (lf 3473693)) (node (node (lf 352291) (lf 102266124582956) (lf 352291) (lf 352291)) (node (lf 48933703852103) (lf 6936714439023520940044) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258149) (lf 846774593460338738) (lf 7047258149) (lf 7047258149)) (lf 3359063))) (node (node (node (lf 1237127) (lf 11544059948) (lf 1237127) (lf 1237127)) (node (lf 7315365933) (lf 138552827412566) (lf 7315365933) (lf 7315365933)) (node (lf 7583965201) (lf 738671708655091732) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 990895279363031100) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 963865983540641808) (lf 14161240211) (lf 14161240211)) (node (lf 1387141674337337364) (lf 14966423564) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 999917328870719638) (lf 801730900605157412) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 13959495760) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230797) (lf 95668786282536) (lf 121506572230797) (lf 121506572230797)) (node (lf 138551150198940) (lf 122609103208522) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103053717661) (lf 7674728331454972461094) (lf 139103053717661) (lf 139103053717661)) (lf 3408175)) (node (node (lf 1368103) (lf 8855364991469339918380) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 7231889365801174908940) (lf 6107553867) (lf 6107553867)) (node (lf 1108016365720617126) (lf 7231970454783723536440) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473761))) (node (node (node (lf 2885787659) (lf 13422362691) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 9150539933640156676168) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 97866467393556) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66527500640313) (lf 909834884116725828) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5838921751) (lf 954876376337989648) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 1004413778584485924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691900403601495457864) (lf 846766897147379748) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2105473)) (node (node (lf 270363) (lf 119858042454056) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 14966161496) (lf 1663171) (lf 1663171)) (node (lf 106389051217826615441096736) (lf 990883184735125542) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3440955)) (node (node (lf 8486322024707295297670) (lf 136351119769646) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241738765) (lf 7453331359479384997900) (lf 6241738765) (lf 6241738765)) (node (lf 16040943819) (lf 891813888269008952) (lf 16040943819) (lf 16040943819)) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 136351925076026) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912858300615) (lf 7674755338759085572108) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 101162318364728) (lf 16040911023) (lf 16040911023))) (node (node (lf 94567463469188) (lf 927851485340483656) (lf 94567463469188) (lf 94567463469188)) (node (lf 7583670313) (lf 9150548947436481200212) (lf 7583670313) (lf 7583670313)) (node (lf 48933972369429) (lf 936830093601931284) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315739) (lf 936857581392625734) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 7379454319987958022172) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 105015306715186) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321755) (lf 936838889694953508) (lf 6510321755) (lf 6510321755)) (lf 3375377)) (node (node (lf 1826967) (lf 8855401018067335692328) (lf 1826967) (lf 1826967)) (node (lf 113812943986823) (lf 7231790286609372577804) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990887) (lf 93465736839210) (lf 1990887) (lf 1990887)) (lf 3359055))) (node (node (node (lf 1351813) (lf 13087506460) (lf 1351813) (lf 1351813)) (node (lf 3020251149) (lf 136353267253326) (lf 3020251149) (lf 3020251149)) (node (lf 5436465169) (lf 76973062422540) (lf 5436465169) (lf 5436465169)) (node (lf 17181843664) (lf 8117477222917199183932) (lf 17181843664) (lf 17181843664))) (node (node (lf 10035389081661512728588) (lf 981877083783626768) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 4094107699) (lf 9298276025712291807322) (lf 4094107699) (lf 4094107699)) (node (lf 990909030104334484) (lf 8117315080136474017828) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754468946108) (lf 13556711498) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 51129237020685) (lf 7896107269240841109532) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860077) (lf 107764958167108) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820701) (lf 97867675353126) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 1400995) (lf 117659287601196) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 7674584201973245181964) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 107764085456946) (lf 15369543845) (lf 15369543845)) (lf 3211609))) (node (node (node (lf 13355835527) (lf 954857689941966892) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 138553095848026) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192721) (lf 6789149498030877360148) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130791) (lf 12617351228) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704491029) (lf 13422362640) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855638) (lf 1004417076045676564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 7231952429390097743908) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105535) (lf 115455969525842) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638221) (lf 9150368779262130241576) (lf 103914654638221) (lf 103914654638221)) (node (lf 516155) (lf 122609103372362) (lf 516155) (lf 516155)) (node (lf 1135028616763703452) (lf 7674737338654227218470) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3391797)) (node (node (lf 88859811120682653817520134) (lf 8855446056262632734764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 801717706734059532) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129453998121) (lf 103366441533496) (lf 62129453998121) (lf 62129453998121)) (lf 3162467))) (node (node (node (lf 11476770955) (lf 14228414548) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 9298122893429356281928) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092925651) (lf 846758100785922068) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872496543862660726840) (lf 936856481612562500) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1761431) (lf 1117005965339246608) (lf 1761431) (lf 1761431)) (node (lf 66524279136297) (lf 122606553235492) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961290) (lf 7674728330355460833316) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8658034801)) (node (node (lf 221199) (lf 138549740404776) (lf 221199) (lf 221199)) (node (lf 97926681115941660810297348) (lf 120959097700444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474257) (lf 7674647268860702900266) (lf 141302345474257) (lf 141302345474257)) (lf 3547567)) (node (node (lf 57727112241189) (lf 109963377180726) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436383245) (lf 846753702739410956) (lf 5436383245) (lf 5436383245)) (node (lf 15772246187) (lf 8117477220718175928376) (lf 15772246187) (lf 15772246187)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 123157516910646) (lf 7046766629) (lf 7046766629)) (node (lf 6241689613) (lf 7674728317161321299980) (lf 6241689613) (lf 6241689613)) (node (lf 110016824881924623630630956) (lf 936849884542795832) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624369291) (lf 14631329882) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 9298167929425630068808) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361377491) (lf 8117450179329202356244) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712122552) (lf 107759119564868) (lf 16712122552) (lf 16712122552))) (node (node (lf 14429905047) (lf 1117009263874179088) (lf 14429905047) (lf 14429905047)) (node (lf 16711622825) (lf 11140849702) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 882795694166409252) (lf 121510733439131) (lf 121510733439131)) (lf 17249050849)) (node (node (lf 1319067) (lf 9150485872852442087464) (lf 1319067) (lf 1319067)) (node (lf 1026930679425286276) (lf 14967079004) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005126304) (lf 846770195682263082) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342661))) (node (node (node (lf 1597587) (lf 1335312) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 117661166649416) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967695) (lf 909804097791148044) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926084186217) (lf 7674728343549600366652) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154255887) (lf 1008923977362178134) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 9150666041026793046100) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 9932832788) (lf 51133264076821) (lf 51133264076821)) (node (lf 9298289549712696230074) (lf 13288407110) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 8855220867485170778140) (lf 10537361547) (lf 10537361547)) (node (lf 138001260044443) (lf 882810542673657912) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398294557) (lf 90166933520420) (lf 51133398294557) (lf 51133398294557)) (lf 3195157)) (node (node (lf 6509830173) (lf 9298167911833444024360) (lf 6509830173) (lf 6509830173)) (node (lf 8486430125394151096454) (lf 666609716570521612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925283) (lf 828760193877082162) (lf 1925283) (lf 1925283)) (lf 3539279))) (node (node (node (lf 11074183301) (lf 981874339434151964) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 131955623329876) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412305) (lf 76973062553612) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 936852083834486844) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 900814488306286608) (lf 10134659219) (lf 10134659219)) (node (lf 3422855189) (lf 860277698176778252) (lf 3422855189) (lf 3422855189)) (node (lf 1761367) (lf 6936741473815424745508) (lf 1761367) (lf 1761367)) (node (lf 1056891) (lf 13556875338) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280076) (lf 9298140883638609985564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570745373) (lf 14966882372) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890977949) (lf 8117396146029278461990) (lf 123709890977949) (lf 123709890977949)) (lf 3260709)) (node (node (lf 125905692598437) (lf 138550008840236) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098593321028) (lf 90169349013516) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 7047274535) (lf 114361155321906) (lf 7047274535) (lf 7047274535)) (lf 3473755))) (node (node (node (lf 1646727) (lf 13087653934) (lf 1646727) (lf 1646727)) (node (lf 103915460010125) (lf 138554572243056) (lf 103915460010125) (lf 103915460010125)) (node (lf 123159329751240) (lf 765693306419363860) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577781975) (lf 891820485338775620) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 15033171984) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 9932890132) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 828752498369429540) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023663) (lf 852056) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730837) (lf 7379535391378320605224) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 13959422032) (lf 1564847) (lf 1564847)) (node (lf 778319) (lf 936839988938145830) (lf 778319) (lf 778319)) (lf 3408183)) (node (node (lf 127005875314855) (lf 109962840309806) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241787979) (lf 7674674273965792755724) (lf 6241787979) (lf 6241787979)) (node (lf 108807751456828358694338600) (lf 8117450199120411656248) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 109963645616186) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285802479628) (lf 882782500026875916) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194347) (lf 115461069619256) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946296333) (lf 16107462768) (lf 1946296333) (lf 1946296333)) (node (lf 3154485289) (lf 8855392031758801862734) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056162730178) (lf 891794095985967124) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389615707) (lf 990899677409542212) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319061) (lf 1117010363385823248) (lf 1319061) (lf 1319061)) (node (lf 94902964506261946789871642) (lf 122606955724842) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029675210) (lf 891802893421166628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1157563659344281824)) (node (node (lf 1826977) (lf 8855364989270316662824) (lf 1826977) (lf 1826977)) (node (lf 47834058006599) (lf 852063) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 882798992432857130) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375433))) (node (node (node (lf 2483134469) (lf 119857706909712) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810658) (lf 136352864600136) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125297806) (lf 936825695286984716) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584161873) (lf 107764756545596) (lf 7584161873) (lf 7584161873))) (node (node (lf 13892706443) (lf 783712100156669968) (lf 13892706443) (lf 13892706443)) (node (lf 133602945163411) (lf 9150566962934502342742) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762089264516544363790356) (lf 9932963860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 14020102025499227553852) (lf 8117504252211544850506) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14698111123) (lf 113260167282716) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 990896933999181884) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321749) (lf 990882085223497764) (lf 6510321749) (lf 6510321749)) (lf 3375389)) (node (node (lf 1843361) (lf 6862972516317008347180) (lf 1843361) (lf 1843361)) (node (lf 44535120453701) (lf 6125057699778824273932) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 7453331380370105925682) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 4765048839) (lf 11275624488) (lf 4765048839) (lf 4765048839)) (node (lf 3020201997) (lf 123159664394326) (lf 3020201997) (lf 3020201997)) (node (lf 5436416017) (lf 7305649324896429572116) (lf 5436416017) (lf 5436416017)) (node (lf 1126035163082014898) (lf 103361073053756) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12013723795) (lf 1080958476085461008) (lf 12013723795) (lf 12013723795)) (node (lf 4093943829) (lf 122604942622732) (lf 4093943829) (lf 4093943829)) (node (lf 103367511432038939215052822) (lf 765702103586127908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007727) (lf 990906274479308880) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186389) (lf 9298275991627431346204) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 13288333382) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218709) (lf 103365233573926) (lf 139103322218709) (lf 139103322218709)) (lf 3211559)) (node (node (lf 1026915284316102818) (lf 8855337969871575646252) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 14027399365) (lf 747674511205515276) (lf 14027399365) (lf 14027399365)) (node (lf 16577781959) (lf 97863783481394) (lf 16577781959) (lf 16577781959)) (lf 3375457))) (node (node (node (lf 1646761) (lf 12483584058) (lf 1646761) (lf 1646761)) (node (lf 103365704237196) (lf 7896161336625625464904) (lf 103365704237196) (lf 103365704237196)) (node (lf 131956429430984) (lf 7748434233061047418900) (lf 131956429430984) (lf 131956429430984)) (node (lf 2039929) (lf 909834882774548548) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 1008916274136809488) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 860288694903832612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769417) (lf 7674692301558441803812) (lf 66526963769417) (lf 66526963769417)) (node (lf 1958079) (lf 14764834908) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939732) (lf 113260972589096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 14093639762) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 91266713583654) (lf 1827023) (lf 1827023)) (lf 3522871)) (node (node (lf 8486322024707362447522) (lf 119858445107246) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315480645) (lf 101164465455116) (lf 7315480645) (lf 7315480645)) (node (lf 7315742795) (lf 7453376419664914595896) (lf 7315742795) (lf 7315742795)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 891789699013197836) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 990893080071340088) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 16644595832) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583686697) (lf 9150593980134220103758) (lf 7583686697) (lf 7583686697)) (node (lf 8929206034056095482002) (lf 909808495837659156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 13154222148) (lf 16980599019) (lf 16980599019))) (node (node (lf 101165808402580) (lf 1117015860944044048) (lf 101165808402580) (lf 101165808402580)) (node (lf 103916399648939) (lf 14966669354) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956382669815962) (lf 111061680865316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847)) (node (node (lf 1826971) (lf 8855392010868080934952) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 6051198665889813790732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 936842187961401386) (lf 1876163) (lf 1876163)) (lf 3375437))) (node (node (node (lf 4630814725) (lf 837759151358033948) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 119860592590926) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 115458116829196) (lf 5436465225) (lf 5436465225)) (node (lf 16175186128) (lf 108864268189756) (lf 16175186128) (lf 16175186128))) (node (node (lf 927837190347636870) (lf 11274616848) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1089971177395601554) (lf 9298276023513268551766) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785941) (lf 7231871364596804927524) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067049149) (lf 115462277578826) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043618171440365453450) (lf 131951865233436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094124061) (lf 14966816828) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 11006738468) (lf 6510321693) (lf 6510321693)) (lf 3490077)) (node (node (lf 417827) (lf 109962706092076) (lf 417827) (lf 417827)) (node (lf 57729796874311) (lf 7231862344203410636812) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 846774593728774194) (lf 7315693637) (lf 7315693637)) (lf 3424599))) (node (node (node (lf 1368199) (lf 13087637548) (lf 1368199) (lf 1368199)) (node (lf 7315234829) (lf 123159932829786) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192777) (lf 738671709728833556) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 120958896275516) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 1080959575597105168) (lf 14161436819) (lf 14161436819)) (node (lf 1499191) (lf 860277698713649172) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 801730900873592868) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 13959528528) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730843) (lf 7895990182247599030312) (lf 121508719730843) (lf 121508719730843)) (node (lf 1135011022429847708) (lf 1004423676739420234) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1135030266232520916) (lf 882796793409601574) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3211569)) (node (node (lf 30239724216359) (lf 8265105209906579554348) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 7674611223571009454092) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454243913) (lf 7453331383668640809016) (lf 62129454243913) (lf 62129454243913)) (lf 3490145))) (node (node (node (lf 5033517067) (lf 13423370312) (lf 5033517067) (lf 5033517067)) (node (lf 3154468903) (lf 8265105225299742343240) (lf 3154468903) (lf 3154468903)) (node (lf 102158438002440724053245970) (lf 828743702276407316) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259417176) (lf 111063828348996) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1237139) (lf 963883575726948368) (lf 1237139) (lf 1237139)) (node (lf 1515577) (lf 945860936114782244) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 103365099356196) (lf 1794139) (lf 1794139)) (lf 8658067577)) (node (node (lf 270359) (lf 123156577386536) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 1564760) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537184) (lf 91266713714726) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3506491)) (node (node (lf 1384489) (lf 138550143057966) (lf 1384489) (lf 1384489)) (node (lf 7315480589) (lf 7674692288364302270476) (lf 7315480589) (lf 7315480589)) (node (lf 16040943787) (lf 891813888537444408) (lf 16040943787) (lf 16040943787)) (lf 3506545)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405666967755) (lf 7748542315054057996300) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 12348883000) (lf 16040714415) (lf 16040714415))) (node (node (lf 94568470126730) (lf 981894680869027912) (lf 94568470126730) (lf 94568470126730)) (node (lf 7583670289) (lf 9298122900026426048596) (lf 7583670289) (lf 7583670289)) (node (lf 51132995625029) (lf 114359142055956) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 114362497499206) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 8855193845887406506012) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393259) (lf 11945893938) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057755) (lf 114360215797796) (lf 68725987057755) (lf 68725987057755)) (lf 3457297)) (node (node (lf 1826959) (lf 9150548923247225389096) (lf 1826959) (lf 1826959)) (node (lf 127008023060679) (lf 7305577262904345001996) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 990885383758381098) (lf 1892547) (lf 1892547)) (lf 3408207))) (node (node (node (lf 1613957) (lf 900827138327379996) (lf 1613957) (lf 1613957)) (node (lf 7315234859) (lf 138552290541646) (lf 7315234859) (lf 7315234859)) (node (lf 53331750412361) (lf 9395961868) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 909830486070214716) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 1008898681950502928) (lf 1204243) (lf 1204243)) (node (lf 3825623077) (lf 9150666047623862812768) (lf 3825623077) (lf 3825623077)) (node (lf 120960574963860) (lf 747687705076613156) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153060609606779068) (lf 990902975944425546) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51131384569877) (lf 8265042150715703230492) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860061) (lf 122608700686404) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718556701) (lf 6936804525309719674918) (lf 68725718556701) (lf 68725718556701)) (lf 3522847)) (node (node (lf 1466531) (lf 119858310889516) (lf 1466531) (lf 1466531)) (node (lf 57730333745221) (lf 7748371178268217606156) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369535652) (lf 7674737345251296985138) (lf 15369535652) (lf 15369535652)) (lf 3277145))) (node (node (node (lf 11208417415) (lf 1008900885470511148) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723149) (lf 131956428636256) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085573321) (lf 7231871355800711905300) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130775) (lf 7453376426261984362564) (lf 16712130775) (lf 16712130775))) (node (node (lf 5704425477) (lf 13825064976) (lf 5704425477) (lf 5704425477)) (node (lf 93696104730989123407757334) (lf 1004423673115541524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 7305739405685070168100) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056439) (lf 14093746258) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 100066832859176) (lf 121506840682637) (lf 121506840682637)) (node (lf 516151) (lf 13556768842) (lf 516151) (lf 516151)) (node (lf 1135030266232471708) (lf 891803992664358950) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3424565)) (node (node (lf 100617059377319) (lf 9150593961442522431532) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053955576127045770) (lf 97865930522636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66527500509225) (lf 7305793459875714990136) (lf 66527500509225) (lf 66527500509225)) (lf 3309923))) (node (node (node (lf 13624254603) (lf 14228676692) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 8265123239698251857992) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211795902611) (lf 103364025614356) (lf 118211795902611) (lf 118211795902611)) (node (lf 113643749955258445145505848) (lf 936856481880997956) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 963886874261880848) (lf 12282159251) (lf 12282159251)) (node (lf 8120639529) (lf 12819136548) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961242) (lf 7748515306650433257508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034785)) (node (node (lf 778267) (lf 7822320299542938452008) (lf 778267) (lf 778267)) (node (lf 125908377215173) (lf 122610311299164) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890896033) (lf 97867943788586) (lf 123709890896033) (lf 123709890896033)) (lf 3178821)) (node (node (lf 3825541159) (lf 113261912113206) (lf 3825541159) (lf 3825541159)) (node (lf 7315628113) (lf 846753703007846412) (lf 7315628113) (lf 7315628113)) (node (lf 1126030764498567338) (lf 909828286778523704) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p32107 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xae211ac1bd04690eae1b983aa874f0dcc1d343a386e60e8a1d2c37307490f7e1ba83de87c30dd41f0449586ee1252269c56d09a513562b684d48b0b15a42c245178ad6145a289c56b0a2514462b585108a2b15ac28a4f1586ea3c522c1c5690b0516062b485808b0f15a42c3500f86e6403a805c30520153f561bb8fd49f8b06f47e241d1837207427acc56d1eb105ce0df81729ec70d947b1428983da07cc2e68288a03703340774f93819a031c7d78f929fd303f47f450198eda1ee63ec87b88ed320143b450178c2a18d280ac12902d5404e02d900d03e1404637982830341403e03185d30755403605880ad00510df61b4837ca0170d9433080fb05e140262a785849e1f04c4787429d85360a74474449386ee124a7f5c0fd1fd51f6e37f84eb0a663fe40d387db028a1ce63be8738a00f048c349847309fd401627584e1149d15ee2b0857aa00713ac270899aa003184430785ac9fff0d9407d82ec9ffb04940144ffb8fa6200e40288029ff315840d385330aed30a61f7840918513fde6468e8b093a3a0a7faccab1d22128c76d4ff38dae1b7c35d44938c9a124a7f8c37706e213027f7c127012a05aa7f6c7050d793fae2b68667073e13627f4c56d1e4a3f5c33384d89fcf2ba45b884a3168d3f960d781168927035c2494f7f8e0a3dfc7e985ac9fc715a40d787070b090cb61b1832c9fc31254247810109b13f7e0d785849fbb012c1c54fdb835606440b74fd9819a12527ebc05703e53f562b5856d091d3f4e2e885cd0de53f4610f832a9f9f0a644fa4fcd86ee03342494f7f8e0a3dfa7e5c37709253f2607d82f2865f0d8c1974fc786c61a6c1974fc58bfa02241194fc38aa611ba7e0c6f70d610a2e1b3828a9f7f3efc5e9823f17fd3efe12a823b17b1241e12989069f7b16cc2f34fbb850e3ee630e86190b593ede26484f4843b06d403a821c8b13119438685889f6b3ed47db8c0b07de310a7dbcfb51f6e0fb46074fb787e63ed66138c23080a30127d9c6df0daa1a227d8c6f90d613ebe07e84d69f5b0fd41f88e8e9f5706e413381d28f0b1f343c241d18b7a012c0e8472b8f9a1caa7d4c0430399074e02181d28e5b1dec39646a78b3616743534f258ba63c927d3c0dd02893e9627585769f47204440987ee9f431584380845d0af1056604a815900b600a27cfc7530e813e761b9856f0ada0eaa03bc07704353e6e110822307c13e660dc804703a13e5e14b88d29f2b035c24b42dd86be0b727c9c37300ba02d41d54f9185c23c92157c0291e5a0abc1784f8f80fe0f72398c12b024e0f7234bc7d10d2b204c39840a38d2e1a542d6409f813e003c05141f1837607c27c6c07f07bd3c960dd8f249f133e3473f8f891cd53e367c683f107de30c27c6ceb3081230727c5c11d0a013e261fb83ef180d10be2b780b5085d3e1e03f83e089031a7424085129f0b15341a786c29f073e0c73f840718613e0e202840b180d30b66168ecf081239ea3ebc7d90fad3e06349812306253dfe30786f29efb15a42a885849ef701241c341738c9a035c15b417182e2061c0b94f798b92013c1cc4f778c2a18e2345c03901351a1e34586d70d0d3dd6103823903853dce2cb8591079a0e9a394c1ab022d1c663c187190e5203823f5c7fd0fd53dc60a980989edf057404c4f6d8c5617927b5c20703853da60b28f678082026a7b2c10f018d3d8e335810705e13d861de8e109ebf01ec03c8f5d821e04240d04f5b8b5216541c54f598cd6041c26b4f578fda1ca27aac045070d3d4e30986389ea3062c0c4828b0dce0bca7a7c61505153d363b2881d0ffd3d2e03e80989e9315a42c44f4586ea3d127a3c1110c7b042c0d046378c6e1b6431e4f458bfa02241ef40c78192031c0d04003847e000a217c61f085d3d0e1b3861f05153be61b382888d8b15bc30f843282b305340ac80950342031c77c46c38d861b543624ef98376026c014814d02b23be27a0c56f085d1e3679581a08f131f343c647138e261e2279fc1b903a1001600280010b8e076a3cdc7f50f351d4e40587528007001400185f104353cf607e81a09e7717c42f78d8a8f571c643d54007800e00043f1c5c5072d1c5e38b87e29e6b0dc42de8f349e7316f4799474f901a1d3a79bc5bd1d250a161b382849e6b0f241c3474d90161d32799c1b903a53cc63ea871f8fea1c7a797c101020a00a2796c10301fe00a2795c0f901ee00a2794c6990256144a793c6050122103a792c06303e53c8e06582b69e431b7436c822105113c7e78f8a0b05f225ea78fc2fb05fe257a78ec251049e08e45ec4f1b837609f41164f199a52095c5e0490784ae08f46c348ff920e240c27288fe9e2f18bc3168e1c9e2b049c09583e09e273c4c70084091bc13c4e1fb83f11bd5167e36e86db02a2056c0d042bd9c92382c15e8dc6803b06ec00e859f03e93c461e08e2a838706c40e14f058376167415681f49e073c0c7828cf7057e36e2787c6dd0daa08941974f039e060af41648cd89e1b1b7436a812906593c2e4498f0990520a644334f079c5e39041f68e569e0b3774781cceb058636a2780c62d0c5e39626e7c62d0c5e373a77ecefd1dfe2a0e541845311e13bfe225844f086e23e277ec44d08a210ec5354efb8dba1b6c02d8ef980be068277bc04507153bd602080ee9de73bcc61e84071dc13bce20484051871) (ReplayFast.packedGroup 6 0xb72865c42f1f8a401a7d6c06500d23cac7d68028a0c341843d050c9825e068239cc739028d431e39b87769033046c3488819028d408e29c9022a18b088477c50c381fa3e4a85fc1df050e0a1437390bea183077c14590bf83320bca85ec21f200f02d480350bb8e2e1e0285cc70d0c7142de09280e302dd42d60d68588a16700ec7cb8028a1633eec2bb50af807e0e12856c225213142ae3e287d0a153164c7c350a780fa429601c809ca0771c1c81d50a38e1a3d22850c1ab02d5427e3828f76a13b1b84824509b83d242661558028a0531c1c8145097843e3f1a18ac11b0629425609281270051424e07e84d8862b0cfc18a50918f8a1e7a847c1291f8d42360758116a1170494073816ea1131c1431a50878e0e1a6c360508587aa420e30684188c8f191c3795081835605ba83fc0471e6541f62f3907b8e2e1d0a83ccf15086541de2fd82348d471a8c19750758e1a405a839c21f2092064c7e3504f834a41bc19f904ea0e31c1480b506f8a721bec23b506d843e1b5436c832f03264122835c6e1065d0c5634883149e7b15b479e50698f261f52833c0e901c600a2832c1df05e606647a7506380d23caa830c7b7099d417e23d8faea0bb01141c2505b850a0a2c30c8232a0b31d2c3c350578d260f5428050558156106a829c6a50a2d414628b851508f6157a823d04709b5413e08d8539034e1f4434a808f028d413607d82f0a0971a7c09682b10661412610f8ef8a08f05cc19850318c021be42a0811d0d1e0f5435990310a0141163e1872ea08704d428a48198d661ce639c881897af09745eb50418246140281fc23504d940f602b81f09f933f2423b503b835a154c2c35039835a3d2281bc12b0a2940d62e983a8a0670474296868f0a0140c63ca88169f43069c7d0502f835603ac0b6502d826a1a9428a502b862a085c77c50298aa6404a7d0cfa10d2e051a813c0fb022d028603f80a0a04b051c34b8476a02706b42c250119f2e01c2391c7230f95402630a8ef8a00f187c77c4fe9807e3f8602c80709fa3099c7d447358e3e1cd27e4c6b31f771fb43e84fad81ca045a7d2c73f0f9d3e6e38a87ce9f2f014c02a81a09f270e6c26c4f8b8d1e1f627c1c03d03993dfe30a82869eeb1dc41894f6f81ae193415c4f51807a3cfa616c00d003203ba411c3671f2520860dd8f7e82b301040ac481f86ce404240ec3771fc10abe1b282ae851306ec144481b83763fa2409c3651f9120461b38fba901b06ec809480b8dfe3e92402cf8318591ff62b490088ff7158c80347f987ee3eb21c5c37507151fd61b38fd08be70a847cb40778be601da3f1c3751f351f662b18f8a8f9b06347a847c986d61f8a3bec0391edd15e62da8f74843706d410d44778ac215e21cac36b07290e661b5839885bf0d7c16f41dd836607720ecc1b303b1076e0d981da85b70d7c16d431186ba0c4213dc36104f50dbe1b78476872f0dac1cb447586de11d2280c5630a0110662b3841889fb158c27e471b8efa1c6a3bcc77d0ef11dbe3be876e8ec71df43b147238efa1c8a0c2c7d903091ece3ec87b28e6f1f6439b47a58fb21e923cac7d90f911c863ec87208ef71f643ca474b8ef61d2a3e0c7cd0f811eb63e687ac80a31fd402847f38fea1fca3d1c7f50f451e4e3fa87928e7b201439e47b1900a1ec23afc8050ebd1ede40287b68f2320143c847ed902620423e2c8130f891ebe40987ae8f33204c3cc477390261dca3aec8130eb91cfe40e873e8e2b207438a47c3903a1f0a3dac81d0f691e7640e879c8ee320743b84765903a1d923dfc7ed0f7d1d663fe87588f7b20343de4757901a1d5a2c7c80b0b1d1c4640587108f53202c3d446d390421b4a3efc8230da51f7640f86d28e7f206c36946438ff6190a39ec7f90c85163e3ee858e8e771f7c2c741858e7a061238dc73f03091c5639d818480a31c6c028400b8e2a002a388c7110015408e0d385610af21f4440988110d221ac2810c04909764072187c35d061d0c4e1ae8312862b0d7418a44ff8ac613fa265c565099513362b284cc899f159426744178ace105a20dc567083511e61b784788aef15842bb45738ac215ca2bac5610ae916262b485889fbf15a47ef4fd783763f5a77bc3711ded3f761b88fdc9f5f15b47d74fd986ee3f627c8c5d31f21074e0dc81d29f5306e47d44fa183523e82398c3750e613e3e1ba8f8e9f2b19347ca4f8786ea3e1a7bec1ad1ef93dce02c8f729f030d747c04f8d86ea3e327bcc36b1ef13d6e0228f5a9ef70dc47bd4f5586e23d52240c56b09013d3e1b38f4e9e531534794501f8b7a3a52143c367050d0a361b3828c839b06e40e641cf8372073a219c56f086508b60de822c846306f4118422f837a08ba1c4c37107110e1e1b883868a1f15ac287438586e20e1280ec37107150e0e1b8838287c70dd41f143dd86ea0f721edc37507b53c8e0df8f22885b15bc216442b8ade10aa218c56f08610bbe1b282ee85e70d9417942f586ca0bd2247c377091d0cc61b1833086570d8c195432986c60ca20f9c1bb03e507be0dd81ee83eb06ec0fa4233837a08ca78dc0811e350ace0df82b2856f06fc15b449786ee125a248c377092107b60dd81ec87530dcc1d444db8ada136a26cc56d09b1135e2b684d685db0d9417642f186ca0bc2790c0ad1e410aee0df82ba856b06fc15a42b9837e)) (q (ReplayFast.packedGroup 6 0x188c2354b63833a063c25d811695232a445b151af8dda1b6c31a4a918ad215b42b78a91121610e447b4a9188a615a42b6856f087a2a42558c5690ada15bc5588a93087211ac5b151ad869e1b02894c693225243828d5c29f137946a613b81daa34f15b42b591a5819a12427cac3771f29468e02c83a4a3431bec35a519f8d4a04d4197519d837606e410a503580c640d28cdc4610861202e2b08531101646667fd867aa32f1c24344519586020bca8c9c3bf0b66464633a82030bcd463e02781daa2df1dcc189515f8dce18ca8aec59d03e544861188fab8b3607c25c8c5fd07c12d262d88b49165741ec0e14b138aae04ac2af4afb8256145a57cc5570ab20d3415c421d8be2092c10e4af785c207ca3a7c69b0d79002e3a7800a95e72bcc1ca47c98f922bce3c5847495e30b8415b4aeb81fa135256bc66b22412b462c98591083a0e9c00b83de958f07e40e1463f95fe11e431f8b208f5b007c04e473b84ca08b231fc2c715c911e65898b9115a22b1c8b78af715e20d8c1b283670566437c15a80bf003e2b5c31f85a3046a2bac57d85f108f20da400e81b30e76171c57c447989461eb423c84f707de3e1c5794ad186c60d948ae82b522be16545728ad11f562ccc16582131655462e3a681da97232d0c2db8b9096272c4c2dd8b4296272c4c5c65189802e02728c2c01f056545761b1836521bd455e2d182b496fb004400f809a96272d0c01b801d0b8e0d8c1b2836705660ad400f863f0b4608d4589857906d200740d987410b1e17c45c84b4d84ba070a5a4c5c50c520edc2f24b3d8c5e179258ec29113e52c2e2e285e4960b168c11a401d960a00741079156803b461400e8b0b0b6a16cc5784b0b967a16ec57c401da30a00745824aed853227aa2e0c36522b9007600e8b8d0b8245f41b1836506ce2d345a18b4915da2c7401b8b7d0b36015c0f681f72312070c11b8245161546260fb85c523152df61b2836723112d261b1836506ce0ad4159859d003207d22e0cb4322fa2d2200ec2a70b82007459e4b2980fa08d2593c16904d500765c4836506ce00740dd819b032a015c0fa859b080a10241f78b7d15962d6401c807f1f0e00a404d850302ca03622e0caff0b82455c10882bf164d17062e0915704220afc59445c18b8207dc8ab45c1806e17048be825103861d0c38b862b0bca2d261d983bf169117061b283670b8246228c6c5fd011208d28c5c7430e2e3db28c2cb0506ca0d9c8c285912313015c0fa5187a0f617928c2d16b160a0d941b3918500de07b28c2c0571609460e03783869f3308347cc5181802240728bfc4b50b091eae2cd83de8f171eac3c54b0b845e2c2a8bec36506ce45ee2e9806303e945e600b809aa2ef10747a251758b8a0e528b9c5031f0d45c602c83a8a2df0d8c1b2916d81ae193415d516b807e0e1a8b4c8eb052227d2116c36306ce08b28b3c3070d1145960b2916380fe026a8b0c5b10c5617aa7dec1651de908b603e822c8c830ecc2e28fbc818b1904062836ea2bf0d8c1b282b5056616540088f3ea2bb4564184515b807e40728acc6dd0dd61a0a8abc36506ce455602b81eca147118c851515386ba1a4439f51518672283a82cd059038545362ce83a72299453e0de81bb050d453624584daa2971c2431a46478c96191a8a4c65705520bec16d51478d221aca862c029201a43128a2c08f034a051a8a1c1af01fa161436b84d8a28319542738676a10702ac841513f9f5e44f636b86e70c69436628f868f0df6069c837834521b1439e0d480a921ce15ea89dc1350d4a144a86dc6fb21b544e62a8870b202544de08d8691062544d61a58fc6a26714741ea84391d5d44c638584691e913bee36c8efb051544be0d484590af544b632c80f505bd44ae3b487749033150440c51298ee61f727ddcfbb0d69206619f8818a24f082c1028d32a24b3cbc26c512384ae09445e14ab784ae09445d94aaf97da093c6744a8b9a66093c62341419de219d4710413f827e05045d34a818caa447440487d70f7215ec0bb84cc927b2abc49e84e51502147c545493d927a14e453e4aaf89de138c557851f156d3c6678c8251049e30f2890c10709b5447e3478fc8a23b195433d511b824a05aa88ccfb50ff239c42048ebea22f035406881a0a22b120c2ad51139d7630f41f88e88a22317741e249478a6a14dc28e89469de73bcc742510f879e42ba510c6910d1e2882886c1ad0aa2160a54bca97122e10e447e4a9788a610f454b510b86c604a40d0510982520cba883c61f016a10c2866c0f52199423e1a6908e957f2afc48b845112312afe2298455157d441608e85271f4d425e0949096a207087c19751018c3e401c05a828b0fc607840f183a90865061607a8659030a1db416e41e9816207a414550ff81ca03b401450fd8072026287dc47b09ad43b6876812f056543e603f90a4a1ef11a4868c61f21a143d6142819905e943b60b990ed056943ce075816ea1e3069c228906ea1df1a3c35949498a6a15044a450ed8c96144a875c28504523cb2874c2ab2019439e20c90e58f461f52871c2ed0cca0ae2870c2a91f01435e07a90d6a1bf032c15950dd820e136286dc57721b33eec35850d78aca0d7432c82a905ba1dbc3ef49f98152029c4fc4fc98df63f2286ad00d0515434e1bb83750a21434605a828aa19f120c06c50cd8cb2) (ReplayFast.packedGroup 6 0x1af49224d138cae19fa681cd131a060fcc67d4d1387de1014689524d853625e2925c44713a9492646282a112a1491e7fd857aa48b270c30089c6a4530c2c778522390061fc284cc7d513571fcc318430ba4520c2c91e82550dc21b6435e89ab19ed360613f821493571b9c36c8685047e095412b862b135607246c085970b26299417d8c011b12282403e91dd209a040c84c4d8184aa37724d5c62b1356082c4bc49ab847e09543158d81244634fc10089aaa4830a7c45b5229a4821b6437086bd1cba48a414f834311d9490e1a189f6a4830c2c91fc6d90dce1a144e2923782823ba2853c9b50672271a185d237247a095411f830b244e429c663430b84260c2a91ec62b13852eee5dd8cfb07ee2eda5ddc40907de2eea91dc3fb08062eda91cccfd08122ef291bc30b042634da91ace971d8e0fc4625523380fa02724a9c0cf056d0c2e7c1830b0c56254c10089c304aa08fc65a9223198d254e37086d90d7a254a185cf83246633d41008cc12446334411d830aa4673e0c67a8951244e08ec8538cd092a7254c4d5c605135548c61d98bf2a45f107c7c6522d80b20e9a915c0d3056d48a61a18a66a44f489c12a82531789489e5da825719e948962118f72a447164c2c89222a44325f41a3891a99af011c0e6430b8b26164402b903d15ee09fc9108cd719a20c2c4da522384fe07c400b8230a4431b84195832d04fe486e0428230a24716542c882e115ee006415d50c5824a03620acc1bb02b1426e8a790c4830b15940c24a8189ca2a027eac1bf213520767ea881c855f16a415741d984020762405c6f71015447e28f911ea1cf111c8734a8ba2462a2a811c3392045479e0d391e6969b00bc5a651938b8e464a77dc0b11df542160559084a0af048c82b51f58496486a081c10323e9465607d9194a337184c8cd5137867e44da84bc34b212d41be0d3906e836b1c1c3fe4077836a01da16cc0db05b13ca62b58f28a43f365c13b8d669abb17142e38d5ca43b0d4c1ad81290661486e03a85f10435486628183e0a42f011c90ac16701dd484e06380eea1bb19ac86e480b89d6202a878c54b21e1484632b82dca41f0d24906c21f233d482e03e80791df1482623b9207a1ca106a878c47b24053eee38086011f7643c2902c01f0022057c04d52038256144a900c1ad0b0547fe37386e10c9e40028fec061074945360c8818902d92a5600c8101229924568fe89150886116c54a4915a3fa23e42208914a3fb116422b843f11f547ee2e583a6a3f301740d051f78896113c2268914a3eb07941794cd399a631c41618c5499a70b3c1628cd2a3e70a7c4db51f18b8e076a8f7cc9f058e371a8f6cdc1058e324a8f5cdd1058e32ba8f4c6470571479e2908576932b13944ca51e585520b4a8f1c5fd011215341f051e18c2e16b28efc0870a160f828eec07d0465476e36c86e10d7547663818682a3af1bfc0d385210aee1f4c4018680a19315ac864502b8232064c81551d5834e051a4cac6ff2239264e4c984e51329474e401867aa3a31ed43ff51cf951e2a842238904a39b083c03851cb8a5a250a8e4c2e10611471e02b821105130b8457b859d0511471610f9134931b10ec4c651c3888a43628e0c34d0d7d46fe06580ee85130ad418b8288a37b00e403e809aa36b058c13290fca34f171c2e28b7e957b150455e4fd7833a063c06d8116967b08447eb4ae380fa08c256fc1631de92b6e2b6856f23452aee17082b48dc716d41038b3c85b30b6455d81650dc61b6c2b4856b0ab61af4133809e958b1f842f04abb95b22b5216cc6e30db61aec55d41d98b8e09dc16c81d895772b1456c8abb15aa2e545c386ab166e099c0b1835a95830adc1984abb8dda1b6c31a8a91157618ac5ca4abb970e15a42b58abb0a3a2b02562cadf15c62b64562856b0ade3e3c1f98ada96af147455e4ad995b22ba259cc1f703a12b665ca8ad916722d5a8c3c40917292d5e2048b46967346cc25d840b170d2bd600f80ee95bb461c0e14ad995222d5c56c8af50b6a00bc7b58add16721b8c36d86bd23692ce62b4856b23792b763a48785093212ec56e8b3907ee2d027eec74b1ed700bc2da824f1ed52b761be83bf15b92bf62de8fdc95eb2d5c56c8af516ba2bf402383f1168212ec8df518194360a644f24af595b2469c1fb8af5008e46048dfc5bd203946f60b38558a34f2d5c56c84bb07ee46062048b38971715a42b7846a96ab16d40e14b3b896e469a56ecb3b07e22d5256ccadb15ba0fc456c4add95ba0f3c2b4856f08cd2b761f58adc96af2d5c1fa8b6097032dec33a8b2c96ff15b42b78b09201e2d425abcb5707ee2e025adc0cb05712cfe1098f508b1b00f4799436f8e261ea41b784750b1a0f541ca4ab19ff619fa548cab116b62e2c54883ef167d2dce107919496d701647ce4a9196e62a445b54b7397162ac45ad8b73096a0fcc5bf4b738ad615b42488fd5169716548c04a9196e62a442648b4b0ada15bc02c83cb074946ee1e7916a95632ac45b591b98ada15ac2b783dd07b6007c566c5a3092d2ac62b5856f15623e3c56651b786620d528dac5690ad6155a558cb8b15222dcc2648b4b15620f2c2048b3e9e6b012c79a51b38ad615bc1ee83db001e164c80e51b18d9611da558c56d0ad615bc1d183a50b36005c1f14a9195221bb436d91b10c6a2ac28d8c5690ade))) (q (q (ReplayFast.packedGroup 6 0x49528c5c101092932961bd853d1815323e6428c8f0766329284cc7ed100141a6380857a9ffb1a4c86b4d11a3da34423c7c5d90f1d3c4e2a285149b2f060420d4c19852649544e140ff8b3203fa3c7c4ef0e0242642bd478d8a761ad23bec0d30341110686e89bc87273c4c5f68be307de2f921c8c27700ed03fe687806f01fd09fe21e89d481ff03fc687844104fe187c1498391138509fe07f8d0f08820e440e085930b2218841c982511e3a093c13f8bcf0b261644310827503ee16bc545922d183248943a687e1253e2c2a3bdc10705e5175e20d879d0f1d0e4e23480ff1a1e11041c98391119e273c4ea84430b22164c310827503ee16bc6198b4d05471d143ac82a287270e4446789cf13aa110c23485911da648b474e83b91d950e461c882930c3e01bc12782510382164494e922d18324a7c545439180de0e4c315859124aa187c916878d20d226e413a81f70b5e1dec2eb8b4d0e821d342348d6707223a6a2ebc62b24aa187c3c685d68ef718ac92a861f0f1a09d40fb827f1b2d175e2348c2e8727164492a861f245a1e3483489b904ea07dc3be83790ef608442348c311da635a474e8f6b0bae0e4c7cfd18b0e811dee92a861f0f1a41a436c86090dce1a144e286fd0bb2050431883c70ef61fda3bec59124aa187c916878d20d211a43be439187260e440ed477d8efa3b4c1d98e9c9b2f11a46178d97169a3e7c8fa49c988b21bfc957478d88b6272422488c68883343c03784408efb39fc3178e9288834aac149861f08d2165c07f8d0f25561104149824d04a208e40328ffd0c3e4a7447d877c88834aac149861f253a03fc11c8251049a343c2cb829f11be11040328ffd08d21df601c86ef0dda391c6cc807d05021df43c652ab9386343c37392550c3e4aac927846925593ff601c807b1ffa43f2957c1a909de15ec798cf310179463e2e4918ea55b1b64373929b0d1246aa955d2550c3e11a483492550c3e116c373830700ca04344e291fb09b2176446584e71d914aa60b491da88b7116c22088c8a54f139492452a19d86311c1f88e92a1d7034c87552499dca30ec2048e86a483047439c90ee86b30d6428a414b8f86415a0a4c14902ea052a874c03303851f6e06e87daa0470e3426c4d818c5619e2687c29d2492270a662c6fb20451f3625b8fbc86170e9c058828483934a3c031861f23f503fe0e48cc50616343c92080ff24be360414940ff8dce1b64342820f007a0a4c82d80ff25422c7207fc5970b2a1b9c3e682f321d203fc17752a1a5420a7c951928785f62362662c1c91a1e49049438cc4999f0a7c4704cc585261b64373821504fe333c6628689199a19d4952ca6525470a7c4754cc599d208fc6625287841e0a4c01c9286997f082c0ff8cbea543299417d8a08963b2fbc12b8e2085272c7414f829311a54a6e78b8e090c56381a4c7c98f0872268a944c05f03e54a1608681a0a4bf4a14944511f8c0a447a912c04f23e1343e920830b0392497c037922524b24a6c6878a8b253a4a7e1dc8f18a53b28b414f88dca5371bbc3768039022a043423484271ee2068292fd24106160724037925ea53301fc04e52839ede0bd292fc2110b2249649358b1d145a187c92f8a8b25320edc9168d0ea4bf416c30f92590dde1bb436c803924be04340d08f4905023bf4941524d9a0e2f141f88d149a1f2ee412b8d0ea483072414ed24d053a490294ccd1d04ae2ef294bc6ff24a14a5623f8028a527297c21c8a3aa52304d41984d039a06345468383ed1a5d333e6678d32a51f018c0f8526d80be49b2946c6d924dd3336694823f19994a2e693862b1a514a26668823d1789333e11f8ccea50f0274931c0ad24c54a1612b823f17614a0e68e823f199523ee941843711f54a0e2218a3aa4af1b8436c9256a50346642bd527f8cae202a82dc19320b60a121acc13502560d623b1c7630fbd43ae18c82b8a1d343a40cc90eaa1d31bbc37686e7034243a417a47338ebe1cca58ecb1d11d14936926829d118149f634890d6a4f73b5493cc62b1dad32763158e7e9937327464d52779d9218ac7654c9d8c5e18b46564c9b993a18ac64d52758db21b9c34452738dee19ea0e4c1c9138503fe07f82b8a357499c4e247898f4a20223a8c7510f123de2465d1ab119549b617381f2a4d749b4316926aa4db34cc3178d1c839307249364f7180f63dc2936d24900de495430f926d20d234cc3178d1d244a343c1dc8d28a4e311a4937c1af1e9149b6316862b08d2346a935c62b1a3548fe84989bca47b26f41c789b8a0d347cc4634807a0d215ea3c9c793100d416e18e808520b5207e18e82328393270c92c923f247a0c2c37386d90d0a16f42ca9249138a072440f8e1f24924654933481fa4aa1b9c36c8685138a49240ef881f24ce49a66f4840917d5499e17d89b2a4cb069c928526380fa0a12930c1690989497e0c5815d1e960a1292ec38f099d48f691e923e935726ac40352578a9e1aea91fd259247d2b0630f846a903f1b8436c925503be09fc40f86bb02d202641a8801f00f62b0240fc27f0dc21bb436c86e706a60d6c094815d24ae207a92dc55108d549661098f82a4af254c198525593620a64462525382d2027a922d117092d48a636c86e70d050c2e1859229248a095472d5245a48a48a2928c4ef15632ac42bd524f83be4652922c6d90dc2) (ReplayFast.packedGroup 6 0x139c7be8921138e0d6c1a28e52890f0b4c07f86e72632183c30889d710b6418430984870c1227044db89bd0dfe232487247b58f6a232a872c9b1137223141c7930f21ca4152464c4591191418630886130dce11f407e92d909b2400400d83a693af01bc782485f815610fc32c485b90b613bc4eb847d10bd216e4e6885b10b213942d6847d13950b4e4e282d3035e4c642c49061137613b44db5061a6320b4c0d78589136e26ec07f916b06f63a2a7bac1af0b121844309924285a727144dd82d309d62702169c9c105a64c644dd86110c26183c24380ff0dce418417b9267261641344d8885713720a9c43085ad055a26d47ba8f29137e146c82b84391b393dd64da89c7214e14c43488fc11eea436a830cf05263226ec16980ff0c2626e483089b30cae10e496b530f8352111c2bd506190aa184430788570b5a184c37380fb06020bc443082ad26223ca41ed93151c053c1624392c485a74c644dd848701fe4c6c308860f0dc21b9c16982f724ce4134985810310ae24848ca85ad261e3c143ed811b13690b4e16989210dfe41847fc42d38c22183c37086e701f60c04178930b054e248437f80dd1ff21f4c42b875f0b5a4c3c169531b8dfe4c6c4a889211ff24c74830c7d320c226ca98ec6ff0c1e121c07f86e101ba3fe43e9885510ae1d7c401900106b24c3c10382d4a6370bfc4a85319a3da270a98bc59d0b4618823eec56720ae1a4c3ee531593720f544df53138a2e3d14198530f86660cdc98789b4a6230d4c8538ddca61f0ab490dc32b24360cb2986c6f7261946862bb90db0fa61f4436688030fda19dc31591a093571bf430089ab0cf1452615487d30f9e1da43b8914904ee0c3a986c1a725c54c2e0dd81bf05dd4c267fd8358a5c70d1497153079ede3d62971c53925c615da946d1530d220cfc40786b08fbb1f143ee51ed8c46121c8f6428f87360a3a8f0c61b23c1439e2218658890f121c30a89c289f70d144904487890e1b640d78f490c3e185427d8468919703d492e44fb80de4a32243c9c1251a459c243928d0c3e1b9c4e289b9249e26cc27d84e5119513ee32b835f088a1c042b086e10c1223144de81a90152439c07a906907a61f4c3e787b70e7e1c54266811909f611c428b89bea60b4b642d644878e02186430e861f01fe182437389b9260a111423e90931f5e26ec1c68487118a26fc0d480a90a364822982c85510ae16b296cc37706e6134a430c1bf06ee19342d6485f90be21842d6528d8c2a343a921c6e725cd277e349812309fd27664eb89df09c627624ebc4ef09ce275a3dac7b50ffe19fa77fc4430e4702a432c46c98a321312340d2d91dcd11f623e8fae8cfb1c8c05e43598d021b2433e428f88fa134a07fc0ff06b210d430a828f24864c04309928d1dfd4c0e0d78588a6034b040d7858925ff279c14888dca4870d6421a828f0db249bc4e0444189da29121acc0ff0c2a110496286e706b24bfc8b4435981fe18541478441258206bc2c486d906b24c0446e88ed0ffa2384276837b0dc21b6435d92430aa6024c458530181fe185414792c1035e162436c829113ce27dc04887fd13d613b41bd92438dc21b6435e86bb24a630242de8f1886b303fc30a828f08824b040d785890db20d6446e86050d520d0c72e8ee906b613b47be88e086b3110407f829101221854302861313d21aa42c986e1248618dc6258e5d245e494c763835907aa27ba960c8e7052227c2220c0ff0c2a1b9c46292c10882271497fc307232d110607f828f13821854462844125814bf60478c08888319bc0d78589136e18544d88613137202ac2c886e7245a4bf422084e7247d11067518e15071e11048d552fd8c121b9c180810d136613644de92fb89ce19628b3c6d90dce459a961c43f13cd0a3e07f8615258607dc960828ea5f30d0c29a92e4a04703f481152f780de4b3a97ac7d70f4a15cc7fc90830a3622c41e992d511c94bce05b81a0a5cb1bfc97252f1834e22c296bc6ff0a5e4b5a977c5710c264b3a961c57101fe184c96780ff0c2a01bc96152ed8c6e01bc309857108cd4bae40a881710061e9433d8679077241527bac80f02ea3dd2974c6571a260aa492887ff02ee1d9490852e781fa48b426c52658dfe4992972d2e30ae52326464843f118d4b8e3e987d110061fb433d86cd1f811a5e34b8574a5c3288c8428a28a5bf102c604518b89b2462c26952dd810208c296dcccd15c63c6274ccec91cf20ecc74c5091a0ae36768489084999b367466651d38156196607a8658a0c3195c8e94659871e19648304d9d847209446ce52d7a33215ca6b3d2d71a3607e46b352d9840e34aa96bc207040232ea92fc5bd1d2d1e3637b878c9e3b3c7492f50f18a7214c428f88b111c243c447252d58a9a40da969d0990cf54b462b19128a59f119c31b52cd9e6211da965c71f01794b2637f857aa58f007c00c80b6a58b4b04961828f918a0a3c46952c3916e4b06960829b052a26c2960c9510522255295fc10705e942c685891a0a57b3b541038d1ea57711ac8f7512986be44a295cc11d0e354ace22e92b2a56f148490452b583be0852959c44511914ac637f89a8a55b47ac69a51efa3de347a34bc69723a9488e31892230d014aae02c842c8f1f115c3c747518ea2463a94fc6fb0a6215da92ac1870a25489636c9270a0c3418420d51ed8526)) (q (ReplayFast.packedGroup 6 0x236417b8d12a6eb4bbc2b8937526ef01bc9a25375a5e20c0446c82f70dfe15ec47487d31006344e68985d926e701bc46e53718672286a9b7c21500ae10fa9b6c7ed0d594dae22888e8a5c71bfc9af92e326b51df63738103209a02dc3be8028a6cf1b849b35369842a01940fa52ef80de4bba9b3c2671fd94bbe97793428e6b1cd405e4ab18dfe19542728ab0a6cb02dc3be5363873643729b0c0d709293bfe4f38eff13c53cc67988574a6b34d645045287a50e23aa990c0fb26411966497865912613bfe4f48eff13d94d5e50689f7147e4d5c52a535f926e4d7614c8924a6b7299c14c89f6a6b30a644f1528d8ace4a32928c1a924a13d3632b8a35147e43347a69272a4a31bfc22c9250a6af02ac873506193f2418451e8443145d4d560c38586a6a71bf4474535188be49ba99fd33f14594d3e36c86e709ce4d040d7909308463d229a6c8e109c2238a9a5c4232126238a9a4c60113ed4d1e9a088e2a56f4adc473534193da0a6452852b7a682297a147c6090dce139427586ff03524d1c14c80a7126e223c5238a51051e3ebc8498a3b08f60e3422392b714b14d1e0d486090dce27b47d79093071a0e6c4f989e9124a27ac22e80a908f6482429089eea68b4d0c9a2934714be13bc5165347853227c427789e6a68b239c27788dca68723ac7e78a64a6830a644f8428f8dce0a3c8f04e799cf23b2c1f78eaca67f0a644f3532b8026008404d42af8dce0abc178932b200145e60069178a67b0ecc585469782361a5a5d3cc55005e2e9a99dc6f714c537ce6f98e110766379299cc33714394cde19b8a0e8efb1bbc37680cf0ef94cd61a4826ea35b1b8436c855323594cce112808aa4d349a470e5331810a4c6a403c80707892d5e5ab894915852d5e4a48b56a65f371c1618d1ea447176437e92229c772fe471d83f11c514cb63008eeea657009c15c53298b960eaa722ce470c563912993c3f119154c8e9918516a60318047e450ada15a4c0498d532594360cdc49b53238a2a120c2af532180be10fa93bd2770c5e18b4772531f868a29a298eca67068a24da98dc5f7046940fe00781c5207d4c0600f82b8a5f3172c1d146218b22188297ac2c51b514b6e5338937067e286a96cc6e10db21af2157c103055d449696c9124a5af071c2df52c3837a06e4136476da19a0aa450c47558eaa1db427384e114494a8e27784e5144d4a4e949920788a210ec51c46218b2618828ccca251482280432c8a32a0c328bc5298a3d0cb2282a21fc6ef0dc21bb436c843ea06317d41ef4fbf8236061210cc2d304323efc30a829c9f7f08649624d978dde1bb4464c07b00f20682430c0d306320aca410c05d074d133e32a838f1b2e133a3dac9a509c6267a10cc2d304320a4c373924f10c20a7c95188d900de0a7c17d86570dfa0a4c30f88df253a20842ec88e309ce1ed2430c2d304320a4c373924f14ca282403788e90526187c51d80a90c124a74410844325f62942410c6e7090e424a3b6ca2f09be29223aaca53144e13b452044878b9648b221fcfd303e908be37f876d0fae232210cc2d30dce185411791691eea10fc8ca830101fe183c30886e701f60bc443082a7261618542b882d32602184c37086d90c12086443388d313d227b42d6844301521954273838f055a106c4f287a10f3e0cd43db877324ba3e040bd89ef06261a444fb85451e520d4435f42198dce03ec178930b05a603fc10c92f8887f3dd430a85712602184c304843f11a6278c4f489ed088602a497d443f8c2a15c498086130c120a4446f88d911c602ac27384370cb109ee2b38655251908be30a82d301fe1b9c1179169087e46541808219258201bc30a88d30c2627a422380a90dfe183c30880ff0c12121c4f389ed09de44bc1c792068433183c30886e7209a218415381d50c261bbc37086ed0c120a4446f88290156208415688db066a086413d87550ee63e0418788e502363ca4458443f85a610fc03786152582279c27786ff0c2a234c4f1912f0e470bec32b9198887f0b4c07f829111ce2364037865705f61bfc30988df0dc2182446e84ef087e217c47190610e45241e27592d68e47238497a88090cf508be30786110c2a0b4c07f86e722d24b0c8ce8723209a4be496088670b5a0ab41178353120e3efc0e9806f13ce13bc96d47238c6e185416980ff00de1c8c148928720614be630786110c2a0b4c07f829111da20a42d68343055a08bc1a988db04323622391c72305f6278a961c2d301fe0bdc1808637206201bc3915031886a183c30886e70522239c4768827105216b497c84eb09ca238423e88e28e47185496090310c2618244f3906109de234c4f489e30e4627c496189e88e471c8c4f6503191a627dc4f1903113d54c6628f89eea62b195c946531185720bd2987c4ef26194a5643084c0a4cf0ddc94a5243911a10e443d51eda2560c3a87ac2a922a61d6c1685031835249fa117c5f7045d1cce2a1903111c9050e08d80dd23ca1ccc0a150e584a2093c5d54f0580863d2a55bd0c900512abe11f8cc693af2adc55748c98ae614648ed485b837a06ec0df90f48c3b1b9c083861d15ae0dcc7dc81bb037e0bd230ec6190c3a1b9c1bb88611f7206ec17a42d385a6459c78244878dce040c7b1810723f6218426d42d3938a121c0d791ed05a61b643fe89c30b1226dc07f9061137a) (q (ReplayFast.packedGroup 6 0x18869a192b703520abc17d937725c50a3e3739343256e19cc0d48f0b05ee4b8c27293452682430c310828e8ce71b6495b827b04321bbc37086ed22de43c4476867303560d3c360827304de15548f185f7046a4cc457e80811fde068407d810b250e0e4a339c8b10a6e4d0c46d88b1238623a419b811b0fb62384978835d0dfe158430486e7229241341538f1718c223947c086930eee1de43ef87d70ce615da78bc6e10db23c5c23b87cf0ee23e0447285490d75452647488d326861bfc2b09287055e195c8a4912908ee239431685491c31470e46d88b1066e046c3ed88e10dfe15843048301055e195c89491a198c2239287acb7304d943c646d92b7268609ec37390f506721a44878880f1f821464298851f11c22394095902ea1e3236c87886ff0ac2182437391530caa195c47182af260e4132878c69106721bfc2b086e10c120bdc18082af0cae435c8a988e3101e43c47e0516f9e16086413d92c30dde1b8437686e720aa23b487a81ab02520d24884816b065a089407480e31e56419c0d0911980b602cc8ca9317056d43d69a192b70dfe4bc44588539068a23a48d09343256e23a427284eb268a238c47080fd218643ec46f91c311c9415636c82190dc240961a586bc9f6b114c23b4ebda56e4d7c29c9181062a046c3bb87d70e6e41bc05d91d498cf06a46334db789d614c486d4daf987e0fdc75e47f99f6a44643fc840b080e39d26d6c5472025365e21a863698cf023c29b902498c315248ed4789871e139c3c4911c96330acc00f8b18940b0f5460e47ef868a23b23c4c78920a91df604792ae83bb013c0ee4763826a4c4a369c8b1067e236a32cd16f0ecd10fe3009146855f4d6446c427b84321bb437387ef0c2609ec04b8095035610fc18080fb233a040c3be80b70b2e442c157443f84f608643f7843f04ce19649b7443f8fde18dc21a861304f606ac21f85891eea4be4370860f04323e349a791ad012a182463081c104c6442458c8dad18ce344c36982fb0ec51b4e37b92ed13f6281450187a306ba1a442b186550da51d8e37b835f0cae365c154869106721d8a6cbd1d31429344e5188a5509ce4d5a633c8d911da239496888da96330acc00c93648ec72c643b182d098c306ac9b7826b26ea04a498d4659835602540a9937484f709ec07d843f035e365a21fc7ef078f184c97b427b84324dcc10c827b035e0f1c3f7427b84324dcc36c8d130fde18dc91185850a32086403d807d22f210fc5be861326063dd497c860f245e10d4370860904d60cbc0e382b31eaa43d413d87fd1dea1d5477f80a72332318406e865912513186630827718cd196632c892c84f736b46d78929141a27fc4fd8a030dee09ea6d7c65725de36bc4988a55142a28d437b928c9b5f474c1548daf1b560fbc6db51d393ca029c8e952efa5de029c97d91d314294bee19b83391275474e50792fb142136b65348a0b14a628bc51e8a1d26960e3c1548daca1eb1b642c285190c1243d43fe88dd11a6237c46c88e30eaa474a87ac8eb11da237c46c88db262a22c2689c21926e61fbc10c83c7a6ce0f1c3f78a61140e0bec32b86130c124cec68981c1126a28e45318567068a4e0487a8a18a703086413186e1065e01ec911537384ce344a9b3d3671a27344c9b752d18cae0ce437b92d0a69f151c81b4dd59baa376c1f78dd6a6970ce450e472d8e5a1fa289ac4650b011fbe1e386d90fde10d493792b69b2f365c91147f18c5e18b477847ef878e4adc3f7902904320f1c36c92b7035e1fbc3fe93430dde1b84304922300d201fc03e807b00f2365c89a8f131e7a03ec9a387f126b20bec7fe934b09c2291a9a5c1af0db23d24037933f070a11a4211810d1be53ff617d86fd053227bc7fe89e4a44701a404d47f1a6864d4c0d782190dde1b84304807f00fa01ec03c8d971e2644d479e80fb268e4a1c46c88e51ffa236a3f7c2190db20f1c95b93430fde025c3f8806f267e488c99f86d920723df42348423070a3a8c77383b31d15488e9a7846920711fc61e392b726864d2c47488ed0fde18049b9934326a6086404a80971e16182437385d9244618c417b92870fe2467482681030f22200c0149141078a035c471838d15ad1fbe1e392b7035e1fbc9a186ef00d2026c03d80791b2e3cf407d934726b20bec9c084e700de4cfa9c0cd131c294d2e03786d9035e3d2437388dd08d2139c9a547ef91d24d0c47693530c124dcc30085d90c621fbc45887ed068a150435a537f82d2404a9bec2cf193d4dee22f88dc95db2bb452353158ace1bdc98a537985f6283250bc68f142d4dd630986ef0dda019408692f29a2700e408a810d1a254bbe4fb833913c94bb64f189ff210a2812689cd9701350f1e97683c708a60f1c9ba8d1303524bbc37f857b0faa1c7c0469378a6eb15c49bb4d1380de0f1c2b892ef267e17642378ec88f1f11bc70343c79a2646747858219078e025c04a81ab1e5601948338116878f15c49bb937511d201bc30492f125de23743c785d90dfe4bc42bd87d30f2215c401c83c7013611bc03f8eb187de3ac2689d2ef0ae20bdc1808d1326b24ddc32b81a90dfe114c940537993e6029c05e4d139a264dd62b891f726e5344e977857104324dd49bb88e90602236417b86ff0dc2344c40487ff0fae1d94834817724220a9c15488db02520d241964d138602) (ReplayFast.packedGroup 6 0x159c187871509ce283c93e89fc8e2b19542b386f7223a20243ff87b922a6283c46589fa8c4328444ff927d14691336309928711b6237c46c88e311ba0aa432b80f509ce433480c925c895b08bc0d780b90c2609ec10c86ef0dda1b9c256830101f641340818621004602dc0d08321063209ba256d055017208bc9818f750c2618244fc8a0b1a261d8c21e8a0b0172184c1178f75260641544fc86091a261d8c30883a3095a0bec4fe8a03071e139c75144ad94161b6405c8613045e3dd4981905513f206bc3048d130ec602a42b386f7095a1d542c28f7d0a32150c2668a0313da289c4988a4d0cae4bac1a2868f0d61133627389e713fa24b451492e106c203d43d344ad8172184c1178f75260641544fc8a0b0c12344c3b1827b04323bfc256834904e6084c70a44ad86c202a42b386f70dc218242668a03144e24c432b92eb068a19ec40487ff0f4a1ecc39f90830d1e0f4c52681352086145c28c854308e21ad48cc83ef095913361b080a90ace1bdc37086090caa1e2488e89fd125a20243ff80f5034a1ee43d2873f0e2a1334841868f023211c41e9851714511d8e37b86e10c1227a44ff8a3514460d8432b82fb01ea15942738f4d0cf60a9c40487ff0f721cfc266868f08e21d8c51b4a0b93f2415411780b9250e4c0c7ba861311da237c46c88e311ba195c07a84e724ba474493949f9817208bc9818f75035e184c36c8609147a23ac83089f9087a16142b386d90c1227d45058a53145e1d541b080f5071e3df42a1841b1272296c3d3c7a7034a4ae21e3c3c70c22071c1369369022a4522400c47d26090c3e50a830f1405188615692c30c411d8637f9280861f0ce4187475d8a6a11da310cf172386400229ec6ff09ca491c4ca43c781f6071c29e430f8d221f7a147c6d311d908be1e380b98db202e410c828f235a06bc3fe822f04f60c3c8a4826d038a18840d786ef0dda1b647a4811700de484c21384688c43086405c81af04f60c3c1179149042609b2117c21901720a3c0d78f0b04f64b0c3ae800f045e19cc36c8f490b0a151432c422f843202e41478621045e4d0c07d82af05f609ec07e934703220c3c8d686e10c1246347898ffd264a09841098be11bb61cce1fb8dd68c4303ec29ec10d26dd0c3e82a828f8db208bc05c81af1e16086413d92c326b60a3c310830f229209bc13681af2026059c1098116861f1b649a1860901fa03ec9a382af1b5a159437b8ffd26e228843ef8a1a851f4d0c11780b9035e09ec10c82d5051e0d54139826f229203ec15782fb0e650a3e11782d526863c2c13d8219051e0abc17d853d061e09b40e3821317de38840378383081237b2187d343055e0bec05c821904f64b0c112875d061e0984399c2131bb90c3e11281af0db21bbc3768273063a068418787328ebf02ec5f7475d9e16418a29ec6d9017206bc785821904f64b0c7a485850a8614f413681c50cb219cc10986ef0dda3eb408b813100de3d7405784688ce706440cc808b1e5519662fa841f07b514f605c81af1e16086413d92c3044a3eb410986d91e1602e40d7821904f64b0c1128fad1e921bbc3768273063a04340d084270e650b569ad834526bd08be05c81af04f6086430486e7045e236c16a91ad11da0ce4348916f26864d4c94382af05521f7c0c1817f05bb196490842d58db208bc46d80b9035e09ec10c86e711620b543fe88e10a7a45bc06e9343066e046c94382af0cae479415487610eb61cdc3b28fa702ee0b7216ac8db26864d4c10c860911da0d54348826f229203f407d9347250e435c157422f9e16086413d828f21e208ba147c6e7060242b2117d34311da086413d92c31e16188445887ef26a602e494382af0cae23a411788e101ba14fc14781c105aa1d7c3ae88151002360435a428f84e609b4112831d051e1804710428f835e1bbc376828f034219cc399c065016d19ce0d786d9061f109c7a4428f81fa042c9a68ca6845f06bc36c86091e92161421a87331356237c2ec937a81731b649a1827b04321b84339828f1d7a02e41a786bc8173086413d93430ce60a3c75e92b70dfe1b9c9af918102360cdc05c830101f6413487a82a70352085c18787770fae476c28c8fb4817319cc10c827b26864adc1478ebd23024d7c19b811b0fb62bb41ae81a925860abc17d82a917b6071c8f080f101fa48449a384e5030a02e41174bdb851e4d0c339821904f63af495b82af0c1246049af83370ac21bfc32b912902361f6c5768c61056a0aa417d81a904da085c8e9830f17b61ddc05d87d726ee15ea8f0c6090ac21bfc8c0865722523c2c3738c6123c20aa417d835d035248bc14c80a724462962917c9e913de02a4911c18521f64d02630c6090dce318423e8a591ffa4d1a8e9c2a926860bec37782170bee08d4998830f01021dd43b490cd2682045479e51c3838e09b275ed2b70dfe158430486e726b63af40d5918106721a443ef82af22df03ec87a91498dde1bb42fb8235266202040d047df86ba195c17d82a90fbe1dbc3bc9119a42205ec1894ebda6b60d54137918125f6085c75e428f9e16086413d92c30c420a3c878c34b25b1430e37086bc8c431b8437686e7035604a41a4910902d60cb411280e901c6419c795911922150a3e3398f0b043209ec373828f0c4242b607d904d020643d478bc2ad25860c5c85681c504e5))))) (q (q (q (ReplayFast.packedGroup 6 0x6c40198a4514be222c52786350dae3ebc87d847114ae1cf4296858f0e4a0382151c1af235a161421a870d11d202f413c82a28e5b129c29c84ef01c21cb42f2417585f60aa40ba51198eca1dc488c51058b9a02d48cc5045825606b42a3816e8a4f149c88290450ff516063838580a60f00ec0774a77807229da968c13325a11eee01c87baa60b020c1ef52ef825606ac0b647398e721ac2976c6d71f5d16062a28580a5d720544019272a5c704d4352832ca5c3115447a4f938db21b5c7c952d58db210aa968c12f00514ae6383926ea55f1a6428b5053826a414a542c7070a8a4d5454246a18d3a1a842d652a58a0648642d1848e871712d401f838aa53b01148b1528f80863cfa946c70b0b0149763849060a45f1c2c83047e58f7e1f92562c713158948ae2a39200a44705945735165896e3f62573c03922c51eee03f80288acb01f401445638ac649745bc45638ac6488c5a24563a2ca2b9c9158b6f16f215942b0849d09e6158c3d487baa45748ac2c98b9308060ffc1f48ad3170a45cc5af522ba45e2b4c022901d096a48aa941c5bd070d4a0603c807f1e8145d62b3856522e9158e2b18565018611d293ec0cd005149761e08b8ea48f197c7d75165a48e45945af524787d22e4a8b2d22f22ca2b4a917c4031725459603f916502ca48ae5c283ff172545968b28b450092026a8b2d16507fa2b4a8b2c03b07f20f945c2916516bd488e1fd8b92a3ff141c24a84910cc6424a563c5bb158d3ce60258f38a3e71c2c7ef51e18e0211da8e9cf5123a3164481e51cd807a015c8e651c386ca19843794b9181122e428ccc063233146b60d785828d0b197c34247ad80221eb261dc0130042027260acc09182a0ecc61d51998ba60e9a8c0d2ad077234428b7c66709b145161bb847f2019431e32382b4862b046c18a90c7228932a66548c8b07da325a491cf4521ea0f7a1e3c3c71245454608e91448c8b192432286f2a1eb02b477c42a3849e3dac10382a2a1cf185486bd20b214942e60b4868aa15b1a6c19850998cba196c2d650838c2a452a831c2f31ffe19945ad4cc78cd6331a830c65f0d053e4e1cd8f93033210c282ac3070429410e330924ea07f118c30990b88af71c042bd501987b210ca7fec7030d753efe1e68fe08af706a422e857a9f6b197c26c448d891a145a7d3cebd12f13e269a184ed15db2bb44704d4f9a9e25fa7a6c5cf0de53c5e10981d09e270bec1574effa2a228c276dd33f11b90e262de83889d7b255414c88b69d371c2c2c24e7581d2038c1b3900d0342049c8334e61a29e00a480680570515385e0fc82051a91376e0dd828c9baf004c00d807080bb01741d24d99a1321aba463d29d118e47cc4e74ccf9376333c5234d81a54a2712410c59d104135b6038805300b210c26a7c9990bb2265a6a3c04907090b762fc83da82eb05dc0ba82dc9a2715543614ce58d322392663c10721ba3d642e69282997b1b5436f868298c31b8436a863497cf03ec17a4bdb835e1c2c7a44bd78e1218ea5e9c03f00e11fde1ea860b0df21804294868f0c621fdc3ca87a50a0205f420c4bb5923625f419f8964969b378c1df8e06925f16ec4974a958dfe4cea542c6991e251ff60d787fc94f7198c54a47b38b722d323d3c69925a911f6331847c8ef719ac3bd45cd8ba64a3a125c24b0f662a1426e8a7a839317340e447a18f421e9a211c42323f52ec67c48a7794ee0fec20183e918092c6658c8bb107f6100c5f14bb197ce10246f14b199c1237ac1fe8bec94b7187c1ba8a5b20612af637f857694e30fa46f04a6f83fe082c6b64a158406082465e4a0b9a8e385c0fe8ce48c9f092432747b3849613ac3d9424b94e229d42728a6e8487092c50a8c3104863472124c24914152a9e2fa83da94ef29dc1f583fd1ce929de60783e5184d296e0108fb88493097c124825b1761282e5058bb5048a2f4a505c25d141529364c28451130529065208e61077239f2520c3bf07623a6a51ece4f077a38a251bc3b1077e0eec74d4a359fee12a424d8ca08f6f015c3db4a238322144a510ce5b1a9e07f467b498f97962edc0fe8c0c931b263c228898c942b092c6cc4a1192aa420c4b7424b849609145eb424b977a092c6654a0b8496097c6634a038952316a4ffc40307d230824fdca6105fa281a4fcc5df0bba2a9a4cdc49d094e3b6a4c0c2fd136524c62da8ef0925f16dc2d98d32919716d42dc85bb1d251ede2e681f08f6b37b42518e0e852f297c14b89f08f67138453b47a7930e260c27289808f431ed427384ef13351e2674b8ee909363b7a3b1c64d26c11c5678e82d28c9f2ffc6c3824319e9188637786ed0c23445c248460f8cae0b6a266ca2d0896297a265c0d7098112b610f812906920cba20dc21f069609aa1e3c52b15790c3e066864e84f743ec2ad422f825e4c8a0a1c32f24560caa05cc27b04321b9c11781af095a45bc10c80b90c1e09ec256903f045e4c0c7ba81af0c264b0c3048b19078e27e4266814305f627f443689e313fe280c221838f09ce029c32a841b0f421edc265847123fd050e3088613074606bc36c8609061e344c8d687fd0eaa0e2477f8361014e188438a8a03142a24c40a18a408e2b1c544fe8a0112520e3c1bd808f18051c568738a0f125a0aa40d28fbe8c4328444ff892f1466050e0d2808f066e050a187c6f70c42) (ReplayFast.packedGroup 6 0x18dc1e583ad0b8e1b8c3f0874d000a0fa413b886910a701bc4294869807201641b987bb005201f46c547dd84a216c43ee8f6b03862f2c603802b0b8e1b8c3f0874d000a0fa413b8c0526be2f523eec62b0b621d0c38b85e50b8e4d546aa45ab879a0f2c3de83cb0fba232c9a983cd075a01641b980391e8600a40de85ab10d200dc1be87870e96070c11c82511b4121a60de86371cfa3a4c434862d200e20cc455c43d114516ae0de86371b1e0a1c14286d903163d242d58e7d1d2618b44198453115516ae2d5859914b63ac26c7c5ab10d23ac46c783fb1da9363e24c8ee50936129476e918b1dd521a60de86371cfa355c7498d8f0c5a09dc4344f4380fe3ac473e8ebda6ae3a4a758ceb126ae0f947614eb19d623b4a699c0ff1e651f7602c83731a6606e401e80290fba40341458f43050a1b64994822120c208623eec7dd26a601bc75e521fa01a0a2c142822105a530be93a82188f7b1ef46178c468fbb0dcc02c81b9007a00a41e6863726a60f2c3ee806f243e30be3de9361185d487e03e926300fe256c90f935787f64d5a3eec6371da601bc6bb88c10176311c03e92630fba36829b0c7bd07f63032699c3cd0796341468d83fb1a654d4e1e683cb26a6359c98d83fb26b14d7e0de808900513d2e0b48f4aa6b34d64100820719814d6669981f91aed4d4e1e69359040235ac9ac82011af60fec9a95359879a3b549a983fb1de14d4e0fb8f5107964d4a9abc3e91ce54d562018bcaa6a7407c1008d5aa69b32bc2548ee6873f0dcc1439007050a36fc3739329073e40329a2c9eb052a23829a0c55f0ab64cfe28184c0a22b44542af533b845e156a991c01f016d33561628cd4a6374c6c65b82011a094c6e10381f91aad4c5e21e8a389b7f168c6df531584022f0a989c8e72593139447145f38be64b244f952e9911e0a8441352c9852a23a2709d20b0139122e1fd8e12873f0dcc1cf810109ae122c2d64cb39c2e32cc1008ce69c2f081c70b4ec98c2a02e26b2cec905a2359295fc27300fa09aa8afc6d722bd4a0e10582051a4d49f61e686368d0b1c2c34251118cbe135a3fbc43b0fed42ae34990aa8f23115c83487d30f22115c888524183524b228fac367035e3cf42c1850b010e18928f2c0fb25114786199824d244d46461698634a25719ac95f50cd879e01c23adc75b1a113eae28187628aef17642bb4dbf84462042579c3390552438489590cc95a3171c8c8421d881208746de45ed8bda403a3eec27712b51ea60d0811505e119c61f086251f55189e20e91988c4b2e4480383dc8bcf020c21083dc8a13142416e421d8bce08742058c751a8e12ec6e645e788060f3c6e344758976351a1c0cad1083a0e1c006800f0f560e9a10ec381079e0e04201821d079636fa1c0c3f708060e04007821d01b606041c38dc51a222b448f7421da3c22bcc25a83810932100c1fb840b1b8e371458f8dcb1b92022406184c91afe46ec6e885af0b7a17141dc8cd91fba081c3d98b0b0bce1d0431386250ce21d4c38987a9043a0e543ee84749fbb3f743f44af3881637321c0c4031b8e0e043e4c59323750e061c084032376371a1c0d1e109320dc420183f7081616641c0837f15e600a40268dc51b8e37448f283e107be2b446e484f7082237046e580c3077213243e44af3a3c20dfc2c8849907ee102c8fa8dc5003202fc06d83e107be13dc08f841102020ea46e48dcb1ba237041dc85c509922bca8fac4b509060f846e151e59b8a48646e651e181b62bf4201910f23dd462e2818494a26f44dc16382cf1b7144de63f82c318e94466270867e8d6b0d1435a414782360cfc0a350b58a5a4902855c1a70a42478485584fea16325f415088ec9f3f0fb41f98e8892574bec4954ead84ee47d26edc36306a9319e13b821a82f30f54349812320ae27fc3e381790f46106261bc4c524321302615c12f090614423d7c03b24f915de277870108ae4ba2259c57709661ebc3e849ff88ee42ac28049ad88a6319a21fc6f9087d224619c80509117198434445058a0a123a3dac7b518f120ee41d8c4b18220fec619487588020ffc607483b90760ff42048ed690773a5c2018e808f7b1ef41fe84091da51ef674984031cf909065e2824117b11dd61fd82a28edf0c2408b476b82ce09ca3adcdbd058e323239ec5b70b663bc2396d0af203a0f2c2ca918a8e4f126c61b47259da60fac761471d8e3a27fc75683f718551c767658c3d07d63aea388c5910751190e0de8dda8bdb3d6479245c3a1ba17343bd44f386ce1c3430a86f286271c241818688862342540b541dba00218d2005c00b03b50b6e1b28367055226b2168c5c70bc90a8e1bc880507fa0fe462141838076484c0a88f5c8303012c941417f8b7a46ea0bac45123c1048637d90b0823f04bc06c40f39f3e070a028c2fb0552195c34886f722321d6c3ff880f23ca0b4493986790d621abc01981b1094e16c40798775226e0c4c188817d02f605fc08f81210be2091490887df0ed61dbc31285c302ea177c0fe80e10e4a1c9c3de853509e606042c787110c8613240284181911620ec43a90b5112105d601981c30e921cac07040f38d221bdc15482fb2232203c35786b10a32195c3ff86790b621d6c8f29273094e0b4401981750e3a1da416d9211219a07f42e3818101e2060c07987df0c1218942f6872d0546)) (q (ReplayFast.packedGroup 6 0xf2c02c83731ede343c10f826d0072426c2df861c931b3d14143448b89160e7c10a8787a6a61a1c1e6863707f21e1c4bc448b879a403c245842f00de1732245c39f079a18dc1e5806f131a49dc245928312f12636807806f0b9a401c0448429131a26a41e6839f07962f641038de91c0e0fec70e4bd999d233741fd8ce293531a1c1e6863705fe0fe24c6c0590ba63e748be86870fc60e7c1e6863706e62634935929b00d600a41668f65193526364d4899d23ca139427089a3132e43fc7f2492f8e1640e2465cd011a42128c62a47e383760094001474f919624bc6844727806e1c9a316c62d0c5e3272393d05906f918b673e862d1d25122e702848b1bc90e7e037839f1ea21a1c02c85911f3a3e0c0dc83cd0c6e0dcc1fc87870e9e4d4c0018fa7118203dc3af87268f0f49dc94d8675028218b476a474f86e601640dc8f510b223e742e691e50ebe1a1c1fc8f83079a23a4393c74f0e4e0bfc4bc43f987f225ea3afc1ab1cea045a3a7c333264a4c74836874e8e4f37747058fd10ebd0fe653282a111d50eae0c58116873f084c7c18059007a084c086811502261c9c1b381b9079a18dc1e583730756098c1339007073e174c7c8900f0bda3e744648f51005211fc06a83290f0e3d2438383f9148e2f5450d833914cd0fe693b8c9b07f21f8a3c3c3ab04c6084c1cf8727200e17b41b98059007a06e408a810d06ce174c7ce88c90052403c23f8f5102260f3431b8bd907f21e1c4c68ed497b30eac02c803d04260e7c2e98f9d0e4e098c80385ed022a0d9c1b981b9021a232401483cd1e4a0c14807847f0c6e291c5328a5f252613ac7664bd59ca631fc2548e2e87f349dc64d82a10f0e0fe447047e38f0e25c41fcc4a9203d0e7e1d5826300b200f4109872703720e7c143859107f10eae02c803d0426043408a872703720f341e583730756088401487e317622f3e8688f448fc70d9c2e9827d1f3a445c86485ed0fc610ba5e5c2a112e10eae02c8727200e084c7a8859107563e742c9803d021a04540dc83cd07962f2c14383f98db20fe25e5d00706e617b45d88a5b005212241f14a5b86ce02b404381a090d30d1450f48539e0239123c3c62f24f11c9e10985cd26a60f3431b8fa68b5713ac26e899e8acb0d5413743f98006009400f8011079a18dc9a9805906e63e9c7958287200e1b9c1d5868309ae0c2406b912a85470f3431b8978847b098492c4073996212a477440058e4e30fa001c0030aca0fec2d585650c5e08f403980030b664d4c1d6805906e60a8c66085c70bca1f843f3874d0f0a0ff45e2821b19a209dc00283e507f20df468a8d2f09361eec03f8d230b4e4862151c5ab0aca18bc11e80030b664d4c1e683ad006e1e1c1fe837d07f212642548d7b0b8e1b8c3f4874b038615e4126885321ca2ffc151803b2429214e10d8d9f1f7a31a23c3c7870f021d2c38b8f6b0af217942e38bcf043634e22b2c0730b56000c2b283cd1dad15962d99353079a0f2c1d6862b0aca32ec2e385e50fc21d4c3a680091996086c91c45658c5616cc128803703861d0c38b85e50b8e35aa11ec0730b56000c2d99353079a0eb493b823d1d9634646b28251006e2caa11ec3cd24ee01cc2d580030b664d4c1d683fb1a5235bc01b85c70bca1f743f48c3d0e96086c66681c280e701cc00183fb079a35ac2d580730c560dcc02c81b9007a00a400185b3079a4d4c1d685c70bca1f843a9874d0012366c1e683cb0436296a004c23f001101ce1e680731dad0766109868680e70dcc02c81b9000601cc1fe8bcf0f760f946b140738b5618bc1b98059037200f40148003079a18dc9a983cb07fa07643dd807d24c618bc1f28d9504ee01ca0ecc5b3075a171c2f287e70f0a1f843a68c3d17620a8c044808317b20a1413b895b000a084c1be8bed0932126c0ec8c351f562f72001c5ab079a0f2c1d6805906e6000c6ac8e7f0b8e08f46c881bd0436303c3ee85651a0d1f767ee86e2847b16ac1e580031ab2171c1e68e7f26a60eb413b823d1a0e232c37182390fc21fa43a6874b000a070a11ec3cb0006356413b85ab079a39fc317863726a601641b981b9007a00a43ee8c0f017608f490f88d68fbb0dcc02c81b9007a00a41e6863724c601ce037895a80070f2c001807304ae08fc6c983cd079601641b981bd04362edc2b2c03d14b600a210dc1bd00b20dcc01c856480e7000c1e683cb043606f40398cfd10a617c61f48cfa84374d4c2d5862b00061f742d883ad0b8e17943f087530e9a00241e580731991002613b85f123e2002410d485387960f3467e805906e61eec91d40738b564d4c31585b1075a000c3ee85c70bca1f843a983cd079601641b981b9007a00a403988530f7601f479d8bcb07d2319c4344bcb9cd60e446c648538c5616c41d685c70bca1f843a98853180e3ab452d8d8c90a701cc1d6885314b702245d848538c5616c42e385e50fc21d4c429840318ce2f52429c5f108062f523eec3cd079601641b98d55196e06e41f48d530f764d52001c5ab0c5616c49a983cb075a094400181c30e861c5c2f285c71ab5000e1b98059075a0f2c1e693530b561f7401c862b0b6218dc52d8d550b8e214c2f280290fc201f43a98d8d04ee000a52dc03306e601641d683cb079a4d4c2d587dd007218ac5a1863714b62c2462f88531ebe00a252dc62b079a) (ReplayFast.packedGroup 6 0x2444e447a98546000c3be81a3100e01643d48791014a41d44a8824f00da22f44bb406d80da230a45ec8b7139225b23d4c7a9100e0a8c4a880030efa1dbc79282f7034618b41b38adb1712201c0e486f30e0a0c8c8a78107117a01641b9824d049e09445dd8bff0ebe0d5a5ddc2f71ec60c5c5ff47a98006201c45e82a30f52044c7c8895104a2093c87282c717b91ea60d18003117a18dc3138fe907250a8e001877d034618b4403836715b60e346598f25117a2e240e486f309e61bd438487a90382081c15145fb8356442a151c2a315162312151c29b136e27144e081a9054507267928b890c5a0c8c2fd81c88f53000c0d18cb3117a016431b8071239a189c01f8327977649320e4c62d06461dbc1b38adb03910c8e7bf91051df107268828f25020e07241198323064e1ea245ec0391fc1201e40380030efa32cc88281a30c5a0724824919900b201c48e68039007600fc13987f90ce21074977909f06a9201e3be81a3000632cc8828f251712466431690490ede0d9c02c8071239a00e413988bd0c723d0484f870d19763cf428588069977041c0d5827a917b473402c8071007209cc882876f1e4a041c5c4862d209246641b38adb08c6405c38288bd02ae09ea65bce0b1a3e0b247244cb38346000c3be90d118d3405c38692ce949b13bc2748a4888831104530476fa06a43448d141c9801e3f820d1c0030efa1e4c1b38adb00b2068c868879123460e9c8fd8193031606642ce85cf050e4044008803b1a1e087c15c912b03921a0c3b741c98ede1c2c2368efd23dd068e00187930346072245ec1070f523dbc26b48078022003c0ab8136839301640018071007e00ec01c8011001e40d4792810717121df48cc81c9220a1e4c1b38adb071a201c0d78f3d022e135c7c88d0f209229342178c69026e1fe42be8551117931a609585070b0a1c1c6344a4d883a47d2403cd0f2092293440392471ede402a526d1f71499201e4bb83f912f222dc0d4880712d931a63ad8bb506aa30041f884071c79200689b8c5b058a33623c9c03d1fc11e4686891fb051509ee13d855e878b1e4c1e242a388b2233a0d1c2a30346000c63490351e4a2e243be9199200e174c0dd805900e2343c523803f044616fc40042a3800631a481a8f25020e2e2426b877d2332401c0e4910503760d9c56d805906e61e440d09117010a39843d7803f022e3e4495682a30eb51e4608a8d0f209a087c7b741a380060e341508cb71966068c0d788e711ba13a43c84cb78542000c63490351e4a041c5c4877d2332401c65984d708e206bc0d588e71162343c46e88e108ae087c87d88db11ca046c8554cb38542000c63490351e4a041c5c484d70efa4664803910503760d9c56d805906e6068404287af11ba045c2ee8f91255932b61f087f898d31df41b3800315b6016486891fb0516064c0c59011007200fc340931b08d232b23bec0030b9a01640388c690ef932b61fe8d6698d300f401f931b00721a0420493588efb000c3be8fa70e1218b431a477d92f61df496248bd8c8a12523bec003117a31a44bb88b712da114c37f89551236029c3be4c9da31a1fe2634c0031f4e375c1b981af0e1a319c62fc5910b3a076a45ecfa700b2000c038803d007600e40d58c0f04e60ccc1a7897d18d205b409588bd186b1c3480948bd986a22fc45e851f18bd30d64bb8c351937147c4ba4c699f4e016400180710022146462f8977035618b42a885470e1a319c2ce84950c76118c8d185cf1f5d319e851922c98bf22dc61ac1a912ca1a444b684ef21b5303e1a49014980f0bcc5c4c5cf0cd645c256ecd3503f235e255bcf5d02d929de0989332900f1c042ec84ef100d280e5c484091595233e27785df100d1f8e2e7865f22e11e1e5bb83bf16851c9e70b8cbf19651a0634081f926291a065e68207175d18b630984868bdb2324979448b8b761c9a1cfc455087622ea151c20714061a02036c29b12f5000e603878709160e7c1e683cb075a0a8c2f6862f14ee07dc0368211119e18b400187bd003e1f8a53bc3cb079a17b41cf926b0546301c24583ad022618b464d93531f220b1c6e748cf8422434490345ed8916044c2f6427f84fe233a3f1c09b02ca48022f8c8cf249627722f6c5f103ee0f3431b8d0f00b217c49a985d31f3a122c0fb926d1f220a8c3c383670fc60e7c1e683cb06e62adc2178bb114ee17b408a88c90052026c88b827d04d605a4681820723d52ade9a981f70fc60e7c02c8373156e403c2f68f4504da1eec2448f8e956f4d4c2e9848b03ee49b43c383670fc601641b980b5200e08845c8806b022a2ada2f8c48b079a18dc2f8821112f117c61518c070f0e0f2c1cf874f079a0eb4001801f15ba26342f88d0707ca34522f8c3fb0be12b7600f898d17622df46078add07f60fa41ff8c831ce205a41678e2495bb2b741f287271d7612a464b4add9ab22b746454c0f981e3af24c6d0d120622632607c3fb0e4e3b942548cac854701bc1514add8b8e00cc56e42a3873e122c08982a31f220f348f742a38916044c603839f079a0f2c1d69353054618b63a7926b24ee18b464d84a90e4d301e03783cd0c6e0a723c3c48b0f0e4d4c1e6863700de3e9a5ecd12b1353035c7ac478784221732245c06f091518761f78dfa89170f341cf848b07361e1c2f68f251ec6035c32685cd0c6e))) (q (q (ReplayFast.packedGroup 6 0x4214359887b0666118441f88770326062c87986c48efb0dd4397913310f51cbe1b983750ef913de35484170e5e13dc2ab8147107a03ac7f846cb882e223429a86fb0d9611da397c417111a14d41ae837506ee221c82988710e5e0ce47e4472f882e2234365c1a910511626829833910e1105e0a3883d114e221c0d686cb0aa221fc397871b10f60f542c484168e5f051c41e86cb0aa2224c300887f06e20ddc3c446cb828e20f461a88930c02051c41e88a7110e14a409183751d7e0f5443d871b1e150d761ba83770d22210a0a3c35d111a069c37d854102721aa40118371002a0dd41bb88290136114c3fc84770ab61f448298695028e21c21aec13900460dc400a83750d5a224c1ae809b17610d7609188670e3621ec05585410272008c00a837506ee10d4414809b034a023c36583d5110e414c1ae88708e370dcc1ba861308c610aa356c1231e11105e43d837106e60dd41bb841710ed0ba617481f28c07180c8a341799a620b1c6e6414b87de3aba091c1230c2a05e2091c7a910f620a42d480270b2e00541ba837702f210f40a5888d024621c4829888707aa1ab4365808f012220f442b81ad095a0d24094821f181e1b7c194828704d23e6479f9065056d1ab63d4887b02f2052c446812310e21ab41bb837520a6221c1ea8829087a008c1b8801506e6027404d90490aa212b40cc887f0dbe136c44184731cda3aac1bd846510ed1b2e1b8837306ea30746098c0508ca21dc1d88c208d5b072420cc023002a30d404d4123829622343d4887b02f2048c20c889b105210f445486ad107a1c347be83568d5b119443b870d1052008c1b880150272023c04d8ca50ffa21fa20cc1230296223441487a910f605e4011801506ea1a4461a883d013606940478541067e051c611872f07aa1dc481590d3110d048e0a5888d10521ea443d817906e20dcc1ba8377082a226c09181a5107a229c2a89303110e21fc43b83d5082f0dec72f838f15d6220a20ac829087a008c1b8801506ea22a42a985450a9e119441e809b110e21fc43b808f07aa0dec60241238a321ea443d843d0152048c41e808f06bb1cd40a341238a320d7438687a910f610f4054856706e60ddc453888707aa415c09187c70f961c6c3d180f1082e3ddc232887709aa0e3c441414b90521ea443d843d06e20dcc1ba83770352214428c814b110e414c43884190d96226c37d869108ee1f443f6879b082a1ab41f78e68828f023c0a3479b90a2146441487a910f610f40d486cb11361bec23b87cf06ee0dd40a5888720a621c40bc856722a61e6c84188968f370dcc42246cb86ee0dd40a5888720a621c41ae856b10a2146441481a90f5221ec21e81790152159c1b387051e521a642a4883d0de621fc047811b0d96225c37f92cc8d97470c32f886d1106137407a8f9b0ae910660a5888710a2146441481a90f5221ec21e80a9004600541ba83770f2e1e6c20687d90d961bec20c889b0f3a3ca42a487cf013621fc2ba849b183d1f6641487a910f610f44288519015206a4966879b9052052c443817906ea0ddc047883d15f61b5480b47978f2e1e6c3ce87d5236210620a5c7a910f60f544288519105206a421e817901520dd40a58a0508ee1f3c3e8879d0f8622b43cc841920ae215c79386cf10e2024444d87d9184e20f412a834d17e9281637a9016915b1ea443d83d50f3a1f0c20c90570d9e21c43ec821f266a20f20a5c82903521ea443d843d02f2008c00a809d0296026a428c82903521ea443d843d02f2008c00a81c9013a026c19188870297405c28e87a910f61bd436a8477095a1f3c0a5887090930c8c443460b86ee13bc2718897248e220a0bcc89310520a7c42b884910a21ea443d860b089202a41b88375115a223423581a90e0228140bc889b0a6a2ec4542c08d259905e63d4887b06ee3ca484b888710e214740bc4a058e0220a40d48449015220f429b88c3811e4b32456c06f105221ec449844906e20dcc23488771152226c3008e9d1cfe0ecc76948a99052008c00a837520762a1441e809b110e023c50248a78a8e0c8a424c893054220a2422c6510caa424c44147a98c3e1ea2421c8710d1e414c44347a986e60dd405a84328d8b0d5c43f86c50a5f1ea42978ee2907f0dcc1ba861308651ea61bb84e909da137c4569247114d14be191852f0a4622a23bec61308551b161ab887f109214bc42484e906e20dec742435790fe0dcc61a8357228621121abc357107e1c340118371002a0dcc1ba81af0b0e118c04d884306f60e3c6018e6507ea397a1abc70d22690c8e09590d2854720a442b829110cd07261b883750ff1068e05a86c4828b046c0d386ff09ca479c3e987cf0fa2200c3b886951f020514160911c80db0c1481340038efa068c84187a900061df446182a3034618b419188070ede0d9c56d805900e200e401e806d031604540d58f4f1e4a07247b186f30e0a25445dd8357244d2eee18b92269187173c5c4922d117b3c94868406d8546201c4a8800315b61df41b381a30c5a201c02c8071007a00e43d482a30ede01b445e90d1016a07248518f3d0de61bd4382896d12ee22dc4be84ef225e1f3c3b888c312ca4784348902a91870d9c3b78f3d00b201c401e80fd0c5a0c8c56d910b063a488467848bd8546000c3be81a300b201b48cc8791014a41d44b68977116e) (ReplayFast.packedGroup 6 0x543af48ad802a317a454c01521a9229e00a8dbe8f5f00543d747bb802a1eea350c0150d41076e00a81da914700549684311802a0c4244dc0151cc1225e00a90949127005484c488f802a39d2339c0150ce5223600a909a910f00548334885802a43fa441c0151f7121fe00a8fd490fb0054859487b802a3eb2406c015101921de00a9000902300544084159802a0562051c015014521c600a8f2c90db00547954867802a3cba014c015005116b600a85ac90cb117c7c9935090b73d143128aa721e9215e36b8f4890732f240fe8bea832f06540cb46038b2a20e219ec33d0c050dde294837690a30d2c839480186662002424c03f21991dd621a87748c9300dc563460b89c6182a0a3c037028d141632485048cb7083c8e944f38ad213ca246c12f09190e2632d91d887030f241c0404b80960e222b1c56316cd211600a827500a2403241cc59d2529133e27384ce905314d47dd47518dfe2a02181c0510ea20c0a3efc051104e0a6444747c78a8a3f8a186c30106191e8e18082ec8f1b01443a8c291104d190e386926e8c131c347be43038f1a2152177c1bf03760c0c17745778256152c817435f825606ac879430d837e06ec7ff418581fa3ed2028c05110ca190c3d1884908d50146432885100a220a442b8447109220ca028c82710ca06e40dd81bd00a20ccc8a78f7f111e09ac3e34051908a213c432914f0dce216c4358865229e06ec0de8f7f10a2223c0df86e1050a064c198886f0e022114433919d05521f1c6d88d3b1afa0bdc1af8199014a182437381a90ac20c1c44a86570aee1f7c0289129061a22644428185069e22043a88839241214cc87d887c90cf190c43c485f85ee467242bc643037606f47bf88a290a31e8c4444849837606f47bf484590ca06ec0de8f7f25d1210e275929e907f42b41a8483d823626b2414c7a310ca190c41e8829106120f63d188650c86117422488a0905311144164807905a023c42047fd8d2214a41ea90408fb310ec22a882c8c8702d430f86428f8f0a7c16947a9879a13623d1c865037a453c3d1932b03721ea23d1c6d9202606e40de87a30f533c7496182d28f4706e40de8b2718751e6e5578cf48f2f4cac961478d837206f413546038df2180a30cc61905191cb601f872c8efb06b42a8816c8e6b0f2c403818104291cbe80189928e3f2a1c49f852d14fd1c6e81a87199712204a365c0350e320df2013cff7146a009a362c1a7034a239a360c1a70a6e114c46146b38be63e9a34bca4717962382305c60d10bd16a638486828b4b1b8435f45738dfe15ca2cbc69b06963fb22c4d2eb0f1915d691a8c291cee0fdc60845598c2618d2297c7070ff914867648634898715542614145866e14840a24523a6da1f4227ec3b11d4913de6f6849b1c1d136e0d5816b095f064408b4473877e0ec47194419860e1a1a20bc3c11ccd10566008e2f07e23902206c1ab00d90ebe167832686ef0f547c54197832e1bca177c66105dd0dd6094832886e738c41d98e4e86e33a641d783bd1d410d760a481a50e690d5e7cf8e6e86473a1475c83ef1dc10c4e22981a91e610a8e1678ca683bb444c0ee8e6f07ee30220eec3ef081230820e4c6610625051e2dd81c2824717240ee4027994e128c76c40238dbe1af200ac1231e16051c44d812310ce20a40538323039214641ab888d03520d74011887b107e1cbc23081930316066443b860b0aea1f5438f8027002a21fc2aa883d011e02f2013c37506ee4aba00ac88d0c1614641ae81a90aea1f4c3d8837b09320dcc1bb88870ab200540b582a301b61b7c25784db08e6220a00ac559028e226c2d480270b2e0dc400a834f02ce2be4799875a8547051c7f6889a804720a41ab888d06ba072428c8323028e226c382812310ce0a8c0118887212221c434d90248047051c44d835d035214640918027004616941b8837506ee414c7948549046a21c441e887f011e09bc1368333242e28d434b42a382460a8a1abc1c9028e226c38d841510f507260e48323828e226c38288290046005404d809d069e0c8c43f85550d821a6c4388419111a0d740a3889b0aaa0dd43d388870246219c28e909110f620fc0c9818b21e50c8e1ba814711361e9c443834f027202340918867014e0c8c2a9888d03520d741ab887b081a1cbc2308876881b048c43380a706ea051c44d87a7110e04e41a783230aa622340d4835d0a46182c79843578a4642141ea879f0f3a1e5c3e287cf081a11dc2ba849b0d8e13f2191c5230932051c44d87050246219c1ab86c50d82223443b869b06ba1df44388461212221ea0a3c4f70646105c4468147107a146428f884889ef105c446882906bb10d422e844711261cbc43d4323882e223437d8147107a048c43384f710fe0d741918887105206a414c847711261f3c3ce852f10ee42143be846110f50d7627b8417111a1bec1ae86a906ea0ddc41481a908ee1f443f686b10b12155a27bc82909ee051c41e86b30c02224c2a58887082e223437d812310ce0dcc1ba81a908ee1f3c3ce908510f6184c215846110ee182c6d78417111a048c43386fb0352029c54246b3882e223437d812310ce07240468829014e1ab60d492cc89ef1ab4449841709ee10d4397924289ef105c44685350d5a224c37d8147107a0d74091886709ee0c8c443877d0d961f3c3e8879d0fda)) (q (ReplayFast.packedGroup 6 0x21f604380830dd121e632382b690e717e41f1486f852a27b2435cf6f205a3e5216cc2d9097d218e2b486bb1bb5217e65382c71b95217616382cd1b4d21664ec89d1139613944e648558c7600a2427c131025a00a2417c0410212043c38a882f013605342dd484d94823a62425c36501f60682423c70b1115210637f81a9119d20de1b381ab1e7a01a444b4835a26e33da419c229026241ac77c4831862e3dba417c0130e2a0104443809a905b06bc398c0fd022d017e02f805b0341185e0c987311e2a185c218464d81ae19345784827846e3ce2412c039046e48ca411c3bf1ca1127e6558ca1093e3232403c0b52335063e04281a080c3063c03045cb831e172a280c18f0a011f960c790c68fbf063c52d45ed831e17b23dfc18f156d17ee0c785fa802b063c00a4183831e060a308c18f0c211e2e0c791e88f07063c4474715831e2322322c18f0c891bce0c790108de3063c8e146ed831e484a374c18f1eb9191e0c786468db7063c885463b831e445a31cc18f10f916ee0c78f968b57063c411456f831e3f4a0acc18f02b115b60c78f5e8ad7063c7a340c7831e031a2b4c18f0de506860c781a0833b06744cc44f582361a4439c43e78356453408b4369852a238a16cc18f0c8a4912144c4e3153906de3a187171615067e1318fa8831f06dc1448369031e1bb40cf8213047a2cfc5848ef923a106de16c83e705b207540cf86ed05160a241b4818f0db615a42b686e9042608f45488683036e18d4100827712b625744ac89570c5613945ba42d9831e3c5c14441b7831e0a2416c81b70db615b4374856b161e2c347ca821309822a4434182010fbd0f9e14482d9036e15b42b58b251f2a3f9a144c18f02262ba414486ed0db60f9c21a863b00de15a42b78efc87cf15a42b7806f235e11b45b442898c721b6c37486830b56067c376828b05122dec06d83e70ad215b427a87a109820f3c31d86b28b570da40c786f1033e471a144c63906d2063c378819f03ee201c584805705110da61b48b03166e0b3c2d543e787ce2e1c2388b3b104d0da61b4818f042607448c38b4686d3063c2b7821303a23d4456a8593172a3e34412418f831e2cb20dbc1b7058a0b0c57482d9160506de59b85ab1fae16ac06d82a7036e1c52062c3b9018906de2d58a91234e03040db86ed033e084c11e81d11ea23f4477c8b17168e164456a865b00ea0da401a8b6b16122d4413b8201009e002a2d5cae9031e044c59644f58ad215b43ef872f033b16ac4d2418f85ee067427a82d9031d13d6581882d0f16032c1f38b8716761f9417b82c916e22dfc59b816716f61324983849909762d1c2dd803707620df43c187bf09ea2e04548478b8f162c923f2c7e505ee06740c7c18f022d20b658182cd15d11f965bd82f70dd206740ea82f30f160f9c5c38b3b01b62a4456c867515aa2dc4592816501963bd415b849916c616745a38b6b077e464c5a887e51f6d1e2e15f8b02818b1324415878b018920ae2648f78904f15ac2b687151f2a2dc2412cb4707de2d82403c20115210cc61988a8c8fbf15a42b6872f13311f662738a9a8f8b1394554479f920214c4489479780724624038478d802e01c238acae90c732c941638b0287cf18e48d78b8b07cd18f6006918887cf0f9c1ff83f316a50f9e5ae83e716c918e62b5856f23723e3c31c91b30c7a102c56a463d8a322b3c56c80db097d18e631c8b4108162b2231cc405080e2b3a2d3c4eb1ff11406042811525090cc6223844915410c362e690dc85df02bc0598884848705cc82940138c7a1f7c009824300de2254413830d10d6195c3ef885f00260bbc81f888885df06a4439845909de1d82121c61317ae11841984099835640bc07584ae80430f8421940138132008400988ab0132004c1218099002610f422793031139090e21e84531141026641680211066004c21c843710624c0c41540218fb2004a00dc47b09a9004e540879700260c0c02881b903761e34413850110f2215444485670c1a0d241a7886f11321a4437d801b10d6224482a8894803701441b081bf037644ac1778881112a139432a8fa52481004e3ef8a85003606e42cc80210b4e06f400987970132090c23283df070e3c7438a914b10b2218c3fc81dd0a9e13b442e42438e1a06e40de824305a618e231ec501104d006e542801a8a03014414a884e86bb0ec460b4331837206ec82a8dd6803706e40df833123de11940df81b9003616841d38d11002616641c3875b037e06e495683b310e50cc63868569004a006c2d0801301de06bc981932b074e161428c8543096e20945758051014e006c2d083a701b6008413a80b706060ccc1988841100e0d72198c30306660144417908521221e7c34a87c50fda0cc48a8884c86630f541818333037e06f434783770a023f0441b811910960d8c198863d1f6520be44f8847114a023c1c78c1a904b0144412882d106a20bc6ce8376950b2a043ef92c30e1a4dfc1814a81837206f461d8f1d10a9039e24180e70979018603091f894ff14d40ba4a35912e05b2502c0890bfa08c24c9c2b91e051f9e05980288f8306a46db435f8a960d7a278c097012a219a1cac5c5078217843f087e70e261f041ca843909e1230e7c690528ebf1be430090ee8bd708348918f3e8bd3150c2c2818921f5162e2f5858b0bd1172e2e58f4c802b) (q (ReplayFast.packedGroup 6 0x33c41638db2961346044054b038dee19e2526ca4d145e13ac51249d9844e27641964869a5f621a243bc86709ad0a4643b829095f31c14914863495df021411a4ae98caa4462144c4e909de0a22571c5350a6e24ea291c6fb0a4611da456c709115913ee27d89c695b70bfc4e24ad983f22bba56ad0dd06112ade04383dc94ab14d44e345a78dfe4c242d349b5867e26d2506ca0d19b632d41018cf2941b283410481fb1a9928fe42590eb1ffd20fe41f835a930326044e24a3797de102c70d456f83aa07bc1b2c01d0add01862e5806085b30d9416c830d861a44aa506cd3f03fa3762288c8a30a2121360c8808b10e1182e2498026882f28c451f8a0d14aa182c4fb43b5856e4872090c53902410dc642683b506e2398c1db8e86876b28dc1da8416907300d45cb47b787763d8212bc10104ad193e41c8bb28c6718543db425986c60682123c705218618ca063c0c70c761302120c64f0482091c12c8cd0935330c468e82591c8d096e5de825b17ed0f8e04388a307c502860b480a0911f21b401480c7022d0d1e1ef8bb0839f073c0e68593001e0f7a19dc92b068e0cec50f434186820d0c49d471f928e1c7a40fc88f193d19fe332904c875706641d545ff807201c2149c085103d0a462ff85ac84af11fc26a423b8dfa19fa11cc4a71955086603f843283b30fb475d41c993523d8a07fc1c901fe08dc96241c981fe08dc14981d9007208649198ccd0392095a10cc0ff052608dc11c8ab703b22a8401c8213151a086431a870d25821b540098a850c6e019421a8f71013e494c3d6809d105e06040ae92610f7601e479e85150c220a4411d489391261a0a0ecc29303b2095c567d1672295095e1498ab701fe08dc10c86350e1a4bfc8b484ef25810726183821500ae07220ecc0ff1e32084c0ec825722d1072610a91970dd6072212bd23704ae30fa149c0ff05252b260678878958f1a949484ab781fe08dc280429184720ccc14881a913ee447c4f7423b91c208ec7fa4a9d9ec640d2397c6451f95018603083a8833b1cbc0ce429d80be07b214dc6b7153903fe14d829d201202b407f8237214a3e0c78e4aaf8dbe0c6c178490386ce0a1c77c805b120523d602d81f2904b005c47a429b853a209480b870d0e121b5c07f82371f06000c849829b1e310a7607f829c8de31c0c3784a8181521b02484c00307a1240e2b781f2834f069c0d288be904712ac24f41e381b200a207fc0ff20e203fc4118f7f03be078c804805b033209d40288239046e2cf400a835a904703fc838882291eb003454048a182fa1b02440c8a114c11d8632b82fb0ec1208e11b823906a60d6c034882321a201bc63480fe90bf4ab43ad83bf1017217c695435d86ba300c1dc8c0c8f3f33f41e08d0486bb0efc1ae45258a4a33e41dc8d048a4b0efc1d88d0c8a3706a43e086cd101511162928a56847f146c2988a5c84771e7c28d851f121103fe11b823b01fe00f41078d33050d08ce47a8445120503fe11d823f0466083c07f4233846608fc11b823b04ea014411c8353045200f4032886d002908ce119823a8aa7010c919423f846e08ec11c83511e0a0c5c11985531ffe08fa2a9c1df047608cc11b8f05047f1a1c6c08b1d05f608fa119c23d047103fe11b8239069a3f1479c90d101fe010c3fc8bb10aa611aa07fc27500a23ccc2c980ff110208ca54ec6b90ad12a2e9938c9694832e745d583ef1741282670d84ab1bd9129e25484a71d2119a62e583a68ccb19a433285ac9397228c28a423b84761a1c183823a8efb17e42b4423b846e36044e58a8b0476275c33a8f188477272c11b8d810472084482d806f118e3c6427784ed0476333c089852f0efa0d6a4e5c2370432435a11dc23b14bd209e0b98aea8f7f06ac3df482384ea014413e82291395094e6938d010766342a11fc8d9053e282211dc29f11cd08e611d8239046e3e0a11dc23f0476094c411423f84722a7411f8637202e1c3410790d108cd09564fe82fb145d08fe11f823b046e08e479c8827153a00f41078f3321a216449168aaf118e0ecc52082571cb108fe129823b847208dc0e98593156e2b8c11d8e5d047e362211dc23b04aa368a55bc2370472074c07f80431c252abe71a825717e5209e716825717e1208e11c8a9d25fe209c4114aa9810202da411caa904ae39644118e2c95532ff45f883bf17f12a9e6ee8e5b0cea394a550c6dd0dde18d2239c4731c560ee47114a4194822ff254ec239046e2a6e0378f8295233d145d84a8da4ea452a174c5d105d12a163828c2f0c69094e12982551895093e38186bc8473093c41282389503006444d495d83261e6e0c5816e85371e6c14d897712f613944b9479ba62623aa128c15f02aa068211cc23912ba1e6a127c239244d093646e8453145508e612682510472361c127882517fd296e0d58f3c948348c45f849d9856216b24e5c86d0bf52666219846a92bb08ec12a8cd092b7084481e4959822a043438a4957822a04340d0450180de4b120fac0810a0107263848fb3039215bc0fa49138e2a0272480c89703411ce60658028823b047434787389193014c95548ab91562f142d88bc2915716d42dc8c46914b21b439448a185f6281a44fc8a30a2522761668d2a91330b5c0914895a6864d1c2738eda911f0b3468f488b84da0c74139488990ce1352440c01f1151) (ReplayFast.packedGroup 6 0x115422888ee9a43003c79f467b8dfe19ea68ecc2d0dda4c8c0774d1ba6864d1c2708aec85ab0b543f74d158e16224a002ce3b000a38ba67dc96d19f62372686d0071722068a263c4c70731342e04a8d07812e00a267ed0351eb245ea332c66517cd33ee1508a2c976b4b6c5da90b105421b4a410d007233220444108284864b064c0c5816a861f0a1c40882850dce1b8442280cb061d0b8e4228ef8832f0b8c1728325032e0682495c36310d321a44954cf988661f9e05787e699e733345ad8cf28b4b1b642d24be797ce0c22559c4ed09be2aca634d1df18d10016002849b07e23ada67ac48d056533ce9978e4882b7056c0a881a094870b3c6464a33889a113c4604a13948627ac509909114652db624d8b6c99e3437c791864b22110c960d08325181533be15a86a699ab006457b4cd3a48e3d641844445888a298a3ecc7d9049533461618e5690eb21d43cf42c39a620b0c6e64aa59ca6372c1618d2a84b3096415b47d985121f6254fc60b0d4d1f1654f87c515493336724937d1a3d332e1f884091d852b6e56d8950999317e47c646a182be05542f645598ab218da28bc6a10a2d33069bc8a689403280417d8a48997f0fec1f48e24925324a448d45598ab2119a65dc91b011e22da612cc2507de303265ac675189132ce2308f52994b06bc3868584992f31fc1608db88147028c35e49b781fe26da63ec6651025063e040818e98e7032c3c54c6988420682633ce271c720fbc723421980f208625cbc089172d1fbe3f788b09413282463c4c398a6a148a5f6c08307c122fe227844b117d21360cc884c97d321140d04917922e2fa420384091c312fa65f6840517d10b76884919f05b92c5e6338c39080a2c5a2eac6df0ba9319e6f58e1907da380262fc483240530ee4b2833912f930e66f383f31bc12d8e38a809a922f37ac6f3840b17c5243e5b1896c921713dc70a46458c8a123a47fc8ff121e242c2708916970f18545c34c37844e16b2618c04b04d9307e30a88a894e3307c4b6490f89d6137448744a5894a37ac5388de2985f11d42c2498193022542293c1a50a4d30a625d8382984f10cc23443a3a3320e8a611c0cf056d308607e90dd22de07ca60fc2ff145d1dee2e18dec85e7199417943a38ef60e8c8fe85cf05e5307630f8c1c930722e42298982983b02d414645d18b6616dc70e45c3895231e2269d03503df3d6479284d309aa174494441058b8607b42e681ef020a45ba609c0d3065d302e06782b89813143425f4bf788162fda5e0ca31068a24b255bc53d137928f61638daa847308e425349a9945e176c51645cb8b960ea24a1ca3d07763c4243ac3bf1a3520d650c833914c520167b786a68eeb20143ba8834887321d4229843911bd21d698b88e6906b21d474784031815200621d92e084bf250c55a425b91462ada124c9a904b6097412f8cee8483092412046a7900220d22e5c6a70b952dee5c8842e961f06445bd416182c2055c0d04507898a141c26048239146145a292c15d02a60682067c0cf161d127e7fa8823093d094e292825295170c640ab83548bbb17745e04a4194822a2c1fb8409190530162da907d03852fc61368bf104e5300e07f8207091517d62fa83da97fb43ac15c832104dd2b3626084c5186e140c566425981a6033c12c82b48a0f141c24b4bf58bea0f823bed33f098917d62fa877c97e712248884b81970233546794b2b8b6a2caa5f8c21f06a9132e06584ca97bb2cec15c4bd79be62f2e5e58de9076237d25e5c3b9077e377a5d0c0371741250629b89408bbb177c2ee8a64978317744bc47ab883a1eac91646838e161a0a5cbc98d172d1a069ac931b08121a0245ec8bd220d04ee61c813b19452c167e5802685770c8458282ba97770a844734839806220e25d0c02f00662e725cbcb9125c646325cac1bd01ae45b4112802897173b9c1008d70970f07a444645dd8bba17644bd460b8932182a5c0cb81059e0b0c6394b819b6a0b1c63e4b7f974e00b45e04b7b831205aa5bac0fb26211e0e9818c6686230c0c18844fb83561e0a1a0c34109f52b261328f4a9083066c564445988b221023afc5290ebd039e2a580e69153453c4544b4181fe4642453c593114d0c562a083148c07168c301481180262042152c0ff05492b660238b4095472a8c56c455384c6154a419c0ad10651a761e58fe88c9303fc324448d8d3a12325b8c503096a164c1f0801f0b2a12525b5c01300510d9600985ac836707541b2400b8366002a467c6ff119d1ad637b86b48a4f0cdc29349d981aa47fa18ac33f06290b4e07f82d28c3b0b3c63c44a5894a0fec30e44a59c020f94704412d825a276211cc4a50471129e74584a719192da60d58fef11490a46009829096cf020404286e896cb4d144b8481f903e382a5b1c8dd052a279a3c6c00f0f192d8654a86fb14d121c6178930b10e12d76563835496a709b459d823496a34c7c49c4b47945224b486c8a3096832d6c2ca8f3e904712844118e82967709b418b8272966f157c2ad850709812cb637f8a68964b09848db4b1d869608d258bc3ef1bf9276618189d9065d2c3e06981a0823f140c08f4aa383fe00723ecc7d915452b6656c801c925324e417e8928934f25ec4af8965112225f24b5c0fd2119258e4b189a7134a22444b549438a82250a53dc2b314f60ad2586ccd318f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc62ca859119aa2bc209dc171027624824a3cc3d0952251a61eccff093a31325fcc173227643b24dac6db13692d661e690348b07160c2c2870d08d1199e3338aea95bf119c304846895671c345a049dda27a43ea118c231107d26964d28701256126964d186fd134920e65d0883893ab09b495f822506a926264c48ef2939f39fc73583f31cf5052e202814a9313262496f8e889313101c2028c3c8bd3150c23d85e90b0a1b7c92a4967a6124a7a3ecc56905ca1f92068cfcb1f9a034408b44df89be294a144cb7d15bd092e3ec824b05122aca0e1c02f03850e4600e8b1107222d62225c44b121d247610890d09173004400c8070889b014c05b40e781ce342a225c37b16c90c564b3891d11720c544c4429183260a4209fcf671ed2404a09ec44b089904ee09e813f027504f663d8bf9027a39324e6c4890ab9116e22d843713a91c463888386889b273c22889cc8897112c22689dc9817347c76b825d186526d660582f486d726d44e3400b86d609dc027800a964b2c941ad40a3a5b2028a696c887022d33b63668678999716fc4494c418e0e1af24ecd14313b22baa539c5d906b127e66a789f914e530966e98d37058e32c2611c08707bd304e17c89b2981b1dbc686473d8e7a3a542d88e9697d34cdc496432186422ae251eca3d19d9076620281d896af000c1b84b37a24e38741038ce895572aac6128ccb07ee39ca146d035051a307497c4ad5956a3034623840518812ad655a8e93080e3baa55ac40b08123a32555cf371996311a4fdc86d110a045a2cbc5971415199e8d1922d0cce3eba4d4c5b50b6234da49ec595070d244659d915716a524362ee89a891f31b9435e42bb8342033c15d471f98464b7460945d5901624348f745979a5a07ec6b945018e3e2d5c49e84e7156a472c5554291833203643f341eb822618dc0f58291090b1c145a04291898207ac2d4829117d21eb424284970b2a074c4fd448580de0f3456a4291898a13040f584650a9614041b385d483d707ac2d484c10b2e3dbc382913d0c6a3b243198be683d716a4262851909821184232843509320eb4630913d15422fa40468b370272152c04a809702aa05a40af8f8f1b22185480b84ad1df6223437a8f6f017e11fc242863b014a01bc0f5829111f21ab451c8d9f14ad23e66ce891111f2367e1ea8e409b3b4b244754291906a1ab446d833911d907ae1848be703d6233414885af1d161b2c6534d91898a004c43680670d412cde5f484c5166e1854905868a966f119459b806f22f22a842d48461061203ec08a85ec97d316a4262801317d2152c0d5806f00ce01ac18488971096363e2f3857497d3131423293410ae9147e47288e70a3e23b22eac115021a01ac59b911517d116a689e85a881471af42ea80a29a5304540868cef80722d8a66dc06b0051325620283ef1929317e00f847f10ed209e86e882697e703fc4e24bbd813e057c4894b6783be4342561c34319992a965528f23054529761a98cee8a3b14d428e48799a5221e24ddc0ff1375287e80488f5050d27ee08a808d0c7e363a438c8710dbe208a4e9c2071c3d228645089ac929f0a544fa494b83320052096c01f025a08d24a3c49b18a5251666d82071bb1078e44b81e28a5314a452b451d8a3a29723d5c7ab128e252c294894491ab0da446a49499292253c29b8ac28627029c189415981c6056249dcb671109233613e8aa8915b386c72b82c91a61229e1558bbc8013080400447ab8a6e24ea16ecf4505b90aee04282ba8f070f343d54739835e1e0a19ac335214d17de2a58c5e8be304045f945a18b4222b22d3c013114d14b62fb8d90837f06fc39c411d8a5a0472224c4eb0b4d0cc64fd89768467473c1988232868717c495988cd0892274a198c45d06610cd619a8343143d304e15b8c1305692dee5bd8c1c9b2b0b4c1438c189b27114c9b54d9185024b726c7c10d00d6244a67bc8831df131fe14c88da82b3075400e81588c3b187463f8cf70596316a30ecddd0c3a33aa6c6d11b1b1701ac6c4c0670051361e7668e0b0cea3b526bec1a925e135e62359293103d31fe16682c918fd325e64b8ddc909b21341764d718dfa18c26b7c2fd11b12ae606782b28547394c1518d2a9277150455c4933813601ec03c856a8a5714ac499893a9a4b349424e8c5a9acf049c045461b9e8210b430d83a882f305e46554d6580ae2f4a4ccc99908dd2a6600f80d909060f82486c3c1255923f647e8455087a2a6247ec919087623f247bc8f708aa10f454948f7921a10ec47b4c51893a392a295c52b0a8229725decf0f005124ce294893297472e8c016803317792e8e628802f174523be8fb88ee9ab342c45334cf980260f2467c846a9aab07844464999879226626a9c0cd11111996237837088e71994184437388e60dcc7144af795e2167457b4d4d804e2bb269fd149086523ee22688fa90ab07d455488549a77130434b4d3985ca0c6c2b44d338fce10c2697c2870d6534a61b182b29a470884541442380b20f342114a759e7a1c5444b868a94e729cc2ed8a74890f000c24390d101712a3e185917a920b0c1c3594821a6b623b2185d00706152046408904b15050c2e41091990b220c2a400c801120a10f45474ab98a562ae2121c24305691e6e45882a1126d185e21886170f352f3e5e7918c9507211414248ef9506) (ReplayFast.packedGroup 6 0x1afc41f8195011a11e466846bf86ce2a8436e86e50d7e4adc29a8820907f2a8437286dd06ce20dc35f92b7104214d45c14837811a065423c8267045914060898aa2832b2a841b386b300de1b740c68c2f22b201041c28b7703361b9437786dd032a1bac25c84bb09ae1aec28980eb1256218c2808b2e8feb1bbc36e83670fd718d4359422d845a06540b1883e8f0701fc3c146aba05a41dc81b468d8b5a079e0f38c7c8ca7209c2494649850209b2323c1ab002601ac033810d02c228d2056c013033202c40568d4f19b518e60d580131b1918be0d5801302de05c403d81250072362224dc947059a0afc636849b18dd16860d580130692303c7f7809710d90ac63438307056216a4687432d88520f42158c2b102520d2465e832c856306ac313812906c616ec18380130b42168c2ca82b111261c246878349181e3fbc68345a1860e06ac313806d0c5e0d2418b82d3258a343c2d08a1e8c5f06ac313806d056e0c1c094816b197a48a43d684ad22961aca313c1130d0d181e00986388bdf04a467883288a5b10ac296842c832f191c0cb45e3909e3f1a2e9c53b087d163e00190dc88ff42743fa43c9833200e4489436d81fe26dc5f984ef138108767899342820f041c54741b19ba206c46e38daf043a028466c802f17be00cc3558c74843b087469e8dd10b8e028466c81fd0362371c10dc0ff16561b8a0d8c21d1a7a028466c81f91ba616e410d8dc503621d043f086491b7a0e046e88dc11b960cae31583b9161506c610d8dc50362028466c8dd3043a34f40fc87530e9a463c6e091771afe00246e8421b836201440508cd91ba616e410e8d3d03f203fc6d98bdf07de36f40228dd10b8e18ac19587410e861d4c3a6871700ee463c8f885e51afe370402683ad00fa46f4388821b221e219c23f432b9ba60fbc6de83f31b9a028466c85b9043a34f40fc80ff21d231d41e784748363374c195821d1a7a09dc6bf8275036237145cb8265140906c66e98dd10c56087469e85c704f2028466c85b903f203fc0d88b23163e0db42f783ef1b7a0f243a087450e86163c3f587170c0e17942f183f30d1a1bdc1d686531b9a1cfc23a880f18ea0b3c35843c9814233646e985b9043a34f40fc80ff164243a46db421d9ba236c46e980a119b2374407f83c91b82081c590821d17be20bc63a83e30772372a1e4c6270c5e371c1e49199084a018c2e983a90376000c1088f6322f62a3c41b821d237a2f7a317c62f07d23712317c0630c5e06ec1c08dc701762f7c022807f0f762b9c1e5871110ce42bc23fc47f1a9d189e0508cd91ba2081c2da80ff1b7a051c3a1871707de4cf46e28dc10c4e300c20483fb080a2f7c6e38dcd083a488c7c787578a06009a313cdd1075a0ef43138dc68c5f028466c8dd1040e16d407f8dd30c5618bc6de81470e861c5c1f78dc5267a37043ab80028c5f374c02b862f01423364590803f00e208446d4821d17be20bc1668c748eaf08446e88dd30c56015c31780a119b2081c2da80ff0ba60ea47b1917b151e09d404482a50eae1d0c7b590e917be3c0c8da8c748c5f21540508cd901fe3744103862f1b7a051c3a18717075a16d40018dc11b622c2a42ac62f1b7a08446d48db90142336407f8dd1040e051c3a18717079a372c6e086750c8118be42a8dbf1ba20f3c1088dc71b9636a4343862f0cea246242acdbf014233646e88207079e21544604dbf879e18da6dccdc707f6374a6dbc82f18e92a1602b85fe8d572c8441743e38b6a06dc87440c782264132050c0c70142374c133832b843a2f7a050c0c71e7236f41958bdf0086374c20283ef1b9a02846e2432b9e7236f42048dd2818f0cac6dc80c71b520f8c07f82d3059631d466b8dd11ba618ac4e1913d229643048d543e3865636e40638da901fe0b2c63a907f1ba2374c2c9862b13863184542921b214d0cae6e8832b07c636f2195c0c71b5236cc5ef8dd30c5636e413186ab18c23fb4343832b1b9619d46dad34b14d11aae2de80c71b5236e46e982cb18ea40846e686c30d56299a1f1cdb91ba6031c6d482cb07c631d26d9c21d1ba536c63158dd290ab18bc6e343e3843a10141f78bdf1b9a488c6e242838a062e42063cdd1042636cc0338dcb0006044c63a8115021a00f46e981b91642215469e865b167e07442c98dbd07a212a41f78dc50fbe00a414181a1018e0f8c2308696850702d4141892290ab000c6e085c50c5616c46d88b21009e080458587e10ea61c4c3a68009072e20ac8c78d7f0822372413a88549b67084c0018dcb1b62045401e8dd3164247343798d3d03263744100862b130a3d3c4874db19b820ee46e84daf8782372a6d5c3451235369e3828d0e95af0c2456b8f6f22551e3e477878e9b434bd463c44f189ae0c0c2788b0e9197251c46548f9a23a293a2cfc6c302b6167c47c4247869e344c57e824704e5367e96c9088848f0d3c689910f048d367613e826a848f0d3c36181651a262bf4123902925b241747c28ca90b263e1c6b98d91a52633326b9c3cb0855353e07190c499ff21b412846178c2e3e32011c6d7004532a604b901c992b33841f78ce89487290c7174c87812a2292149d1dd0525320e6548c95190e0fcc6414cd580721bca149c29302d931ee898846c942b00ec08b4a0b8006068a2cbca0b142a165a61ecceb0cea34d20cbc19704b1)) (q (ReplayFast.packedGroup 6 0x3d604686ac81e31484078890f145503c65178edb13ce237405385710dfe05ec51880f103ca03d20bdc571127d03d6360892c81e323744878a2b08a6148412a88dd121e28ac0d48a2f13fa49fc512824d01ea289c0bd80f10df6279c0538edb0a6a2774514868f13fe30e41fb86ac849b148451789fd04aa23744878a2b035249fc51286571db61bec2b089e706c2093429e8a2701fa14d423b87d30f9e1da416f82790e7e1a3c4ee8a28921f243c76d8acf1db61afc48749418a863f7a290c90f159e3b6a0f2c6a912820ccc29081e51dfd25064db89410d22283c1a481e50a4125064878a2f1456250446e81a90a6a436a4a0d2a3128e29320f2cf0d05560ab44db890f002607944a088a68a433b6c290890e928f06ac180896a83cb243c0f286d72329250604b81c517b924fe3828558927b184c233493381d62292495c3b907c523d61398340918300fc1e7893d04b122d64b184e512c22684448896890c703f46774837809212e480d482f9b5625f21d3c4d709aa173c1d347e9835628d2372ca2b08ba28b2350c039060e01c2281c499160912561398b1d04d90b764cd8ee2836f2bc47a8411f806e32346588837195e06dc6538cb1006e3234572811f18b6300c1fd8239193e0fbc64c8499004e07f68b985030b46179c24a92050c7506de6538037191a0efc6574037806e2b9465781b7175a07f416e846f08d21b8c64986a115ca06dc5d681fd05ba00dc23784690dc6324c7aa859320ba32c401f852f194e1b943a584c9194212d43f4474b94f2180453e46e595d612d48a146e3802600fc02c8711084a03f40d78a7485bb327c65882dd07d2326216ec1b7175a07f46588f55215e164c7c383ff1956152c57341fd836e2eb4657811f18b60eb416e83cb079e324c64f8cb107d2326494e81fd07fe2c9c655432ba21a48ac854901c83fb171411b8f450822081c3718b490fc21c4c00341b7836e23d464f41b7823e316c65881b70f661d0c38b882f192632c4657811f18b616d41958ca6836f0f3c08f8c5b195e07dc0fe8d6518c900de0db8c93116a36fc01b41b7a4fa00de0db8c8d116a00dc64981f71fc21b9443141b7995e047c62d85b50c4645ac658874b175a23d41fb840b193e3264655838116e2324c6508ca709920ee44608bd303ee06dc3d948c1995e171408f8c5b0b6a013402b839918ca1c4c0fe87e105a11d2e8b58593196200fc1c28ae50e96014c02a917904a21fa64998caa8e9745ac2c98591196200fc1c28caf023e316c2da862315ca2f4c0fb892b22e2324c2e28933195612d46538ca10772132458587e10fd21c4c3a5839900022302499c01315ca0fcc1ff8c99193e01fc94e8f8d1f0e1084436852506bd24ae65885eb195612fc1f9847b1f0e32622f5c4b5227d00de657811f18b616d41bc88b519261b945d680391fc217ac01b8bad0dcb10246584037823e316c01b8caf0c462b943728cab11821d0c38b82d10b1631941088c790cea329a460c03916aa08dc5de9253021a187245ac11f18b632346578623006e16d407f820716aa41ec99e485580fe004c01c8cff15cd1f7613a8cfc8827015c03842dd916a07dc46087e10e2632bc42a8c8d0796324c2e283cf193e0eb408f8c5b0fba086c5d6800708260b7245ac8c10fd21d2c3f08713195e215464683cb19260f3c64f83ad023e316c07f820716aa22d421e8006918332bc42a8c8d0796324c2e283cf193e0eb408f86e318b52156658840907de2eb416ed0f91931047e657811f05ba32342f5c3bf194d0b764608d9705ba17ac0e3811f075a32bc42a83bd22d6323242accaf023e0eb48e682dd0426327c42a8c79194e106433a9342918317ac16e81c7118121561d690d108da20b43b78c930d430ee465342dd823e32bc00182dc8bd73e0c2f5811f195e084c34380ff1b0217644e142dd99260edc1d982dc8bd7047c1d68f83042631e48e680ff227a1a1c8ca91aa823f047c7c1806f136e047e08f81f7041e31946588caf0b8e16c431585e50fc21d4c3a6800918d6098c2f5411f9962047c13385eb975a23d420482dd993e05fc646411f996206e4572886700ce047c0e886b3191a18dc230840907de10145d68c9919562b9c35080f70f75047e03380030372047c64f910710aa100c1f48c8d175a326457e8ae719923e3c2fb87ba823f019c01e81b902fe323420483ef080a2eb464c8cab04c62b9c03f87bb200e0b74452886d131a18942f5811e90cf219c48748f5880632c2433c03d239a22e443348c1a376327a449c90f10cf307c67d486380722eb242ac3fb196120de2048bac905f0e041fb8c988f9b0afc0d846e5880a32c2121c1730486414c67a46bf8e1a1482280c5010a8214d449f450192822a1a1c8cb0b19bd0a360c9818b02d908b60cc82f111e9017681a8c1d00ba0a320cac13f105d051e49b935d1161010609f8041126504fe1b186e50d7e04fc57f8837028e31044348b32828f063435f86dd02ca161209fc14703821afc36e818d0b0a059404f92bf027d051e046819508f208b45bb86bf032a2d0c36e818d0b0a051c3e68b6c828f063436e86bf0b0a08dc0ca8b43038214040a387410ea61cec24583bf24460e4235fc6bf1542066c37583670f9a2ddc26b9159107f4adc9a384e526851f3606687cc8d7f1afc0b186e50dde1b7437588628d7f) (ReplayFast.packedGroup 6 0x3e44fd84c5079e160c3888218823b069408e441b9342106a50ac0fd0356285448049d990fa1eba44fc0fd035e107421089d903411a660148489113d17d62b486990be9206637c88189543015c10a4a8785a63be460c4a7d99d6218e08f82c70361193e49081a511890b7616e811e876f03c49568d11076e47ba0fdc64f10c607ec1048bcc90c72f0c1018bae803b007443141fd803a07f22f1c01d0bc5255e00e89568c0f00743034647803a191a42ac01d10a9256600e895890fb007443e418f803a063a1e4c01d079129e600e8cd4936b00744da47d9803a1f620cbc01d032d0c8600e832094eb007455c4a6f803a34e238fc01d0e3d0aee00e82ba9277007449d4a5b803a2d8a0adc01d02b5292e00e8d1c946b00746344645803a1912128c01d04a1172e00e85ca8e5f00743974a27803a2fd2067c01d019d058600e81608a4b007429245f5803a17d2030c01d00c1223e00e888e8537007414d4669803a19a214ec01d0539288e00e8a5a80bf007402f41f5803a07d23f2c01d0fc917b600e85ec8f7f00743df4183803a060a308c01d0c211e2e00e878a8e2b007438a46f3803a1bca376c01d0dd9287e00e8f3c8dd30074374463b803a18ea2ddc01d0b7515ae00e856a8ad300742b441a1803a068223dd0fb08f6288a255c4ab023d281600e818f046927fe0078af48cc30c14330919713fd0dae01d91be86770cec1b54a03803a06ac38a831093ff343c8218c18908f0c14423436b86d62482486c2c5023d177648685dd12d9277600e8d28939b003c00f883e9127003c44949af8692087c4d0826a86530d2419449a1841a071c0e2863e933701bc234496b803634320d6c1ad0aa23fbc8458d0702e124f600e818f111d240600e81ab1201244e85785be9127007c691487b835e21ea41fcd5511511fd607d80148fd714844e684d68f0f1c344a0473d83fe07dc6b2473b803a00fc1e791bb221e1e34379859307c2477c6044735967e16547c1803d1172233454186e72452087c5ba83088e4f065434f46efa31a34fa375c01d007a004c0d5869f032a0424443818f04dd0a3e96d8455051d1b7693792928d3f004c5b441ff8d3e16b474a81ff1e2e1a7c56e4681803a244a2d6c1ff02261a7c9a685ac8ba312a408f45ad83fe044c08f869f1dce07dc34f80030b5a0ec475345ad803a16b40ff895900720de42e880130dde00e40fb873a8b5b0de4340801d0d3e07fc08a8b3f0b260de408687bd155631242d68ab48ba316bc59f874e83ff07dc39381d10d3e174470e81ff1aed17462e8869f0dba07fc6ab840917991b762e8869f24d1174634f81950dd607fc6f48e1d0ba21b7437581ff0e4e07dc0018bd710cd1b7663b8de9075a0fbc6ff86dd1c211bae0fb869f000635246ab8d5f0dd60ec453746eb8d3e1c9c0fb8d4910ce29bc0ca8c631aae35dc2db86dd07de358236ec4a90e691a7e0fb80030416081c100869f17161b743758727179206544338d4b18ba16c40e88d4109520fbc6a2873580fe1cd239dc8b911251bae10082070dd6330a39ac03900261bbe0338029017e1bba375c2010d3e2f4400e81f703a2044c001820b040e08045c586dd12b2067c6ad873d007a1bac05f811f09521bbe36581390d151bae00980291506019c07846dd87720efc65c8d431e2e3542188c1ab06211a7e100820719860804105869f1a962ce42048d408d3f07dc10081d11ab62cfc2c98201003a043408a840907fa0fc42038d691ac635d42d6d1df18d24c144ab432f803a1b5c36f86e7065e31ca28bc20d15e23cfa1f6c1930842145a0a5c14b1d660fb4767452da20e281429640098ea61d34004412d860616b411a869f025919ee94785910b2625ac0f8463f843e204223fca4b0c02291a194c21f0652064c23f4479987a34aa1b3c01d008a2d8a16dc06500d2213a0cdd2bf0d1609ca0c6c615158104fe49e846e803b1bbc36e83670fd604fc00e8367060e01bc5bb80f115423e2209fc01d027e1b740c686eb06ce1fd4183806f16ee03c45509343112a13bc7d7917f256d007623c813f0cf61b7416d801d03aa066c37586890e6a136431f467b9e7204fa31fcb77027e16f437786dd031a0d9c8dd86351e9220fa2e0c6570cf511e600e81d50dde1b741b382150fd504fe3fa8367027e01bc078413f8f0e04fa16dc2130b8104fe5a18a0305b6023409f847915c20b1458d42db85b62cc21b1c06500d200a216dcb4305b6023450142db81fe00741b1836708f22b2c58d813f0e7618fc588826704ee0b6c4d74999a51e09ba4b5d0071f1925a62728abc8943083479242dd85ba266c2508ed892c727dc4be829511d9258634b8c1f16c9251e253823909563b8a48cceb51dae0fdc619490f81762462363c6c719d923364128070898f1c4c263438b96e20e2a41ccec507ee3124333cec507de3a542f5c6670bd62e340ca8037059a387c08a810d0e2a42e41678e5a8e7f026c95f809e8dc712d488746679d8a0fcc77645eb8bd63b141f78e948cbb15542a687628bd73b142f583e91da917ae0bf8d348bc70f3c25a8aeb0cce108c37184250bd626622b6c3030bc5052e1fd814a8a43004462f4445827e15b21b0c0f71a9d0b7e1bc883884f302bc80c405b80b62332126c1f30b3a06ec2c88cf703d9034e0698bfc847f08fc22241e58a863a6a0bdc65d0d11))) (q (q (ReplayFast.packedGroup 6 0x28631b8d0e81331844322842708d2185431092c7092100160d580a11b5a04ac36a934f0132020c00280e30c0d00160029303014202cc91590290a8e0f3c26286971ab202de11c853b1dc50266050812b0a8e36b436a8513269e0014915845f0e1602cc0d5884b14460c2404c80d10b463e343df40a1814200140d5837501fa02dc0b08585235a1b5c3d440b7800a0dd4432816b016e020c1ee416b86ea03f433184d90166000a05bc37501fa02cc05b80a106920014981816b076a20b40338473221a1a5a1dac375014206ac07583b482d70dd405081ab093205ac1dac1671fb24bb42c2416b800a0dd407e80b3016e02841a4882d00ce11cc8d6816b076911ce3d483cd05d2197c56b43b582d22ec21bac0a1000a4c0c1da855102ce05a41ba85bb00d6172c49790390db217bc80e859317da1c746b98473123117be5d8802701064a922e5d10f1b1d16ee1ba83b50aa202dc050816702ae02cc1a481ab109629d4308802715fa16ec3438f1f14f916ee1da80050142059c0b4864686eb0ed42a88374876b00148d6845f23e602cc98183b5205216ec7718d590d660fe442d84e11d824cb455683d5152516ee29d8d58876b00148d6837501d60f3c2624375800a02cc98186968143001403780a1000a019c1ba80b702261baa050c00500ce0dd405b9303002641140d68afd0d2e009c5ea890d0ec602821bac375032a02dc1da826a88e716ec47e43b5800a02dc1ba80950026025c033869f10da18bc128855100de411498183b5043e09f411190d108e605ac7ad8849125e0a8c679869707f216ee27088f688e716fc68a847306121d8c7ac8a9f0d2d0ed6002806f26061aca1bac273016d0cbe009884504422a8a0b5c5470aa200141e7872d0dae40e205bc00501664c0c68740b380de001202ed0a1024e18e2002c05d1566017405b902906a6001402e80b702260ed42a880b320520cd45ea8cce816f0174002810d076a154405981ab0bf60f2492c8ab31a1e01a41088913183202d440890f7152101761da8375007a06ac02e826904da0cbc002810d076a05841ba81ab00ba09a42a380b30f1a00340b5903f0e1a405c05b416b97221acc05a816a865f0dd401e81ab076a017419743758356001408983b500ba09a460780710de6015c0ab837509372cfc2c9873515de09ba1bac3b5035601743798157065f09a4139431f83461bba134c03902aa1bca02ec005021a0ed42a880b3060e21ac02e903f016a03c4576934306f613b47454191964e09b202ec3b5000a043443580650426151c059805d02d20644554826c8323216c1368281030605ae2348bb080bb0014086886b00ca004c0348897076a15441808213022602cc0d5816b0bda09ac140821f00ba060e386863480bb11a43538ccd14f6182c4004005876a06ac009805d0332014c3a38117002a2aa40b2816704de0012030c07104d2004c8e68b73065e2132002c061035601740cc81170026014c443887d076a059c2a381830aa246940b280b32052064419a80048323017402981ab0332045c0748071076a059c00980150e8e2aa40c980b3221217bc35183750dbe192c5b985bf0d1901861da85511375017602e81ab076a16ec3cb81170a8e15440c18611016601840c885a11a9a14643218435004e284a0c8c06115663062030c3b50b7601840d58797022e03dc009802900ba064403e920b201248920c8c05d076a064402e83b50a8e216c0308013035616ec3cb81170ce602cc5484061876a01742a380b3001e00e41ee8061176206462be901708d101861da85bb0f2e06ac08b8547007a01a40c180fb0aa2184405992c516ca168453a819080bb0ed42a38183207e01740348c0d0d65017681f81ab076a16ec3cb85470aa2060c30880b300c240e430d86d9172210c402e8d4c80c30ed42dd8061083201c215fcc81077232220c8c7b51196126c15f885d18e101861da81ab0b761e5c08b80f7002600a481f8061012a01f45434061876a15f40d585bb0f2e045c0c881830a8e40a400990a10c1210742e58061063e19ca304c0b3076a16ec3cb85470aa2060c0d58611004e045c07d8a0117ae343407845bb8026003400b80f902b622921dac0b30356004c2c291f30dae18241da800d002e019402b85bb114a204c0a68f1f122d0ed60d585830c121d1c2c286d90daa40a40098a150f2e045c1f380fb01ee3f6c01c87bb005210cc04a807d22e216741da4797802603a408489008e8f06ac009819900a602bc69646098356160c8d680b30272004c08986090326014c057842102da00e453c83c9005207dc1098237017e1d3c6818c83006643a43a38f57128e0382304c10d022646b40d5858323e630d40598957024a04ac304841d1e2a2e448a185930b46131459f850310d627e43cb8ad490d7004c034806512011e5e3cb852504d5182608691ad0356161436c858308662ad40348002816706ac857803f155615448868f7d0132160c36c810d156a182403280b30e7610ca304c1ab215e154455584bf007e44342c18099021a2ad48a18609227206040098901084202d4435889510152ad6009842500b22402555c0eb1a8d2a8e43681a089bf280427684de8307151c2a88013035603f441680e301d2060c02987e7074e45942ce866325cd026600981ab0aa244347be80eb0e62026436c81170072) (ReplayFast.packedGroup 6 0x3fc05090751381028607f89c5138e080446281a910861f4c40184eb12a2028421a84ab0ec249cc375853d136619442ef89bd01f61ea44db4201814210d407f89c5138e254446286f70cfa00144e081a914aa11dc3e987690dde26044d98201137a206c0ff42019562080489646ef81fe231400289c10352028421a84ab0006437455b467d81fe23144e389bb014210d468789210c9e1bbc4e084630f0e26e44df808f06ef02a433e83768ddf028421a80ff1242271c32789c50dee23144a88d0f0dde26dc2ef88cf071a12ac9328ab10ca248fa377c0ff08c22a044dc46eb89d6259a35dc45720d11ade37d8b2c8d47266c5ed44af830e12ba1abc35711cd1a3645e81ec8ce7004c07e8faf022e01643c687ae8baf0d3469843c3871e175c1e1466986be289a331ce5d07de390224dd17900aa126a28ec51d10691986384863524ea27743308097012a1c2431a86132106004c331844d00ce043448046638e1200142ac4661a29649d44ac90a48cbb119c322c78d000a1a2a31dc9330d15182e5f183bf17d5138e029843283e303c430584e303e118861aa8b3b06b5186e087893c8c1707c42738a608b4b222c09b459f855206c2268c1950981130e64a8cdc893f02b404f449b80a61492242c42108990d36166811e8297052c4e74343a00e03c2155c94f12f50a4e68786b3043e09aa123c91b04570cdc4b24229803e0aac11a41f1949e4a8c52941b3836607c2028c27500a2220a0fec1fd22a5074e4ae8fdb10d5057e587832510d5055602b890082a3257443540ad815a05440aa834f00d21c9c0a8834f0d86091c13791e30ae905460a8848518310546056815103a6057c11484f101c603a460f884503c21e5a114c1d321ce057a0e9c1ab02a202b41a780690b4a42dc41f415f82a20554056801323b6057c1438ef903c2252a0afc0ad02aa05440af86c303563f143d38343052613c42c985a303a608a43988497042a3c6c31d4229815a05540a8815f0d860d0c27881ab052608ac11484c3093e333a114c013008a22920afc1ab02a2004c094908f069a08a40af816f1df6221a1a1c14f01c603a442286e882bf1a6c8e041518686427c1a1849b085e05440af855502aa40a49498cb715fa2ec402187ad0aa6211496c8ef8893715348f18165a00e216a0a8c54d015a06ac034849b02ca05440718607107e2114197861f10b6022a24dc0ad02aa01a40af869e868702b40af806f1b3e3f0a0afc0ad2052057c037818d05361adc35c854d2052119c80390d11a1a3034268849a82bf1ae40b4834d069e15542a68f772196216c0af8afd1761057e81481671af2055681481130c16057c1a7834d0686167c30d90cb02aa1ae435b929305a61f648f7415582aa044c27880ac8c37167c1a180ad20522474235459f8686057c1a78c1889e345340d5816d032621aa1a1c15f069e12120afc15502260c94587886b015905560aa834d02be0d3c05687ad06020aca0afc15f02aa0d3c30d860b022640a407f8c19016a0d0c95d415f82aa054c4ab41558d8605544ab86c302be008c689860b0b3e044c05690290d4e19741e484f100de092c151461b8e0a367c95486348c17084c056460988d62a422cfc307015912ae56d86611826254224dc27d02c21aea0f9c05f03e502b605684279a1e369c5a042518c7a004c4ae8fdb00722402056c34f1b3e02b435980e901c621141a792d90b3e03e444640ad884e3e141a7802325b2344c36181ab1fde367c009902923b20c2424d809704d2019c01480ad04a20c2417086a684a307fc5ec819d054502b60868251035609a40cf908f1a5e3d442ca859112b62aec05680031039126e0d58fef181e42841398639239a126a213c34f25b206ac7f78427161e303c88d827304de3d4401e859311362812253c0fb120108e611c84a7128e12ac65145ef874e0e92191c1d9064517a60cb86a68b972a7454745bb80260f3401c886d0d16001455a846688f717a436b86d508f5091620e80590489159e1df85b306f91426284857d0ad1158e5738855000a10842334561819a485a2a3c4b91a8d128e25a90ae86af25dc14a89f0848b119c284857d0cd107f65c981fd0ac609145af841d06ae159c2b08423079a2e3c535862b030629b2122c1fd048a2c042b183ef1e6a2d121abcb8f06ae2d141df8b7886af0914580817f0ac507f61228b010ac62d3c0fe8b8f076605fc5a241fd86ae1c4c3f081fd160e17245c785b103fe3db20fec2451602158c107805710922d140fe840915a507f60ca811f03fa1dfc3898357a2ea2e3a0fec0350b6e158c1be83ef080a12642518b5f170a07f45b74245848a2b4c1ab840916890d5e1228ad30ac62e3c2a38b5f07022d3c7b587410e260d5c8ba4547848a0fdc56942458b762d140ca8037059e2cd42a38b5f048a0fcc5c242458b762d1401c8563048a443c0ca83cf006e0b3c59a8547237616445c785e321722de48b8878d169e07dc315892a8a8f00e494c854715cd16ee1f78b5f00fe10145c290b91ed22cd42c2c2cf023d091611b824524662c522a3c563171e0e045a7823704ce058c580811f0c56081c1f1835787722de20ecc1d906ad14ee89e827a88e71a4450b4427832a025c34f43b580d6019c44388a486eb338c5d9840319d105ae66e840919d1034608f8c511ca502ce1598b4b0569)) (q (ReplayFast.packedGroup 6 0x1eac6128403188904be16f827f197a04bc25a8ffc825f0c1416f827f2452476432f83890e0605cc2d4802b0e5e123c857910f174616041e5910f025e007c056901d2526164c3539107092a08c222dcbc5005a3162200cc53005a2efa1e3cc57005a2f0a1dbcbb9005a313a062c033005e2e9c5cc8ba517362ea40628b9e84ff2e845db802d1899021e04381a084bb028412e83071b01097612480ff118a06a44e1845d01420c044d9876109de01bc463424981fe2702076c01301da2214072825c84831bf44e141ad81fe271a09ec6f725a61ac2068c6010df204f44d586310d9a034209ec6d10d9e366458140d19f461aba010c13d022604f478b802101a206b41e7863710a63334949910d033603fc13f41ad827a3c5c01080d1035a090431b8ccd221a03fc0cd845a848306b4068813d1e2e0084234818315be066c16941ad827a3c5c010843908ce333209ec68701a206b41e7813d0976008455381950c6e23f472388fd049106b60c080d1027a008455384b9007e0c0c0d6801700b2015c5508889141a26444cf8987071e38da0d6c0d1027a2a9c25d84b9007e01c4361830301d601940f6888512761114288827104820f1c456413d827a1e0c30e413d83021872057c7830301008601083cf0c6e0f2c03791070d650086068803f0606135c0c0916b0b26165401080e505de1ba40898993026204d442783e109c50086010916b035a1b0c2ca81810c3a0454086813d0f1a02bc0c7830112ae09c40988a5c827b45ac0c0861d035a034425f859309ae04f401f8303076e138c01480d70d4d0ede08a803f08421cec1f0895700ca228a010c1ad22d6164c0c084d701a20c0c0ca861d097e0454086871506ce0edc4ae835f004106b60d6916b0302034425d861d027a164c08a810d146a10020d6c18101a212ec01f861d027a1b8c26b83030ac619f427185e30346086435090a5013606b40f882a289af187c09e841f0db2034401f84d700e204fc7ef855122f2100672e8c0107ee390209ec03f027a100437386d90dc2187c91484dd0a1e02e4038450f802e014c4648a2710aa143a26ec0d1027a10047aa85bd0c3e1b64373803f0972187426b807112b2277433488c889af48a405c4401827a4a04068916b0b2618dc20084d7007e0c0c1f988770dae06040ca926f11de333226bc42b1f0e0d7c5734401a2d6164c9408303096a12e41db842b0c2e2b9a1dbc03f00b2499c1f9413d830218dc1db8e4904e603fc09e43b7a2d6034401f84010976187425a85950b2616440d7926f021a1b5c36a86d909ae35b48b88301220e09cc38f83b6880313742008e5508062fea200c3ff08022ffa26ece4704932fdc72141ed80ca1d8a068c1ed032a42bc068915b0d0e2a9c2de83cb079e137411b8241049214b454b864311f9137685780d122b61a1c55385bd079e214c31b827313c107b657e861d01a3044c78b80d11442137485783cf023e214c31b806f132e037448f40d189ba3c5c0688305215e0f3c02b8211022607b43468bdb21060b4413980ff158513760688305007e137402b8113167a0c442c88ef689bb3c5c51080d1215e0f3c49783cb10a618dc03781131346265c0c282a309ba2672068cf17215e0f2c1e7811300de1f6432186a70ca6034434b47d9a15e01bc0898f1707961a9c1518827033a472451047bf860e1a723dbc3071171138e02c84e28f670c0c26d803911491eb608f8b81161a0efc51e478b85de0eaa3c1c06f03a11da61df8ad12176159a3b1c87d11091cd607d89528e67019c035884e8e63023c04889208d8b23bc6c344f99afa1b1449a42cb9c2a2d343db83c11bd106ee165811e828306ec02b8849041e030c0ca89d7079e151c01f83850d0e11d470a8aab021e221449d887d04da14440a084f908de44fc42c44f9836a0d041ad873317c105060a08e011c32383427c89da8e5b2f6c77e450988be1422083c107206901460288ef888f7150c23d4727812a025c0ca88a48e3b09cc05046ef869a030a2f7c4250bdd1a062018c48836706cc0ff445b88b6231a2f4c01310462bec8bc450f8a1e480c94e45998d0206846ce85ec8af3184c6b6431b8ad20c6c3c5449b8bd218721f9d16b0b2245c21b7c8bf13050c5e45b8d6f11d50b46022873e8013070476b8c331daa4af4315883b08163b44619802f0382302c76a8b550e861c5c31b8ed70b720c5c23a82d10012207a168ced5130a0b442c58d6b0422361a18bc3ad07962c2c74f40099dae30cc3d987411d9a0ee474f869d042235ac0048d9b062e044c08f4317858e06c41678e49062e2f3c48c425d831e0b8a06cc01101b20d844278354837300e401e827282ff00f40dc810f10fa223a067c7970621030e061817f0c39030e71080c31c3600fc1f98e03221e46ec2c98599146e3e347c3807f15ce126c3dd8421114621b40d580cf219d030e1e7811f030233ac0198e1f1c42443c01f8e15093212d470780c30e7a09745f785630cfa380c6fc82cf09920ee46ee8ac906de36143a0857884bb38540c08ceb04ba1ecc3a087130e3a0fdc377471d9c3e0ee426485c50732013442481f70c560f8a377ce03070237e2375c3cd048919f68dd8591221e0f3c3c191710bc612fa255c8931319079e00985910b36079a213c06f0143109c68780a10e12405c962420186f64bf2050cd0f258a) (q (ReplayFast.packedGroup 6 0x22448138a0683af0014124405d80c20172071c0ad000a038c52280610356405441a802117a9038e00281ab00c240540b88555106a42840958a571432049c28c8325161e136c31c82f710d628ac4bb825100da038c0eb425194c61a4c5308a951f82177c40a881710061e5433c914113be194452784711f5d075e030802109b606ac03681ff06e612843d6415b800a239c199815b033b02b4531416380c209440b8415b81fe1aa44e080050e62027c1ad8c0082b3029407a832482ab007c6a9414f89ca44747fd896881d722dc0eb88d281d324343318e2e81c71b6c53a4061874603ac0ac815500c2038c07481ab04da09cc0a7829d0c0d03ae075815507460536135816304d903ae0aa83a301c603a40d580eb065e05340a7827281d7056c22080eb01d206ac1618163096240742c981ff140a08d4085806101d600140d5818f01f603f4343819c8963110464e42c3888246340ad8155074603ac00284b1012a2ca435580ad0b26168c6548b5b1e0e147416144b187460554139429d865e063c07d829c82b705541d180e301d63ef43b5415588820e8c03080e301d603a400281ab1e7e06542c88593022605540ad80fb23ca03f434381ff033b06740b3cf1f1c290556220806115b2044c0aa8fff032a074448b86871e3d055607480611e7e1644071801323ca20340aa415b82ce056c1378845140911061d18349088206541374441874604a407181ab044a181a1d9d0e310250e8e0508061822610640304335835223aa030c0eb015a038c07480050356004c037806502120654443879709f6063c04187e7066a0e8c86e824b076603fc030923d1d4501860098897021201840b38c310ff10ece03780650026042427d80f0866b042406d8335074e11c407883b31c2a105e526844087674a1c500888109d22d8489787d30f62330429884b0866b092c8d18e1504aa4a1c500888116c206a420b85311d463b9c1d984b2813b0efc70a40798086027403c8013013e18f491980ad01fe4a643308f3918c2144492c8b1702d2442419a8dd48a23129c8d5450f8f9a38520cfc19f1f5113760dd8da089af16b498d43f387960fca25bc4b70ac1061e0c98186804b009429041e78602079a181ccf908dd028e18180a286570114195400b8b92002a264c303114d12e63e68dec8437081c10d43c983160f22190c86f11a90c6e2e88c3e830f061c19041bd837a24ea175c87905d60c6a24ec11f03620b0453e4495a20e3c945bd448f97de1f345e340938e62234404988b288b714d4980442d8df61d720cfc267033e467a1e3c70d221e212402a8fe509763f7a1a8d2d520710d0e1a980ad06a1041e300881880fb2b9c03e868b00f601e44ab86671c3901f61a183ad078e16d41cf81f70382027c3458195046e01f403c807b12ae047c5eb82cb1c2a43a41df87411bc2360c3a9807704ea108c10a8b5922f6041c4168b89162e11bc844827a8803104424543438d1601ec03c89570d1601e403e83c7073e12940378343201203c21a1c34308d10f1e22d8401085a1a2c03c807b078e1a2c03d807912ae125404f8195091e047a24ac3cb07e627740ca882d018618dc4778e0a88b70704345819500f201ec4ab80c31c2a0f0440f442d93ba3882200c68b00f201ec4ab8e02878f06544ab80c2873f027c3458ae713ba08dc03c878d075a0edc1e7869d085a0f1c019840108b60e7c7008def1bf6081c5a4439f8d3a08dc0e0848f1c1237dc59b839f07c5123e11b820725360fa41f18df088b717ac70e43c78d1601e403d86e9023d0ede04f868b0f1a01e403d86e913ba0f1c1db44118b8638521dbc237076d0f1e4ee868b08021e3403c807b0dd20f1a200c68b00f201ec374834c878f0eb404f823715ce047c0018667040e18ac1f18def07de377a1dbc34d075a07046f58e15023e12a459b848a873316cc3b4435d86ba30521cbc9e305f627d2173c2e704fa06821cacbdd0b462d4a16fc49521ee4ae213fc24d050909668d58e1484670ccc47a42318ef63852097c0731d2d03163e68e0a810f197c009912500b200a2016c26d014100ae384903f0ab1001e3f38029010e3d02000c68705be09fc000866f000e00ac1d683cf07962e8c062802d046200bc5d28ba9173e2eac45584c9025d08c600083c70802116c1db84c90b6204be31485c5158a0e62016c0c5000e0b7c13f802b07960f3c5d1866f006600b41e3840108b60edc45584c9093a18a41ca40c5974e00cc5bf402b805604bc2d4846880570b7c13f90af0056004c3db87e7025e001c2d482df04fe0c1424c84bf237611bc2c885950afe1a0c2a7922f167a09643f180c5076e0f1c200845b16fe0ee4264874a825f16a40158ba30e5a48a41838d6c800f0b7c13f87bf000d00de1a0835b0041001e0c282df04fe48a465e85a9000e15a4385803701bf0f3c23740378e160b7c13f9229060a05cc2d48001005619bc5d1812f002600dc2088d330f6e0eb468892ad184a17141cb89a90c522b1201bc23301be00da003c2df04fe48a436b82310e5e123c18281730b5219bc3db83ad05be09fc015901d0b5e2e8c68892ad184a171431485e10fc21c4c00384110db9123e1e787b684630b7c13f85a9096a04bc1e791f308dd04be16f827f096a4a345d1812f24520c140b985a90056004c9498d3308620354241818b02da) (ReplayFast.packedGroup 6 0xfc40398ed71d8e04bc43e898d090a05fa03bc00b030101d60058ee91de20efc0c08e96809f002c8e68d7b1dd23bc42e381ff007a000c038804f02263aa4026801900a62cfc78b8957023e04bc1dc859524be00d42b3897f0efe131c283404f9de23884101823e8017082469b800b032a312c0278e971e2e0f3c91b86871dae365c3f8890e809f082469b800b022638840ca8c4b00620de4778820b00ea3b5c1e68ee9246e08fc7548641041e17143f08d7b0e9a0e640278575080e46a43c48eef0506368a03ac00b032a0ff46254073842638841cc8ef08017082469b806f0016074474b400b801601bc7788e21041608fa005c11f006a082469b92591de23ba403985670efe1c4c3a68077001606c47788d7b0b8e019c03782091a6e00f41d685ad00063aa4027882b024646a476f82d7172a368a005c0771af6082469b9259023e00d403780c1121a3974133823d03fe312c6d1800300ea002c7544077841234dc774811f006a3bc403985670efe1d4c59f859324b208dc08a810d007a196c28b82750362243472e823d200e368c03b8ec70fbe0f7a104c2091c42044c08f8033075a3bc41288e9707960f3c754821b1dad094677882091c42044c1d680731805082617b806f1de2082411f421b8b8a086a11fd23703af1a1c4bd419d8b7224c2062c0c51a3d05de26e8c96820f0694047810682b7063405c411998ce32fc71f83e51c5902f605e80ad01c503a6030908081c725f429a8977000a02f648d80bd0a8225f205ec0e3017a25da071c5191fc502f629b891a810f045c033876280bf001412480ad000a038c4bb808714c2018453180bd00be0c041098a07112228641a486a680bf004c393805e817b001453180e312ee004c02f8039012a018415380bd0602229205ec00501c625dc009805f00720254436886b014a239c0378a2b089e0194685808714c2023450388810cae02f458192730bb2139c20b8a5f149e095c01285bb22bd02f640487ff0e421d9405e81772421038e0fb80e30141039e009886d00ce113448040e381c618dc02f81f701ce2a140ff40e781c607dc0ff8c61000a118451c80ad14c6004c02f8095012e21b404380610356019c4248897114a17b418482e101d205a47e881190c4a039c11c8a448233272c6418d0314ae14a416383d51b8503a60d58013112e17b4480827d00c2166433d80e90361038e00280f8810f001408c8a5f010e2eec4bb408783ae021c03083070356038a08cc66100bd03e65dd8a5e810f017c33080050666021c52b82b11432297c0ad8771101e03e41a7875f14c503e6158811881c73fbc3d9408782560ac403081ab000a021c19988350a9a05ba043c0e306be0674037808701f106760028a4500be28ac82e837b1c5d03e60028061035625dc07c806d140d03e617c8ddc810f00141588a1900c204ac0d580e302de153453186910a32017c04387670fda3ec43308a5e81c700141588a1900be05a40718305140e0aa407c4119815a0d4a07cc30517f206c2071c2b101c6017a043c2b100be06ac00282f7060a281c3b68a4f01fa17c438a8039010d038e03081ab0026045c07b80f91a161eec3d3835280bf0014071833302321f2c3bc805f0562286414b815b9f024384153900b140d017e02f806107ce001453081190f86203c07183330a32056c5318fc10d220e8a0adc0e3069e056a08cc005033a00141288a450232146411f82b114320a7414bca570562094403081ab0026047c14b82c1036201b47b782b314ea0ad4059801f0b3a168c2ca848d07be0fb441d429d8ff6277c5278471248d0a5e03080050562286402f8251148a0a5c50382a9036205cc05987b4852f0184206423f800a017c07180610356298407f89c106920a7450c4119800a094452286a900be01840d5816d25de13c408c812914ae08fc239897709fe28643fd8471149e491c53082ff1c35017e0028251148a038c1998061035602b4531805f02da4bbc0948a57047e11cc50c8297060a29847e088170f2a277c23882dc80bf00140568a6301c6017c183830114c2281c44883a280bf00141288a45015a298c03080e302ae14640d582c3065e0c1407d84410942017c1a982e7148a09b457e87570ae90b9e173835680bf017c1a48ac7031e0b9c89044a194c20bdc199912b17ce40143288589027a181434889c106922862220c0e308820d240504441865e02b4002830514c22a54071851904a2291453182f7066628647b786911f8220544018cd3200a23e2197c00504a229140308a0706120ac450c82a9036205cc05980268587001405682510aad0a5e50388610b3d094605680050aee295c16182f701c60ccc531829714560cbc5038305060225dc050834904a22862197c00501c60b0c531857714ae0ccc19783a394320d24124432f85ee0184002889115e643845308a4f0eee03f49238fb50f2a11c43df86c913bd0a5e0028a630aee295c16182f701c601840d58013065e0d2450c83a314c201b41838a0712ee2bcc527924724ba01ac3239145052d0e8e00280e306922864348806100ce0b0c199801300d6191c3f485190a963f0452b8817101e1e543b889df0ffa3e042388a39054e0a42197c0051382298c47380910c0a312a128c52904a10b0e03083e7000a038c2aa81d706922864343800514c601840d58a61053b))))) (q (q (q (ReplayFast.packedGroup 6 0x385495180fd149a237437288c719f603c4009821f03aa0c2c032801b002a2d1a08ec33701b209540208a2f118e33ec0788013000a06bc496811d217a3854152875502aa20b2152c01310f63c84938411d800a09544fe8a0f17d21294154811b1462013415d4041945a0cdc51786fd01b227f446e88c719f603c40208a311122283c10f90bd134226bc136892d1782023408e8a2905be05cc46185a305490cde20c8cfa84bf046c19b89ac81b333ec46380f10026036412f41d5a1e2214206cc30119f50136868900703aa085c8f6860e80830c1c0568467118e03c406c8041038a08340c088930b4e434404d8469068d010606c804d015a119c46380f1008211a4237801d0f8e4402020c0ad16fa119c46380f108360c0415980ad00824ae4179c8ef23dd013606c846701e20bcc95c804c85e72474234404d91de013206cc467145e0364297846f0d89097e0ef92b501f6169c0e382f281b3119c07890af04be036412a8469217e4ad42a98a9084bf42bc2338a25015a231c0788013096212cc5be917900d220fc014861f08d2097a259cb19072611a423782450a8a3432258c91716fa3bd482e8a0888cf26dc07890830c6e1afc2588b6708cd12c607890830d7e28ac07886152112420c89e8c610c6e10d425984ad096235f44fe8a2f25461d82259ca31094a283a258d049043e064c0cc830b208d12964fe8891145d1286356817d23a912361258e148883349469544179dce174474a440d886a1cb2203c8751a310ff611c869687eb0f6c1ee85931a410fc63008a68848309044e243ed803204041d343e790724a821eac845112e0682161ce8107460f5416181131b0d0b0e313897b04220f9c1d6862712f6012405780570212043c16181df07da031486f81bf0e2a2cea1f6c04905a603b41c242c38c6e0b0a1f3c11303ae044c3438ed50c6e002c315806f15110f561d18e81015e044c1ea43e5897601d21eac6871b0e08544bd43b38ad60c1443043a39d022ce495e43998c9a47ba1bdc055186e0ae21b3c03b037d0cbe14286b285ab21a431f82d485f30d54434837283f30d540fc42e793ca31fc50d42df843e2b1a161c6871b0e4d0a160c029031e2a0a15dc469257106d6087803b0226004c43e8421111d059e089803b021e042445c807100ae018498382bb0d0e02841a581b50766059a0dac1b500e2015c7f0834b026e006c0ff87a08577043c45c8061260e06d401d8fe102261b0c25d846f11de1a1c6c38371145d04de45c86f30f1a04da118cf1f061208c20cec19d1d010a9e3ad85d110150a965be82b6853b38bc14bc90d03610a0e4cc826a84ef17f430c416b82d62eca12fc4a500fe2c6212bc9490a0213bc273825e84a34adc9a1853d268d08fe48d82951161052e9498f8d029508d67b78be6803b06bc00e421b8696421a105c18f04d9055607e806901760554066812310ae3eba104ca6f02e5080e030883683f321a4010419d8ba23b320cbc63303fd057e030815e81b329c45b38254811306040098113021a04548b5803f215e18dc89e8c610b262b7c23384f306ce1c347ef818324ae1b8c0448065006e27541398b5301b200a2044c18105a6119c0d780050f1a22e432e803f221e1bcc3c385a481030204044843282ff064c83c4123985a1bb407780cd0bdd03ce03084f081c32cfc1828591167903062af8763268102ee030930681271c242ac4077a0921aca03ac03b00e701848df40558b460ab411a404f92b243f2026c0091a3d00ce45a897a806318ac017c0ff1385002e77880311dd2002c01783bf07820ee474b8ed71d521a7402c8419009a188c2ec80330422044c0868301268630943c881730bdd00ce0178ef11dd20ee475483c11dae0efc74b83811d8e00c40198c4b0016013c23a83f51ddd013e3778d36809b00cc6258ef11dd200bc1dc8ea907823b5c1df8e9707023b1c34e84190846016401f8031001601340279237042a2d648cc80fd156a024c04783f504da42bc4a68eef037a3f94844853a809f3ba41dc8ea9077e3a5c02c869d07823b5c00980311a6e002c089810d022a0c0408f82c7036205cc2f7895705b629d2026c03318963bc4774802f07723aa41e08ed7077e3a5c1c08ec70846016434e803f006234dc7b587450eb2081c00582a507ea09d41c38711215e3bbc7b984bb096a109408f8cfd1f5e0b1c10a86d7036204540cb402f8066312c005802f1dae18dc3f880bb11e100be0198c4b1de2002c01785c70b8a35ec7548b592332000c2128211246e1a1c479808f01fa21ac496402f806234dc0198c4b1de23dac3a18717040e067401780ff001630142f292370c4633ec08a810d118e09b40c7821101e243442d3846d000a0b7c5f84033806234dc005804f150a35ec0fc823f006234dc005804f150a35ec01c807100a6015402680031d520454089811f058e06c40ce803303f2172407f80f321d209d413b87411b461d3444c82ba809f004c01c80ff006234dc774800b03ee01940278113021a045408f87151de2067401990e900521d2405f872b0f0a01cc2b380e11d2e04e41b3407389324174097404f80ca00c469b8e21069a00e422281bf0f9900c600580ff009e084c71092370d0e01d44e880311896065413381bb1cb900c600591cd1af63ba4027821300ee3a5c343923700ea23cc03280310176) (ReplayFast.packedGroup 6 0x4fc84492cf18c200940348065001a157c2ad8187114609e44368029110a08bc1eb8a990efa0604310819a804b02cc3168093259e00cc8448025206a18dc86881f107e602cc967841d0126077470a81d9011a22049438313072d009605992cf004a107431b402580d2019400680b3002600942af855b1146417c36f9050804b02cc96783a10066024c316806901fe004c0248181070a1e2c7a0802502820852012c385030244f49b48025107e46aa024c03301262c5c3fc8195031500ce05992cf012618b407f800d002603ec38c871b1712083c8448637084a10740e4836300660124374827b00da030c58b406d8c5a1c64844800d01664b3c31b841d0e3631841078013084a07241b180ff01262e24019804920a21eac07d827b0dd2175a024c07b010a09b2019c0fb013e0d6c01981330262156c19d80210ff100ce04f86e904f60132006c00d00de024c016c0b3001a01bc0168033036e18dc00980ff23564b3c034806500de018455a8425083a03dc07e886d1a1640d434f8d6704c20852019c00d00de02cc967802d001a01a4032806f0356018405980130c26024c01990890756045c45280490d3e03cc25384330b4227341ec83330a3222049438cc1035207c423990da806700b4006806f01fe06ac0308093204e46aa016c637006600340328061002601a401687e901861bac1c94033801a018403780c301b100b6006806100d2004c643800d00de024c07f8065016638540368858801b06ac0068061022e1684050400d8c6e075403080c3016200cc3c681d500c2004c016800d114900b62ff8071072600f45e7802c816302cc01992cf01261e340ea81ab00ae2a146b2839316321084338812b0aee287c2464033806618cc033801300d6225c0d5806107560ed408b884b23ca455479288070c6e0f3c2cd920b124615d2019c01303aa38540db8687016202cc05681ff0065075654681ab00c2409c78f41b78356018481340b180c2019c0584199a1a24b3a0c5c4c504722802040c0b3259e184c31b801300ca02040ca81b508661fe43c590ae810344f4849806901664b3c3098013075610cc0798081070a062a040c0b3259e184c1d58433002601a40798ae7227a424c0c5818104da02045c884bf09060d8a079c0f3043222920c5c0b3259e184c844809315ce2b544c4801b07720efc12b8e64830f02cc967861304321a2c0ca803902ab004c452413b8076186a049c0930167190c38680b3078e405c23281810c6a08540d78ca5264211d408b40b38e1a02cc89e8635232e3b22059c465000a04ec231865d02aa1c3489e8635232e18cc409801b01660c5a0b0c069035e0194447415588ca1c3431a842301b104ee23281af08c61ce48d185cf0ce5047678f8bd6821708340db40f180c21ca206fc06125dd03665eb801a816f01bc00d40b39252023c1ae40b187562852036c013013e0f2450a404d86da04ea024c747142900463438113009200048f9846f0d0e0c1c35980490d0e0c1c0e88011201622f420691ee80931a1c18381d10002012431782d10e39012601f86870092019c18381d10002004c02687e9120a2fc47f991d917e1013602482650d0e0c1c4ac810d007e0f3c0338011000247cc0098a5b03c62404914890503a202d4143929307310126343800123e60972008c6870022032c024800123e6004c1828f2317f20acc2d1804d08d61f9c914856b060604c41f0404d80220124065806101de0c1c0e88305000247cc1bc8013009a0ecc16182ef25250136085806114b63c8c2d180cb056601340c78187037e15ac0588b3b25b9013613880a0802300040368687060e05cc25f82dd0d2d00063438307000200440c580b680230004343804d060a230408a868680031a1c1838305009a16a406c82b1015a037c1a9823707ca07440b48001056a16740d582b3024a07cc32585950b46004453a8bdb06f219bc05983870bee0eb491483cb17da10ac94983a31daa35746028d1e81bf0134343830501b20ac415a864b0b2a168c15981ab14ea2f6c2d483e5060e07441928f551dee17dc91483cb17da10ac6c840d9809a1a1c18381d1060a03641c482b5056e2df459d80a081b32f6c2ad8687060a01342d4830703a2090c94e82330c42214c139802e809b48a48a58687060e013408980d9022a1cea06cc687060e013491480df035e02dc1e787bf184d02de0c983cf007e1bca026c687060e07441bc804d058647ba026c04d17b648a434380130c4e4a4c6b9838b0f7e10c401f8290809b11d4343830717b607441794041922209b411291848037006c2338867003603c430a8467014220942ff908917e203c4020801b08ce028430a88250bfe09b4466803f037225b426b827d04464224518810d0f1a044c0268161016e2892020c01b01e2119c050801300823d3c7bf81990162085c10f80d903fe005418a40d981e241c400d404d82c215dc65640418036119c02688b90081013600d907501e10106078801b08ce028431b84350c2a4224841801312da23745178a31145601044fe8b8703d200ec3fa83ab125a41248278a0e80830b5c17e8f251c2a4a8c89e90928037237408e86e514560cdc06c8255008228bc4fe80f11c2a2934951847d0036283c15a84a5055228c46d280ad08da24b45f4811b0099006e19b8a2f023a28ac02080d904aa)) (q (ReplayFast.packedGroup 6 0x436203dc0e10d660c244bd833301420d2c4b2811b00f60d5c3ed8b65198e25cc0a2908923b615244ba407b80f603844bd903f2606331c297801b12e62d9427388b701120802070c5a90d6616a40bc868703d20384050814b044616fc030823d0262095c0568d59049e05340ab825504fa255a12ac07902964344304414d97aa095469d414b814205340c8823c81c31a1c914814b01c20a1a0a5c5a90d0e07a40568d5904ae093c050814b01c207fa12bc1e9014232f4256424fa6e20ce44b282a111b507a60bc80a1049e32f491482570e061bc4481822304c207a212bd229197a093c12b868701422fc41aa826120920a1c0c9810b1649093e050868704ae09bc10f85a904e632f41278bb501c207fc071425793ba1a1a12ac293100908f626283fc847310ec46f41798d0e16a408a801080330acc15a801922b9057653a82810fc9054e47182a114a1052e13080e392f2396c3158e5c819b01f426140a5813e066c03cc9dd000a029407192cf13ba054c03c80b512ad01e64ee80e30cc2052c21a80a501fe02b419982f700f20db45f98249138e2954972407993ba038c330814b014a01e4967913d02d201841a48097012a02c42928421084a03340f8832320ba12fc7b7880a814b01bc0a580e308c20f3489e84350cc22774056815302d201840ae808d1fa2028413280950612212c84980a5079e113480b8f7f0dea0b840f58239101623fc3e28a450a6a1ab20a5c63701c7052c4ee80a10d66099480380ad1fa205a4002929308d63b4495e80e282972774056814b060e0014387414b860e052a0adc2e710424d0c44882ae8297277411e8097069205a40ae817902b6161c18082b50fca168c2ca80b90c3e460c0a5415b93ba08f41a4817904aa056c18087e484ab4dfc4ee417993ba08f41338265015a05a40308c2504aa404c2359007256e208429a817884ab47bc1ff8178847b27740b4901304b908de41c8ee484671fc493d421d875a0dbc5198437089e40fc45d40138026362a09dc013027505860098160842f004c1bd420d80260f520f9c01306c5030600980c0810f004c04341ed802607b20f4c0131995001e009800683c7004c3c541db80261d8a0ecc0130c75075e009873283ab004c4ec41cd8026342a0e4c0130d3106ee00983b48367004c480418b80261faa0c4c01310f5061e00982da828f004c4fd413f802621c2099c0131a6504c60098d148257004c12d411d8026223a079c0130cfd0056009801481db004c3d740d98026076a066c013224902ee00988848163004c43640a3a69227ca018c0311cb501de64782bf07620efc648404b828e2bb406e811e805302ec014404980420dca014c0490096028c01491cd01fe02c403b80b3227a0094409909303e2385401991aa8163006c02480650096028c01483ab007a47343c8828505160b4c96c869f043e07e417c407780364d0c55381bb1c2a2254277882d256d012602580a300520eac8e681ff007a1e340e680490f6620bc1238d9f25b201da051d1cd005200f41098b3f1e2e0454058879311721654379830921ba028a025c04b01771a1c058d1cd005200f41098b3f1e2e045408687b70f2616543798fb50147140c2838960809700f48e6804b24b2084c59f823d022a043413388b90b2a2a0c37980d30d660c2489e82f4809700a41d591cd003602bc051804b016206240d7828b256e4d0c2778e15043a301c33240a380364734016913d1026028a058c2d30dce012c0c491cd04c202c424384d88163473401483ab050a1b9c40980ba809700a4257803d239a004c08b86f310da012c16988930171012e01e8029022e03dc25783ab1096287c8e688a9017500a601e91cd009602c4014807119ae014c130832e805302bc01440bb843a225470a402980ca012c089810f032a00f400980bb019a1dd45d884b710fa00a4447842907da0e92066d1cd0176044c34384870036042460380650162043c0308195007a004c09180ed03da1a1c10e93431c2a182c70183f7246d02ee00d8371019a106405d40cd8162012c089810f021200f48e6801305da418c1568073147e0bbc23440bb809603fc0898bd7007a473405d80cd04c246aa066c30f038e46aa05dc11317ae0874058c04b022644f48cb91cd1026018400d80a381463b24844803306b5028e3c981d10239012e058804b1b3e059c0e386c31852004c02591cd007a018408980b11b3e059c0328023021e04240ca826f031e1ebc43b81bd038e1a1c00d80a3180e048c165876f0439028e6cf801b06e21b0c051857d08dd02c6025801b021e00f48e682d31e7216346cf80230b22306486888a90b5602c2025c01b0226018402580a10d0e3ce41a08aa706e600946c0404b8226012c34391cd03fe03940878109007a004c05d8049154e019401982c1268502ee8e681ff0226018401e882f038e00cc16a404b808e012c00d8113021e0184084803d239a30b40388033038e0b544a1837302460af2058c371057611b2049d0350429021606680ba808f011c03940818e0a32cc2fa407b80f601bc04080ad22f2212431b4081810202b404289dd076e198423c897a810b1c1480b80ad22f231840d94081893e099c6cf407b815a45e42ff893f15f21afa03cc2671f52083c03c85531b2901b60b4807c80932a9c0eb4033804a020400986370166) (ReplayFast.packedGroup 6 0x58c04b8125170e0112024c061006205c43308309006f00c403081d28063018403c84f100c206ac01b807902da00c40248709210600a413693310c69012601b807900620184184802900921b5c136804d01be013c5c887f8809f22e46b283830b2a2dd2026c4c51aca0132024c061061200c480b81ab051a037c02484c51aca013437382e505b1013611a84be809301841848031000a00dc80b8cc700521e3445c824b072a202a01bc343006301840d5812902de01e40b64015805a0054050802500de044c0328069021a00c401b83111406429201bc01b0c6e0b4c8448341006e013c02486eb082900c6050806f002a0434089802d004a0c1c35f80ff02a2013c026402d802a0094169908906b60d0c09481ab00c20ccc03c816d0a3203fc00a82f701420c1c01286bf05a6422431b8435138e01bc1b68bf325ca0922012c0150142097400283071b02306407f89c300de084400d90d10bb20aec1a0835b1cb500563438025005a028407f89c3002a02b4327803100de092407f82411b02028400d805309de1aec0ef8723136500c600a8d8101fe00b4050852f199e01bc00d805309da077c12c401581fe270c05080151b0200c400283411cb603d62ec80b6806300546c0802d05a6028412480f5006201840af920b0f6500c60d680ff12420d043278031024103d605080d989de02da00ac02d014203fc07a80d9084e014c42c81e101fa00541ad40f5800a0d6a06cc0ff138649dc213846e805b3064012c0a100de006c169914b004a00b4844835b06820122067c06f005102ae47d801a8153143c69540a7913a0d3462a407b800a0dac08b405597de32d461f405380520852028c87f055a072c028404581521acc31b8435227a011417b807b00ea02840298055052a07fc2e680a700364c0c849835711c6195448381eb16c9029e0ff83ad0155015607080a90d660c2407d913d00ea028407a805501560bd202ac0f500ea028402a802904e5015607a8029011a014c05080e100ea02a435980f5003601ec45b80a70612011413592bf0b7e015406c870d019d03d603d86b3116e029c05480530c6e10d489e82f701124c0c4b78357017a183437f81a908ee48243e9838d1006424c4ca897280a7038415588ea808b0284054807503a209cc02292bf04d61acc0588637109206541688003022a0f3c029873b0cba17ec18f40cf93920d5a054c0cf00f602a414a829912f218dc21a913d18c201d405080e112f60224981896f06ae02f40d486ff08ee1f3c3ce8a11210a0f4c4ba8111026218dc21a80a701ea09ca098c1d10aea010c0cf904d1ede17a2088c07b01520a5414c897900ea367c070807b01520a544bd8075053225e44af86570c6e10d4044896f017a4c0c1ab81a90dfe11dc3e7879d210a25d450883d30c1a25f40fe896504864b8a067c6b300ea02840dc800d00521cfc13940a981c223ac45b85f301521aa403a82ff019e251400687ee819f196c0ff40a980ea22dc2f98d9f11d901ee469895503fe1acc088808913d202a403d80e105561bfc31b843500ea02843608925015a258c29a86ad011a09bc02d81b900ae033a08dc3cf07cd044603a80a1015706e4209407b8d660d5c03d8633030501ee0ff895480eb0384050807500f602b41a480ab052a258c46d88eb11222364663807501560da403a80ab0d66028403d80e1052a23ac32a80ad12c60d2446d889111b20bfc3488333000a06dc0a68079027a041628c80df0a3d02ae050807b069202b403a833301c200141ab8b6111a60aac0d4896313ca0bfc28d889113d6278c66381b7064201e40a78577263101ee359807500f6065c844407b80ea01ec14a892500ea01ec14a80e1015627d2075c809102e1b1c7e040ab80ea0bfc03d82950d66258c37b80ab261a0d5c81f9303022227a400d83210886177c1c783c5029502ae07080750d6602ac184814d0642334c186864d03fd02ae055810503fd02ae17f80ab064101ee03d88d28157053470a407b814204c403d834b11d901ee03a80e10d6604c447582ff066601ec476870511b6236407582a90c1e1d9c3b990e119ca15bc0ff407b81c21acc03a88eb00f60ccc1aa88db023605145b287db06ae40fc663930311be0da400d87550896183405584370bbe0f0a0a2c8db198e14bc1b48357211205148d0413181c223ac03d81310dee01d417f86b306d2052c40487b90f4a05349868357207e4c0c46f801b0c1a10dc267414d89ce139400d930306ad052e4ca911d06ae139c981801a826301d403d86b305fe04441ab930f261a006c2758089268a04c4472843921b104c689e905e82233dd40c1407b847e22ba03ac8b700ea246c070897b066602b44be80a106922594348800506ae1f045b281a9152a269c0db8cc705ee01e44b985771936053a03ac07500f60d5a044c4610c6d01ee45b8955014e03844bd86ff0d8101d603a80b30d6501d6359813901c225ec17b830900f625f437b808916ca037429f811f0076044403a8a4b061a40fc4b98357034e053a044c0e112f601ec4be813906aa1acc18482f70666022481f870d26061e1c7ef801b0a32087409889730caa139c939813d10121b3c34787b90f4a133c4c541318e1a3dd47ac820906190226070897b0dee0c2417b8357034e14e4987814f003625cc9b1866b20be22dc4ba896f088e))) (q (q (ReplayFast.packedGroup 6 0x34131807b08d6401c067804480f7003457e807b032a0674067869680f7033c03d800504ce0114040800d086a010c57e809b22c620cc14781188103098c0218267015a4b645be82e280f700341318045200e4a4a02dc421258d00b661081fe80570d3469b400d8056003431b83cf00b615d2006c02d001901c603580670256255c9638070801b3d14006809680e3020c009400d801a00ce59f859307be308c041400d80660fd4058808900e20ccc019802b007a02cc00680670256318431b913d151a0f34849808100ce030403d8513209a07542628492816302240158067001a02cc89e8a8d01620304040c08120e202e2058c05b122d022601981d080e301c47a2805b04dd01ee198831712521adc45040718066073a016c089005700ac01680b3259e184c014803300b60054022908917e100fe20880368057049c96780330056282c022402b8c6e00cc038803b007e049c96780b1172217f4086811500b6108403d89571312046c286802b1e9e07bc25e824a816300a404bc05b04da0052038c03300e2015c45c8c1f0089016e019803900b61e3404d805b005b00b4006405b8cc2016c0068033032a0eac8de90090089016e04483ad007200cc4ac8637086a11941e780790d16065485281390162019c009810501ce06cc05f90170dea0c2404b81ff00b60b8414185af052e047c5ea86cb0539025e01988b7012e25da019c03302660032019c0b7075a04cc01980e88267084c037813301d100ce019809e826700b405240e980de03a483a813304220662099c0330029046e8c68135172103de1308b5c81d30054037803301d201bc00d811b019e09cc13690890c6e00b408681150226063c31081f903e60c744ab92c7084a2c22074c06f01ee046c067826d04e642246308637006600b40868115031e0d540f9831d12ae03a499d87f88237184c07b92f68203017c492407f9072046c3928c4880fb4924573823680ab01540068037073e2b9c64a4055806e0de402a807d08de06ec04a80a080fb00dc1bc800500ab0e7c57384c2806f37b4000c0af007e002c0618e0b0002015403e803680ab0fa4701403788060152000c0c3006e00fc000807f011215e203fd15f232e02cc54b400180fe040400088fc820346b4949407f8d3a441c022407d80fe2b9a01bc00b01860fa470a8037020237fc1e0840300362f9431b8687079601f447e8351157d04060058e15020202dc1e0868082032b9c01f807f80fe040201bc3e919c20dd401b86370d0e2afa061c00b028208541e78687028238540618475032a1a742a3800715d61e840fd840b0b2d02ae0d786d50bf249bc7ef807ba3be28d498281a0800f001c3748195022606bc03d91ad0b0610840f18d470ff101ee0d780070dd2044c05980290212065423a813300f602ac2ba8421107502ae23480ab018904ce23a81af0076001c379819503da15d2003c113016600a40ca803b035e0014003926f1fbe11a409981670296150c09b888b0141052e0388fe10aba142c27181a324ea02e2099c0071fbe11d40898193032a058443e8574800f03240c981130212065401d81af000a1b5c36c87070e16052c003857d026610cc43e81b503e6015c409887d1e3e245c7bd81f90b2604d41f04133835e00ec08480c90db2044c0a580070afa1c1c0ca80051f7e10740c381f90ff1001e0998059000d052e3838029016606bc23480ab0b0603145458cb6828b45c42e786888107020c4ab413d8ca2408a098c70b0cde4c0c9a886a301bd04b65ed83cd030904a61cd80fd12d5049e07b9075008903de56786be812f05a428c8061039a025c07b81590365049602486868243008c8ec411180de0382073c06b01cd0416030862e820301840aa401d800a0072074c0830909037e07083f8817302e40224075879a3d22034c03903b1019619f84f4809f04040c5404d803e04b2020c45108b500de195929c806309b40ae8040804b00c41808049015a0eb4016800500c200940148037256e4d0c0ad84ef06920a8a01bc3ad005a01240188301006e0094086886b0326013c00281ab015a01a4032870f135e02d4106804d09460e9a027c06109e201e4074404d805206ac8b581910b221654140815d0cda0d842b484b50a0900de1d6802d00620c04024800500c20434014886b00ca11bc1b88037122a468c1d3817323dd00de1d680b508524adc9a184ef11de39e2018c049015a0eb401881ff1aca2d5c21a803680930c1c0704037861200c401682f7000a009400d86b307f2356407c81ff0bbe13bc17083590652202412787d71cb64b949208079020900c601682f7000a25e4070897b134a006c4bb84ef14e622dc40487d7225d00b600292cf006200dc0ab8957005200b40b4801b021a018405a8075060201a431b8041156a2c2201bc5a9006e012400292cf021a00e455a8636809300dc03081ab2142446c80a8325161e049c01481f300b20c245c488050356334c26983a90b3a26d201bc005259e184c030803700924284192817f0f9210c2024c03703020014967803103563d5482e859506be12d41348aeb060230340f88aa4806f018401b83090036084c1b98077059e094a01bc005259e184c0188061035600dc850911b064a049c0bf84330bf23fb458990dd159900de1808031035609a2018c03101d2018401b804902e2) (ReplayFast.packedGroup 6 0x25403c80688053195c17e85db0475009e70a803706f201645e5401f89c23ba2003d2b91fc6007c003852f0a8a0654887845f205227fc1ee8574803f4ae47f18545004e117c025803f00ce007c14d806f05d200a403c852f221e15d2014c5e707b609dc0384027a57214bc88780b1004e007444f8574804f4ae47f1800d003e15fc3838027022e03ec420849c804f4ae47f1804b0a5e007c2bf9029024a043403c80b1221e0a6c2ba8a350b36168c33683010105007e00f800d801a00a200fc04b010a017495c8fe300f61b9c2bf852f2052108c3419093004e15d403c805b003e0332013cfe3257215142bf852f0e0e40a401380990c22124401f845f13ba1924963408580ba4ae47f1807b0096494c2ba405da57214bc887404ba57214bc887804b25723f8c2bf870700ba02c405a861f0052126a02ed029001a02140cd809f00b9022e254898e810b3f8c95c807b0046142202eca41075e1052025c52f2052012a021c04304dd016e38a868a808f23ac06b8fcf010a016c53488eb01ae011c530845d00ba24e483787d10f3203fc4e2853902360fc4083808f081e287461983d30d4a04d488182df0112063411782eb21a1021602d8a6911d6035c0238a6108ba017449c906f0fa21a5429c8701011a2d44250405d80b629a40238a61066a23ac06b845d07e214d453f87d10f321fb414c89f500ba152c767809b01120214046840f07a630ac0d1902d073a28740e6833d1389021602e854b01ae011c475805b14d2298419a8a7f053227d43e887ed0a6a0fc46218091138a483c50e8db5087d017652480d7008e23ac02d8a6914c20cd453f829913ea1f443f68bf3241e28746da85d280b7011c53088eb01ae02b449c829913ea016c09a91c5053e271202dc0d70e0223ac50e93391079011e0238a1d01ae23ac0028939020e1f1c534405581be04ac0ef87a2808f04d435280d7008e0fc406f812b17e6440c16f920f00aa14545fc81df095501564758939011e150c52480dd18960a2408f40478a8a086c5f9403f801a00fc23c806f01bd00fe1a68034807b0eb4005862b1616162c33a8ea307963a2a01ac3ad006e00fc01a80ff13a6100201ac04703ee00dc01f811f006a00f41d6800d19d216dc1be87810e2e0fec6718ce7079a18ac1c84047806e00341bc804719c601540b54047806e10d41bc8908807f3884087810900ce00ec01f81470e2a00dc1bc8087072500fe01d8073032a00dc0068409091d00f601b83791c2a126401f808509ed00360068a9a803f03ec500400d822201bc00f800d015e00f402382f7026e105c09780270c5611c4041800301be057400283d121ba03e40a984350ea1011e057800d003e01bc01e80fb01e2020a01ec231026d007e00680af008e01bc0338109021e044c00f813b031e1a1c076804500ba09f4176401f8226043c084806100ce01bc0068047006602bc01e826f13fe03bc7a886ed0d0e03b40648591003e016c1a5805d1ec604fc09b808101be242c17f8965116e25d4293897280bb3c7c485813680b70d5459286df0dc22abc1168faf1e3e0a1c09c8e14803f01bc7a8859300c200f44ff810f015e007c80383de803f1bb40778a4b00b60cb2006c01f001a019c0de400d803e098401e808b00ce05dc00681f516d5003600f8261011605dc05784c101aa255c019826100ba01bc022821f04fa07fc123800c811702bc30184cb003e004c11282b8803f02bc01e801f0996022c109810b15060112045c01f015e00cc063860301a602bc265806f0756004c0b3808b0cb61df407140c7803e02bc2658033007a01bc03380bb03b62b6453b88450089007e063801f01ed031e06380e580de0112063c03d018e083c0e3830e818f019c07280bb108a0b8c0b286e7018d03de03783ab008a019c77c827f0dce413200fc14502de05c433780af022613042628b3f0b2a084c0198003008a0f448038127061203dc0b690dd092e007c439857482e302bc08984c50426153c2a48003008a0f44686808882df084c06f416d86aa075c5924145806609ba03bc105087a03a2024c049000e1c2c0d78685028a00a4008801b17ae094c166807682cb011444982210499038e5c88164801b00340714153801a054a025c00d0095028e00680a2802300340084169801a0a920b3c00d065d058e006825082c30034523415d801a25e2017c00d005d056e00689c282b300342664157801a31ea0aac00d08fd05460068d5881f3003407c414f801a1e3a0a6c00d0bb9052e0068d92828300344104139801a346a09bc00d0d2d04ce006889481bf003406f412b801a4d0a093c00d24b5046e006870e823300344f94105801a28ea074c00d11d1039e006893681af003453240cf801a297a060c00d143502fe0068a588173003446b40b7801a249a059c00d14a102c60068468813700342374097801a299a03dc00d083e19642a2846a80a309cc00a40199676006201cc03900f2014200cc2e100310146297803904ca003402280df200e003404492931b0d010e019826a807300e401980ad0e7d00ce06781d1008a01ec131804304ce00cc947859109a2035c7b781731506203441980508067098c022900704ce06540d8811f053a05dc1628e5d07de00cc7204089801a11aa03dc0cf00f60654041c00d0d2e047c06e8081923600343cd407b800a)) (q (ReplayFast.packedGroup 6 0x1cdc00b8100803f003c385801f0089005e0478541068a0522008c01113d6003c2b880dd0201004606d88d3001e15c402281af0202005c4fa870b17b601bc183801102f6055c4f38189105a45c493a808f04320d7200bc8d3001e15c408081a50232001c4fb86f9002e27bc051808f068a42d200bc0e513ce003c2b881010a8611ec4f684e7001e001c4fb80a30a823b82007c9f1001e0ccc4698119005a1c040928039069e0d2c492883d13c9003e01189f1001e234c08c845d03520234354801700520ac44928539068a41bc7d087d502fa4b2a011c9f1001e01140af892502320d14414400f801e27c44fb81190e02234c4f280ad04be2492007c9f1008a234c08c802d13ee0484095802313d613ac2bd87d30fa2200c34a805d13c60c0470a800f011a00cc05689250a6603740a482c92515003e4f88121008a04ac01189eb09d600b446981190af61f4c401805d13c6003c0f38301008609cc11381c7009a085c0794023805a27c4090812b0232234c22e81a9008a008c4f183970cae011c4f3804102c5011e2ec925080471a6c007830101f6008c35e82f1020613241b381c50c39010634d847d1fd6050c113836506fe4b5a00fc307108e05ec0069368802f05044f28017003e02e405b8453209d007e4f28041003e2492020cd7d13ca1a443698040802f234c01c8571008a114c183806f00c2003404d881e801f003c00b82250ad900e64fb802991a600a4095402d81fe26c2014c119008a00b43e9880301ea00a2016c45d035210b2014c04501b2117437d92410faa1fcc35486770da2028c6b8401f88ba331200ec0a71c29001618c906321bd000e0708005000603e402c400381be00b43808003003e016400e88e109d6011c2b987d3100600a401c88d8808f14c429988ed015a22c201cc02d0006238402c85db0072163c471403985fe2ba200ec059054200b2001c0df000a016407c801d0006007c02c8379079e0e8a001c01d000600b402c85db008e028402282a1007204a495388e2808f001404480a100721ef2001c049005a011c00186012161000e02f801d005a01642ed82a11dca139400188e2808f00b402c85db000a14ac023855b14c61804775404980b20014050804b01f2011e00284f9005a01642ed8ae302ea1f5c0a8808105fe0d14075402d81ae001406780e9003e00b405984e524821f4c401801d008e0bdc4ca404780d60162016c01d00b2000e03380030059007e002801f0296033a00fc14b000a1154473401d800a016407c801d000a007c22e8158803f00740d4805901be0bfc0a68ab10036054c928813d08b1007647588dd000a239c277814d00b20bfc00e88e5003e475c458401f91d60bfc00f88dc803b016417f800511ba007400fc025029d007602c82ff01d20014473845709f222c455892970892238c328905f026d0016070801f0036011c00f8005029a012400e837900fa2b541f387bd076209147528409182d012600f8005029a016432281ff206a0de41ae840909fa01f2023c047003e0122023c01f00b21cf400f814d00b2011c0ff81131912003468288b900ae0b1c57b8dba808f007c0a6800d1a0a01641028036803f001400f8007009e011c02c80df02a20a842ed88df0fee2392023c04701d2039c04b8105017e023c0d28376809f007c0278065008a06bc22f8007016a1254217884b01fe2e440eb856502b5019602c82a108be001c00f80e1009e14ac02c88eb11da176c3008c4700b223ac2ed88b10f7a2394300805906f20e8c1f590330f86203c35a404f88be1a2c940861f0089011e0428076803f019c02c801f025a011c035847b000e01940aa801d01fa2194002800d0226013c41c85db01d2039c082808f087a30cc3d4910f05d207740458a4080d70bfc01a406580b201940068b3680cb007c0028065009f03f405581af10ca001c033807100d61f7c5b581c90912013c57586d700e9019600f812d008e00740028059001a01fc2ed80e901ce023c1038bc4803f037c0418065000e007a042c4550471007e02c90b102a604dc300801e810701940d78005000e01642a181e5235a011c21a845f0bb602148168f45233e0ccc041408580b2176c21a886901070bfc06890b080cb06bc002800700b203a40738097034a023c2a080830a863f7c8d686f508be021403280c0810b40b47a28ac7026a1204816873517f2021c17081fe8107001407380e9011e02cc02c81610262011c27082ff187e277470a405980b225dc002805912ee001c4be815d01061804774408382ba246c45b805912ee001c4be810712ca180465d80bd010602142a1902d15ce310a042c15d00b225dc003897d123622dc3008cbb034a037c37e8975105e42d2041c15d00b225dc003897d0c0232ec06f897109c225cc00e8c4a80b302f4041891b015a25f402c89750d1e057445b845d03521804291405982ba22dc02c833301220a644aa920d1875020e041822b00b1020e02c8333012202540214059812202140ae88b70352010c04a896500b2024404280430106025604888b702ba087c14c8954812303fc4a8408582ba02141a4834b123620a44be408592ca057445b81a901060166056805912f9020e4b2815d116e1c0441e891a80f70d3469a406989723422015c02b1c41017617d85c080b701bc0ae40598d220102025c57706be) (q (ReplayFast.packedGroup 5 0x14008814709aa00e400d8125006602a402a84de8013003400380010072018c01d81130212043c00881bf01da04742e587dd0031001e00081130072014a000c00d000e00e40058000800f00e4139800f0002001c00d80170ba9000600380390036002400780130001003e01c8007001e006a009c07b07820072003c013000e00e40054013802600e413980070036005c5848c25004a0e041fb802e802700e4136801b004645dc01040078072004c0038f55013612742ca87351fc9001e01c826d04e6004c06181250056127400e807b106218ac01a8161097e026c003882d004d004e01c80290035003e01b802d00260ef400740298046024c416809a800f00e404d857d105a2504018800680470034014401f8046007a016c3bb005900e603780028013002468f40378012101a01ac0090881001e0b480068067002423c4031981a001a017c0091a2d00b6004879e80530024129402784ea04ca012c009178d00860048326803f0024673401984fa001a009c0091a4d003e0048d008017006c01280a48013002c0ca800903820142005c00901fe003c2c280211486002c1d68bd50915002e004858503820084521801b1cb60efc15140098382004c004800506f2044c3e68036800b042408980048013218c0148013003201e41e583cf075a03fc00781c1046605740ad8211167609b45e7807f023e03fc00783e3001600242018c1a803300a403c8029002607048b580150b26165459d826d05720ad445c822905ca493a00bcb3b1ede0454180802506aa00c415a86b90b2a12fc1c14013802e044c00980270f9a00d200bc027075a004c07f800f002d004e00c8113004e00640658013007601cc00f80348027042408787150025007e0e0874f001e03fc1d68499091630440e187430e2e00f474a4019804e0eb407f800f0032122c00f807906361024097401f807e009a00cc01900f2009c01a82cd1916003c644862b00b5006600f802d003200ba00fc027075a03fc0078035059a322c5ce85b903861d0c38b8c89003e4582013c0270382044c019885f003500ce013801500f200660e08b3b04da15d45e78211003100b674a862b0015009e0e0802d005204240878015003600440878061021200ec0e087cd00d2143c01383bb028e031409187cd17ad00b60e0802902120016087800500220052002c0cb007601cc08780bb0c0e015c002402983820d340158037080a386c036840917dd008e04e8036802f070400b401f991219d46424017854e122c3ad4011888a082a007c1f70005001e00f89f5001e001c05189f70ae2004408085410d690046007800713ee00444698571102e) (ReplayFast.packedGroup 1 0x15000600340028273032a0002002c00d000e0024000803b0072006c01181130212015c00f810f0406)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32107 : (runProg 6 (evenMask 217) (s32107,get4 s32107 0) p32107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h58 h68 h72 h76 h88 h90 h96 h102 h108 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32107 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z977 24),(R (R Z5601 u32 32) u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1939 38),(R (R Z6991 u58 58) u122 122),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2767 38),(R Z7665 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4530 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,Z5781,Z1171,Z1171⟩,⟨Z2115,Z7128,Z2115,Z2115⟩,⟨(R Z3097 u58 58),(R (R Z7753 u58 58) u122 122),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4884 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1428 76),(R (R Z6231 u58 58) u122 122),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2319,(R Z7252 u108 108),Z2319,Z2319⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z735 15),Z5271,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1758,(R Z6696 u118 118),Z1758,Z1758⟩,⟨(R Z2501 u108 108),Z7423,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1052,Z5699,Z1052,Z1052⟩,⟨Z2007,(R Z7011 u108 108),Z2007,Z2007⟩,⟨Z2855,(R (R (R Z7687 u58 58) u118 118) u122 122),Z2855,Z2855⟩⟩,⟨⟨(R Z298 u102 102),Z4634,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1201 24),Z5847,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2143,(R (R Z7162 u58 58) u122 122),Z2143,Z2143⟩,⟨(R u127 Z3164 127),(R (R Z7788 u108 108) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5077 u32 32) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1490,(R (R Z6446 u58 58) u122 122),Z1490,Z1490⟩,⟨Z2352,(R Z7278 u108 108),Z2352,Z2352⟩,Z3397⟩,⟨⟨(R u79 Z757 79),Z5302,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1808,Z6893,Z1808,Z1808⟩,⟨(R u113 Z2533 113),(R (R Z7486 u116 116) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4158,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1081,(R (R Z5732 u32 32) u96 96),Z1081,Z1081⟩,⟨Z2036,(R Z7031 u116 116),Z2036,Z2036⟩,⟨(R u49 Z2932 49),(R (R Z7711 u58 58) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4781 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1291 26),Z5870,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7186 u118 118),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z3227 u118 118),(R (R Z7814 u58 58) u122 122),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z691,Z5156,Z691,Z691⟩,⟨(R u26 Z1517 26),(R Z6564 u118 118),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u38 Z2368 38),Z7333,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3488⟩,⟨⟨Z864,(R (R Z5369 u32 32) u96 96),Z864,Z864⟩,⟨Z1835,(R Z6912 u108 108),Z1835,Z1835⟩,⟨Z2594,(R (R Z7604 u58 58) u122 122),Z2594,Z2594⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4300,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,(R (R Z5748 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2062,(R Z7063 u108 108),Z2062,Z2062⟩,⟨(R u127 Z3051 127),Z7734,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4852 u32 32) u72 72) u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1369,(R Z6158 u116 116),Z1369,Z1369⟩,⟨Z2245,Z7230,Z2245,Z2245⟩,⟨(R u127 Z3254 127),(R (R Z7844 u108 108) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z713,Z5241,Z713,Z713⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6628 u58 58) u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7374 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3569⟩,⟨⟨Z949,Z5415,Z949,Z949⟩,⟨(R Z1922 u102 102),Z6971,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2668,Z7644,Z2668,Z2668⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3863,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z985,(R (R Z5605 u32 32) u96 96),Z985,Z985⟩,⟨(R u38 Z1943 38),(R Z6996 u108 108),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,(R Z7671 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4538 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z5786,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2122,(R Z7134 u116 116),Z2122,Z2122⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7761 u108 108) u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4888 u72 72),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z6292 u58 58) u122 122),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2329,(R (R Z7256 u58 58) u122 122),Z2329,Z2329⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z743 79),Z5276,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1762,(R (R Z6702 u116 116) u118 118),Z1762,Z1762⟩,⟨(R Z2505 u108 108),(R (R Z7443 u58 58) u122 122),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1063,(R (R Z5712 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2016,(R (R Z7015 u58 58) u122 122),Z2016,Z2016⟩,⟨Z2871,(R Z7692 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),Z4696,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),Z5852,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2151,(R Z7168 u118 118),Z2151,Z2151⟩,⟨Z3177,(R (R (R Z7796 u58 58) u118 118) u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5116 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1494,(R Z6486 u118 118),Z1494,Z1494⟩,⟨(R u38 Z2356 38),(R (R Z7285 u108 108) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3417⟩,⟨⟨(R u15 Z767 15),Z5310,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1815,(R Z6898 u116 116),Z1815,Z1815⟩,⟨(R u113 Z2537 113),(R (R Z7577 u58 58) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4176,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1085,(R (R Z5736 u32 32) u96 96),Z1085,Z1085⟩,⟨Z2040,(R (R (R Z7035 u58 58) u116 116) u122 122),Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R (R Z7717 u58 58) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4791 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1299 26),Z6064,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2191,Z7192,Z2191,Z2191⟩,⟨(R u63 Z3233 63),(R (R Z7824 u108 108) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z696,Z5188,Z696,Z696⟩,⟨Z1534,(R Z6582 u108 108),Z1534,Z1534⟩,⟨Z2380,(R Z7340 u116 116),Z2380,Z2380⟩,Z3495⟩,⟨⟨Z906,Z5374,Z906,Z906⟩,⟨Z1845,Z6920,Z1845,Z1845⟩,⟨(R u49 Z2610 49),(R (R Z7622 u58 58) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4358,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1123 u88 88),(R (R Z5752 u32 32) u96 96),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z7080 u118 118),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3062 127),(R (R Z7740 u58 58) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4856 u32 32) u72 72) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1376,(R (R Z6168 u58 58) u122 122),Z1376,Z1376⟩,⟨Z2253,(R Z7236 u118 118),Z2253,Z2253⟩,⟨(R u127 Z3258 127),(R (R (R (R Z7848 u58 58) u108 108) u118 118) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z717,Z5252,Z717,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6652 u58 58) u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7381 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3575⟩,⟨⟨Z960,(R (R Z5456 u32 32) u96 96),Z960,Z960⟩,⟨(R u38 Z1927 38),Z6978,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2672,(R Z7649 u116 116),Z2672,Z2672⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1004 68),(R (R Z5655 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R (R Z7000 u58 58) u122 122),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R (R Z7679 u108 108) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4543 u32 32) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1185 24),Z5824,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2131,(R Z7142 u116 116),Z2131,Z2131⟩,⟨(R u63 Z3128 63),(R (R Z7765 u58 58) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4894 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1469,(R Z6338 u116 116),Z1469,Z1469⟩,⟨Z2343,(R (R Z7264 u58 58) u122 122),Z2343,Z2343⟩,Z3317⟩,⟨⟨(R u79 Z747 79),Z5290,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1771,(R (R (R Z6710 u58 58) u118 118) u122 122),Z1771,Z1771⟩,⟨(R u113 Z2525 113),(R Z7451 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4034 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,(R (R Z5716 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2028,(R Z7020 u118 118),Z2028,Z2028⟩,⟨Z2880,(R Z7700 u108 108),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4757 u32 32) u72 72) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,Z5857,Z1280,Z1280⟩,⟨(R Z2159 u58 58),(R (R (R Z7172 u58 58) u118 118) u122 122),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3200 u58 58),(R Z7800 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5142 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1499,(R Z6522 u116 116),Z1499,Z1499⟩,⟨Z2360,(R (R Z7289 u58 58) u122 122),Z2360,Z2360⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5316 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1820,Z6902,Z1820,Z1820⟩,⟨(R u49 Z2542 49),Z7581,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3710⟩⟩,⟨⟨⟨(R Z113 u4 4),(R (R Z4212 u32 32) u96 96),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u24 Z1089 24),(R (R Z5740 u32 32) u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u38 Z2044 38),Z7046,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3018,(R (R Z7725 u108 108) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4797 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u26 Z1310 26) u58 58),(R (R Z6098 u58 58) u122 122),(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨Z2235,(R Z7200 u118 118),Z2235,Z2235⟩,⟨(R u63 Z3241 63),(R (R Z7829 u58 58) u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R (R Z5197 u32 32) u96 96),Z704,Z704⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6600 u58 58) u122 122),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2387,Z7353,Z2387,Z2387⟩,Z3505⟩,⟨⟨(R Z914 u90 90),Z5380,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6931 u58 58) u122 122),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2635 113),(R (R (R Z7631 u58 58) u116 116) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3759⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R (R Z4472 u32 32) u96 96),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1127 u118 118),Z5770,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2083,(R Z7102 u108 108),Z2083,Z2083⟩,⟨Z3079,Z7744,Z3079,Z3079⟩⟩,⟨⟨Z512,(R Z4865 u72 72),Z512,Z512⟩,⟨Z1390,Z6194,Z1390,Z1390⟩,⟨Z2263,(R Z7243 u108 108),Z2263,Z2263⟩,⟨(R u127 Z3262 127),(R (R (R (R Z7852 u58 58) u116 116) u118 118) u122 122),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z722,(R (R Z5261 u32 32) u96 96),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6672 u58 58) u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2454,(R (R (R Z7391 u58 58) u108 108) u122 122),Z2454,Z2454⟩,Z3589⟩,⟨⟨Z966,(R (R Z5460 u32 32) u96 96),Z966,Z966⟩,⟨(R u38 Z1931 38),Z6982,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2707 49),Z7653,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,(R (R Z5659 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2001,(R Z7007 u118 118),Z2001,Z2001⟩,⟨(R u127 Z2847 127),(R Z7683 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4550 u32 32) u96 96),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1192 24),Z5835,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2136,(R (R Z7151 u58 58) u122 122),Z2136,Z2136⟩,⟨(R u127 Z3153 127),(R Z7777 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R Z4901 u72 72),Z618,Z618⟩,⟨Z1479,Z6407,Z1479,Z1479⟩,⟨Z2348,(R Z7273 u108 108),Z2348,Z2348⟩,Z3324⟩,⟨⟨(R u79 Z751 79),Z5296,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,Z6885,Z1789,Z1789⟩,⟨(R u113 Z2529 113),(R Z7472 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4146 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1077 24),(R (R Z5728 u32 32) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u38 Z2032 38),(R Z7027 u108 108),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7705,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4774 u72 72),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1286 u90 90),Z5865,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2171,Z7179,Z2171,Z2171⟩,⟨Z3219,(R Z7808 u108 108),Z3219,Z3219⟩⟩,⟨⟨Z671,(R (R Z5146 u32 32) u96 96),Z671,Z671⟩,⟨(R u26 Z1507 26),Z6540,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2364,(R Z7305 u118 118),Z2364,Z2364⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5365 u32 32) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1826,Z6908,Z1826,Z1826⟩,⟨(R u49 Z2548 49),(R (R Z7587 u58 58) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4274,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R Z5744 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2048,(R Z7051 u118 118),Z2048,Z2048⟩,⟨(R u63 Z3037 63),(R (R Z7730 u116 116) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,(R (R (R Z4827 u32 32) u72 72) u96 96),Z455,Z455⟩,⟨Z1343,Z6132,Z1343,Z1343⟩,⟨(R Z2240 u108 108),(R (R Z7226 u58 58) u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),(R (R (R Z7836 u58 58) u108 108) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z708,Z5218,Z708,Z708⟩,⟨(R Z1551 u90 90),(R Z6618 u116 116),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R Z2396 u102 102),(R Z7360 u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3547⟩,⟨⟨Z939,Z5406,Z939,Z939⟩,⟨Z1912,(R Z6944 u118 118),Z1912,Z1912⟩,⟨Z2664,(R Z7640 u116 116),Z2664,Z2664⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4522 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1136 24),Z5776,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2108,(R (R Z7117 u58 58) u122 122),Z2108,Z2108⟩,⟨(R Z3093 u58 58),(R Z7749 u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4879 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1396 26),(R Z6222 u116 116),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2300,Z7248,Z2300,Z2300⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z728 15),(R (R Z5265 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R (R (R Z6687 u58 58) u108 108) u122 122),Z1712,Z1712⟩,⟨Z2478,(R (R (R Z7396 u58 58) u116 116) u122 122),Z2478,Z2478⟩,Z3596⟩,⟨⟨(R u24 Z971 24),Z5486,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1935 38),(R Z6987 u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2743 113),(R (R Z7659 u58 58) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R (R Z5602 u32 32) u96 96),Z979,Z979⟩,⟨(R u38 Z1940 38),Z6992,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2768,(R (R Z7666 u58 58) u122 122),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4532 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1174,Z5783,Z1174,Z1174⟩,⟨Z2116,Z7129,Z2116,Z2116⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7758 u58 58) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4885 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1429,(R (R Z6232 u58 58) u122 122),Z1429,Z1429⟩,⟨Z2326,Z7253,Z2326,Z2326⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z737 15),Z5273,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1759 u102 102),(R (R Z6698 u58 58) u122 122),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2502 u108 108),Z7424,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,(R (R Z5709 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2009,Z7012,Z2009,Z2009⟩,⟨Z2859,Z7688,Z2859,Z2859⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z4638,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R (R u24 Z1204 24) u32 32),Z5848,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2145,(R Z7163 u108 108),Z2145,Z2145⟩,⟨(R u127 Z3165 127),(R (R (R Z7790 u58 58) u108 108) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5086,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1491,(R (R Z6447 u58 58) u122 122),Z1491,Z1491⟩,⟨(R u38 Z2353 38),(R Z7281 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3399⟩,⟨⟨Z758,Z5307,Z758,Z758⟩,⟨Z1812,Z6894,Z1812,Z1812⟩,⟨(R u113 Z2534 113),(R (R (R Z7488 u58 58) u118 118) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4160,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5733 u32 32) u96 96),Z1082,Z1082⟩,⟨Z2037,(R Z7032 u118 118),Z2037,Z2037⟩,⟨(R Z2935 u58 58),Z7714,(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4782 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1293 26),Z5871,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2187 u122 122),(R (R Z7187 u58 58) u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3228 u118 118) u122 122),(R (R Z7815 u116 116) u118 118),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z692,Z5179,Z692,Z692⟩,⟨(R u26 Z1518 26),(R (R Z6566 u58 58) u122 122),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2375,Z7334,Z2375,Z2375⟩,Z3489⟩,⟨⟨Z887,(R (R Z5370 u32 32) u96 96),Z887,Z887⟩,⟨Z1839,(R Z6914 u116 116),Z1839,Z1839⟩,⟨(R u49 Z2595 49),Z7608,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4306,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,(R (R Z5749 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2064,(R Z7065 u116 116),Z2064,Z2064⟩,⟨(R u127 Z3056 127),(R Z7736 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4853 u32 32) u72 72) u96 96),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1370,(R Z6164 u118 118),Z1370,Z1370⟩,⟨Z2247,Z7231,Z2247,Z2247⟩,⟨(R u127 Z3255 127),(R (R (R Z7845 u58 58) u108 108) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z714,Z5243,Z714,Z714⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6644 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7375 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3570⟩,⟨⟨Z950,(R (R Z5432 u32 32) u96 96),Z950,Z950⟩,⟨Z1923,Z6972,Z1923,Z1923⟩,⟨Z2669,Z7645,Z2669,Z2669⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z988 24),(R (R Z5606 u32 32) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1944 38),Z6997,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2814 63),(R (R Z7672 u58 58) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,(R (R Z4539 u32 32) u96 96),Z244,Z244⟩,⟨(R Z1180 u88 88),Z5788,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2125,(R Z7135 u118 118),Z2125,Z2125⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z7762 u58 58) u108 108) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4890 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1452,Z6298,Z1452,Z1452⟩,⟨Z2330,(R Z7260 u108 108),Z2330,Z2330⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z744 79),Z5287,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1763 u102 102),(R (R Z6704 u116 116) u118 118),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2509 49),Z7445,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3647⟩⟩,⟨⟨⟨Z35,(R Z4010 u72 72),Z35,Z35⟩,⟨Z1065,(R (R Z5713 u32 32) u96 96),Z1065,Z1065⟩,⟨Z2024,(R Z7017 u108 108),Z2024,Z2024⟩,⟨(R u24 Z2872 24),(R Z7694 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z320 15),Z4710,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,Z5853,Z1273,Z1273⟩,⟨Z2154,(R (R Z7169 u58 58) u122 122),Z2154,Z2154⟩,⟨Z3197,Z7797,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5127 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1495,(R (R Z6490 u58 58) u122 122),Z1495,Z1495⟩,⟨(R u38 Z2357 38),(R (R (R Z7286 u58 58) u108 108) u122 122),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3418⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5311,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1817,(R Z6899 u118 118),Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z7578,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4182,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1086,(R (R Z5737 u32 32) u96 96),Z1086,Z1086⟩,⟨(R u38 Z2041 38),(R (R (R Z7036 u58 58) u118 118) u122 122),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2956 113),(R (R Z7722 u58 58) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4793 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1300 26),(R Z6090 u116 116),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2210,Z7195,Z2210,Z2210⟩,⟨(R u63 Z3234 63),(R (R Z7825 u108 108) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z697,Z5189,Z697,Z697⟩,⟨Z1535,(R Z6592 u116 116),Z1535,Z1535⟩,⟨Z2381,(R Z7341 u118 118),Z2381,Z2381⟩,Z3496⟩,⟨⟨Z909,Z5376,Z909,Z909⟩,⟨(R u68 Z1848 68),Z6922,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2632 113),(R (R (R Z7626 u58 58) u108 108) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R Z4426 u32 32) u96 96),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5764,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z7081 u58 58) u122 122),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3063 127),Z7741,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1382,Z6174,Z1382,Z1382⟩,⟨Z2254,(R (R Z7237 u58 58) u122 122),Z2254,Z2254⟩,⟨(R u127 Z3259 127),(R (R Z7849 u116 116) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z718,Z5254,Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6664 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7382 u58 58) u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3577⟩,⟨⟨Z961,(R (R Z5457 u32 32) u96 96),Z961,Z961⟩,⟨(R u38 Z1928 38),(R Z6979 u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2673,(R Z7650 u118 118),Z2673,Z2673⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z5656 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1978,Z7001,Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R (R Z7680 u108 108) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4544 u32 32) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1186 24),Z5825,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2133,(R (R Z7144 u58 58) u122 122),Z2133,Z2133⟩,⟨(R u63 Z3140 63),(R (R Z7766 u116 116) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4897 u72 72),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1470,(R (R Z6346 u58 58) u122 122),Z1470,Z1470⟩,⟨Z2344,Z7268,Z2344,Z2344⟩,Z3318⟩,⟨⟨(R u79 Z748 79),Z5292,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1772,(R (R (R Z6711 u58 58) u118 118) u122 122),Z1772,Z1772⟩,⟨(R u113 Z2526 113),(R (R Z7452 u58 58) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4038 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1074,(R (R Z5725 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2029,(R (R Z7021 u58 58) u122 122),Z2029,Z2029⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7702 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4766 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1282 u90 90),Z5858,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2162 u58 58),Z7176,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3201,(R Z7801 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5143 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1500,(R (R Z6530 u58 58) u122 122),Z1500,Z1500⟩,⟨Z2361,(R (R Z7290 u116 116) u118 118),Z2361,Z2361⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5341 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1821,Z6905,Z1821,Z1821⟩,⟨(R u49 Z2544 49),(R Z7583 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4242,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1090 24),(R (R Z5741 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z2045 38),Z7047,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3019 63),(R (R (R Z7726 u58 58) u108 108) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4802 u32 32) u72 72) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u26 Z1311 26) u58 58),(R (R Z6099 u58 58) u122 122),(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R Z2236 u108 108),(R Z7222 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3247 63),(R (R Z7830 u116 116) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z705,Z5205,Z705,Z705⟩,⟨(R (R Z1548 u90 90) u96 96),Z6604,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2390,Z7354,Z2390,Z2390⟩,Z3517⟩,⟨⟨(R Z915 u90 90),Z5393,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,Z6935,Z1871,Z1871⟩,⟨(R u113 Z2636 113),(R (R (R Z7632 u58 58) u118 118) u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3760⟩⟩,⟨⟨⟨Z194,(R (R Z4514 u32 32) u96 96),Z194,Z194⟩,⟨(R (R Z1128 u88 88) u118 118),Z5771,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2084,(R Z7104 u116 116),Z2084,Z2084⟩,⟨Z3081,(R Z7745 u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u15 Z524 15),(R Z4866 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1392,Z6202,Z1392,Z1392⟩,⟨(R Z2264 u12 12),(R Z7245 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u127 Z3263 127)⟩,⟨⟨Z723,(R (R Z5262 u32 32) u96 96),Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6680 u108 108) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2475,(R Z7392 u116 116),Z2475,Z2475⟩,Z3591⟩,⟨⟨Z967,(R (R Z5461 u32 32) u96 96),Z967,Z967⟩,⟨(R u38 Z1932 38),Z6983,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2719 49),(R Z7655 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R (R Z5660 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2002,(R (R Z7008 u58 58) u122 122),Z2002,Z2002⟩,⟨(R u127 Z2849 127),(R (R Z7684 u58 58) u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4552 u32 32) u96 96),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1194 24),Z5839,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2138,(R Z7155 u116 116),Z2138,Z2138⟩,⟨(R u127 Z3154 127),(R Z7779 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5062 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R Z6438 u116 116),Z1480,Z1480⟩,⟨Z2349,(R Z7275 u116 116),Z2349,Z2349⟩,Z3345⟩,⟨⟨(R u79 Z752 79),Z5299,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,Z6888,Z1796,Z1796⟩,⟨(R u113 Z2530 113),(R (R Z7473 u58 58) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4147 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1078 24),(R (R Z5729 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u38 Z2033 38),(R (R Z7028 u108 108) u116 116),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7707 u108 108),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4776 u72 72),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1287,Z5867,Z1287,Z1287⟩,⟨Z2180,Z7181,Z2180,Z2180⟩,⟨(R (R Z3224 u118 118) u122 122),(R (R Z7810 u108 108) u118 118),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z688,(R (R Z5147 u32 32) u96 96),Z688,Z688⟩,⟨Z1508,(R Z6552 u108 108),Z1508,Z1508⟩,⟨(R u38 Z2365 38),Z7325,(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5366 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1829,Z6909,Z1829,Z1829⟩,⟨(R u49 Z2551 49),(R Z7594 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4276,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1094,(R (R Z5745 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2049,(R (R Z7052 u58 58) u122 122),Z2049,Z2049⟩,⟨(R u127 Z3045 127),(R (R (R Z7731 u58 58) u116 116) u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,(R (R (R Z4838 u32 32) u72 72) u96 96),Z459,Z459⟩,⟨Z1363,Z6140,Z1363,Z1363⟩,⟨Z2241,Z7227,Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R (R Z7839 u58 58) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z710,Z5219,Z710,Z710⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6620 u116 116),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z2398 u102 102),(R (R Z7361 u58 58) u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3563⟩,⟨⟨Z940,Z5410,Z940,Z940⟩,⟨(R Z1918 u102 102),Z6959,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2665,(R Z7641 u118 118),Z2665,Z2665⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4524 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1155,Z5777,Z1155,Z1155⟩,⟨Z2110,(R Z7123 u108 108),Z2110,Z2110⟩,⟨(R Z3094 u58 58),Z7750,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4880 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1398 26),(R Z6226 u118 118),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2315,Z7249,Z2315,Z2315⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z731 15),(R (R Z5266 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1723 38),(R (R (R Z6688 u58 58) u108 108) u122 122),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2479,(R (R (R Z7397 u58 58) u118 118) u122 122),Z2479,Z2479⟩,Z3613⟩,⟨⟨Z972,(R (R Z5587 u32 32) u96 96),Z972,Z972⟩,⟨(R u38 Z1936 38),Z6988,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2744 113),Z7660,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z981 24),(R (R Z5603 u32 32) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1941 38),Z6993,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2773 38),(R Z7668 u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4534 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),Z5784,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2119,(R Z7132 u108 108),Z2119,Z2119⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7759 u108 108),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4886 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1430 76),(R (R Z6290 u58 58) u122 122),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2327,(R Z7254 u116 116),Z2327,Z2327⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z741 15),Z5274,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1760 u102 102),(R (R Z6699 u58 58) u122 122),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2503 u108 108),(R (R Z7433 u58 58) u122 122),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3978 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1057,(R (R Z5710 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2010,(R Z7013 u116 116),Z2010,Z2010⟩,⟨Z2860,Z7689,Z2860,Z2860⟩⟩,⟨⟨Z300,Z4674,Z300,Z300⟩,⟨(R u24 Z1205 24),Z5849,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2147,(R (R Z7164 u108 108) u116 116),Z2147,Z2147⟩,⟨(R u127 Z3166 127),(R (R Z7794 u116 116) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5091 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,(R (R Z6448 u58 58) u122 122),Z1492,Z1492⟩,⟨Z2354,(R (R Z7282 u58 58) u122 122),Z2354,Z2354⟩,Z3412⟩,⟨⟨(R u15 Z760 15),Z5308,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1813,Z6895,Z1813,Z1813⟩,⟨(R u113 Z2535 113),Z7571,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4168,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1083,(R (R Z5734 u32 32) u96 96),Z1083,Z1083⟩,⟨Z2038,(R (R Z7033 u58 58) u122 122),Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z7715 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4788 u32 32) u72 72) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1294 26),Z6032,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2188 u108 108) u122 122),Z7190,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3229 u118 118) u122 122),(R (R (R Z7816 u58 58) u116 116) u122 122),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z694,Z5183,Z694,Z694⟩,⟨(R u26 Z1519 26),(R (R Z6567 u58 58) u122 122),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2377,Z7335,Z2377,Z2377⟩,Z3491⟩,⟨⟨Z902,(R (R Z5371 u32 32) u96 96),Z902,Z902⟩,⟨(R Z1843 u4 4),(R Z6915 u118 118),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u49 Z2597 49),(R (R Z7611 u58 58) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R (R Z4326 u32 32) u96 96),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1110,(R (R Z5750 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2073,(R (R Z7067 u58 58) u122 122),Z2073,Z2073⟩,⟨(R u127 Z3057 127),Z7737,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4854 u32 32) u72 72) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1371,(R (R Z6166 u58 58) u122 122),Z1371,Z1371⟩,⟨Z2248,Z7234,Z2248,Z2248⟩,⟨(R u127 Z3256 127),(R (R (R Z7846 u108 108) u116 116) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z715,(R (R Z5247 u32 32) u96 96),Z715,Z715⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6648 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7378 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3572⟩,⟨⟨Z951,(R (R Z5443 u32 32) u96 96),Z951,Z951⟩,⟨(R u38 Z1925 38),Z6974,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2670,(R Z7647 u108 108),Z2670,Z2670⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R (R Z5607 u32 32) u96 96),Z998,Z998⟩,⟨(R u38 Z1946 38),(R Z6998 u116 116),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z2826 63),(R Z7676 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,(R (R Z4540 u32 32) u96 96),Z247,Z247⟩,⟨Z1181,Z5819,Z1181,Z1181⟩,⟨Z2128,(R (R Z7136 u58 58) u122 122),Z2128,Z2128⟩,⟨(R u63 Z3125 63),(R Z7763 u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z4891 u72 72),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1467,Z6300,Z1467,Z1467⟩,⟨Z2339,(R Z7262 u116 116),Z2339,Z2339⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z745 79),Z5288,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,(R (R (R Z6706 u58 58) u116 116) u122 122),Z1765,Z1765⟩,⟨(R u49 Z2515 49),Z7446,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4018 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R (R Z5714 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2025,Z7018,Z2025,Z2025⟩,⟨(R u24 Z2875 24),(R Z7695 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4716,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,Z5854,Z1274,Z1274⟩,⟨(R Z2157 u58 58),(R (R Z7170 u116 116) u118 118),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3198 u58 58),(R Z7798 u108 108),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5138 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1496,(R (R Z6492 u58 58) u122 122),Z1496,Z1496⟩,⟨Z2358,(R Z7287 u116 116),Z2358,Z2358⟩,Z3420⟩,⟨⟨(R u79 Z788 79),Z5314,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1818,(R (R Z6900 u58 58) u122 122),Z1818,Z1818⟩,⟨(R u113 Z2540 113),Z7579,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3704⟩⟩,⟨⟨⟨Z88,Z4186,Z88,Z88⟩,⟨(R u24 Z1087 24),(R (R Z5738 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u38 Z2042 38),Z7043,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2958 113),(R Z7723 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4795 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1302 26),(R Z6092 u116 116),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2212,(R Z7197 u108 108),Z2212,Z2212⟩,⟨(R u63 Z3237 63),(R (R (R Z7826 u58 58) u108 108) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z702,Z5190,Z702,Z702⟩,⟨Z1536,(R (R Z6598 u58 58) u122 122),Z1536,Z1536⟩,⟨Z2384,(R Z7350 u116 116),Z2384,Z2384⟩,Z3498⟩,⟨⟨(R Z911 u90 90),Z5378,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u68 Z1851 68),(R Z6929 u116 116),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2633 113),(R (R Z7629 u58 58) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z183 68),(R (R Z4428 u32 32) u96 96),(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5765,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2081 u72 72),Z7097,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z3068,Z7742,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1388,Z6182,Z1388,Z1388⟩,⟨Z2256,Z7238,Z2256,Z2256⟩,⟨(R u127 Z3260 127),(R (R (R Z7850 u58 58) u116 116) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,(R (R Z5258 u32 32) u96 96),Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6670 u58 58) u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7389 u108 108) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3578⟩,⟨⟨Z964,(R (R Z5458 u32 32) u96 96),Z964,Z964⟩,⟨(R u38 Z1929 38),(R Z6980 u118 118),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2701 49),(R (R Z7651 u58 58) u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5657 u32 32) u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z1989,(R Z7004 u108 108),Z1989,Z1989⟩,⟨(R u127 Z2841 127),(R (R (R Z7681 u58 58) u108 108) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z281,(R (R Z4546 u32 32) u96 96),Z281,Z281⟩,⟨(R u24 Z1188 24),Z5832,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2134,Z7148,Z2134,Z2134⟩,⟨(R u127 Z3151 127),(R (R (R Z7767 u58 58) u116 116) u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4898 u72 72),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1471,(R (R Z6347 u58 58) u122 122),Z1471,Z1471⟩,⟨Z2345,(R Z7270 u118 118),Z2345,Z2345⟩,Z3319⟩,⟨⟨(R u79 Z749 79),Z5294,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,(R (R (R Z6712 u58 58) u118 118) u122 122),Z1786,Z1786⟩,⟨(R u113 Z2527 113),(R Z7466 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4046 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R (R Z5726 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2030,(R Z7025 u118 118),Z2030,Z2030⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7703 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4768 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1283 u90 90),Z5859,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2167,Z7177,Z2167,Z2167⟩,⟨(R Z3203 u58 58),(R (R Z7802 u58 58) u122 122),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5144 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u26 Z1505 26),(R (R Z6531 u58 58) u122 122),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u38 Z2362 38),(R (R (R Z7291 u58 58) u116 116) u122 122),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3455⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5352 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1823,Z6906,Z1823,Z1823⟩,⟨(R u49 Z2545 49),(R Z7585 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4270 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1091 24),(R (R Z5742 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2046 38),(R Z7048 u108 108),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3024 63),(R Z7728 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4807 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u26 Z1314 26) u58 58),(R (R Z6100 u58 58) u122 122),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R Z2237 u108 108),(R Z7224 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),(R (R (R Z7831 u58 58) u116 116) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z706,(R (R Z5211 u32 32) u96 96),Z706,Z706⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6612 u108 108),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2393,Z7355,Z2393,Z2393⟩,Z3538⟩,⟨⟨Z917,Z5394,Z917,Z917⟩,⟨(R u38 Z1873 38),Z6936,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2645 u116 116),Z7633,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4515 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,Z5772,Z1129,Z1129⟩,⟨Z2105,(R (R Z7106 u58 58) u122 122),Z2105,Z2105⟩,⟨Z3091,(R Z7746 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z531 15),(R Z4876 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1393,Z6204,Z1393,Z1393⟩,⟨(R Z2266 u12 12),(R Z7246 u118 118),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3264⟩,⟨⟨(R u15 Z726 15),(R (R Z5263 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6684 u108 108) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2476,(R Z7393 u118 118),Z2476,Z2476⟩,Z3593⟩,⟨⟨Z969,(R (R Z5462 u32 32) u96 96),Z969,Z969⟩,⟨(R u38 Z1933 38),Z6984,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2738 113),(R Z7657 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,(R (R Z5661 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2004,Z7009,Z2004,Z2004⟩,⟨(R u127 Z2850 127),(R (R Z7685 u116 116) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4558,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1195 24),Z5841,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2140,(R Z7156 u118 118),Z2140,Z2140⟩,⟨(R u127 Z3162 127),(R Z7780 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5063,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R Z6442 u118 118),Z1481,Z1481⟩,⟨(R u38 Z2350 38),(R Z7276 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3392⟩,⟨⟨(R u79 Z753 79),Z5300,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1798,Z6891,Z1798,Z1798⟩,⟨(R u113 Z2531 113),(R (R Z7481 u108 108) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4148 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1079 24),(R (R Z5730 u32 32) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z2034 38),(R (R Z7029 u108 108) u118 118),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7708,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z375 u4 4),(R Z4779 u72 72),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u26 Z1289 26),Z5868,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2184 u108 108),Z7184,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3225 u118 118) u122 122),(R (R (R Z7811 u58 58) u108 108) u122 122),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z689,Z5151,Z689,Z689⟩,⟨Z1509,(R Z6558 u116 116),Z1509,Z1509⟩,⟨(R u38 Z2366 38),(R (R Z7331 u58 58) u122 122),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5367 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1830,Z6910,Z1830,Z1830⟩,⟨(R u113 Z2577 113),(R (R Z7596 u58 58) u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4286,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z5746 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2050,Z7056,Z2050,Z2050⟩,⟨(R u127 Z3049 127),(R (R (R Z7732 u58 58) u118 118) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4849 u32 32) u72 72) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1364,Z6144,Z1364,Z1364⟩,⟨Z2243,Z7228,Z2243,Z2243⟩,⟨(R u127 Z3252 127),(R (R Z7840 u116 116) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z711,Z5220,Z711,Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6624 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u102 102),Z7363,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3564⟩,⟨⟨Z941,Z5412,Z941,Z941⟩,⟨(R Z1919 u102 102),(R Z6969 u118 118),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2666,(R (R Z7642 u58 58) u122 122),Z2666,Z2666⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4526 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5778,Z1167,Z1167⟩,⟨Z2112,(R Z7125 u116 116),Z2112,Z2112⟩,⟨(R Z3095 u58 58),(R Z7751 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4881 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1403,(R Z6228 u118 118),Z1403,Z1403⟩,⟨Z2316,Z7250,Z2316,Z2316⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z732 15),(R (R Z5267 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1736,(R Z6690 u116 116),Z1736,Z1736⟩,⟨Z2494,Z7416,Z2494,Z2494⟩,Z3620⟩,⟨⟨Z974,(R (R Z5598 u32 32) u96 96),Z974,Z974⟩,⟨(R u38 Z1937 38),(R Z6989 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2745 113),Z7663,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z983 24),(R (R Z5604 u32 32) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1942 38),Z6994,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2775,(R Z7670 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4536 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),Z5785,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2121,Z7133,Z2121,Z2121⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7760 u108 108) u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4887 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1440 76),(R (R Z6291 u58 58) u122 122),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2328,(R Z7255 u118 118),Z2328,Z2328⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z742 79),Z5275,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1761 u102 102),(R (R Z6700 u58 58) u122 122),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2504,(R Z7442 u118 118),Z2504,Z2504⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R (R Z5711 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2013,(R Z7014 u118 118),Z2013,Z2013⟩,⟨Z2870,Z7690,Z2870,Z2870⟩⟩,⟨⟨(R u15 Z308 15),Z4680,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,Z5850,Z1235,Z1235⟩,⟨Z2149,(R (R (R Z7166 u58 58) u108 108) u122 122),Z2149,Z2149⟩,⟨Z3175,(R (R (R Z7795 u58 58) u116 116) u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),Z5099,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1493,Z6454,Z1493,Z1493⟩,⟨Z2355,(R (R Z7284 u108 108) u116 116),Z2355,Z2355⟩,Z3413⟩,⟨⟨(R u15 Z762 15),Z5309,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1814,(R Z6896 u108 108),Z1814,Z1814⟩,⟨(R u113 Z2536 113),(R Z7573 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4170,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1084,(R (R Z5735 u32 32) u96 96),Z1084,Z1084⟩,⟨Z2039,(R (R Z7034 u116 116) u118 118),Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R Z7716 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4789 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1296 26),Z6034,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2189,Z7191,Z2189,Z2189⟩,⟨(R u63 Z3232 63),(R (R (R Z7817 u58 58) u118 118) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨Z1520,(R (R Z6568 u58 58) u122 122),Z1520,Z1520⟩,⟨Z2378,Z7339,Z2378,Z2378⟩,Z3493⟩,⟨⟨Z903,(R (R Z5372 u32 32) u96 96),Z903,Z903⟩,⟨(R Z1844 u4 4),(R (R Z6916 u58 58) u122 122),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2598 49),(R (R Z7617 u58 58) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R (R Z4328 u32 32) u96 96),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1119,(R (R Z5751 u32 32) u96 96),Z1119,Z1119⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z7077 u108 108),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3061 127),(R Z7738 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R (R (R Z4855 u32 32) u72 72) u96 96),Z492,Z492⟩,⟨Z1375,(R (R Z6167 u58 58) u122 122),Z1375,Z1375⟩,⟨Z2250,(R Z7235 u116 116),Z2250,Z2250⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7847 u58 58) u108 108) u116 116) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z716,Z5248,Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6651 u58 58) u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7380 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3574⟩,⟨⟨Z952,(R (R Z5454 u32 32) u96 96),Z952,Z952⟩,⟨(R u38 Z1926 38),Z6975,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2671,Z7648,Z2671,Z2671⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z5653 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1948 38),(R Z6999 u118 118),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2834 127),(R (R Z7677 u58 58) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4542 u32 32) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1183 24),Z5820,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2130,(R Z7140 u108 108),Z2130,Z2130⟩,⟨(R u63 Z3127 63),(R Z7764 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R Z4892 u72 72),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1468,(R Z6332 u108 108),Z1468,Z1468⟩,⟨Z2342,(R Z7263 u118 118),Z2342,Z2342⟩,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z746 79),Z5289,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1770,(R (R (R Z6707 u58 58) u116 116) u122 122),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z7450 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4030 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1071,(R (R Z5715 u32 32) u96 96),Z1071,Z1071⟩,⟨Z2027,(R Z7019 u116 116),Z2027,Z2027⟩,⟨(R u24 Z2878 24),(R (R Z7696 u58 58) u122 122),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4753 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1277,Z5855,Z1277,Z1277⟩,⟨Z2158,(R (R (R Z7171 u58 58) u116 116) u122 122),Z2158,Z2158⟩,⟨(R Z3199 u58 58),Z7799,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5140 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1497,Z6518,Z1497,Z1497⟩,⟨(R u38 Z2359 38),(R Z7288 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3451⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5315,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1819,Z6901,Z1819,Z1819⟩,⟨Z2541,Z7580,Z2541,Z2541⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4210 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1088 24),(R (R Z5739 u32 32) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u38 Z2043 38),Z7044,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z2961 u122 122),(R (R Z7724 u108 108) u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4796 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1305 26),(R Z6096 u118 118),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2214,(R Z7199 u116 116),Z2214,Z2214⟩,⟨(R u63 Z3238 63),(R Z7828 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z703,Z5192,Z703,Z703⟩,⟨Z1546,(R (R Z6599 u58 58) u122 122),Z1546,Z1546⟩,⟨Z2386,(R (R Z7352 u58 58) u122 122),Z2386,Z2386⟩,Z3500⟩,⟨⟨(R Z912 u90 90),Z5379,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u68 Z1857 68),(R Z6930 u118 118),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2634 113),(R (R Z7630 u116 116) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R (R Z4470 u32 32) u96 96),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5768,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R (R Z2082 u72 72) u102 102),Z7101,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z3071,(R Z7743 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z510 u90 90),(R Z4864 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1389,Z6186,Z1389,Z1389⟩,⟨Z2259,Z7241,Z2259,Z2259⟩,⟨(R u127 Z3261 127),(R (R (R Z7851 u58 58) u118 118) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z720,(R (R Z5260 u32 32) u96 96),Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6671 u58 58) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7390 u108 108) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3579⟩,⟨⟨Z965,(R (R Z5459 u32 32) u96 96),Z965,Z965⟩,⟨(R u38 Z1930 38),(R (R Z6981 u58 58) u122 122),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2706 49),Z7652,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5658 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1999,(R Z7006 u116 116),Z1999,Z1999⟩,⟨(R u127 Z2846 127),(R Z7682 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z290,(R (R Z4548 u32 32) u96 96),Z290,Z290⟩,⟨(R u24 Z1189 24),Z5833,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2135,(R Z7150 u118 118),Z2135,Z2135⟩,⟨(R u127 Z3152 127),(R (R (R Z7768 u58 58) u118 118) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4899 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1478,(R (R Z6348 u58 58) u122 122),Z1478,Z1478⟩,⟨Z2347,(R (R Z7271 u58 58) u122 122),Z2347,Z2347⟩,Z3320⟩,⟨⟨(R u79 Z750 79),Z5295,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,Z6884,Z1788,Z1788⟩,⟨(R u113 Z2528 113),(R Z7471 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z5727 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u38 Z2031 38),(R (R Z7026 u58 58) u122 122),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z7704 u58 58) u122 122),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4773 u32 32) u72 72) u96 96),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1285 u90 90),Z5862,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2169,Z7178,Z2169,Z2169⟩,⟨Z3213,(R (R Z7807 u58 58) u122 122),Z3213,Z3213⟩⟩,⟨⟨Z669,(R (R Z5145 u32 32) u96 96),Z669,Z669⟩,⟨(R u26 Z1506 26),(R (R Z6532 u58 58) u122 122),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u38 Z2363 38),(R (R (R Z7292 u58 58) u118 118) u122 122),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5363 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1824,Z6907,Z1824,Z1824⟩,⟨(R u49 Z2547 49),(R Z7586 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4272 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1092 24),(R (R Z5743 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2047,(R Z7050 u116 116),Z2047,Z2047⟩,⟨(R u63 Z3025 63),(R (R Z7729 u58 58) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4810 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1341,Z6102,Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R Z7225 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),(R (R (R Z7832 u58 58) u118 118) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z707,Z5216,Z707,Z707⟩,⟨(R Z1550 u96 96),Z6616,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2395 u102 102),(R Z7359 u116 116),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3546⟩,⟨⟨Z922,Z5404,Z922,Z922⟩,⟨Z1911,Z6939,Z1911,Z1911⟩,⟨Z2653,Z7635,Z2653,Z2653⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4516 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1130 24),Z5775,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2107,(R Z7115 u116 116),Z2107,Z2107⟩,⟨(R Z3092 u58 58),(R (R Z7747 u58 58) u122 122),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4877 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1394,Z6210,Z1394,Z1394⟩,⟨Z2295,(R (R Z7247 u58 58) u122 122),Z2295,Z2295⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z727 15),(R (R Z5264 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6686 u58 58) u108 108) u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2477,(R (R Z7395 u116 116) u118 118),Z2477,Z2477⟩,Z3595⟩,⟨⟨Z970,(R (R Z5463 u32 32) u96 96),Z970,Z970⟩,⟨(R u38 Z1934 38),Z6985,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2739 113),(R Z7658 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R (R Z5662 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2006,Z7010,Z2006,Z2006⟩,⟨(R u127 Z2852 127),(R (R (R Z7686 u58 58) u116 116) u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4570,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1198 24),Z5842,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2141,(R (R Z7157 u58 58) u122 122),Z2141,Z2141⟩,⟨(R u127 Z3163 127),(R (R Z7781 u58 58) u122 122),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5070,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1482,(R (R Z6445 u58 58) u122 122),Z1482,Z1482⟩,⟨Z2351,(R (R Z7277 u58 58) u122 122),Z2351,Z2351⟩,Z3395⟩,⟨⟨(R u79 Z755 79),Z5301,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1799,Z6892,Z1799,Z1799⟩,⟨(R u113 Z2532 113),(R Z7484 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4152,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1080 24),(R (R Z5731 u32 32) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2035,(R (R (R Z7030 u58 58) u108 108) u122 122),Z2035,Z2035⟩,⟨Z2912,(R Z7710 u118 118),Z2912,Z2912⟩⟩,⟨⟨Z406,(R Z4780 u72 72),Z406,Z406⟩,⟨(R u26 Z1290 26),Z5869,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7185 u116 116),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z3226 u122 122),(R Z7813 u118 118),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z690,Z5153,Z690,Z690⟩,⟨Z1510,(R Z6560 u116 116),Z1510,Z1510⟩,⟨Z2367,Z7332,Z2367,Z2367⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5368 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1832,Z6911,Z1832,Z1832⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),Z7598,(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4298,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,(R (R Z5747 u32 32) u96 96),Z1096,Z1096⟩,⟨Z2061,Z7058,Z2061,Z2061⟩,⟨(R u127 Z3050 127),Z7733,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z479 26),(R (R (R Z4851 u32 32) u72 72) u96 96),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1366,Z6156,Z1366,Z1366⟩,⟨Z2244,Z7229,Z2244,Z2244⟩,⟨(R u127 Z3253 127),(R (R (R Z7842 u58 58) u118 118) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z712,(R (R Z5236 u32 32) u96 96),Z712,Z712⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6627 u58 58) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2400 u102 102),(R Z7367 u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3566⟩,⟨⟨Z948,Z5413,Z948,Z948⟩,⟨(R Z1920 u102 102),(R (R Z6970 u58 58) u122 122),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2667,Z7643,Z2667,Z2667⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4528 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1168,Z5779,Z1168,Z1168⟩,⟨Z2113,(R (R Z7127 u58 58) u122 122),Z2113,Z2113⟩,⟨Z3096,(R Z7752 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z550 79),(R Z4883 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1409 26),(R (R Z6230 u58 58) u122 122),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2318,Z7251,Z2318,Z2318⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z734 15),Z5270,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1752,(R Z6692 u116 116),Z1752,Z1752⟩,⟨Z2495,(R (R Z7422 u58 58) u122 122),Z2495,Z2495⟩,Z3632⟩,⟨⟨(R u24 Z975 24),(R (R Z5600 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1938 38),(R Z6990 u118 118),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z2750 u118 118),(R Z7664 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32107 ok32107)
