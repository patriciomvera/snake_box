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
private def s30834 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 138550948364346) (lf 57728185999399) (lf 57728185999399)) (node (lf 5436383245) (lf 14966161496) (lf 5436383245) (lf 5436383245)) (node (lf 66527500509225) (lf 765703203366191142) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624254603) (lf 16107724912) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 9298122900026426048596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102157552558725185994768402) (lf 846753703007846412) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 7453331380370105925682) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 94568469331996) (lf 1237139) (lf 1237139)) (node (lf 8120639529) (lf 1004423673115541524) (lf 8120639529) (lf 8120639529)) (node (lf 66526426865737) (lf 801722104512135188) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056415) (lf 7305793462074738245692) (lf 2056415) (lf 2056415))) (node (node (lf 778267) (lf 6862972516317008347180) (lf 778267) (lf 778267)) (node (lf 1026937276696404162) (lf 105015306715186) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1827035) (lf 7231889378995314442276) (lf 1827035) (lf 1827035)) (node (lf 3440955) (lf 936859780147445834) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929465358) (lf 666609717644263436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 846767996659007526) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 774704907278172292) (lf 11274616848) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1369155862324903952) (lf 9298276025712291807322) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1744981) (lf 909804097522712588) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 7674755359649806499890) (lf 8121032761) (lf 8121032761))) (node (node (lf 101165808402580) (lf 8265042150715703230492) (lf 101165808402580) (lf 101165808402580)) (node (lf 138001394393259) (lf 1004413778584485924) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733373595) (lf 7748479269057321205780) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050873) (lf 909830486070214716) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191210140627507527822) (lf 8855337969871575646252) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 105015977639996) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445746397716005126304) (lf 6936804524210208047140) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3424585) (lf 7248609368) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1613957) (lf 963877533110681628) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 9150512912042392404040) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 6789149493632830849036) (lf 6510223439) (lf 6510223439)) (node (lf 16040714415) (lf 936839989206581286) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 12482723856) (lf 13892968591) (lf 13892968591)) (node (lf 499763) (lf 1004406080392364044) (lf 499763) (lf 499763)) (node (lf 102762089264516544363790356) (lf 6789140490831622602772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599019) (lf 846777891995222072) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 9150368779262130241576) (lf 1286173) (lf 1286173)) (node (lf 68723570860061) (lf 882810541465698342) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 8117477200926966628372) (lf 68725718605853) (lf 68725718605853)) (node (lf 3277077) (lf 891820485338775620) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 100067235512366) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 122608700686404) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 846766897147379748) (lf 1925315) (lf 1925315)) (lf 3424597))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 9150666034429723279432) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 801717706734059532) (lf 53331750363153) (lf 53331750363153)) (node (lf 942131) (lf 882798992432857130) (lf 942131) (lf 942131))) (node (node (lf 14161240211) (lf 1117005965339246608) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 860280997248581652) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 7674593213570546450452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754468946108) (lf 909828285704781880) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 103914654638221) (lf 9150512894450206359592) (lf 103914654638221) (lf 103914654638221)) (node (lf 516143) (lf 1004410480452206634) (lf 516143) (lf 516143)) (node (lf 139103322218709) (lf 81371109064724) (lf 139103322218709) (lf 139103322218709)) (node (lf 3211559) (lf 945863681135755332) (lf 3211559) (lf 3211559))) (node (node (lf 127005338443943) (lf 109963377180726) (lf 127005338443943) (lf 127005338443943)) (node (lf 981897982089117834) (lf 122609103339594) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15369543845) (lf 909817291930681380) (lf 15369543845) (lf 15369543845)) (lf 3490145)))) (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 131954818023496) (lf 7046897705) (lf 7046897705)) (node (lf 7315628101) (lf 14966161512) (lf 7315628101) (lf 7315628101)) (node (lf 108807751456828358694338600) (lf 7231952430489609371686) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624369291) (lf 16913031292) (lf 13624369291) (lf 13624369291)) (node (lf 3154485289) (lf 9298167936022699835476) (lf 3154485289) (lf 3154485289)) (node (lf 133605092925651) (lf 882782498684698636) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 846774593460338738) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 100066027552796) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 860278799299035172) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 7305739396888977145876) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 882808886963765308) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 109962706092076) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 1004410481391730744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 70925010313305) (lf 765702103854563364) (lf 70925010313305) (lf 70925010313305)) (node (lf 3547567) (lf 990902975675990090) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 129204361715851) (lf 138552827412566) (lf 129204361715851) (lf 129204361715851)) (node (lf 114912858300559) (lf 6567779557548658819084) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 7748515307749944885286) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 774704907278172292) (lf 11543085072) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133603213631667) (lf 9298276037806919712880) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241820755) (lf 936825695286984716) (lf 6241820755) (lf 6241820755)) (node (lf 113643749955258445145505848) (lf 8117504239017405317170) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107144219) (lf 8265105201110486532124) (lf 6107144219) (lf 6107144219)) (node (lf 138001260044443) (lf 105014367027236) (lf 138001260044443) (lf 138001260044443)) (node (lf 8191345281055680184474) (lf 846758101054357524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018081) (lf 936852083834486844) (lf 17249018081) (lf 17249018081))) (node (node (lf 6509830161) (lf 9150539918246993887276) (lf 6509830161) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 122608163848252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 7674674287159932289060) (lf 942187) (lf 942187)) (lf 3391821))) (node (node (node (lf 11074183301) (lf 1080956280485314600) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 9150539933640156676168) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434569) (lf 747674509863337996) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194665) (lf 990883184735125542) (lf 7584194665) (lf 7584194665))) (node (node (lf 10035389081661512728588) (lf 14362001424) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 499769) (lf 1004413776973873164) (lf 499769) (lf 499769)) (node (lf 121510330671253) (lf 7453223277486374420500) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 7674728341350577111096) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 116559507521576) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570745373) (lf 1004417077253636134) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389402717) (lf 936830092259754004) (lf 8389402717) (lf 8389402717)) (node (lf 3473693) (lf 909834882774548548) (lf 3473693) (lf 3473693))) (node (node (lf 125905424130181) (lf 109962840309806) (lf 125905424130181) (lf 125905424130181)) (node (lf 12101532535098593321028) (lf 1004418178912763974) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8929278100447367282850) (lf 7748515306650433257508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277145))) (node (node (node (lf 1646727) (lf 13423370312) (lf 1646727) (lf 1646727)) (node (lf 103365704237220) (lf 9150539936938691559502) (lf 103365704237220) (lf 103365704237220)) (node (lf 132505178595529) (lf 7674674273965792755724) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577880243) (lf 936842186887659562) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329107) (lf 1080980466318344208) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669479) (lf 1004403881905946644) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917328870719638) (lf 6936741465019331723284) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754468700348) (lf 936849883469054008) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 121506572181645) (lf 9150539916047970631720) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 105014769811498) (lf 565315) (lf 565315)) (node (lf 1135030266232520916) (lf 7231871364596804927524) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326251) (lf 990899677141106756) (lf 3326251) (lf 3326251))) (node (node (lf 127005875364007) (lf 123157516910646) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436432453) (lf 122609505861712) (lf 5436432453) (lf 5436432453)) (node (lf 7047274535) (lf 936838889426518052) (lf 7047274535) (lf 7047274535)) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 12416524453) (lf 131955220676686) (lf 12416524453) (lf 12416524453)) (node (lf 12249052440094292082700) (lf 6789068428839538032652) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7315742795) (lf 828753596807315494) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 1008923977362178134) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583686697) (lf 9150566962934502342742) (lf 7583686697) (lf 7583686697)) (node (lf 120410953375891) (lf 7453376395475658784780) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 7674728338052042227762) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 116558702215196) (lf 14429905047) (lf 14429905047)) (node (lf 67623924883483) (lf 1004400584444756004) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072629275) (lf 828743701202665492) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445859000902036996286) (lf 891816086218522684) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 119858310889516) (lf 1269911) (lf 1269911)) (node (lf 43435608825863) (lf 105015709204536) (lf 43435608825863) (lf 43435608825863)) (node (lf 106390194929471084095537184) (lf 7305712384087305895972) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260741) (lf 114356457766992) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 1597456) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 131956428636256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 113813078204559) (lf 7305649320498383061004) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 7674737338654227218470) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 1008900880973791248) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322978) (lf 1004384090159480844) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133264076869) (lf 990868890010189836) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712122552) (lf 990889780731117618) (lf 16712122552) (lf 16712122552))) (node (node (lf 12550643867) (lf 9298167905236374257692) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 105014367191076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 7748515297854340235284) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 103361341489212) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 9150548925446248644652) (lf 303139) (lf 303139)) (node (lf 44535120453701) (lf 1004413780731969604) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 828752498369429540) (lf 1990885) (lf 1990885)) (lf 3440975))) (node (node (node (lf 4764917767) (lf 900827139401121836) (lf 4764917767) (lf 4764917767)) (node (lf 4094009357) (lf 8855401035659521736776) (lf 4094009357) (lf 4094009357)) (node (lf 62127843434513) (lf 7231889365801174908940) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541456) (lf 6936804527508742930474) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570453523) (lf 16643981328) (lf 5570453523) (lf 5570453523)) (node (lf 4093943829) (lf 1004423672578670604) (lf 4093943829) (lf 4093943829)) (node (lf 117112082825364) (lf 8117306064141126238228) (lf 117112082825364) (lf 117112082825364)) (node (lf 2072701) (lf 882806689014251576) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 131952670539816) (lf 86322065875085) (lf 86322065875085)) (node (lf 139100905906333) (lf 1004423674323501094) (lf 139100905906333) (lf 139100905906333)) (node (lf 6241820701) (lf 945837291514511380) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 7748569367438147846212) (lf 3522847) (lf 3522847))) (node (node (lf 1026913085091496068) (lf 119858445107246) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399365) (lf 122608834904134) (lf 14027399365) (lf 14027399365)) (node (lf 7047258181) (lf 882795694166409252) (lf 7047258181) (lf 7047258181)) (lf 3473755))) (node (node (node (lf 1646761) (lf 14228676692) (lf 1646761) (lf 1646761)) (node (lf 103365704188044) (lf 8855446074954330406990) (lf 103365704188044) (lf 103365704188044)) (node (lf 123159329751240) (lf 828739304498331660) (lf 123159329751240) (lf 123159329751240)) (node (lf 1126035163082014898) (lf 93465736970282) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14295408787) (lf 1117010363385823248) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925158) (lf 1004410478975811604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 6936777493816350752788) (lf 53332287348821) (lf 53332287348821)) (node (lf 115457138689183988937637950) (lf 945857082723811384) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117288054694580748428) (lf 9298122875837170237480) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 882810542271004722) (lf 1614019) (lf 1614019)) (node (lf 1135028616763703452) (lf 7748380198661611896868) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326257) (lf 936857580050448454) (lf 3326257) (lf 3326257))) (node (node (lf 8486322021408760414342) (lf 9150566945342316298294) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241738821) (lf 1004423677276291154) (lf 6241738821) (lf 6241738821)) (node (lf 16577781959) (lf 945846088949710884) (lf 16577781959) (lf 16577781959)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 119860995244116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806791) (lf 7453151215494289850380) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943787) (lf 7231970444888118886438) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020136461) (lf 1080987066810892384) (lf 3020136461) (lf 3020136461)) (node (lf 7583670289) (lf 9298276023513268551766) (lf 7583670289) (lf 7583670289)) (node (lf 8043744303020015894674) (lf 891789699281633292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9150697582724241866934) (lf 882803390479368242) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319061) (lf 136349911810076) (lf 1319061) (lf 1319061)) (node (lf 103916399648939) (lf 882810541331480612) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439179) (lf 7231970434992514236436) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067553) (lf 7674755365147364638780) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 138550008840236) (lf 1237135) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 122607895412792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890896033) (lf 801730899531415588) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211591) (lf 990907372917162066) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 10940022812) (lf 4630814725) (lf 4630814725)) (node (lf 4094009387) (lf 138554572243056) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092566125265038) (lf 738667310608580620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 909818391173873702) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 1080959575597105168) (lf 11745222795) (lf 11745222795)) (node (lf 3825623077) (lf 1004393985764278284) (lf 3825623077) (lf 3825623077)) (node (lf 5973385237) (lf 990868891083964428) (lf 5973385237) (lf 5973385237)) (node (lf 8389615675) (lf 7453331383668640809016) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 95668786282536) (lf 12550627467) (lf 12550627467)) (node (lf 4094124061) (lf 1004400584578973734) (lf 4094124061) (lf 4094124061)) (node (lf 53332555816989) (lf 882786898073387028) (lf 53332555816989) (lf 53332555816989)) (node (lf 3318163) (lf 7453376426261984362564) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 9150593961442522431532) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 122608700555332) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 7674692301558441803812) (lf 1990887) (lf 1990887)) (lf 3162451))) (node (node (node (lf 1368199) (lf 11678277678) (lf 1368199) (lf 1368199)) (node (lf 59927477723173) (lf 9150566955237920948296) (lf 59927477723173) (lf 59927477723173)) (node (lf 7584096337) (lf 6936777489418304241676) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541456) (lf 846770195413827626) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161191059) (lf 954876376337989648) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 860277698713649172) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 6789149498030877360148) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672121417788) (lf 891813887195267128) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506572230797) (lf 7896107275837910876200) (lf 121506572230797) (lf 121506572230797)) (node (lf 1135011022429847708) (lf 1004400584847409194) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 123709890977949) (lf 81370840498196) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260709) (lf 936856481880997956) (lf 3260709) (lf 3260709))) (node (node (lf 88859811120685952419553314) (lf 138550143057966) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 58829979639883) (lf 111063492919370) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693605) (lf 891802893421166628) (lf 7315693605) (lf 7315693605)) (lf 3375457))) (node (node (node (lf 5033517067) (lf 14631329882) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 9298239990318203011150) (lf 96218744414351) (lf 96218744414351)) (node (lf 131956429430984) (lf 7674692288364302270476) (lf 131956429430984) (lf 131956429430984)) (node (lf 1024085) (lf 828760193877082162) (lf 1024085) (lf 1024085))) (node (node (lf 14295408773) (lf 1117024657037197328) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 945860935041040404) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 7674647256766074994708) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105567) (lf 101162318233656) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 9150666016837537234984) (lf 270359) (lf 270359)) (node (lf 1613893) (lf 105015306551346) (lf 1613893) (lf 1613893)) (node (lf 778331) (lf 747687705345048612) (lf 778331) (lf 778331)) (node (lf 3506487) (lf 108858899759174) (lf 3506487) (lf 3506487))) (node (node (lf 31338833174565) (lf 117660227125306) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241738765) (lf 122610311200856) (lf 6241738765) (lf 6241738765)) (node (lf 62129454243913) (lf 990882085223497764) (lf 62129454243913) (lf 62129454243913)) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3342701) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 116561655005256) (lf 3825541157) (lf 3825541157)) (node (lf 7315628113) (lf 122610311299164) (lf 7315628113) (lf 7315628113)) (node (lf 108807751488355205487820872) (lf 7231925408891845099558) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476787339) (lf 16644333688) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 9150566961834990714964) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438002440724053245970) (lf 7305793435686459179020) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798679) (lf 7674692309255023198258) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237127) (lf 9150359765465805717532) (lf 1237127) (lf 1237127)) (node (lf 12416639145) (lf 105013293416468) (lf 12416639145) (lf 12416639145)) (node (lf 66526963769417) (lf 801722104780570644) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056383) (lf 7453367414664683094076) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 95669054717996) (lf 778263) (lf 778263)) (node (lf 954873085387358340) (lf 122607492759602) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1827031) (lf 7674611236765148987428) (lf 1827031) (lf 1827031)) (node (lf 3506491) (lf 936859780415881290) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 102815948431499) (lf 123159664394326) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 666609717912698892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533805) (lf 7305793449980110340134) (lf 8389533805) (lf 8389533805))) (node (node (lf 85771370446980) (lf 927833887449874448) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 9150666047623862812768) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 909804097791148044) (lf 48933972369477) (lf 48933972369477)) (node (lf 8120901689) (lf 8117477217419641045042) (lf 8120901689) (lf 8120901689))) (node (node (lf 1269787) (lf 9150485866255372320796) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1004417077119418404) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855819) (lf 846758099712180244) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050865) (lf 936852082492309564) (lf 17249050865) (lf 17249050865))) (node (node (lf 1318945) (lf 9150485875051465343020) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 990896933999181884) (lf 127008023109831) (lf 127008023109831)) (node (lf 1153045214564843680) (lf 7231952429390097743908) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457353) (lf 120953527664732) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000375941) (lf 1008913529384468508) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 7896161336625625464904) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583965263) (lf 7231871351402665394188) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 91266445148198) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 927837190347636870) (lf 13422362640) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3422855189) (lf 882810539720867852) (lf 3422855189) (lf 3422855189)) (node (lf 121510330785989) (lf 6936714443421567451156) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599003) (lf 846777892263657528) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 100066832859176) (lf 33537050976269) (lf 33537050976269)) (node (lf 4094009373) (lf 1004410480183771174) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 909808495569223700) (lf 6510321749) (lf 6510321749)) (node (lf 3326229) (lf 891820485607211076) (lf 3326229) (lf 3326229))) (node (node (lf 88255274378863047984037892) (lf 8855256906177794457646) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 107764958199876) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925283) (lf 7305793448880598712356) (lf 1925283) (lf 1925283)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (node (lf 103915460059277) (lf 9298276015816687157320) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843385361) (lf 6936804511016068513804) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896979) (lf 882798992701292586) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161436819) (lf 1135020364117164048) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 1004396185324437524) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 747678907909849108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153060609606779068) (lf 8117477220718175928376) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506840682637) (lf 7896161319033439420456) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 105014769680426) (lf 1564859) (lf 1564859)) (node (lf 123709890928797) (lf 6567788577942053109796) (lf 123709890928797) (lf 123709890928797)) (node (lf 3309863) (lf 990899676335767620) (lf 3309863) (lf 3309863))) (node (node (lf 100616656707719) (lf 113261912113206) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 122609103372362) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15369535652) (lf 7748569349845961801764) (lf 15369535652) (lf 15369535652)) (lf 3514795)))) (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (node (lf 101716168335525) (lf 136352864600136) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241689613) (lf 6051198665889813790732) (lf 6241689613) (lf 6241689613)) (node (lf 108807751488355205487591464) (lf 7305739406784581795878) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624500363) (lf 963880277192015907) (lf 13624500363) (lf 13624500363)) (node (lf 3154485265) (lf 9150666041026793046100) (lf 3154485265) (lf 3154485265)) (node (lf 118211795902611) (lf 8117450174931155845132) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130775) (lf 846774593728774194) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 102265050841116) (lf 14429642899) (lf 14429642899)) (node (lf 136351858475176) (lf 1004393987374891044) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398278219) (lf 7453313349478921994260) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958111) (lf 8117450201319434911804) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 113261241024556) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1004411580903374904) (lf 1630279) (lf 1630279)) (node (lf 53332555800609) (lf 6789203550022498926628) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178821) (lf 990902975944425546) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6862972516324592599178) (lf 131956025983066) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405666967751) (lf 6789140486433576091660) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 882796792335859750) (lf 1957999) (lf 1957999))) (node (node (lf 94568470126724) (lf 900814488306286608) (lf 94568470126724) (lf 94568470126724)) (node (lf 133602945163411) (lf 122606687084582) (lf 133602945163411) (lf 133602945163411)) (node (lf 5704933445) (lf 936825695555420172) (lf 5704933445) (lf 5704933445)) (node (lf 17181909238) (lf 936846586007912498) (lf 17181909238) (lf 17181909238))) (node (node (lf 6107389979) (lf 8265123215508996046876) (lf 6107389979) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 122606553071652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 7305793440084505690132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248952545) (lf 945859281747066940) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319069) (lf 9298113870836938735660) (lf 1319069) (lf 1319069)) (node (lf 8486466154191170060422) (lf 891820491177246788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 7748461263454904713252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357))) (node (node (node (lf 13221666949) (lf 11544059948) (lf 13221666949) (lf 13221666949)) (node (lf 4094009381) (lf 9298113886230101524552) (lf 4094009381) (lf 4094009381)) (node (lf 44535523123217) (lf 747674510937079820) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194641) (lf 91266713714726) (lf 7584194641) (lf 7584194641))) (node (node (lf 1204243) (lf 14630469648) (lf 1204243) (lf 1204243)) (node (lf 3825508373) (lf 1004418175020449804) (lf 3825508373) (lf 3825508373)) (node (lf 120960574963908) (lf 7674584206371291693076) (lf 120960574963908) (lf 120960574963908)) (node (lf 16846250171) (lf 7748515317645549535288) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127537679366701088780) (lf 117659019165736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399599773) (lf 1004418176765280294) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510321693) (lf 8117504222524730900500) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 8117477227315245695044) (lf 3522845) (lf 3522845))) (node (node (lf 774711505958748292) (lf 113261375242286) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 114912455614661) (lf 108864469663814) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 882795692824231972) (lf 1876069) (lf 1876069)) (lf 3293529))) (node (node (node (lf 1384581) (lf 13825761358) (lf 1384581) (lf 1384581)) (node (lf 95119165653132) (lf 8265105228598277226574) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353743) (lf 828739303156154380) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315731) (lf 936842187961401386) (lf 16846315731) (lf 16846315731))) (node (node (lf 5704491029) (lf 1117009263874179088) (lf 5704491029) (lf 5704491029)) (node (lf 100617327796375) (lf 860290892853379092) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 765693306419363860) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056891) (lf 8117504242315940200504) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 8265105207707556298792) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 122606955888682) (lf 581699) (lf 581699)) (node (lf 1008927827197329564) (lf 7305658340891777351716) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3408175) (lf 990899677409542212) (lf 3408175) (lf 3408175))) (node (node (lf 6715398561535624495238) (lf 131953610063926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6241787979) (lf 1004423677142073424) (lf 6241787979) (lf 6241787979)) (node (lf 6912794663) (lf 936838889694953508) (lf 6912794663) (lf 6912794663)) (lf 3260771)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 101166412513444) (lf 136353267253326) (lf 101166412513444) (lf 101166412513444)) (node (lf 12249124504285802479628) (lf 6936642381429482881036) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7315742763) (lf 8117396146029278461990) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559941) (lf 1117010363385823267) (lf 15944059559941) (lf 15944059559941)) (node (lf 7583686673) (lf 8855446079352376918102) (lf 7583686673) (lf 7583686673)) (node (lf 133605092909203) (lf 7674737324360576057356) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 7748515314347014651954) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237141) (lf 117658213859356) (lf 1237141) (lf 1237141)) (node (lf 94902964506261946789871642) (lf 860288694903832612) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357961290) (lf 8117396136133673811988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105473) (lf 8117459208518689669180) (lf 2105473) (lf 2105473))) (node (node (lf 1269903) (lf 123156845821996) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 122607895248952) (lf 47834057990151) (lf 47834057990151)) (node (lf 106390194929471084095471648) (lf 7453286336677250744356) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293509) (lf 990906274210873424) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 113260637044752) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 136354475212896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 7453223273088327909388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 891803991590617126) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 1080958476085461008) (lf 5301723147) (lf 5301723147)) (node (lf 1089971177395601554) (lf 860277698176778252) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241853525) (lf 76972793987084) (lf 6241853525) (lf 6241853525)) (node (lf 140754200477880) (lf 990889781536456754) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14698127515) (lf 9298275991627431346204) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 122606553235492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 882786896731209748) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195139) (lf 990895279094595644) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 8855419034664868462636) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 936856487451033668) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 828752498637864996) (lf 1876163) (lf 1876163)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 1008900885470511148) (lf 4765048839) (lf 4765048839)) (node (lf 7315365933) (lf 9150548940839411433544) (lf 7315365933) (lf 7315365933)) (node (lf 6510223433) (lf 7674611223571009454092) (lf 6510223433) (lf 6510223433)) (node (lf 17181843694) (lf 7231952432688632627242) (lf 17181843694) (lf 17181843694))) (node (node (lf 10134659219) (lf 16912449552) (lf 10134659219) (lf 10134659219)) (node (lf 499749) (lf 105012756545548) (lf 499749) (lf 499749)) (node (lf 990909030104334484) (lf 738671709728833556) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389501021) (lf 882806689282687032) (lf 8389501021) (lf 8389501021))) (node (node (lf 103914386186389) (lf 136350717116456) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916332482716) (lf 122606687420454) (lf 103916332482716) (lf 103916332482716)) (node (lf 8389369885) (lf 8117513229723985657876) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 936856480538820676) (lf 3178789) (lf 3178789))) (node (node (lf 1026915284114751620) (lf 123156980039726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114362699792580) (lf 122608834936902) (lf 114362699792580) (lf 114362699792580)) (node (lf 7047258149) (lf 7674737337554715590692) (lf 7047258149) (lf 7047258149)) (lf 3490139))) (node (node (node (lf 109962438164612) (lf 14362632278) (lf 109962438164612) (lf 109962438164612)) (node (lf 1433647) (lf 9150593980134220103758) (lf 1433647) (lf 1433647)) (node (lf 131955422773448) (lf 7231970430594467725324) (lf 131955422773448) (lf 131955422773448)) (node (lf 8389599317) (lf 6936804531906789441586) (lf 8389599317) (lf 8389599317))) (node (node (lf 117108525670547) (lf 1080987063388209168) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 1004411578487455764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 7231925398996240449556) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105595) (lf 945857084065988664) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939732) (lf 8855446054063609479208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 1004410480989077554) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471708) (lf 747687704002871332) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3359031) (lf 936857581124190278) (lf 3359031) (lf 3359031))) (node (node (lf 8486322024707295297670) (lf 109963645616186) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480645) (lf 122609640210514) (lf 7315480645) (lf 7315480645)) (node (lf 16577781927) (lf 90166933520420) (lf 16577781927) (lf 16577781927)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 123159530176596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 7674512144379207122956) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 7674692302657953431590) (lf 16846250187) (lf 16846250187))) (node (node (lf 80999653353768227677749252) (lf 1117015865977405536) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583637521) (lf 9150593986731289870426) (lf 7583637521) (lf 7583637521)) (node (lf 8929188018558074372242) (lf 7674755338759085572108) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2039929) (lf 882803390747803698) (lf 2039929) (lf 2039929))) (node (node (lf 12416458901) (lf 138548935098396) (lf 12416458901) (lf 12416458901)) (node (lf 103916399648923) (lf 1004410480049553444) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139091) (lf 7305757411287486660628) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034801) (lf 909830484728037436) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 7600959372857044434988) (lf 1564823) (lf 1564823)) (node (lf 118211393167559) (lf 1004410481660166204) (lf 118211393167559) (lf 118211393167559)) (node (lf 1153045214564942032) (lf 8117369123332002562084) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260743) (lf 115455969394770) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 13087506460) (lf 1155205) (lf 1155205)) (node (lf 3020251149) (lf 138555109113976) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092016033906830) (lf 8117306059743079727116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 909818391442309158) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 1116988373152940048) (lf 13892706443) (lf 13892706443)) (node (lf 3825623061) (lf 1004396184787566604) (lf 3825623061) (lf 3825623061)) (node (lf 6241820741) (lf 76973062553612) (lf 6241820741) (lf 6241820741)) (node (lf 8255332443) (lf 7674692312553558081592) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 7895990182247599030312) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 860288695038050342) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 891794095985967124) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 7674737355146901635140) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 9150666019036560490540) (lf 1368227) (lf 1368227)) (node (lf 57730333745223) (lf 990899682979577924) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 846766895805202468) (lf 1892547) (lf 1892547)) (lf 3195219))) (node (node (node (lf 1630343) (lf 11677491246) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 8855446071655795523656) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223377) (lf 7231925394598193938444) (lf 6510223377) (lf 6510223377)) (node (lf 17181843664) (lf 846770195682263082) (lf 17181843664) (lf 17181843664))) (node (node (lf 12013723795) (lf 963883575726948368) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 1004392886789505044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 6936723450620822208532) (lf 65426915254343) (lf 65426915254343)) (node (lf 139105067049149) (lf 891813888269008952) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730843) (lf 8265042157312772997160) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551150084252) (lf 1004403883382341674) (lf 138551150084252) (lf 138551150084252)) (node (lf 139103053766869) (lf 81371108933652) (lf 139103053766869) (lf 139103053766869)) (node (lf 3309861) (lf 945863679793578052) (lf 3309861) (lf 3309861))) (node (node (lf 88859811084653856798556166) (lf 9150512897748741242926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 122609103208522) (lf 129207314800843) (lf 129207314800843)) (node (lf 827461) (lf 7674755351953225105444) (lf 827461) (lf 827461)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 15033720928) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 9298276019115222040654) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 846753701665669132) (lf 1728595) (lf 1728595)) (node (lf 13724936103172049240148) (lf 828760195219259442) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 954848892909928580) (lf 1135039055815114768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655849) (lf 1004418175557320724) (lf 3825655849) (lf 3825655849)) (node (lf 66526426882121) (lf 7748434233061047418900) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105535) (lf 990893080071340088) (lf 2105535) (lf 2105535))) (node (node (lf 270351) (lf 9298239969427482083368) (lf 270351) (lf 270351)) (node (lf 5704851525) (lf 990896933328093234) (lf 5704851525) (lf 5704851525)) (node (lf 778327) (lf 6567806592340562624548) (lf 778327) (lf 778327)) (node (lf 3522871) (lf 7748569370736682729546) (lf 3522871) (lf 3522871))) (node (node (lf 57727112241189) (lf 123157785346106) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480589) (lf 12818645080) (lf 7315480589) (lf 7315480589)) (node (lf 66528037642313) (lf 90167202086948) (lf 66528037642313) (lf 66528037642313)) (lf 3342697))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 7046766629) (lf 117661166649416) (lf 7046766629) (lf 7046766629)) (node (lf 6241787917) (lf 122610311331932) (lf 6241787917) (lf 6241787917)) (node (lf 108807751488355205487820840) (lf 7674647266661679644710) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 8855446078252865290324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102158438020455122562727954) (lf 7453367388276404027404) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 846774592386596914) (lf 7986667575) (lf 7986667575))) (node (node (lf 1499287) (lf 95667980976156) (lf 1499287) (lf 1499287)) (node (lf 136901614297257) (lf 105013293449236) (lf 136901614297257) (lf 136901614297257)) (node (lf 103972048137830297584173128) (lf 6936804515414115024916) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2023663) (lf 7674728343549600366652) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 100067101294636) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 860290895269298232) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1827023) (lf 765702102512386084) (lf 1827023) (lf 1827023)) (node (lf 3522875) (lf 990902974870650954) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 129205167038635) (lf 131955757547606) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 6125057699778824273932) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930605) (lf 7453367402570055188518) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 94567463469188) (lf 1080956277062172688) (lf 94567463469188) (lf 94567463469188)) (node (lf 3959873587) (lf 9298240000213807661152) (lf 3959873587) (lf 3959873587)) (node (lf 5973385299) (lf 936825694213242892) (lf 5973385299) (lf 5973385299)) (node (lf 70926621024345) (lf 7748569357542543196210) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1946378259) (lf 9298059818845317169180) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109995) (lf 945860936114782244) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 8117414150532183326740) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050849) (lf 8117504244514963456060) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214830097) (lf 8265069181109560524844) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 1004423675799896124) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 843877) (lf 7305739405685070168100) (lf 843877) (lf 843877)) (lf 3490121))) (node (node (node (lf 11074117765) (lf 11275624488) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 8265096218100487585864) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465169) (lf 7305658327697637818380) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 91266713583654) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 13825064976) (lf 5435957263) (lf 5435957263)) (node (lf 417829) (lf 1004410478438940684) (lf 417829) (lf 417829)) (node (lf 121510330785941) (lf 7231862348601457147924) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598971) (lf 7305793459875714990136) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 102265856147496) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389107757) (lf 1004411579695415334) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057749) (lf 909808495837659156) (lf 68725987057749) (lf 68725987057749)) (node (lf 3375389) (lf 7674755369545411149892) (lf 3375389) (lf 3375389))) (node (node (lf 95119098552453) (lf 102266258800686) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877828) (lf 122608700719172) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 7453367401470543560740) (lf 1990851) (lf 1990851)) (lf 3424599))) (node (node (node (lf 13356032135) (lf 12483584058) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 8265096221399022469198) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192721) (lf 7231952416195958210572) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 7674755355251759988778) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 963886874261880848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 860285395295158292) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 747678908983590932) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609606779068) (lf 909828286778523704) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719763613) (lf 8265096200508301541416) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564855) (lf 122606955724842) (lf 1564855) (lf 1564855)) (node (lf 139103322218653) (lf 6789149506826970382372) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162411) (lf 107759119564868) (lf 3162411) (lf 3162411))) (node (node (lf 127005875314855) (lf 116560447045686) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 1004418179583852624) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1892455) (lf 936838888352776228) (lf 1892455) (lf 1892455)) (lf 3539297)))) (node (node (node (node (lf 286739) (lf 3178869) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 138551887888456) (lf 11342766245) (lf 11342766245)) (node (lf 7315431437) (lf 6124985642184786214924) (lf 7315431437) (lf 7315431437)) (node (lf 108807751488355205353373736) (lf 7453313359374526644262) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7453250302387237781643) (lf 1008919577168183374) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583686701) (lf 9298276022413756923988) (lf 7583686701) (lf 7583686701)) (node (lf 120410819158163) (lf 882782499758440460) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130743) (lf 7305793456577180106802) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 109961632350236) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 860280998322323492) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 7674674278363839266836) (lf 67626206978123) (lf 67626206978123)) (node (lf 1958079) (lf 882808888037507132) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 116559775957036) (lf 1564833) (lf 1564833)) (node (lf 47834058006599) (lf 1004413779926663224) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194929471084095537232) (lf 6936777502612443775012) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3195205) (lf 111057923014730) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 8633913991695816810658) (lf 136354072559706) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912858267791) (lf 6936714439023520940044) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 882796793409601574) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 927836086473162768) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 122608700391487) (lf 133603213598867) (lf 133603213598867)) (node (lf 46734814781461) (lf 945832894541742092) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477880) (lf 936846586276347954) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537361555) (lf 9298140883638609985564) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 1004423674189283364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 7453367392674450538516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1157563659344281824) (lf 990895278289256508) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 15100813469) (lf 8265105209906579554348) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 1004411581708681284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 828752497295687716) (lf 1892581) (lf 1892581)) (lf 3359055))) (node (node (node (lf 13221798021) (lf 13087637548) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 8043744296414825070664) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192783) (lf 747674511205515276) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584161873) (lf 7231925411090868355114) (lf 7584161873) (lf 7584161873))) (node (node (lf 3422724115) (lf 15033171984) (lf 3422724115) (lf 3422724115)) (node (lf 466981) (lf 105012756414476) (lf 466981) (lf 466981)) (node (lf 990909030104334484) (lf 7748371182666264117268) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846119099) (lf 882806687940509752) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 119858042454056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 122606687289382) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725987057693) (lf 936830093333495828) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359007) (lf 909834883848290372) (lf 3359007) (lf 3359007))) (node (node (lf 1026915284316102818) (lf 116559910174766) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490512069) (lf 122608834773062) (lf 13490512069) (lf 13490512069)) (node (lf 7315726437) (lf 8117450188125295378468) (lf 7315726437) (lf 7315726437)) (lf 3359067))) (node (node (node (lf 1646725) (lf 13826023502) (lf 1646725) (lf 1646725)) (node (lf 103365704237196) (lf 8855401038958056620110) (lf 103365704237196) (lf 103365704237196)) (node (lf 132506252353737) (lf 8117396131735627300876) (lf 132506252353737) (lf 132506252353737)) (node (lf 16846315699) (lf 936842188229836842) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 1008923970718318608) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 1004406080929234964) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 765693307493105684) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1056879) (lf 936849884542795832) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 8855401018067335692328) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 1004403883919212594) (lf 614467) (lf 614467)) (node (lf 9298167940976811344028) (lf 7453232293481722200100) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3211569) (lf 107759388131396) (lf 3211569) (lf 3211569))) (node (node (lf 8486322024707362447522) (lf 136351656640566) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315529803) (lf 122609505992784) (lf 7315529803) (lf 7315529803)) (node (lf 16040911047) (lf 945846087607533604) (lf 16040911047) (lf 16040911047)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 138552290541646) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 7231790286609372577804) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 828753597881057318) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 1008926176385433690) (lf 1946296333) (lf 1946296333)) (node (lf 3020234769) (lf 9150593984532266614870) (lf 3020234769) (lf 3020234769)) (node (lf 133605361344659) (lf 891789697939456012) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 882803389405626418) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416376981) (lf 123155772080156) (lf 12416376981) (lf 12416376981)) (node (lf 94905178124558541550665754) (lf 1004403882979688484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 828743702276407316) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 891816087292264508) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 131952938975276) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 1004423675531460664) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106390194929471083827036192) (lf 7674647265562168016932) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3342661) (lf 990906274479308880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 123156241842192) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 138553498501216) (lf 1417261) (lf 1417261)) (node (lf 8191291231262545068174) (lf 7674584201973245181964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 891803992664358950) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 11677319184) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376418857106) (lf 1004392886252634124) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385285) (lf 76973062422540) (lf 5973385285) (lf 5973385285)) (node (lf 17181909176) (lf 97863783481394) (lf 17181909176) (lf 17181909176))) (node (node (lf 12550627475) (lf 94569274638376) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 1004396186532397094) (lf 1548349) (lf 1548349)) (node (lf 6510321755) (lf 8117450179329202356244) (lf 6510321755) (lf 6510321755)) (node (lf 3219847) (lf 990895279363031100) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 9150566939844758159404) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 1004417079266902084) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 7231970443788607258660) (lf 1876131) (lf 1876131)) (lf 3490127))) (node (node (node (lf 1171591) (lf 1008913530458210348) (lf 1171591) (lf 1171591)) (node (lf 7315234829) (lf 9298122893429356281928) (lf 7315234829) (lf 7315234829)) (node (lf 7583965257) (lf 765688909715030028) (lf 7583965257) (lf 7583965257)) (node (lf 16175186128) (lf 828755795830571050) (lf 16175186128) (lf 16175186128))) (node (node (lf 10403094675) (lf 1008916274136809488) (lf 10403094675) (lf 10403094675)) (node (lf 499733) (lf 122604942589964) (lf 499733) (lf 499733)) (node (lf 120960574849172) (lf 738671709997269012) (lf 120960574849172) (lf 120960574849172)) (node (lf 8389500989) (lf 7453376419664914595896) (lf 8389500989) (lf 8389500989))) (node (node (lf 121506572230805) (lf 138549740404776) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551150198956) (lf 105014501408806) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709890978005) (lf 945837292588253204) (lf 123709890978005) (lf 123709890978005)) (node (lf 3195173) (lf 8117504248913009967172) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 131953073193006) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1004417079669555274) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 891802892078989348) (lf 893029) (lf 893029)) (lf 3539291))) (node (node (node (lf 1138699) (lf 14362894422) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 9298167932724164952142) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430990) (lf 7305757406889440149516) (lf 131956429430990) (lf 131956429430990)) (node (lf 1024121) (lf 7231952437086679138354) (lf 1024121) (lf 1024121))) (node (node (lf 10537312389) (lf 1117015860944044048) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 1004413777510744084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 7305712375291212873748) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105591) (lf 990893079266000952) (lf 2105591) (lf 2105591))) (node (node (lf 8117414155484147122316) (lf 9150593959243499175976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 891817741525762098) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 8117315080136474017828) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 936857581392625734) (lf 3408183) (lf 3408183))) (node (node (lf 1384489) (lf 113262180548666) (lf 1384489) (lf 1384489)) (node (lf 5033730061) (lf 122609640243282) (lf 5033730061) (lf 5033730061)) (node (lf 15503777959) (lf 90167201955876) (lf 15503777959) (lf 15503777959)) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 131955623329876) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 7748299120674179547148) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250155) (lf 846767995316830246) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293049483) (lf 783712100156669968) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369155862459154472) (lf 9298167939321234718810) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 8929206032956583854226) (lf 909804096448970764) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440164409) (lf 7674737345251296985138) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1515669) (lf 7896107269240841109532) (lf 1515669) (lf 1515669)) (node (lf 138001394393267) (lf 1004411579561197604) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439131) (lf 7453331363877431509012) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034785) (lf 8117477222917199183932) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 7896107278036934131756) (lf 1826967) (lf 1826967)) (node (lf 127007486189767) (lf 1004411581171810364) (lf 127007486189767) (lf 127007486189767)) (node (lf 1013431976714698912) (lf 801730900605157412) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293511) (lf 115455969525842) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1220741) (lf 900827138327379996) (lf 1220741) (lf 1220741)) (node (lf 7315234859) (lf 7896134315027861192776) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 738667311682322444) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 936839987864404006) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 1135002771930857488) (lf 11745222791) (lf 11745222791)) (node (lf 466995) (lf 860288693293219852) (lf 466995) (lf 466995)) (node (lf 6241820693) (lf 6125057704176870785044) (lf 6241820693) (lf 6241820693)) (node (lf 8255135803) (lf 846777890921480248) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 8264925063722461151272) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 1004403883113906214) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369947) (lf 891794097059708948) (lf 8389369947) (lf 8389369947)) (node (lf 3457297) (lf 891820484265033796) (lf 3457297) (lf 3457297))) (node (node (lf 1400995) (lf 9298239971626505338924) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 1004423676336767044) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892515) (lf 8117414159328276348964) (lf 1892515) (lf 1892515)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 13087653934) (lf 11208351879) (lf 11208351879)) (node (lf 59927477723149) (lf 9150593976835685220424) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965201) (lf 8117369110137863028748) (lf 7583965201) (lf 7583965201)) (node (lf 1990771) (lf 7453367404769078444074) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 1008919572671741968) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 860278798225293332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 7231871355800711905300) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224522429) (lf 891813888537444408) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521223348365) (lf 8855337967672552390696) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 1004406082405629994) (lf 516155) (lf 516155)) (node (lf 121510733455517) (lf 990873288862040084) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326245) (lf 8117513256112264724548) (lf 3326245) (lf 3326245))) (node (node (lf 100617059377319) (lf 8855446057362144362542) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439435) (lf 1004423676739420234) (lf 120410416439435) (lf 120410416439435)) (node (lf 827429) (lf 8117477209723059650596) (lf 827429) (lf 827429)) (lf 3440993))) (node (node (node (lf 10403029131) (lf 15033983072) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 8265105231896812109908) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033618231379) (lf 8117414146134136815628) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 7231970451485188653106) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 92369446043676) (lf 1237015) (lf 1237015)) (node (lf 8120639543) (lf 105013293285396) (lf 8120639543) (lf 8120639543)) (node (lf 53332287332425) (lf 801722103438393364) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056439) (lf 990893080339775544) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 9298275998224501112872) (lf 221207) (lf 221207)) (node (lf 97926681115941660810297348) (lf 1004423675128807474) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 6789167521225479897124) (lf 778319) (lf 778319)) (node (lf 3359035) (lf 936859779073704010) (lf 3359035) (lf 3359035))) (node (node (lf 3825541159) (lf 131953878499386) (lf 3825541159) (lf 3825541159)) (node (lf 6241787973) (lf 14966128728) (lf 6241787973) (lf 6241787973)) (node (lf 66528037642281) (lf 7231889380094826070054) (lf 66528037642281) (lf 66528037642281)) (lf 3178861))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (node (lf 57728185999397) (lf 123158724870216) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315529741) (lf 12818677864) (lf 7315529741) (lf 7315529741)) (node (lf 108807456308923179341512744) (lf 6936804525309719674918) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11476885643) (lf 16912769148) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9150593983432754987092) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953392339) (lf 7674728317161321299980) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 8117414167024857743410) (lf 16712130803) (lf 16712130803))) (node (node (lf 1761431) (lf 8855220867485170778140) (lf 1761431) (lf 1761431)) (node (lf 16711622839) (lf 122605479493652) (lf 16711622839) (lf 16711622839)) (node (lf 12691900403601495457864) (lf 7231952420594004721684) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2023647) (lf 7748515319844572790844) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 102266124582956) (lf 1319067) (lf 1319067)) (node (lf 8412670170696942895236) (lf 1004406083345154104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1843297) (lf 765702103586127908) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 111057922883658) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 102816082649227) (lf 136353804124246) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967755) (lf 6272631652368769122316) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389500973) (lf 7674728331454972461094) (lf 8389500973) (lf 8389500973))) (node (node (lf 94568470126730) (lf 1116985074618007568) (lf 94568470126730) (lf 94568470126730)) (node (lf 102816619585683) (lf 9298276029010826690656) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369429) (lf 8117504218126684389388) (lf 48933972369429) (lf 48933972369429)) (node (lf 66527500640313) (lf 936846584934170674) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 9150512887853136592924) (lf 3959660571) (lf 3959660571)) (node (lf 138001260109979) (lf 1004418176631062564) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675210) (lf 846758100785922068) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018097) (lf 936852083566051388) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830173) (lf 8855364991469339918380) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 105015977771068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 876647) (lf 7453313358275015016484) (lf 876647) (lf 876647)) (lf 3375437))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723179) (lf 8855392028460266979400) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412361) (lf 7674593209172499939340) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 990883184466690086) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957261) (lf 14227767312) (lf 5435957261) (lf 5435957261)) (node (lf 417813) (lf 1004411577950584844) (lf 417813) (lf 417813)) (node (lf 117112149942421) (lf 7305649324896429572116) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 7453367412465659838520) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 109962437656616) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 1004413778718703654) (lf 8389107741) (lf 8389107741)) (node (lf 53332555767837) (lf 7748569341049868779540) (lf 53332555767837) (lf 53332555767837)) (node (lf 3391773) (lf 7748542345840383574084) (lf 3391773) (lf 3391773))) (node (node (lf 125905692598437) (lf 8855274920576303972398) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532535098593321030) (lf 1004413780866187334) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1990819) (lf 7674728330355460833316) (lf 1990819) (lf 1990819)) (lf 3490135))) (node (node (node (lf 1384583) (lf 13087752250) (lf 1384583) (lf 1384583)) (node (lf 846771849111306380) (lf 8855392031758801862734) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085573321) (lf 7453313345080875483148) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880275) (lf 909820590465564714) (lf 16577880275) (lf 16577880275))) (node (node (lf 1220629) (lf 1008922871206674448) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1004400583371014164) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951430) (lf 747678909252026388) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104999932092) (lf 909828287046959160) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 103914386137229) (lf 8855392010868080934952) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 1004423674591936554) (lf 1564847) (lf 1564847)) (node (lf 139103053717661) (lf 6936723459416915230756) (lf 139103053717661) (lf 139103053717661)) (node (lf 3195179) (lf 107759388000324) (lf 3195179) (lf 3195179))) (node (node (lf 100617059360903) (lf 117659958689846) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 114362027802704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047274567) (lf 8117504231320823922724) (lf 7047274567) (lf 7047274567)) (lf 3162467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 116562057658446) (lf 12416524455) (lf 12416524455)) (node (lf 7315628045) (lf 6567707499954620760076) (lf 7315628045) (lf 7315628045)) (node (lf 1925227) (lf 7674674288259443916838) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 1080977171206242382) (lf 1155085) (lf 1155085)) (node (lf 3154452497) (lf 8265123247394833252438) (lf 3154452497) (lf 3154452497)) (node (lf 133605361377491) (lf 882782500026875916) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 7453367409167124955186) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 113260167282716) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 860285396368900132) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 7748461254658811691028) (lf 51133398212635) (lf 51133398212635)) (node (lf 1827007) (lf 882808888305942588) (lf 1827007) (lf 1827007))) (node (node (lf 1826977) (lf 117659287601196) (lf 1826977) (lf 1826977)) (node (lf 56630151028807) (lf 1004418177973239864) (lf 56630151028807) (lf 56630151028807)) (node (lf 106389051217826615441096736) (lf 7231925407792333471780) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3227973) (lf 114356189331536) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 1335312) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 138553095848026) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405666967695) (lf 7231862344203410636812) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449731119) (lf 882796793678037030) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 963864884028997648) (lf 3154255887) (lf 3154255887)) (node (lf 837769598262853778) (lf 860268902083624972) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5704933397) (lf 945832894810177548) (lf 5704933397) (lf 5704933397)) (node (lf 140754200477880) (lf 8117513246216660074546) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537361547) (lf 9150593952646429409308) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 105014367158308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 7674728321559367811092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 103361073053756) (lf 3162371) (lf 3162371))) (node (node (lf 1843361) (lf 8855401020266358947884) (lf 1843361) (lf 1843361)) (node (lf 1646665) (lf 909834889686761540) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 8117396144929766834212) (lf 1925349) (lf 1925349)) (lf 3408207))) (node (node (node (lf 1105927) (lf 900814494413422636) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 8265105225299742343240) (lf 7315234853) (lf 7315234853)) (node (lf 53331750412305) (lf 6936741460621285212172) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991999184976) (lf 7674647268860702900266) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570207763) (lf 16107044880) (lf 5570207763) (lf 5570207763)) (node (lf 466965) (lf 122604942458892) (lf 466965) (lf 466965)) (node (lf 120960574963860) (lf 738671708655091732) (lf 120960574963860) (lf 120960574963860)) (node (lf 9298289549712696230074) (lf 8117450199120411656248) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 123156577386536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 990896932522786854) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369941) (lf 936830093601931284) (lf 8389369941) (lf 8389369941)) (node (lf 3490079) (lf 909834884116725828) (lf 3490079) (lf 3490079))) (node (node (lf 8412490009117514285188) (lf 117659421818926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 1004423676470984774) (lf 14027399367) (lf 14027399367)) (node (lf 860261) (lf 882795693897973796) (lf 860261) (lf 860261)) (lf 3391835))) (node (node (node (lf 13490266245) (lf 14228414548) (lf 13490266245) (lf 13490266245)) (node (lf 846771849111306380) (lf 9150548944137946316878) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1080987069898670280) (lf 828739304229896204) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16309182643) (lf 93465736839210) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 1080981565829988368) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 882810540257738772) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 6789203541226405904404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 936849884811231288) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 9150548923247225389096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 1004406082942500914) (lf 680003) (lf 680003)) (node (lf 1135030266232520860) (lf 7674593222366639472676) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3244337) (lf 7674755370644922777670) (lf 3244337) (lf 3244337))) (node (node (lf 8486285992611741450374) (lf 138550679928886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436432397) (lf 122609506025552) (lf 5436432397) (lf 5436432397)) (node (lf 16040911015) (lf 945846088681275428) (lf 16040911015) (lf 16040911015)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 32438747504683) (lf 117661971955796) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 7305577262904345001996) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 828753598149492774) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020038157) (lf 1117012567442522202) (lf 3020038157) (lf 3020038157)) (node (lf 7583670313) (lf 9298167937122211463254) (lf 7583670313) (lf 7583670313)) (node (lf 8929206034056162730178) (lf 891789699013197836) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 8117450195821876772914) (lf 16577650871) (lf 16577650871))) (node (node (lf 1515671) (lf 131951865233436) (lf 1515671) (lf 1515671)) (node (lf 94905178124558541550600218) (lf 1004406082002976804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 828743702544842772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 891816087560699964) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 136350985551916) (lf 1826971) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 105015709368376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474257) (lf 7748434241857140441124) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162439) (lf 114356457898064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 131952334995472) (lf 4630683653) (lf 4630683653)) (node (lf 3020251173) (lf 136355548954736) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125297806) (lf 7748371178268217606156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 7674755353052736733222) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 963865983540641808) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 860278797688422412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972254741) (lf 990868890815528972) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615707) (lf 7231970454783723536440) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 8855211866882985787432) (lf 14698111123) (lf 14698111123)) (node (lf 4094124077) (lf 860285396503117862) (lf 4094124077) (lf 4094124077)) (node (lf 68725987057755) (lf 882786897804951572) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 103361341620284) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 8855446056262632734764) (lf 417827) (lf 417827)) (node (lf 48933703852103) (lf 1004418178778546244) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925351) (lf 7453331372673524531236) (lf 1925351) (lf 1925351)) (lf 3539279))) (node (node (node (lf 1237127) (lf 1080958476085649452) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 8265123239698251857992) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416017) (lf 6789203536828359393292) (lf 5436416017) (lf 5436416017)) (node (lf 140753663541456) (lf 828755797172748330) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013707411) (lf 1080973869248479248) (lf 12013707411) (lf 12013707411)) (node (lf 303125) (lf 122604942622732) (lf 303125) (lf 303125)) (node (lf 1761367) (lf 6272640663966070390804) (lf 1761367) (lf 1761367)) (node (lf 8389369917) (lf 7674737348549831868472) (lf 8389369917) (lf 8389369917))) (node (node (lf 103914386186381) (lf 7822320299542938452008) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150198940) (lf 122606687453222) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103322218715) (lf 990873288056700948) (lf 139103322218715) (lf 139103322218715)) (node (lf 3227941) (lf 936856481612562500) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 136351119769646) (lf 30239724216359) (lf 30239724216359)) (node (lf 6107553867) (lf 1004418179181199434) (lf 6107553867) (lf 6107553867)) (node (lf 7315693637) (lf 891802893152731172) (lf 7315693637) (lf 7315693637)) (lf 3318163))) (node (node (node (lf 2885787659) (lf 14631067738) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943849737030778894) (lf 9150666037728258162766) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1080987069898670280) (lf 7453331359479384997900) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 991317) (lf 7674674294856513683506) (lf 991317) (lf 991317))) (node (node (lf 14295474325) (lf 1135030259721961488) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 1004417076045676564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 7453286327881157722132) (lf 53332287348809) (lf 53332287348809)) (node (lf 2105583) (lf 101162049798200) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615890572) (lf 9298167911833444024360) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 1004411580500721714) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 747687705076613156) (lf 794719) (lf 794719)) (node (lf 3424567) (lf 108858631192646) (lf 3424567) (lf 3424567))) (node (node (lf 2751782949) (lf 116560715481146) (lf 2751782949) (lf 2751782949)) (node (lf 7315628107) (lf 120959097602136) (lf 7315628107) (lf 7315628107)) (node (lf 1108016365720617126) (lf 990882084955062308) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260777)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 96218878664843) (lf 136353669906516) (lf 96218878664843) (lf 96218878664843)) (node (lf 100948774286038799349235726) (lf 666609716570521612) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 846767996390572070) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049477) (lf 10469212176) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124825265393434640) (lf 9298239996915272777818) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8929206034056095482002) (lf 8117477196528920117260) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121032793) (lf 8117459203021131530290) (lf 8121032793) (lf 8121032793))) (node (node (lf 1515681) (lf 8043681221830785957916) (lf 1515681) (lf 1515681)) (node (lf 103916399583387) (lf 909832139095752740) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139083) (lf 7674692292762348781588) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969249) (lf 909830485801779260) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826959) (lf 8265042159511796252716) (lf 1826959) (lf 1826959)) (node (lf 113812943986823) (lf 1004418178241675324) (lf 113812943986823) (lf 113812943986823)) (node (lf 1153045214564941984) (lf 801730900873592868) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375433) (lf 120953527566424) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1351813) (lf 927848736091652124) (lf 1351813) (lf 1351813)) (node (lf 33538124898341) (lf 8265069196502723313736) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465225) (lf 738667311950757900) (lf 5436465225) (lf 5436465225)) (node (lf 16040911023) (lf 936839988938145830) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 12214255632) (lf 13892706439) (lf 13892706439)) (node (lf 4094058517) (lf 1004403881369075724) (lf 4094058517) (lf 4094058517)) (node (lf 5704818709) (lf 6567779561946705330196) (lf 5704818709) (lf 5704818709)) (node (lf 16980599027) (lf 8117414170323392626744) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 8855220874082240544808) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860077) (lf 860290894061338662) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869853) (lf 7674755343157132083220) (lf 6241869853) (lf 6241869853)) (node (lf 3522833) (lf 8117459212916736180292) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 9298276000423524368428) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 107764958167108) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 846766896878944292) (lf 1990891) (lf 1990891)) (lf 3293523))) (node (node (node (lf 13355835527) (lf 1080959579020197934) (lf 13355835527) (lf 13355835527)) (node (lf 103915460059301) (lf 9298167929425630068808) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 801717706465624076) (lf 62128917192777) (lf 62128917192777)) (node (lf 942163) (lf 7674728333653995716650) (lf 942163) (lf 942163))) (node (node (lf 12013756563) (lf 1080977167783411728) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 1004393986301149204) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151174) (lf 7305658332095684329492) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140754468946140) (lf 7674755362948341383224) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 121506840682645) (lf 9150485872852442087464) (lf 121506840682645) (lf 121506840682645)) (node (lf 516151) (lf 882810541734133802) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 990873289130475540) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162407) (lf 945863680867319876) (lf 3162407) (lf 3162407))) (node (node (lf 96218610196615) (lf 9298239972726016966702) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 111063493050442) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 6778560549) (lf 909817291662245924) (lf 6778560549) (lf 6778560549)) (lf 3473761))) (node (node (node (lf 11476770955) (lf 16107462768) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 9150548947436481200212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618214931) (lf 846753702739410956) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 7305757427780161077298) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 8855193845887406506012) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 122605479329812) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769429) (lf 8117369114535909539860) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056431) (lf 101162318364728) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 6715398563727063498796) (lf 221199) (lf 221199)) (node (lf 125908377215173) (lf 105015306682418) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843423) (lf 6936741473815424745508) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 8117504252211544850506) (lf 3391803) (lf 3391803))) (node (node (lf 7046766631) (lf 136351925076026) (lf 7046766631) (lf 7046766631)) (node (lf 7315529797) (lf 12818677848) (lf 7315529797) (lf 7315529797)) (node (lf 62129453998121) (lf 765703202024013862) (lf 62129453998121) (lf 62129453998121)) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p30834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb2824c1b5036e393a823c2e11fa90aae0158fdd05560bca822cf53081a3292055c0450155410e04083e0a08304cc09783e0829715dc2c9814b207f1f6c35fc8210e8d073e36086bf0b9102ae0dc81ce814f029c00980aa83df06ec0f7503d81020f8a7eac1bb1fa9408e81e8f5920463d1281ed03d07ea0fcc655503d9f06103464d50318252145a811c3fb07e6321a21bc585018210da810c08107c9407e2af83510dcd3fa67f48f59081632aa7f4c409081e321a623ce41081a311a653cca71f2a10347aa47e18fc61f82778c6bd02560c5272ac6310e212e462bf85630b3d1d96025838482ef19bc07182b282eb05d40c381768ebf17ac02983988e8318dc32b415d82ba3bda35ac03b01451ac635a86f50d611ce639186de82bb057477c42eb840a08dc7d9415d82ba0bac6d685e120623b32398c5b30b5a0f3c1d442eb82ba07042f1901f0382178c0ae90211dc2020463580310e721d94398875305d640e239cc15d1dc2022c72a86130382178c81081b100ea086c186902282bb057439c8dad0b6a16cc16b82c51a2239e401e80d700551ce60ae85b50b6600fc77c802b0e72192411a80cb0bc23b341b48ef90b9616cc2d7840d18d609941308ebd1caa1b5430986290ffa1cc43dc83f308123b8477a83e50a12146477884ab0cbe121239cc73918d617848204739807e029239bc1ab0241070e3c887370e8203b20aec01103863be40ae8ebd0e7217847668033006e31ac688826502ce028239cc1c31df2057475e85b50b5e2e445c98dad006231ac39c8e5504c6410c1184739838636b402c8e1103f63be40d9805b1db2179c02782751fd2400a0aec5cb009e0164708805b1db2179c0e1815d1caa0b4c6d685e11d9a00cc635903f208905760ae82d31b5905760e1805700aa00445c88b930bc23b34019803718d6344413080a102a205740d041c38e72070c6d6903d1caa1d7c6358261208b0044052504380ae01540088797063e06823afc73900b238443af90419d9a103477c503d8e720164708875f1d9a070c6d68ef900b63b642f3804f0b9640f481d903f846a184c0d982651d7a1b5432481ff04ea18a40ed8fe70ff940f639c80591c221d7c7668ef9002210340528c6a90032044400503b881a31aa81ac15701411e5e0b080a08387016470881b3003a172c2da85b103f6070c16982c51d7a39e415a8319046e39523afc1b30b9616d42d785e11b5a3be40fd81c3046a090c12c82c5206a395239cc05b1db2013c00e87391d9a1d7c2f08dac8ebf013c02d8ed90ea61cc43af80591c2206cc2f381fb03b640ec13a8e548e731d6c39c87930ea61cc43cb85e706d6172c2d985b1076a0e641be84d7094212ac24d8ef0a07716bc2da805b1db2179c02c8e110ea61cc43af804f036607ec0ed827304660b4c75e831920730b1473c50378c92181a81ac2311d7a0c6473c5033840a3eca818c3f3081a3b840408c6aa05f05a4816c043014540ae08c80d2a0530fcc77042eb9dee172c2da85b30b6216b45c88b9305ae3ecc68881f503f60b4c02580d71c220ad41598ebd00b20bac0f7831b005602e408c81a0a04f1a5c08882f2a04b0efc77b50238b62008c01085e11b5a0b1415a8e78a043090c12d8e5500fe31aa80fcef9203e0fec635501f8bc236b416b8d1117222e4c80ec07d00f6406e08c8113034140662e285b10711405e33686cd0569405634b811109d5404e4028740a023011c1c2500f8c6a195a806c18b03120a1438282f4a01718dc142500980fe0282803c57f0b45196e1ba90068237046c08a81a08cab195437b865aa00f187c04583e2a00b1a8472940d381aa034c0d05003847a000a7facff50ebd10de3208436a0030d9c32082849fff0d9c1414fab8b0a190421d46e982a2057404e81a101a63eaa373c6e70de61ba27d5c1bb014600ac0a8815d1f553ff62c284369ff73f6c0d0479d8fae1e727fcc7310f2d3fde0dc81d0800b001400085e903b53fd640d87f08f5720243d54ff390361d92001c0050006184c10c4ff1820e06827f7c6130c2239723dec7370f79001e00380010fe7179c1cb47358e6a1fca3ccc7350f313fb62f08fe49fd33fa40ed4761903a1d827f5c5e11ed909fe1b3827e9fd31d8440e87669fc33f8461e4fe790361d7a7f2c1b903a53f8e2f486089fc317846464fdf8fbe1cf6404873c821f042c087802a9fbb0434084802a9fb7040c080802a9fb31b0c099852a9faf189c04b84129fab01940f84fd381ae0aca4a1c6fb0dee087c14142fb928627b417d895292870bf418089429fa3093c126823718a93f3e0dd827904553f366fa825518713f2e12a823b1cb5239647588e709f223927e4c64d0c963bfa7e3c12f02660f927e2cfc51dce10347634fc587f60fd47694fc3881a3c0a7e0c6fb0df205540af81a09f7f3efc16482c11ced3efe74182bd1d753ef61698dae9f730f0c7864fb38362070a7d8cfb31f723ec262ccc59058a30b27ddc6fb0de6088c1984fb385923eca7dcc2bd059a36327dbc8811f6b20c4149885c9f633ec47d9c2c105a6362a7d8cda1058a39ca7d7c64b0c9a3cda52dc64b0c9a3ad251fca3f1f5e235e52d845b11ad3ebe2298457087e237251fc45508b2110c51f4fad8df61be402e8fab80c206827d4c04707113e9e02180fa9f4b3e9465a840b1f3d3e9620684091961) (ReplayFast.packedGroup 6 0xa02653c0e30cde0ad2416c03f1fed20ae008801d01f520a61b3904a904f06ec72a46e980861ba2412c1b5211520861bb908e85570d94155428383760a0a40fc36520ed20761b3906c8297069c0a5481b837642ca40bcfe9194d20462bf90aa90130fec830438986ea0e22148c29b05211fce30a90548fc70dd482947d78af240c23e9c18d20191e5e1b587f28f1300ec3cb42eb8ba60baa10cc1b50431164e2bb8592872b0dac1ca439986d60e620ecc1b303b1076e0d981da85bf0d7c16f42db86be0b6a13bc36104ed120e1b78482872f0dac1cb448186de120228bc5790a2d10862be84208a2715e4289474d8f121d323c2c7890f091dee3c4877a8e7f1e2439f41858fc606123dac7e30f691e963f187d28f0f1f8c3d247718f0e1dc23aec7870eb91f2e3eb87ca8e771f5c39d47bf8fae1efa403c809100d1ece40487b28f4720243d147c1902e1f023e2c8170f891e8640b87a0901f208440f47cf90421f3a3d4c8210f511dfe410877e8fd7209c3f54733904e1cca3e6c8270f991f0e41387c28f5b209c3d6477d904e1df23b9c8270ee52016402880e8f9320143e4476f90221dba3b6c81d0ed91f9e40d87e68e5f206c39747b990361ee2378c82d0de11fbe41486f08fdb20ac37847eb904a1bc22d5c7eb0b551fa63f485aa8fcf1f9c2d547518fde16aa3a7c7ed0b5506163a781848e9b1d440c247338e9a0612007c733001d1cbe397800e8e8f069c2bb85930fb620843a38127029a1ae43ec88270efa0b1c18a50c18096132485f431386ba0c4a18ac35d06290c5e1ae83168a2b15e428a44df8af6137a270c57b09c1138e2bd84e2883f15f420f44238afa108a242c36f090916462bb85908b1b15dc2c6458f8aee163a2d1c57f0b4542362bf908ca10706ec8414fa986e23ea2844c3712111418e2c19062a10b0ddc84250478bea411a0e9c1b903a541760dc905ca0b706a482d40798c2a01e2820c3752081410e1ba9042a09b19bc826502186ea40825c8c1ad17211cc602d8730a02f06fc80b4ef186ba3bc281ec37520791d7e1b5875ea033011c80c476586e21d92808c3712021402e1b3900a9fb3157c7ec428186ce0a02143c367050d072e0dc81ca839b06e40e6443b8b0a10ea115c1bd045508be0de822e845b06f4116438786e20e1a1c2c3710709149e2c0852687070dc41c150bf86e20e221c0c37107010f9e1ba83e687c30dd41f043df86ea0f7a7e9c1bf1fa510d62c284348867161421944398b0a10e2178c36505e10bd61b282f485ef0d9417b449786ee125a199c36306650cb61b1832c86570d8c19541f1837607c20f6c1bb03d907ce0dd81f2846306f41184fcf81063f3a157c1bf055d0ace0df82b2893f0ddc24f449986ee12620f5c1bb03d50eae1b983aa89df160c27744ed8b0613b2275c58309d50bbe1b282ee85e70d9417949438172250a15bc1bf056d0ac60df82b0856b06fc15a4233837a08ca1d6c37307590ea61b983a8874b0dcc1d243a786e60e9a1f1c37507c50f961ba83e4893b0ddc24e44e78b06139a274c58309d1167e2bf859e8a5f1604297452b8b0214aa294c5810a5114b62c0852c9f8f0dd47e3459d8afe16722cdc57f0b3516862bf85a0a1630dcc85850ad860e42b2840c377210141ce0de907283a306e40e850158b0640520bbc1bf02ed409e1b29026a17b01740f7428383d607c42f78282a177036407d504b81b2034c831904aa17300dc1be47c78ef21f8c3e34777902e1dda85bc6370ca542d6098816ea167017485781eea16301942fa83aca15f02f405c802a86fb0da41be50ad86ca1a3408282f2a15715842cf4fbb82723eea854c295052e233a7adcf5b094a12e425a8d309eb73d6c25784ab1a653d6e6a884bf1eb5126e1bb849aa13b427471584bf19c5427625c84b519b9425608390949ebb12bc7ae4f5f897e12bc7af47e58e3a13fc2a3909d034e1f940a6874b8f121d2a2cac5770b29429e27f84f512d5429631986310b91428e1b2810505dd4286096802aa13f1f7440ac817102942762bb81a70a8e164284dc6f50dfa1b7a24dc66f09354266097809d02dd425e39186e0a12b160c34983a109d9424e0d781208937038c24d4e558e46395483f85c8a12315fc0d787250b3d0cbe1b1832ea11f127424b810b09d942360d7859ea117184c03b85ab04321fbc3b4c7870ed142260268388a10f06ac0c88172a10b036424e508380b207c2840c5810b06125a83fc5f30bde1c4283ec29313ad41ee1bb80d9093539563918e54a0f30ddc24d5077820a0bd2198c363066141d61b186c5066141ce30f808b046141c62b28478850b0d9c142506fa0de313c11e8c80a0df094c11c8c549f9709447e5506d850241ae31f863b0b9141a626c8506843706d403b821a8b4711b439585a2a0cf419c8348c8b07e632e2834d06720d20fc4647506987ee419e6518c9f08123212832c6fd0de61aca831c10709d541861fc83f51ed501e60da80790435417e0dc826503a51e4e3eb879283a3178402681d0a0bb01140e541d3808a074a3a1c7870e851b3e2db85b90d9d3f562fa8fd4a0b715dc38f84650b251ba604e86e900ba00aa82ccff30ea5415e1b985850b060eb282ac0790431414e10f822107c941460dc804903a10a4614888b4a09f17546e8504d81c6127a16ec35f05b9412e1b9805f0182)) (q (ReplayFast.packedGroup 6 0x28da8f6c03b010205b405151e183ea179c8f051eb86c60d941b382b1055e16e400e81f2a3d301fc11951e782da09a28f2c24f1f65478e30f808b046547863aa8735206d476e55b836506ce476c2d6805903e544ee89d8608a3bf442430351dd8c261f9a8edcb09156e0d941b391db00e207aa8edc059156d47660388384a0a3082c82851d7802a42fa8eac4c30b3d474e2db83e2a383120c8dfc7bd0f352a6e2e786090fee201433d85490a7a2a6a5aac36506ce2d3e2fa806503e52d0600d80a2967f109432d4b3b80b60eaa59bc6490c510ade1b1836501c619bc15b4b0980820e1256ec8d10516275a115c36306ce08aa55bcab715ba470458491bf059e2cea55bcb5506ca0d8c8a78b37167e2d3c1b191c1161246fc38186fb06ae0d4c36f81c704ca2adc20690c1168147463fe8628969f0d941b1914f166e1c0c37d8b4f167e05ac36f8354969f2d3c5aa4b3b84222cea5a7c36506c6453c59b91bf23822c240e38b3f20be05ac55b840f169d2cfe1608b3ea39f0c2435951cd8102028a8e5c5cd0c9218328e0d1cb238119960b48fa6845701fc11540d18cca034424151cb86c60d948a782d715b947261b1836505620abc2d880151fed471e8e1830aa38b010485f51c38df61c2435551bf8df60d9438491bf166e0af459d86ab0615470659b82b905862cec08e8adca37f0d8c1b282b1055e453c2d8801515ba3fdc16b8b08a37b0d941b391bb80b207aa892c46b224943ae8758fb2a36f16e41d491b6a37306f40dd8280a36f124c27751b58e4e194a334c66d0cd146ce34082a505fa0b6a36cc6b90db146c668682d71b5144f601590af227946be0d781070b3e1bd427651ad8f7a16aa8d5c40d1a6546a683191a78dea1c143295157835202c48ab8594a34b04f4366852aa3471c8435751a18ac61ca4863519f869a41d28cec53507ae11047bf4fad8dee3eb4142519b835211842ca51998eee1e023a5c5530e951fbe3bf87ee8e970d043a551978412080c6fd5195821e13b28c9c255049e30f28c8c255049e30aa8c7cc71049a36ca8c6cdfb049a32ea0a4c69f0d463bfa0a3c1470292307a54cca99231a13e452c853714c5463648e854d14a92a6628184f7152214dc54c4fcd9f9a093c1268cb4a317044427751898d6e41da8c3c12d02dd461683388091e9610347c5518381c203740d05181891a15ba8bfcf87196a0fd47b3517d8bfe0f1a496c5490a9614d44964fa59f4a3d8a8bdc3d1225d45e60d685630b3945de8bb88f5088223828bbc45b088a29ca8b9c36302620682534c131066123ae534844f11d52a8e8bb9173154545de8bb846508a229ca8bbc8f5089a23828bac641018210e28a1c0ff228544561a79114a2e7110453b5171a2e223d422c88f8a2e3116c22e8aa2a23b04c488e516f843a0cc28b6c641024a030414287e303be07841d5843aa2d703fc34281850ef20b720f3c0bd03ce0a128b4c0f101f200aa050c03b0141459e24384eaa2bb457409b82aea2cb0204893516388e645163209144a2c309fc0cc82f6a2bb05dc8ae82b0a2bf03dc0b9492f8a92154c497515d8cda14aa8adc27f044e3f728acc2a7215d455e21091558f661f7a8a9c2ef0d220ad28a8c2a51de1452e07f914aa29f035c157514d822213b28a5c57b06ba1a1415282dd0ef61bc24edc0b1015e276a83bc71920ed45268578284a28f0ddc1ba8528a28b030414251438d0a0b728a0c43720e60492830c06700d63f6c830802aa1e743cc3d8513f826e06823a5c1270d721d2c0a747478a9a1d1a89ec21f1ffd44ee39a87e8a2730774140827f0e0a066417a50b3843a049606090b281d303a409251378e56195a89ac12d01de05ca899c03d20a600aa898cd23097e3c22897c0410705447e111911ea25b1f3c3ed512b8b5e4082894c07f224f00ec05250d78e4a435a892c72b200d448e0d5816ea2431c8c3a0511f854e00aa82dc72520b5447610e9074a23704b4097802aa233041c27651178f9e1eba88ac13120e903ce09680f302e5444e3918652a2231c9436286e4a21f0f5c31784208cd319a4388510d835605ca885c60922131cd43aa51079f8e10ea882c61d04651b2e3658330a2071cac85b5101843a208c0c99074a1bf069487e834121bd43fe39190b6a1fb153438c8592a1f7087437986f70662064c4114ff18b063fc23d1c7a30fbd43e607a80ef005543de0ee82f50332402a87ac06b1fb543ce3e284e2a1e3121c83147ff8e6a1ffa877c047070543b613f82850c7608c2875c75d0f2943a635e83d70a2d439e05b8422a1cb1b342974125824a0532871c52f0a5a121c2b950e18d0a03fc27150df824e15340d387db0d7e02540a750dd820a0bca364c6c9026a0ab41994823843a3ffa3a5c6d90e96208a86dc23304d5436602c81eea0ef41dc2c950d7835a15942d050d5835a401a869c1330a5943462fa83aaa07f069c81f50cf835603dc0b850cd827a1b342964317862e08547ff505b8aca431a81fd05b207e053a865c105024143260a7903f0b25431e0d6859ea18b414c039473f8e7e1f52861c6371ffd42ce3208ffea1570104847c05b00e5422e132905c8e931cf43a450778db2203c3ed506d8f261d3a3b4c7690ea141860788120a0ab1ccc3ec505380aa015c0d0504b830a1fb2818c39b09d9403635b87d69fd300fc0e54e558c6e) (ReplayFast.packedGroup 6 0x2b7e2f0908894b306dc2c58a5917c62ccc02483f5178a132456f4a8393fa0a4c4e24a598b162a0c1fd8b210092296456fc5e1217d2ab60b5856a952349043c64a83836e162c26483fb14b310345d84a418afe161423a49f18ba63eca491c4c5243d185630a87e6912f17a42f3872f961642c458e45a997720fd45ed458b95ea162c1fa8af08b17162c1e8857f0b0a11c22c5c3ef15ed16262868aff0cbe1a7c89d450f8d3e2bfa0dbc1b7248514362c185850bd2179c56f90b115e513761dd923b15e511fe491853914b906de92281b707f211fa265c6a10d3e2e4a23fca6b099611fc34f8bda89971be438386aa88ff48dc5eb84a914d62f6c91b8bd708fe132c26d83bb24762f1a26dc57f0b02296452e8a490a7203dc49144cb8afe160c2c083cb178e13645488535152911fe2028bd4883b16a42d391fe872711fc1c9872e87b3160c2c285e90bce2d0c8588bac836f491453586f90b061c1c2c286ab179a2ec45dc84b30d3e06dc5a1841d0a160f645db83af077648845d685b9074910765a1819d0b061c1c2c08a83112e132c8268b7305ee04744f882d917110f662f481b30d3e173c1b6850b176e487c91083d90cba16c43f487350c1207d40fd84da836f2ee434f84b30b9e0db455685830b0216148588bad0bce0eec20d841d0a162edc1bb904d243e48845b983d90cba16c40db87e90e6a18240fa82c509b720b458d441d833a160c38385811506225c265904d244216e408e807105e6420a20dc57f0b0615d42c085851482297452c8a53083a106c2c585890a1e143426e84db20952f36205924494e7160c2c28b4d21622f32493cb5721622f4a1ecc57f0b0a0f64539853901ee249a910c5830b024882537c5830b02161454883d714dd49165ee83fb1809490e58083f915e9490639a860280f30c3c03c523f81ae0ad291ec3c117f1475e108882c981300fc7f24be18b0216148214bc180a617ac1cb4ad5a13e1aa2535cad517c2302453583f31781300e106920897fb016c82b4bf38e021be42bf85810ad215ac0b686e094d72ff45358bf297fb302456a8be117fa130c1fb8c0297fb16042c1849921022f462d891d694d72ff453584d917a248ee2c1858500b60f341d3523987a22c2291bc4c7243d2b5656a8bf3246b160c2c0858507c20f7c010922d8b7e127a56ac5810b0a48b48218ad4a4670ccc1ab52318afe16042b4522f8b021614045861f07cd48b66048a6b17fa13645e88a93079a10345e052158b06161490a46ed8b0216141f083df002616bc85f40b58dda164a059c0b3016a1cba915c5830b02486a549c5830b0216141d283a70b6e006c1f34a6b94d61c2c37c922b0ca62a4a915c57f0b0a191423a4bed833a063c264812094d729ac5f652298e161be43294a6b8afe160c2c28a6b11da110446d4a6b88b615fc2c18585088a29aa549c57f0b0616145498a6d088211d45f6522786a21b923f7c6bd0fde4542912c299131d488e2c185810cba197c565922181b2127a90fc5830b02487606c8498a4370ddc8265219958e42c455c52178b0616141d783b524262b1a90ac3af2427016c1d352118d9a04f4198520f837606e410950d180ca4342906c4690871482e39386b2a4130c0c17a520787821744902c6a704021822901c05303b548063bf83148ca31c1432851ff8906002c1cc51f78b7207c28f5c67b0c46180a8e4c5b703dd462e30f83e4972f17348f58b85a2123eca598c5a90c512c962b481330ae52c7e2b4856b069e0ad210dc6130492086a58cc2e103e12c3e36286e0801f1d840074b0d85c20aca582c10709d12bbe044808b06612bae34b918a95cb16bc2d684250752006c1f14ae1844604e41954ad983ee3eca55ec51921091efe2ee82b7058a1efa559c02101492abe5af8275156d277e131822a8f7f0b5c57245dd856e2c3c2ee8b13023a0b1c56c474f8a320f822eec2bd161d0ade2ee8aef13be2acc15b8b2516320d8c1b28367055e453c15880cb00422b6432e85bf04662c3459886130f7e0da455b81b30e9e17a459747bf895a1efc242850907e6408458f49dfa3ee0d941b182b10b62277c1678aaf20be0b2457549df86c60d9415782b10b6216fc1b3802104662c148fb8ab70e061c3437d8abd155e2b8482f86e115d62c0c32986d504ea19244ef4abd86c60d9415885b123922af482f8b84957b084455e4b8585aa08445c24b05a3ee2c148ff82cf172d47fe10891c8a3fb3f9c0ed4aef8bb617545e145dd8bba47dc57782d7160547ee00d80a4a3f3008415751f786c60d948a74af984ea0a72577c36306ca453c57782b705ae2be48fb84a315f947de01c836306ca0d9c15782b1004216fc1198ae123ee0df43ca875d05d547de1e08afca3eb16fc15851f3802a00840514aef86c60d948a782d715dd47c621283cf08e547be12d8fb2a3d7179c32391eaa3cb179c8f251eb8772181a8f2c3b923c3193430351bd851627525bac5e70c0d2ade55b91bd16e9476e3ce874e8ed318543b48078a37b08348de4b75a3b62dd48f085d30ba22c628f0cbbf0bbe2cba5bad1db16ea2ada8e3c29313992e061b291c696eb47ac8f88b75165e0b145bf4b7596ea47bc5984b75a3d62d541b28367058a00e45ba8b81076a01640f581f523c247928f8cb19058a2dc28f7c70d0df61c248de820f0ca62c4c35686490d42))) (q (q (ReplayFast.packedGroup 6 0x1cba449c34f0dc5197606b80fa8c2b0ac418c82828b7719742de85bb0b6e0aec37c85830e0e16142e78927112e42c491d805b0b1629cc3558b43075e0f3c34f84b51692224c47580e70ad2185458582c514b123ae2c1858106da134482682c714b1224e2bf858511d62a1a30ac369013615a41b68893161600f406b873b036200e40158b4706fa01fc3c586151669249e2c185810cbe1984493904d14b1225e5498b1d05ae2d1432e85b906da0b141668a59112e0b847e94a93968a19742d6820d105919765fe865d14b22a4c44b8a9b163a0b3c2b44a9b8cba296454982cd112d1da601d807f014519765fe8b4500b2067438382a30cba225c17981f1041a0ae458e465d858e1da215dc5e50bd2179c5fe865d06da2a6c52c82bb023a225a54dc5e50bd2179c5498aa1112d2a4e5fe8a9a8cbb17a42f385e5168a2a4c32e820d105a16c416782d5058e225c5568a5895270b0c1658a591526225a15dc2b905762a7a556c70b033e2d145ce82e105660ac400e83191ffe07ca52cc5830b0a2962550c2cd059e2a7e2b4865c95372d14549c20f00b22c6253dc553154129665bb90b11671249e2c18585169642c45e448978b0616145c590b11679224e2c185852431209610790828ed304741b6465d8b06161444b45a980fe08ba2c5c5830b0a484a287c20514d50db61b68b068a1b0b8415844dd8ba608148f0436d81362ac42c085850b1629ac26e856915b606c42d4865d14d614342e9836d0fd21cd42878af714d615a456d85d30a1a15fc2c28aff08ea1a7c32286028a1f16a4286865d06da1fa439a86470a1e180a39dc5810b0a02041f345a98c22184c57a922f15c513762d48af109ba2bfa2c5d04315e915a616c8b0705b215a439d8af08ad30b642c285690b02410c57a8a6b0df21c1c2f08aff0d561a7c82f858a8e770b642c285690b02410c1f98af48cbb160c2c0865f0cc22bec90d8ae68b172c1c38086f90b02161457686e10daa29ec1eb8aa085b30b642b481690e021be42bf85810ade1b8413280a68adb1fc4301456985b2026c53586f90e0e2ac456b85cd0ada2b1c911858b0d562b3c34f86490ad1162e535856d158e248c56586f90b061c1c3558acf0d3e13642528a7e8adb2b5c53585850b0642c455c873b0b9a248c565836f2446162c32e880d0ada19ec34f8ace8adb15fc2c086d10daa15b40b58ac08e7717a42e6892315960dbc25084c9158a2b3c90b869f244619743f886d7901a47aa32ec5e9036617343f383d90c222aec9178ac88b17129456745898c221f9a2b4c5e712462b2c1b78583094213245628acf242e136430188930fe23fe43dc841d0fcd0f660da85cd23b90b6638086f90dbe0f620ecc5e904ea0b640ec43d987b2026c2b4858b0da61b5c56b85891751162e5688c050daa2e942c4c26502ce0d6a2b4c3d9013629ac38586f90ca616242c58569180a192451c458b8b0228ba2b4c2350b0616042c5864915ae249c132826117c22ea45b58be30ad206d41b68377209a48dc9108b83178a197418785d10ed1162e2bf873a8b131c2c37c865314d61c1c2c486ad0b1619245cc86a11475162e2c5857f0b022a7c39dc5351549162e6028b950c921a845544589809208440e5456997c6142c5fa43d996022c1c04d8ab10b02161482183f715e906de29a8aa081370f6457f809b07b22b6c39d81b714d615a49178ae30c2606d42e688250b16130c26e8afb06de162442bc1f503a12096376858b881a2bc22b4c40f16010f6639d809b036e0f642b4840f165915a62c5840d16350f66535873b0b9a06dc91785810b0a215c2b4892314b22a4c54d8b6107b22edc0da82490c260dbc3f488250f3209cc1f083df003616dc82b8bad077613643af8b43041a07ba310c6210c052a8e0b5856e9537103439d4a93881a248c32f8bb68ad3215c2b44a59881a2ee242bc6ed099229ac42b87070df21aac38084c90dbe1784535870b0ca648e42bf858515462fac36986491551215e34f840f17f11cee04d81b714d62c1c599923517ea1cec2e88a5917891cee53581b7160e026c599923517ea48bc5b5873b124e16042c283df0c1e29645e2803310ae1e2c255837c90af06d442b4a598b0216141ef85af14d61cec49386f90afe1c1c37690c1094230140e88c010d56197c0fa869f153526ce01080fa924f160c2c285e90bce249a42bc36f0ea3197c3f3473b875e2a4c5e983bb180116a690a83b515e5162e26486ec8727477c7d9409b94d62c843aa8735040a174c0db870b0df215fc2c28653013614345838649080e181c57b83af08dd026e38586f90ca629ac04d83928ad310342078bbc872748bc0e0808f04d62c843a9824d006206c42c185810b0a48d41f083df00ea006c30785b720ae15a432489af1366269c42b840f17e20e4c5e745698eba174c0d88bf517a60dbc2f3865f0ea1026e38586f90ca629ac04d84c90e161be4329857f0b0216141f083df003616dc82b84750e161be4329857f0b0a0f4c51f8bef081a2ed204dcb210eae20043ad873b049a00c42e9857f0b0216141f0856b0ad20f7c03a81410da2183c04d80c708ea2cdc5f741b794d606dc2c58a590ba600c459085a9155a1c0437c86e124612ab62bf8581155916a63ad8793094213242d48bb107f62f125c9c75d164300c42e9824d206516a61be83c10b51) (ReplayFast.packedGroup 6 0x30ca6eec6810d5137366ee8dcd07ee37126eec3f308123772619c2530dfe1bdc370899897d32fa46df4bf5852a25425f9c44f134d2fa637f86f70dc208445f4825504a6417463f4be9932a2e2e3118998852f02a479b829705923bfa14bc0a9052e08446fd42978dfe1bdc37080a91e6e2f6c5c58299052e22825edc1c91329201e3ef88070c9d072649a829b115102a60e480a90dfe1bdc3708bda97cb09ec1094bdb8e0a1bdc356864917af28e433a8a36937b26f433a89ba97a70a6445041c997a61bdc05487050d5a07246e08db3047208243508d8912a628dc109827b17ad072637b86ff0dc207245c58299068a234a0e4c7050dee1ab42d985b10dfe3b0c350820912a6072415e82cf1d1634a406b923f0566043401581390662089c51b8bd7851a275a5e9c0a90dee1bfc38286e10d5a2bba5e6c1491df12bbe4cc8675132d0c3e4c3833b133102a618780a915de094c11e8bcd170644a46bf4bcd84220c3a5e4cc7707e631ca577c64904222bba5e3cbc71b8a0fec6174bc7881a0fcc6194bb987fe101c6174bb79b8e103461a40a981520c3c1088dc11706178c11c804716d636224bdc3f5190102a618782111b8216c42d785e300822edc4ca864d1bd645ec054897b187e37841fc8df909920b5466a4bb79b820b0416a8d9f247e33524dfc6790cee26fa054c6ff01522dae03f80a4926f036c15940a9866229a409c80a8861f3fa41878649126e07fc5778253047a359c5b58d7e95df2bbc37f86f70dc21b544de4aef8dee1c143558dbb0d3e26ea49bc6ff0dee1b8449b430f9fd22bbc6e081ff1af22dac6c48239061d2bbe7f48dc1126a2e0c11c91291b1125ee37f842715de0f8a49bc9370c4e25ea5dac3b518e92ec6213903c975b016c1d44b9581be0aca5c5c34514712e0e5c1825304a230fa5c1cc2d04aa3702398c42b0e612dae2d785ad16d52dde4aa834911f92d8602481ca861f16bc2d6805921b22c6413d8b611b3e3624187898696d709ec0f7801b045d2d8637f832d065e09ec043822e96af04b407246e983761ba25a9d1b9227915ee2bd916a9043420441042ab8b8a0aaa0ecc1ff03b12d4629b9188969b113c8ab4b4ba32646323a3c33b0e8d2d2601891ee8837174420d4b478bd2481a5a2c0bd1f592d0e05b910e83c704ac8744077849201da086c10d03c52cf60829208967318d49064b37869a447259ac1a721f92cce39288108fe706d43f942d981ce0b62585c5811fb101460288b52960f39ac13a8e3e95ff179c2f48e3095ef0d541ad813106652bd62f0905e80ef01dc309821895e714641f24af1809205ac07d4ae381a603ea564c69722990b7634082dc95770d2c10e9210957301fc03d8ffe9563164c556d15508452aae099852a954306b42ce4a9f8e0a1bfc33890a4952706440c4817094df007408591b6949b2934537844b08c629c2537ca4d11ba11244794a4d88c2117c22388de947b17b41d4496580be068222bc45308ae115447941e383c60bd24b1c2991311249e25d84bf1ab924762f481da912f0b5c1628cf891170b1416b8cf48fdb0b1416b8d008f2319a415a47518ea210241f98f1c8ea33c2c1fb8f028e87187c045855f07c91aee31c85c88d4b022429083e48cc701fc11845bb8dee1bfc36f45758e421aaa26dc12706721c740d38539029b16443ec87db0efa1afc77882c7029912062c0913e862f048c0c9831688ff069c0a7441d85ae0b1c588441b876a42e220cc96309f225920c2c07114a503365338a85089e23a2059c20d00e501465a685bb077611fc0288b430836160c2c0858501360db455c923717c22d2c5a384d9147a0f5c526405188fe16ec1dd82bb0df21c1c2e8891d00a215a41b68b0b036202cc5a5921f124612845a886ab1526136a059c36b09b2128c1be878b1ff21ee420e875080a324742e8847f0b760eec555836b057615fc2c185750b0a225c1be878b0f2a1e447fc87b90e861f2453780cd124e2d2c26c84830902222c51e8a4f0732198c35d80b300a20eec07690690d4a04a40d381850e661fb43ec84190b25249e2c1858106ee413449340cd8b06160406780cd1696486c59c4a6f8b760eec23f857f0b0616045378a4d0a6a293a537c5310b76039c1bc84d9169613545374a9b8a8224a248ec037007215a4585447f923a2d0c23f8b4707e62d5a537c5830b020ddc826921f16720b1c1b64927858e2ce248ec47f168e16ec37c8707124e2ae45378b510d562a4c48e8bf294df11fc54d8b46924f2d5c23f83fb168d24762618a9f14dd11fe2dd836b057648bc59a81b517c22ae404d889708fe2d5c2e68613123a1bb42618b4b019e136432f891fa35a120a48ecb5717c22ae42068b4288ff2d4423f8b4317c2102c55c447f96a22f8455c8405124d106e2dd83bb112e039c37c857f0b06063c0cb87070b022a845a8841b168e2f8455c8171028a2474490891f09f21aac23f4aa18b760eec37c85830e0e1aac5498a4914a6130c54fc4d91695106e2dd8aab16a20eec37c87070d3e1aac20d4a9b87a20fac5a44a938d3e2d32539c059041e18561708b190b72185252cc21d233d249e1e88b48912f225c475c4bf09722ee244bc927094216c484080410dda0e0c1e888eb094e225a493c4a107020f4437684b911d72f6c5f483ed1801225e5eb8be507da2fd2397c5830b0a)) (q (ReplayFast.packedGroup 6 0x201c2ca460581be06821c8cfc518e231941f98c66871f09d43f940a18fa601c4050427b888a269a054c7f11fce480a050c0a90fa6028413d8641051a0e3c4ca427b81521f4c050838f038216bc2d686430722093c7e8824d04f631342d785ad0c8609cc0fa85cb16962eb464c91e11fce1fc49068b748bf3108c3d6879e872311cc05487d3014217e41c788b31342269c22585ad03ea07042e586f70e0a2eb43ab82130ede2d243a987551fe63f9c39a839115fe181408f8117200e13b44db89af0a060e347b8476f992632a41dd8ca48eaf16b42d7864304e607d42e5820f0f0e2d2414ec7570ede0a723c3c6f70e0a32a463486ad0d4226ea2fcc38f116626844d3844b08e616b47cb8bad1eea0eec7c844499976193465543918b5e16b43218bad04e63dcc03b8e6b04f6480c71f438f871e0a343208071049a093c0e085ad24122eb464c920d16950e3e03883910c9216b45f48641175a1e24887898b04e607d42e585f908922d243a98fe708e638fc1c78f72889319245f486410f1211222fcc64917d219043c4827303ea09ec401444988e632a21c8c5ad17d219045d68789221e262c13981f508920de43c3820f08e632ac7cb8e411eea2c842fc8391133747f43a9478797d219043c4910f0dee18ac38286ad132e1c6c2fd81490c9e0f243c3880a889316b45f48641175a1e24887847308910e3e1c8838f03b511262248f97076a3dd2401c473195239ac5a4905900ed1ff6230871d24491e26231899b08a222aa050c7d300e20282224cf590c9a3db2001c7fd10063fcc3ae80031f650286850828d0c8211cc2d980a90fa64284224828d0496093c11b80670142190490491890f111126850828d0c8248240548237049e092c3e985b3053223142248067014211cc3c4c03b0e1a1c2c7948e6d00fe09f43c48ffaa14326543e9870517d2190490c8b8b08e6488a050c03b00fa428405052258352140c2ca8fdf9fbe0322901c5eb2405488e37b870524221acc3ce521997d21904239910f17d2190423187050612019c08b8997147a13b42fd88af09f63e3a90ac16d0b75118e2318449115945ae27c8d7ca2b73e3465d83f51ed9456606f915a9afb3e84659840d1ec92fd63e681e297cb00d47d947e581d61f925edc38b09d91f4e5e98bda8e8f1c643a34731898a19920e4c3a9017a09fa084d1b700ca190451e40a9839235f4054873117ea04244798be50519042638286f70d5a083401f828d21da042490a922522d64862084c5b30b621c143e982f522b204241785215a4464852912c7050dee1ab49089219a43228da911c299243e464e17e88be9afb07243988bf5232635f26c3c299118d35f614686f70e0a084c13d8d871afa1acc6c286a7244328dc90fc29911a135f66d9823d1af9464e106828d0076464a90cc15d02921a7c12a8c6ea42f08240fe8d76a42b28dc17e89eaa2d70a34320829911a219d433b88d3118e3eb423a428da2d60a6414688b4a4233f2477786491dd9481e03081f0a35b045c0d048f391e646b25a8c62716a14786029891ca067331c1638d908e632fd405481c9206601c43984dd9a3c23742398c7311e16481c6ec8b4b241248361dd8fcca413282414c88c2a40f1c34385803b023e045c239842f206a0682819cbf5015207240389032a3ff020405251eb994e0bda819c20f0b5a3c2c718916b141219048198b4b23d60ee45d68dd8a06743b43208f0b0e1a1c2c37b803b2066045c0d0900704fa28fc8c650a99ba230fc1fa8de09bb330c412a8dd897eb07245e9cbf521522f4a8f7cbb91ba2100461f51eb9bd6095461a51e1847a36028efc71d18654776245802aa37b04f41994dcd9b9a37846e883f11bf1361e6c38dfaa36f01940f742e780c20b9a6c2cdf5047a36128d6cd89047630fa6c3c23d1b0d464e052904d81724132479c255047a309a46fc8df088223ca8c6cdeb047a360a8c4d189087e237a8c4c44b14213eb637f86f71f5943b60c990ed04fd456e18d82b4a2b345640cc915aa2b31c3438587050342456417b516ba37a233a5facbf5215222928a6c6491eb144fe8a6913ea2af3e3c3248f90924f249c69b514d8c9a192c6b0513f9a9e19246a651298dee1c1435941c98392265288ecdf303fe35ca840c2bd1b29042608482b48f3b42044cb47638ec61e743af48afa44a22ba173c2e703e138c6718864b223938c66fd864d1bd5072671881c8a06b01f481a41c9839201c45f486412252443c6fd864d1bd61cc46ec83bb1be944f6239913b835e401a894c64b0c9211cc6f4511d8c9237a2887c96311551e8e3d18594a1fb3fe41cc50ed863e021c87650e9863e08c2844ced1081a31ba840c2fd1309413603f827ea09705b426a503383160584804827e9fb30e342714e31932a3c2c38286f70d5a17842d78fd917d219044c588a908a238c27ecc7050dee1ab44cb86ff0dee19dc33a898d13321b7c2b380a69f5b158436f49ab8c8211d24d4c9ab0cea26a2785c2111fd138c65f486410dfe1bdc4cb86750cee26644c686df0ac2156c1ef847520452fa64c1829311512f5e0b680a6937b460c24f42978dee1c1435540a981520a5c5f489bd0dee1bfc38286e10d5a2f5c14c862511a526f6054829717d226f2619c50315ab2b542ca4b8b83ba2cf24dec6f70dfe1c1437086ad171626f25f4cbe90daa) (q (ReplayFast.packedGroup 6 0xa343828b8b146e27ac03888cf051a190450880b10c5648243bc844b24b228923bcc70505e244623b5ca0b09e6287a223ca27140a140450b42f18bda2eb213bd07f03e508b638e87790fc2222a10bc1230e0a18dc1168add207609dc59e8303013218c43198705020a0bcc42a82a305e218dc2c3812321e618d437f86f70c56085c42e88b51396273c2e4844b016219fc27d838d0552108c4e287b10f5e0cdc3e2877f1fb23bc40be89d1062a1ae44ec855716160d4c37142178246026410b916084ef40ec31b858721e618d43158277116a27044e589cf089602c492c42778c6e161c87986350c560a2c46288bf119202dc27d843f135d08b631b812301321c141168add088e2cf4181821724be01c431b88b50c6a272c22780b10e3a18c431980990c561f0c4e489cf0a06466c1c68aac842f18c4319870521ba215415181d50c6a1c3437f870b0c560a2c4628831016e209c15488c1066e085c13b876b0efe3bc418988cb024e2c2c44f44478246026422380710c6e497c4e485030c6e18d4315910f10a63f2e33b89cc888f048c04c828b119a22fc0388635118a18ac4618503088e23244298677118d08b631886330c6e048c04c870515ba463c90790e721ba458492f885d0b920aa411683551f9641bc0e980711392140c92150e7824602648735161a2c2048a8c7c12301320c0c873d16100e2439a8b0c28b22ab19d446950e78c6e497c87386350c5627244298503221f22d44e589c122aa274c88789caa2ab49844e750e793b219cc4e65009856a0bda72bc85509a139461bb91dc969b4664189422d8c3208b24d6c24f049a308a4c8c0452011263e240802a9317262c12982391cad262e728823d1d8525ee11e8d7e915b46448c7414b8a96052a445c58d0a6216ea428c1bd037606fc8b0484f8e0a04444278aeb06e641ac0dd81bf05ed213e31d863f0e0a0ddc42a906b03760bda091c123239e25ea3e1c705021a409c0888a3d10aa13ba091c997024606bc5a686f7102219d44cc4123969a0264382888b0c6218cc428884f10a618d4091862b132626244c7871d115a262a288c7c30a21262e4c1898b11520e344c8915521cd22b623088ac90a718cc31a87050912041c93584ed214a007c1d4485180e225ea223c0b7088e26ba427c84f0a0626b42448852909f267c428884f09f21724244899ca07706bc2d186330c6a499a445c88b13292d3692e8996932306a4227859492f7048c8f048af854a1f743ec87770efa46cc13a831285e306ec0df82f091171914091888a8d7718f435d47eb889626ba091c1230c6e2652399cf2112f63c3a247c3471201048e09186f7035e401c3208637091e11ca288c0ff1fb1138677c903b1d99123e03892688247264c93491cf091e49a43208705132e262c5c58985024613e445741238d020d7c226871f0aee1bfc31588a9131e06a40588b4d01fe1fcc1ea87dd0fb21f143f5873309c2048c288847b0a5e2642299d26b0b91123e38f863b0c7e190404c862b0e0a262c936844d09124464831898d0716123c4548991035202c42998ab0a4db212c42685c8a4d70ddc1b984e690ab06fc1bb866f0b91214e42988550b9149a631b87d2a4cf1c1492549b9858e36624d8c9ad137213dc4d849ad8a0613ec4d647c38f86204c354526599ca07dc66952638896498605889aea23b447410281f71c85122624490628e7f1cfc06451ab9ab646ac60f518d835e168a879d25f035e168c737c9c90516230a144ce6f231902862808a1a8133028431b90f323c21c1404c926115b902660508637051243cc92f81af0b461bdc33a92651186234c40888c70a020dec37f86f70dbe498c2b28099113d499605086370512497c0d785a30dee0a2c4e489d9012e20444e6850106f6498e37f86f70dc21b7c5eb8c890bc23f3292fc8cd0516274a879c0a10c6e1c1445490f324be265c930c3092415497e1448993035e1bdc33a89991022497633b898ca4b70254644525989f626ba8e7c6f70e0a473a887c44713910a260508637221e07d4879828897b7041c5ed525780e2488a92ac0c30341494e0d3889ea4a3161c31a9222a21f161c05086352446028431b8071221d493e32a80710c6a161c238524d8d0237741528c33102605e43b982dca497041c5d684ec915b22b422388aaa493103c644480789da201c2735247810608ba525ca630cee292a921cd850b523f327b8cf8f1ea60ed47b8511783c6445c5a14e6f849e490a6c2ce6f1b09491605b89af81fe26ba921ce6d046e37aa4d7c38d0d0a26ba737c237049e39ba920c6a11f1d3f467e88de903ee38fa7e8c20503fe35ba479cfd111e548c62af90d28af315e43f7522388e2195290ccfdf0b25483639e80c8a3fb008400e80c2a3c343cc887828991520a2445a510f914243ce8798295051e260a879c935051624e2850c11105ed416623a88968fdf0d7c3f7412982521d3264cc465193140ce0ee82129ff72fcc4594c99889a22b23cfcc990f3d225e44b8ccb1f8b0b1c6ca4d3b80b610d264cc2c705ae3672321c45f0c851d8e3b1920297d31bdc89e49afa1e6108a445c28d17d1201e085849c8aa30dec2a88c8a900734cc69d83b51ab11fce38f85948f3f1fb466947898d7a452a3c3c88b2065190e2fd86428edf155c2964757851a2fa44ca40a18b6a0282321c5030e3e) (ReplayFast.packedGroup 6 0x33ac9564e7f8cea4a02675c6f7042e1bfc5d8c34d0dc12cf622d8592942b06a450a4809a0ce4614404840f08163d3a514c559218d285604a854b219127e62ad85ba90a70abc010885293eb0f5c64d4773868e234a38ac0952449190e44f83411181181690087748af3188c36c42aba3ba22fa0bcc2170e161c148cf863502f2027c04e81ab0af20c0c082920f021a181406185b322e60aaa2bcc179042e467c2bc82650e2a4a822bcd19f0c6a05e40d586430b4640ec8c786ff0c62085c81e92b7244e0274315877304c229a44298e7f0af227be33a890f941a28a427d8a148af322fc46988cb0af22302429c2af003a4a423b9c1ab254209a4927813123291c560d5809d02ae493a0bcc179020a190c0d788528c87467c13bc63524ad05e610b8277035e05e48cf4277842e190c37b8715233e1954959821700fa01fc5a0827723e618d48c6903b231e18c45d8843d0dfe18ac1348331038e0abc80892450ee620447d3844724c602bc59e89ef01d6243c48449ef99c609d4675490f921e24323b9ce7f0ee619d44f747738ee627d433a8a2893eb27d41528e811cfa0fcc74549f5938a02bc4fa47738ee602bc92c89f513f1496619c833b123527d64f9925913e939fe51d89ed144e282c50989ff256a0e341528e7ea48b1bdc31592b91022230c45a88c5117e23242239244a57345544684715a33e085c0bcc71502f24a6651986751469190e13286428e2b4a64321c643254115e6340833b0e2a15e295bc55921a53ade75b8ec307e63ae295ac33b13fd4ac6236859a90a7214c9594a71888a29c28cfc17924fe4abc82d821702f21bdc93f81af255e2044940870d0dfe18ac959806b010201fc03e807b10a6467c3b78ff1020a4a1c95891dd05fa1e2495a84f514394ad60d786f7200e01c493d838308e610ac08b8ed88f130bf438d829313a21e244e252b380d6028a958d281251606bc10b870d0dfe18ac040807f00fa01ec429876f233e3fc40829287232622fc465878911814abe956929d25014ab68aa9280a55705b486352a98ac21b928e3d1c714394a9e34f8eeca4834904774525185fa27ba927c6350e1a1c2c033811724a9190e01d811f022e190a3b9c9d906762712321c853014505e6927817908b605e43b986430352494438e85950fbe1cf404792a68ee7161c941464380e205e42c3925124f617ec23c8f8e879311e4776417982f2483c7db82170792027c04e81ab1fb6019c87c81208793161c9418773119e01c4315925324a2230c32185fb0e3a494c2ca87dd0f42161c01d83c9014611e4040881987e63e020bcd2510b0e0be4181817923ba4a0c22d81a90e3a023c2ca87dd0fbe205439e8ddd10324a9e4ea80af0191206614985fb102701c44e4417982f21dce2c38457254d05e69288587042e4aac94188cf060622fc17c871d0dfe4aa440c88130fc21dcc3f9817905ba0a8c15288c102620d2c19752a9860622fc17c92a8a55749442c392ab250701c494152aba4a60c0c45f82f90e3a165446787dd102a4aa66ee85fb254f01c446152a58dfe1bdc13286e0a5470cec4fe52a18426016413b529f88b2233a94ec67525251816382810d21ba030c302802aa5331bfc94c529b8426019c0f9525180e2494294cc265212d1ffe3ff8628a4a3494494047498e92032256ac71d0cfe13e456a529181861812947c0e30939498e4e4926313813f7e7ef858ea3bb4a444f55193a32623424d7c10523b9243e48789af1225498e4e59263139d28564f789d9142a4a3c5145297922e4a561498904a52728e414989d8a5230a4c4e04c3383521c742308c32a51f02dc3f54aad93b62ab4509844b14154a360c385a0a5171c6c467528988ce44ea93dd27b14114a1e94288c8a4ff49fc4665285939e0a4c512527fa4fe28c2941d28125064a14518850314114a1614989d30a062722941c8cd0a06230a940c8d120fa28da93fc29313a549f67a98f9107e63df293dc293139149a600b802301450aae38282ab05e649a48524b4180222d0293cc3b516e949de6678031183d3b6676c8ef7076a3b3293ac33913fd49ce19c89f28c0b1c3438580db0c0949c61a5826ca44f1bfc37b8565244d49be111808ca113422477f47a3810e46521e3c7a3078d06de0db892f154d06de49781b6a4db36e41628e82a4d731ec78d83f51e1149a601482b4a4cf17b41d652619e521924793521f87ea34e28c8d21f0a5d41de31190769b3f33541638d9ea23f447c8c89194a4bb27f419c8916a4871c745184d03858a340a90fc52d091a15ca8eec06104ed455e8ab864d0c963e828d9c3471475466651c8347122d465630c8232a1b7004c0e290daa323008415a518f8bda0e928b0ca39122e0d044fe4e739a0a0b1c7394d3f9a7e353c1f98d2ea21f1bfc37b86e08557043415550f3a4d64652873c8850cea2222837c1c70bc51dae0de81b904d5111e223876b09f613d45014a058a0613e45024b3d9406285c4f289af141d2ab65058a27142626bc4f642778e1a1bfc38586f704ed222e30b83e290ab049c2bd42178246085c42a863717a5215610b91e090a71c34385882780fa01ec0d047c381be0c6c157477980be0ea2288c97509ee25ba10bc123042e0a343828b8b0f860a6490f88bf00e20a6417e86810e360a3432088c524121de42fd88c909f614423e1c123042e))))) (q (q (q (ReplayFast.packedGroup 6 0x258c4d04aad931a361c50e4a9fa442265a3bcc5b90ef12a2e039805500b610e2541c9690bf6259a53dc04b070529be30d83de94bb159c3734a538d86232a527c111159240542f791ea948b1bcc37e86aa90171bfc37986528f6b041417b47a5835e1ca480346b7808201ca327c3d70c5a1c5c311853d0d6e193c40587a50f6a145c0bf8420948708240ff8e08945b23f44aa83411289285e76483c11dd91e062ef878094271c6c921476f8d861dba408c1af102127e63478a6e8d3b17645a446718d8648c2244c68f091117be2fa91b68493092434e8a5d09e2294a084c5ef021114462888670885710ac51e49efa04625764ae83ff080e0fb464249ed93da27bc1ff840718c927be634840d1d9127b67778ed3080231c24adc64106ea256c44549e787da3b1a4f1c1fd0412390a4edc201040e35d24e5ce131df607ec6d74241848e090234ec24909fe1a72124ca45149213e45214247848e09224b5c61707bd25764ae83ef08023d3a4aecc8f07d2328a4adc02320d5091e12e824704b2309a124c249185a090c627424984b609224acc95d08b2256a487c90f1e760eec7ab490f87820ecc7b948af9e5e0efc784485587660f041de8f728de3016437848538cbe34823f5c1ff1c211f862618ade8493092412e8d7e8f8f101c1f68c9c8f6f28cc17f89e88f6318042ff8a8a8f1312e425984a51aa51e0e68384ab1a1d1e062eb85d11bf51dee2e985d90bbe3db2378c5ef03dd1aee25f84af1d951a7627a8a4e8ce3257c4ad84f912b1144628884fb0a0625aa319c6331ece12947b04633896a12ac7cd46318cde4a3a120cc811cb609046e046058e1a1c2c26fd1830931112e6a984ab1a690b6e34082da884728242298a30874b038c2684361843a04c41a58330865b08741a68268862b14fc53d427781b219c20c0d1670add05e609b919082530cc45ca832c818b05e410b8705030206bc18a86f1042e03143188179062a436c0c0918d207606bc31a876b0c56214c13b81290c0a0d8417e89e110c627044f189e708960e3427d80af0cfe108c3d887c509be11ec54f43618c6618d41d281af0dee18ac33a890f244e2044223838724c60d84057869d0d7619dc50b46bb8d7627844f28909071a0dec04a8c828d771fac4f9890d054a069442a469d8cee283a302c6352326230446288bf1192230c152868101fe13ec8a187c71fb10c560c081af018a18d40bc82170e1a1c2c38283150606041486e810d0c0a009406181a106460c6c1364315862a031431a81812076463467581290c5627ba18ac12919d64552094c0c50302463481d81af0c6a1bdc3158a1311a22ab44ed84450b3e15f437b862b13ae27b45138a0b088e0d8407f838d172215542118919145a1edc0d2812884ef09dc31981c704d64a6c08f83148a671224299460585521dac457877b214909de08281c70f01060613b80c58dee031410b869d244e06bc408818102f21aec18a826b038a18140d7870d0e161bdc803812100e22b8c21784728c0b085c06281af02f21aec0c08315042209aa0c0c217018a1a740d78fb702f21dac30280130302164437b90070b3e155c1164181842e031434e878303024a0408282ab05fa05e4083928703221aec91386ff0c56478c3b7878924ba097c1088c631d861e161fd8eb88f0704143c0c11725411aee675869da5024a740c046059f6e43d22c8c191033202347ed422d8c2e109c1ef4183a5260d1c94b4181818a06bc0bc82170c561c1474088c1045a489c469833b0d721bc4940928b23260aac152817d0306060430282dc845b1bdc74080c5035e05e41168811118e0c4e33b9280845b2304940928b042e18ac46983570d7209b418a8107020a4a1c8c9914b0555031637b9281042e1bfc2c8929d018a0d4437040c5842e05e494085910d3a4a7493f871d0e0a4a5c541812706720314181810521ba419c15181a9042a0c4c3c187e10b7614c459e40c58b22085c0bc928124fe1a7494e8a83252e0ce409387e5238e0d740d4876b05560bf41528781038e1aec07e810705ba4a1c27c857b018a08b23c0c69d2502164410b8179253a49fc155862b15064a5c19c85770e3a1a043f781270fca471c3c282b1054a0bf40d4826b042a1e041898c570f06031c3f092830b291aee31585770e3a2a0c34087ef1f6e1c143c286bb054a0bf41ae81a913960a4c05789f91455272e4e589d1016227e62bd916725091e16315870513f212245158789250d1e06152928105fa1c3410a861904661e8c18980830f021ddc8a19285023e3fc23bdc1c704d51bc60829067062b1c34385861904661e8c04181a082fb0d7434082fd054a1bc43bd878505ba05f418a469d842e1a7473fc34d221d22be154876b0632447c0e282708d3b4a0494e85918dee49fc0bc82170e1a1bfc3858e811cfe234c2c881ab06a21b94138826d0ace1d0c30c82330f462b7c04190990342041408a91930721164644f854b2502230444f9185119e0ce409387e5118e494c1ae871d0aee18ac38288af21ba0a8c7e489f911963bc435e87830f0a1bc43f0869d0b213f2637f86f71f92164c3ec877d1de2232c2ad86de915f233c45a92810e3a15dc8c982ab0d0222bc3f785931196192c2ad8efca30b230444f8339024e1f94463871d0aee18ac18182ab0d021fbc864c9f91195419e601826a9d03) (ReplayFast.packedGroup 6 0x1272314c2c505a60b5c67846118d1a408a28bc4f50d51053e0938341029d14560d3853923d644b428a424392aa0a6c469407787e20fdc7b3400386ce063437d870d156e2bf45d08bff0c2201dc59485d90a2e2b344ef8b6304861d845fb859f17f63ae432982750c92000c4ee85490c511d8628b8acd15fa2e840b68bdc8a2f2ffc03b8b29156e0d8c1b381f70d3a1d4c7f98bcf16f22d8a03bcbff15fa2e8428b829f156e2bd47f681d104be2b340fa8b6304ea01dc3b3876124062f2c2038b0107962f9a308c36306ce184c3088b6323c62f625eec36315fa2e841ab8bff0baa0d4c11a86d1156e277c1328b631652184c0fb8275000618a43248bfa96f3478c1fd8bd8921749644854afd96f20b5457e4b7986c60d948a782c116f1145e28b8bfe979f09d403b4bc386c60d5a5dfc2750431145e28b840d07e610245668bd924f62fda28bc40d15fa0de415b82c716f105ee1eb86bd0256078c28b87d102f61ecc2104bbd89aa2bcc2684bbb826e12342944bb3807a48925d7c5030e3e117c92645178b2644b428b4a1588b628522bcc7170af11e0e34686b28a37146c24b46bb8d761e0a5d5c4050806323a5d2c401188d2df65be8401081a3e5a5becf6d080e3d5a11fcc3f047e31525b8c3ff0c892d9e185812096bf05ac1384b3d8bbe174c7684807a25e42fc1e685b1100d2cb6200840d1bd52b46822840707fe32221f7cf9707de3e323e3cad10f8e3df41fd8ca495a33e4465a83ef1f0d2b0e2d683aa955f06f459e49c7a02a3f524e1c3670e5618dc38843058e4e0c14359497fa23605ba0edd0a50ca5003e00781da8e030d941b382a512fd0a7e14f82b716e22b0c5578bc306c61c3437d836506ce2efc3298649138e0a944e1429f956e0a7c0ff8bbe853f2b0c5af8bc3155e01dc3b38761156e480c5d58b2d175e1db456882350e1a1bec5df86530c921c0414f4b2d87f62f0a561cbc306c60d9c8f18baf15862b44130808f17861efc1b3836323c62ebc1fb8bbb02d21da2568cbc306c62b44839822b175e2b0e1fd8ac295a32f0c5af8aaf047a0d9c4c1473b8bd2181a380c0c723e22eca322c379102e10041fe8cb888df00f45718155203502ae3808a6b0c8a10f42378b2d0e16067c37c857f0b0a196432680ab041a0a141468ffb24fd02ae5688c050c8a1c042378b2d015616bc39d83ed17b91c063228a6b0c9a1c2c37c843d0cb211bc59682d90e02063c0cb8ad104c209945d2833102e64972568cc050c8a101c5684b01809a48c2322cbeb0c8a2ef4535923d17d62c043228bbd08de2cb42b4803714d60aec2e8836906fa1e2c5be8bcf17ba48bc5b383d918092f3e1f98c04960319149688bbc8c8b11bc596850f8bc248e2237ca6b0ba6143c23783af160219143268bea8c8b19141e88bbc88df48a49698be117ba15fc2c28c0507da11bc5f54b018c8a2ef491582bb0c0e1fc43fd8ff90eba3ecc0008035160248ec91b8bcf17e20e6426c8bf88c8b177c01c92d3245616042c28a6b0a1e0aec7d987550e6a48f4303864514824b548218bdca5ab0fa45f552d395a20b5c04d52d1896a2fe2915c24f18092df6330865f16fa48ac5f852cf88b247aa966ccbf1b2e033c25784858cbe12124cdc99b1f654b2e2f780c122a94b2609981ad0ab205ca2cdc7250b354b1e01e80fa92bb00ec4ae52b382764aca922c03b24894b1604283e2a58704cc0d58170a5831bd4831459b8aae166a95fc45d11b13e6e37b86f51f354af637b8432a577012c85f52b3826e00aa946c72522753f663928fd88a5f1b0c29750e5827a43923b7c7250aae4a343b752ad8a322bcc2df84968713130c0208388a5430ebc584529d808e473294bc0451fed4a461d78384a51f1ca42cd528b8e523f22942c7c90fed15b67fc856ca5071564550527b82d2493a931c4c52109493e01d91cca48b0204015524380fe00aa918c5e10709489e03d80811ff9489606c802aa4431a2c83152098a3a127424c868f22312b662ef8ad89fdb01347f652018e5242328f5c71f0b25477636a85d50c51471e41691b78b5a4362059c03f00b202ca8cfc3650d1a1c428c5c08b23154556032919e956706bc2ce46ad8d161ab2011c0151565005e00b8023014932568aa82d7058a33ca62ecc89192a0ed46594c3b98760b1462e519f8bea0ea28cac79f07761e1a8c8c7f70c05461634984eca2ab33141638d8ea29719a41584a4b949619e433a8a489abf357c69c83f11a89240e32d914307c50c5618a89028ccf19ac3338710a28702e47ff429d849a2c84102829ca26f18dc88fcab9224d43d60b686b4a1b71b1419950678d121a1c2e4503b8c6e46d2818c2f521461a4491f4a4f8d2e293a811c307103d3f662b0859a9f931a2c3554f9b873640c40cc84389ee70c241094f6188d618d489b4efb8e3e3bea1eec3dd08753d7e39086de9e9f0f3c8474efb835211942ca4ef198160b1c6144eb9956e2ca40fd8bfa9d031a2c2764495892a14ba709cc6912a1361e94085011507471c46349579506255a6bfc5f10e2135d610881d085570bf41554d53a4f6230a675c5e1070d31a649c82931141313e394859e984f03d40778367215e068409790f8972b46e401590af00b20a12493cf5f124d2d260fb82031c292cf60dd8286803f005c00f807280bf017c1d34963867627da455d2091156)) (q (ReplayFast.packedGroup 6 0x386c8458c468a1312140ff8209148607d41e785091c2e047467382d51c42422c5d28c4c8a130ffc521448594860f3c2428e4b07fe38fa242ca4303ea20b42e58fe9079a33e41e783af03fa12147cb8eed023a353401b837d0f163fcc28482d51e4d1426845825f19522f3c735448583fa290c24283ff023a2eba242ca4303ea20b42d785cb079a33e40dc83af00b60dcc1ff8d61006e0df43c587b908020fa41fe8cbb1f1a3e8c040924515e60f940658f9d0a121212521c1f5079a0f3c52181fd03fe3b4408e8d371af6365e16a8f0c9b230fb47a64d7ba1162df46464a43879a0f3c7138e2d1c5e290c08e8cdd03ea0b5470c908b19ff101c6214cf983ea20b467c8cff1c5a427408e8a4299ff07f40ff8ed11eca12e408e8d3699f312d467f81fd03fe057408e8cf899ff42747218209023a384267cc4b519eb12fc6ac43a186e60a04092827f05061c1493383a1215d30164e6828f118d2ffe2b9856f17f714642684bf9a30215ca5fbc1790add2fc65f88d6903fe373a5f8c20503ee38b25f5cbeb040a07dc71c4beb9bbe07fc6b642838b7e0a0a5f3c1ff18792f864668bd989f22322148c29117b227525eec87f053620ba5ecc28f119d2f2e55c80a489270ffc77c43a186e60e8408584eb092617225e0cb491aca07fc6d84b49840a2d225d7ceff03fe385a5d0c69f1b612e4e31b80c496f33e3c39d8e3c96e709c403f826896c709842d446518dea194235ec209040637ca356c7290d59193e221864e8a2b1af428a47a188be1fcc3ee87a108be45f257cc367035e3fc42ce852101121ef2572c105240d29be19a824b170527760918652938f1a5c850479b87a201ca3b6c5190c611b5e2fd8bae8507088440e400d801a103436b83af080e3a4474a8e990b9a0f3c746828300163a4a141c40d001a3a6436b84071d220f3c74685e71d2a0a0c1d7829f16e6103c74b83fb1d1e146431091830d3e1db404486a507c216fc20a849d093e128426b83950f361f24283476d801a10341fd8e8f081e3a5c5b9829f0506101c74885190c42068480d811719e60b3c73a474f938e42c2141c00d081a101c748818b0dae0a7c1fd8e8f1d321734324874f1c062774234865b21860a0c53790b1169e2b9481342838cb601640c581890eda0a0a572d0c306062d3a4eec00d081a3a643a78e030c9217342078e97080e3a442cc86d707f63a3c4ee8a6f084a11d2537c1f51d320ebc7468b75041a1fec5c98d8e8e9f00342068e950c92173436b83af080e3a442078e9707f63a3c0ff85e90c0e1fc47f98ff9179e39340458b3f0e9e3a324eece950b32062414f8059079e3a3423a89dd0a323a4c27484d9144927760c5818923160a0c092876d83de17cc572474f8ebe2f0426c84150e9e3a4a36bc00d081a0fec74784071d221b5c3b6801b1d2a022c72680130b9a01cc4ee87671c0527760fa89dd0fd2083c1068e8d1cea363c1dd86a722162c824eec5e90bce380c3f48e8c8edb00342068a6f1c060fec747840f1d2e147c36b84071d2227745908d8f0ece393430f865b0d4a10a45b1476783fe192412a8bcf0ece1db457c49dd8dae07fc32485e90b9a1034203800d1d220fec74787530eaa3fcc39a8bcf0c0e393459f89dd1d192d8e80091e3045e097c1974b2984ea24fa537c6d70b9a0fec206800d1d1e101c748864914de02cc6c74a6f964208145374afd83422b9608f82f2957b0f943de91c894df1fa474685e70eaa1cd430389dd87763a5228fc61b0a3e0f923f4c42522a91ef68c5812507c11b5e206800d1d311886042842907c116ae28f8a6e801b103c2d5800d0c4244bc68084c91d65188600687bd0b56103c89786d70c4213241dd8eb08daf173467f84c319fa33ec1dd800a8c43173453d84c9098e3ac40058eae801b1ef42d5840707f6103c1d783d11d5233e475090c10992172c2d88eab157a3a94753800b89b2179c1b5869f094a197c36b800d00160e643cd8ff90f3220143f887e90c4219ea3dec5ab080e0fec20789dd07a2101c20783fb0b561ef44eec9dd15ca183c754891f19f12b9667a891f1d3d27767518cf7123f132453d460f95ca10941c280110026474c1d445ab8c1e0f4430784070b561ef61e68e9c8c1f0fec203860f002616ac0738b01070a2d8c3c38ae5112d16ae4ee84a1080e247c26182d70b562c043de8afd07a23a9257ec3af019e1b5c1e88ea68daf197c2f385d509b21a7c24187bb0f721cd436b47bd87a23aaa2d5c5d513ba247c261836b0c1e12841fd8d971b32364c067865f09b2022c2418d7b0f7a06d430985ab0bce3672566cb930ff5247e20784071652178416b8d9a8c1f2b342d7860f13ba128420383fb081e2ca42618afd1d423a9c7528b09079a187c1b780cf0baa197c7558e9d2092247a57ecacd15eb16bc91c491f89b2179c48f4acd880e0fec2078afd159a48e457a4b29a4723aa2566c0cf15fa2774250840707f62ca491c83af1d423a9c1e683e507c63aac74e8509082a179c26c8acd09092ca65848afd8bc20fec2078b2905ae2bf46cb4b2993ba0dfc2f080e7080e0fec23d82d71b2636541f283e315ca142420a8b2896c70b5c6c94b299b3a36646c88d97259a0eec2f384d9159b2b343dd4afd9b362bcc6c94af59d523a845798ea493bb039c4ee4acd8f320e524eecadf080e45ec44b47618a32) (q (ReplayFast.packedGroup 6 0xac24883e68c8b0d9c05c80890341171e1a38a008b873ebc93045a7842217bc24283cf0caa384a258c4ff09e225ba224c35704d90bae0028027004200541e78655090a016c1b98e131fb60a040928705075a1aac275830b01c6271a144c3cf0caa254210cc4b31a69076612f8f0a80eb12fc25a8d5a800b01d414483ff09620a24326864503b201d42e88485075e016c1b982eb1af217a430387f10ff23f9c3c98401187e08646c48275000a0fa41fe837d1bc237e42519245010237c42e18af285d712c4144864d0c8a01d42e88485075e00e42d387950f1a1d7439a8b2105d6181c2f48c4d04323802144c64503b212c403a85d1090a0f3c1d7875b1bd6390401c85e90b8e181c90292110eda1e543ae8b211f660a24224476d8ba20df425b811d1a9d171e1e78deb007217441d787f90ff61e4c3ae85c71f660a2610c82888eb7174424283cf079a0ebc324875b1ade17a430387f11fe63f9c0048d8304322eda3adc5d1049e00e47d9875b0f26169a322c1d9096201d42e88485079e0ebc8ab86451f2237945bc824f00722e12322c3cf22ae076425880750ba212141d783ff1bea391401c85e90c0e20643fd8cb50eba08646c28fb283b3076403a83ff09620f3c322876d0d3e38f23b6c6450962076432480750ba212141d785e90c0e1fc47f98fe700121a7c1e783cd0ed9191625881d90c9201d42e88485079e0f341d7860d0fe23fcc7f386451c7a00243b6ce6904322b42004c23d0011191603a84b103b2192424285d1075e183425a87f90f261fc47f381d906e6016c0dc803f005612c403a85d1090a0f3c1d7840d06fa0fcc3228c4719360014045827518a519161b9805b037200fc015924500fe38dc7328275000907661b9805b037200fc01584b100ea174424283cf075e07647208f910bd21a7c30487f10ff23f9c3c985c700fe39b413a80050b4d171e2e88cab0066169e25a837c8477084435841d986e6016c0dc807503b21004626924507d238ea0ecc4b10c9a0dcc02d81b9007e00ac03a83cf0caa12141e6840103b2491403f904d0c9a0fa473382750b4d07662e883af0bd2181c3fc87930fe23f9c65a89ef0c8a022c0428c5504fe09d449f800504220df463884a109460764657876d18c101d625883cf079a0ebc02d837300ea38bc7ac85e90476398c0de8219191e20642e38dd090332b3426e423b89620f3403a8e2f0bd20f3c7ac8485075e09d411d8dd10ef6137411b87f10ff63f9c3ae80051f6508ee1e680751c5e09d425883cf1eb2193432a848500b60dcc0dc803f0056206464780c704762e9445c481986e6016c0dc803f00560f3c32a904d0b4f01c449f407589620f3c32a83cd0c92169c03a823504aa08f440c8dd91e161ac48028a3690330f3c1e6805b06e606f410c8c2f0b8f00fc424802a843306f402d83730076490a03ac5a7079e0f3410c81bd00ea371c2e3876187da371210cc485096219242d387610b9a0ebc2f486070fe23fcc7f38009079a01d46c0400984ea184c48e80090431171e1e683cf1b8e016c1b99245177101d625884850c9217341d785a70ec217a430387f11fe60f3c1e6805b06e606e401f802b00ea2064922807f1fde217c1f68bbf0b8d217e7a2838f1cbd206632485cd075e17a430387f11fe620646438bcf1092397a40cc075075e2064424c08b13dd206632485cd0bd2181c3f88ff31032101c5df8c509033184c2038c508ec30f3c1e6805b06e6389c6b481b907da38949228cfe8b4f12c432485cd090a0f341d7824f0b4e3ecc3aa87350c1a181c2f4869f1c55169e1b9805b075e0f341e784850962169c01d86490b9a195440c8e270bd21d84303802b0fe201fc7f98e5f04ea400a40cc03506e6016c1d783cd079e121425885a70076192414f86551032014466e8761203a00aa40cc649079e19541e683af0bd213743f88fe7000a0fb413a85c70ec301c442445c78076016c1b99245005601fc72e45a7849e17342e38b211f66310c643802d0bd213743f88fe7000a0fb413a8c850b4e31422e3c6490b9a1d5439a86070bd233fc71344b1879e0f3459483cd14861dec24283cf075e016c1b9803b19c200ac0de84b10b8e00e41be87950eba3ecc11b824f1ce1171e0de86551eae3db442f864b024a20dc222888e896306f432a84b1050209fc37b818b200e171c7ab8f6d0c9620dc22d88988b8f171c2da895b103112c62e3885f103212c41ff84b51f1d12c62508fa1094612c47ce87611f45217e0de86551eae38b47b68e610c9609d442f4ce1810220647ab8c69975e3db240cc819175e0fa47c6481990323e5a583c0991fc9290e02d8373148606e401f802b160e42bc142900104fe1bdc933821f1f92085a583cb07090a01c46344ba5a15e0a1413f821f02452df6894821696532df45d28cba960f0dcc02d81b9007e00ac1e78655090a0f345948071160e2e965be8ba519512c1e03f904d010224fc5838baf87fe3642594c6551f2e01c472588a5018e32ec03f904d165239c25d2cb7d07fe3232521c3cf079a373c6f483ff1bf512161e783cd090a3f445f883ff0a11169e0de808b0055142628481ff040a35e2284cdfb03ee392a242c3cd19f20f3c0fa83af1fd220b411a85cb1486121410481ff0a1239047078e3d0c92047434f8ce1006e0df43c6878f0e6a200430185a723ba) (ReplayFast.packedGroup 6 0xea451e8193031606642dc85f10502431400a803d0fa6087415a89c703461aac5b341a396ce1ca423b8a3f112d042600287a10346042238ac11115fa329c27543c7802a004c0ad813e8213016c0028073008200f401d8015002643447ea81110d2e007c8aa810925961e841b3858b07160f1c0d78ff1024213ac82387d31046256421b8a5b027e20242cb85630e29296e099851d0b3e1c9452d4959884a2be21e3c7d3104625641e39221194e42b24acc45712b10f1e4a7848112a222840d483c7128d2a8669482d71b81296e64a8a2d06ae31641fa840b1e39290e16982d5058232fa3d0c03f211d14ce8a28a3d050906060c085728a2b11843f641a38a2a068c0028a4321a23f5434b801f22aa04942fa81bb00b601cc3e98a1d008208842f185328a2b001452190d11faa044434b84eb003e455409292cb03760d9c2c5805b06e614540d080871766048418386770901145608f87d321ba087465341a3800a0e2c14d851514b6068c0d788cd118613f43d045158536001452190d11faa044434b801f22aa049452d84eb08f606bc0d588cd113e1f4c46188c708be08748b388c11196049c28a4a5b8536001452190d11faa044434b84eb003e455409292cb03760d9c2c5805b06e606840438bb3118604842ff90470f3d290e00f8367000a162c02d9145147a0a140c9818b218a00ec02086bd17e211cc52149799b7e07fc6b3401f800a17bc02d807312f2007a521c4011fa125e601f804117e200ec35e840d0a11007e002801f1c261c9c3268652803f254c00f91e08e2b199c24e401f800a25e400f894f1142251c22d871d127223f40578714931f478c404401f800a384c00f8373035e1cac48e81db8b5a16e40ed497980b60014039803f007609c41a8895d8cea25524adc72b218d24768928bac91670d2c85a48a385ea1a5e2f886971675222e80d8170909f04e493743c78e3e17ec28183c69033301c2068ad28fdb140c30083c68f0317c43458b3a8ec3000c1e0829e8e9f2d2490b8bc08d7b1af40fb8be68d7b312c1028c248c9b18d41784485904e4952175c5df10310b9e22e844311450a2666782c519f901be14a8952800b247442786bd05d60f3c1e683af05120b9c326848503ea01bc107876112b6001459480210e9d12161e683cf05ce0bac7188289123a1af41d7811d12b644fc24290470586296a3b0c20f228a116422e844311b90b9e35e811d05cd09ee13d88b28e9f028c0b48aa0872722cc5f989b685cf0e4c0fa83cf0caa1f4c02d8393090a17d482b86bd03ea0b9c8238289109e0d9c3c082eb079e0f341b98761086e27bc4ae874f023e209c01580a3230609e4134816d1b9a08143f64761890a07d43c082eb00b60dcc3b090b10e9e196c13592450922410a3b0c4850bea1af40fa82e7109e0d9c3c0805b06e60304092821f231601b408f898e87271af41e786550726083c4a843938512247442783cd05d61dec1e783af000a00841c9885f0ec237441f48de08ec30ffc3b043938042217c4f791f311160e4c1ff83ed080634b47a5816d05a23c0a1c9c39307d220647c384b71a890e4e71783931a71222e4bc8c6890bf4514445885e92f30ffc40c8fa1096e3582144c07105110e4e2f4803507250a2617586bd023a0a2482383cf112d0a2635e811d123a0bac1e783cd075e1214144895b8ef638c48ab87e3227e12dc40c491d80e20f3c32a8bd2909f1af44278485079e19540388e12914b271c44cc0e32029213e10785ee8d7b01c435e479587e63b7a35ec3cf05d61af41cd87950e9e3f5481380e30cde17bc32a83cd00b60dcc65387d3043a09ac01d8b530bc6213a42fc65b05011af635e82eb04261e5624286b1079e1954240879512a11af61e790b10d7a10dc03885ee8d7b0bac1e78655079a01c442f915709261af44a8485fa16201c42f78125011610c442f8899079e0bac1e688a5040a3b4477683ff1dfd22966d98da307fe36a244cc6b1079e1954180848090bf016c2fa905716aa1ac43c082eb079e19541b9885f1c624844036802b059640ac89f485f92f225b457284f909ea25cc4b391692125212639490d4895b372c6f684ad199d1e060dd802700091dee3bd8781209d206601c88188fc71f8c326914c903343ac1be47e39eae192c7b6476d8d4237ca2d3c6a11f41124e77484931d990bae03882eb105a1ac402d85ad20ae3fa40dc83cf0caa0dcc24087950eda12140028e13114a04043c985a68f2b455c35192108edb0dcc02d81b9105a16b482b85ef15ca1e4c35884811fd20f3c46785a78eda169c18089508b4f169c0ae44818902254a3c9c1ab184e04823b6c33524ba466487d8b0e8b4f1a7c7608eed2116031c6374481946e0a6c46843ad83160482175c2111fd20eb4132811d079e0bac2e182d5227d0bae1d6805b007e084417585f520ae169c13081250e9e047c1b383730372045c413802b079e3f5418390b10916195450e8677146d0e8689884b9096a3462175c3ad04c2016c01f82110b4e06e41d082810b5a0baa1d6c05b007e084408b811f0b4e06e41e783cd06e60eb410f802b090227bc3add1450cb512061b385f504f2415c8c184810e9e1f8c21b4645853625221d6c05b0b4e0494108882d0b5a0eb482b85af007e045c08f81b9079e0f34322828105d71bdc1754645824a0dcc3a789ef0c8a)))) (q (q (ReplayFast.packedGroup 6 0x3ed21aec86d06e20dcc1ba837706ba21a2174c2e903e10c9631286d882f70fcc7bf40fd81fa18dc0bd40fd8a8621b441885c5005216cc00c837506ee05ec222832510fa03f443390e510f20f5c20f8421012a025c41d884d035a0d841a58131043a22cc37e832b0502099c8288ff721ee0aca20fc54310da05ec192887d01fa219c20f837706ea439443c83d710621114012837100320dcc05280a31046158c1b0819910e21bf4277887508fa3d1c7bd837b08da21a2210c37106e60dd464d8c91190a11b443483b31939107e0a68317804a00644ad80a281fb0c9443e854310da05ec07e8317111220c4222876f083e20ec3958b9106b1107e23688690e5620c401283710032050404a80a30aa22044438431781fa0c9443e88310a8621b40bd802500320dd435c895b1076028c0d280950aa60d040a78c9f0e8a0f5c3be8317228e21e207ec32510fa20c42a1886d02f60dc41b9837506ee078c44480fd034a20ec38a8563231a21e4438886907ae0d761bd8f39071a2c1443a41e390621114012837100320dd43b785650aae1584236883b014621e44388869012a0f5c1bd8c8481fb14c42a1886d088a02c407e883b012a04ae3a4814e81fb14c41ae872b0a8621b422280b10afa0dcc1bb871510f20f5c0f1812b0fa21f543a687b301fa107c3a0846d10d213a41c68874864b20c42a1886d088a0dd41bb81a9064a14c4377887921ca219c21088890e32164c3ed86bf0f4e22140a7883b0aba19cc438414f812a053a3d3d03b02f510861bb83750dde21e4872886706ba16041928531106206a42a1886d088a05ec058857d06ce1c8c58586c30ab620ec3888871012a049c21088850e3a4862210d19f0d16218c43a84f101fe41542c740b58f4e1eac3d687df016a1082377c54310da0f5c1928531106206a4222817b01620dd441e88430b261f643ed87ad0f9a21043d4842103c621347eb86ef10ce025c44487d7194620ec129834f18ed210e38990b69083150c43683d70f5a1f3421081e30dde219c3eb821d24e220ea41ec8310352150c436844502f6009400c80a5107a028a192c8310352150c436844502f6009400c814d014a028c1928879107b42dc29a854310da1c4c379859306c21f645fa88668caf0c9443c462d86ee140c27b8885244221d20bdc88110620a644268657108e150c436862d08a202c41b88375107a21f423a81a90e3e21040bd88890a9227bc047921882f7150c436837716162cdc43c88670a6a05ea420c71f106206a422880b11076152c41fc095243120f6038883110da2204228837106e611cc434876f1112188c7ba8f59076a3e5a3b7c831004a00641ba90d70ede20ec0518879012a27d238ac5590649195e440829b1061150e320837306ea030421d438b86b221c41c586570a860dc41bb87148ffb0dcc1ba863508751c567cc84ab1ec5195e1bb84fd0a0213cc44d92211121150e19285430a7622522c5c63508650e2e1ac88711086150c42184fd06e20dec7b1435990e20dcc4ad8359235e21021acc359107a1cac012837100320dcc1ba81af0b4211ac051883f06f60e346418f3f07f23ce21acc72b25610c960999146834720c4426828b10b905361b88375101104460608faa82130b4c6cc406f824e069c38e84f90299007e18390ca800b007c084903b0222001400f8657071604243268325078e25641b3858b00b601cc01d803f00de062c08f81ab20163f540d190270e221c8c49a871506b22e0a38ac3191705195e2f88697175a14567ea914480df0e2c1e38935000a162c00f8367021219341e3805b00e600fc01d8111071625640378515228a03040d191251fe21c443898723128e253c45089550a06466c3ec877d0cae251453786b9062d195e1b389591fe2016c039803f020e1934192858b22e60c7c5bb8dba8a2b0e2c002801f0212016c03791550a6602b48818947129e228404b87fc82230e2c002801f02120f1c02d81110a6602b48818935049a01bc28a894e80df01bc453451591421ff44a341118a2a0f1c1c58935000a007c4ac8fd505f2042432683670b161a5c1e381a30e221c8c19291b90222195c02d837304960934127871519021e4c1ac471585f2409c18c8c808a2b00141e386570716145408e9047126a093c12689ad0586318228ac109000a195c32a87e921560e421c5c005003e042432683c706ce162c1c58acd1faa195c34b81a30e22270c38987270e2a070410285148c3b06ac8b945158a2a2d2c4544515852a26244cb8993035214520d1cfd50d2e1934192861d03451c560028109159a195c02d865500e602cc3f4804106532f1c85441a38c9a0c944ac83670b16068a192ce5525963ffa0d1d2cb1faa04440d18231064a0ca457e46578076423a1e3c3c7000a007c56692cb021219340d1882322aa016c03980b3007600f4020827110122af421292c322420d5a1e3c01f0212001456692cb1faa1a5c8aa864d104625641b3805b00e602cc01d82710e2a195c7fe91210e562b447f88521078d2b4608881ab03011c56059805b00e600ec13892cb12b23f5408886970c9a208c8aa83670b1611ac85b87230e2a056c0c04acd8212001400f914514b742dc3959222947b140c27e8a1e814302845194959a1a2451490941a38026423a084c005003e1e841b3858b00b604248a285332426) (ReplayFast.packedGroup 6 0xccc0d0827921790d7e2ae835e8883027c04e810e872b179c1e186030fe21fe47fc87cb072a1104282460b86a205d22d2c60d0b4a182a2f6c5ed1afd006600c879283b700640ed47eb80324522141c01905051f6600c8bb28faf006492247d580324aca3e8c01912fd1f3e00c8b948f9b006488d47c18032419a3dec019184d164600c85908f6700645a947af803243e23d6c01922d11eae00c906a8f4f0064899479b803241823bec01910351dbe00c881c8dd3006437441cf8032073a3b5c0191fb91d8e00c8fda821f0064087402b803200aa2e4c0190b911d462338f9b25111d3632d87bd12d6450a3a4c6f5200d18ae62081fb18dd065e0ca8196867f16c43154325867e0c921acc53d06b11d161a691008e7b01043cd4715887a2dc2335c03915b100a601c80288a3719ac28d46ef841a471a375c57f1385125609b84948d0f1a1c2ba460f8796183a372c04d19d51b6600c827302fa42ba315c5b91cad15ee0be862b0af51b5e74d800d18b519162ab90908c670c0c177462d82fa18ae145882e8b8b1cac89d45938e562e422bdc593109515de099855d219d0d7e09981ab22bd0c460838e8082fb05f442c86330b8a1b9423a417d90b21bac0be86450dde113c372883682fb20bc42c81b9037606f40be83352372395443f82690c5905f636c884510b246e4382885110c221648dc81bb037a3954375887f037e1bfc13f81930666219438f86d90e2a483c152862d1d06381472782f906be0664056862b0e0a06a42bb830911061a0436b817d0cea1fbc188888710ee15ec1a888730ec620e4558854722ce21ba38ac63310d51bbe31981bb037a395444746eb8b8a21ea372c1bb037a395236cc859037606f472a8bdc8d1b436c1a94657824e2852322c5c510b218cc32b86451069195e2e288590c661194228888c8c8b1134419463b9c2e3bfc0fd8db28c6703043208aae8c5b0a640914625879e13b22e2c859037a46e42e29269037218922e2c6f7218e06e40de85c50c4b23cc3b581228b8b06e40de91e7002d17064bd8dc08b6749a43b545a39b7a0b147434593837206f413443258e2e0c922c7c63b050d163602088068b1706b42b181708afb1c746ee43c7879a0f1c58082128833429c20c454194be24842a08a568ad743442a8c697103d150e2f485d303f618220e1c03703860df20d3c1a7034a233229dc1a70a96116c41f45398522384a29bca1d0c8a231a297c7270d55144e37f86e289df1c742c644d38d8a0d3484b44c18ea23c8478783f11e69106e2e8841b0bce41b223ec6350ca5107e392881088232e4c32943d78ace134a037c3390a7201ba1d8c3b31ef10e2e0d5816f06ef0644090437587820ecc78a437386121ac21b8c3c31e810d76168832886b30f5c806431787220b341944197832e1c42182c1310655078e10487ea83473c441da8f2e829f3dc41d883bf1eed01de03b8f48829b3d8c7c283f31f3d04ae22d81a91fbd03f67848f1b07e63cc2064d17f01923d241fd8c8881930fcc2068c9c816b1a3418240298bbe3eca012c6fd0dc1006607e8fb70256222407e885d106202bc05a814d0a62053c43e81a90afa009443687fd06ba11a40c9818b033221a4316858f0fbe1cf4014801910e2159c41d8095019100a61ba83770a5d006643e862d0a6215f40d4858f0fba1f041bd84a106e60ddc43c856b003205bc0d180e70dfa1304277847d10e900662b5812b1112171401485b306e200641a8816b163e3f9464a41a38256425c44440259062053c43e857d029a14c405a812b11121c8c07e885d0346009443c911710ce1b145d840258256222407e8029004a17041b8837506ee43942ad823310e209b41358af11eb5068e07e81a2829f053409588890a86078c436414d829a02d609588890e4620c40128019014602941a880b510e2159c37286c510ce0c5c43e857d025622242b383750ce221e407e885d0a6a445c43687fd0326062c8af40b586ea04ac444867110f20d440a0808f01fa2174057814f0aca21f40d4857d016a21b41ac835d08d221a21acc0fd10ba02bc1ba812b111219c443c814106a2053c2b2887d035215f429d862d1fbd02d629d8b4307ae1ebc3d680b50f9e1f6420885930b1e128c3758512829f14ec250812b11121c8c07e885d06b20e2c372887d10d21b142be841f10ce11a488b886c825704ac41d8551029e157433c8870829f21e42c58537029e21f438c80fd10ba20c40d485930fb21eb42d18b4310d9168e41880fd10ba1b4414988810c6a46d487345518b16154429bc14f10fa04ac41d85310a6e195a2c5c14f10fa20c42bec43d08ca113c440835d10d915460a7887d0e3203f442e814d011e20c405784218352486220fc37506ba4674436435d86e60dd42c5414f825620ec38a8879035a053c2b18871083e150c43683d70b460d7220fc12b1076053c2b188810c4621c41b883770c65053e095883b12b62204311812b10761c5443c853d01fa0dd47c583d710da150c7db412b825621f40d387190aa60504368802506e200641ba83771062028c22d88090b2615bc3ed90e50d7e053c433412b828200941b8801906ea107c440812b014627ba095c0fd10ba150c43680b70aa60504012801906ea0ddc21e88310146069404a842107ae21e4872812b10cd150e1b983750c6a11ac219441f81fa)) (q (ReplayFast.packedGroup 6 0x1cda43ac2fd13d121ce3ea852a90e34a0494384fb1aa521be135831f04e121b608784e890d700843f54869811202142bf486785a60b5c1628d1d063633da432c2d71a3d218e6a482d71bc921862b482b290bb329c866921a90b31364067865f23821d7a0cfc19f099d214616c86df1785210e16b8288908330ac6d78145198120d616182cb1cf120a64d889a3133a13e44cf4135827204d401547bd8086044c08c86150f7a028c0a8847a904f243c7b847ed86ca04140d047838e521e0a314c71d03521fb2306c6290c1a330a406c319194d1ef600b861500861ebc05147a7835e1e46083812080c3018402e81a08c73064c8208fc70c7210e2397c0e30cde2c32388c5cf1fc51c3e11a8fec809b178402692908e1700ec11a8b6a8e0f0f0479846f98bb642e2225c44b095212ec69846ed81822ce2199c08703410146028833280c7014403145ed80a217b2374c05110691abe028914a890b0144242466980a2222a30ec0510c390066028801888df014423744df80a2137a333c0510f21196602887bc8c2b0144413458980a2199a2c2c0512189160e028919e8b030144571457f80a2406a2b4c0510cd1132e0289172896301448c144ab80a21e9a23dc05120a5107602888288837014483f43eb80a21ba21b6c0512039046e028811a81a7014406942d980a21c420d0c0510341063e0c78968857706ac549812083630a3c464419f80a2199c4de419d89ee29fa0c2c7550e6a2dd2055c26120b9026e32f83d880a30674055818501361c2c0cf821103b2475c0288fff236d067615d819d057607540cf870b050a02ac0c2809b0df215fc2c187070422076453586ab0362194c0ff8275127e250449e893b0c9213e460042bb813635d405541b1813602ac16c86af0df2160c383858116ca2d6490d821109a229ac35581ff10a1067605582d911d60db2055c09b023a0db4055870b0df2067421e865900e215fc2c28a3e833b15fc2c28071245211dc1f540ab883a1be438386ab0576067c38582850362106c07380ab0afe160c0ce851109a20f4432c853888370b5c59543eb85ae2c8a15dc18501361c3c0cf8a72836310740c2809b0e1e067c0fa885900a2016430a41858362061458b82d7096106c60c282d305aa2b6c08e809a81570fac055847b12461bb20c2c56905aa0aec56081b116ba06d40c241b1808a026c385819f04c23f9482e85af04160a145b141858ad20b540d885810b06026c16c8185243615a416a8b9f095e197c1b78a6b042207444168b9b0b5a106c5fe8b9c8577026c2b482d5042207445cd840d175106c63098ba8830b1abc5b782d515cd026e0c2809b170e0b4c16a872e813706143578b6d14d6210404d81b1162a417c55f84ab16b62e640c285cf057616042c186af16da486c5c7865f06de0f643f8840d171201340e8838503ea0ebc26586088957097c18c83548363026c0c2858107d602ac2bf82d715462ba204dc18514d6173c15d85810b061abc5b6921b171e197c1b785850da22e6442e8b890956210c58a81b105ae026c55f84cb208619ec5c685891019210e0c2885d17122e64420905f108521760c28b990da2210453585cf057616042c186af16da486c5c7865f06de217416b8b151fda08d412f8b5b0c920f6430991d090bb0fac05590c115d121060c286af16da0fac0558841162a178c16b804115d2035c0b5886290832e642d785e1171216042c283df1081210e2068abe90830fcc5c6472f8ad22c52357c2c70d5d03461dd80d08d5f0db40c282d9023a210a258caed030a04745c3419d8afe160c4288419031f12c44ba418585f206740c282d9031d061643282f9030a0c0438386f907d602ac357885d124607d40ce858305f6289c17a81d504062c9c26c872e830b21941f580ab059a0b2458b816b10c21cbc4918b271082035c17c86f90b061c1c42e86af09b21a8c963896f09922c6c1d9818490830af4420486190c20be40ce818f831e0482432c2cd059e2b6a430c86110b9218e26480fa90c30af41668a6b0d4e039c04d83eb0156248c17c8707033a075417a8b27156a2c44252816901ae3e9c1598bed0b722c6c5fe83c1168e2c74942906890bb0b345954841859a2c42068c4d90ebe46fc06843e7a45a0f9a3afc4d90ebd1bb62c085830dda486c4208afa90b307fc535483390662992428c57f0b0610644b4484d89f629f2425c4f91519211e01d91fb00e5211600d807290870b1458a484185ae2c9a376c41d15b60b1457343eb87d616042c286ed07bd0fae9148a4107d520fe4bb867512e920f600891fa87d70fac20183f717a90fae5f183eb17dd1bb62d785b70b02161491a904307c220f4009801b070a1bb482b83af107e103c5638acb0baa29ac0058ace907f14c456b809b01ce133a41ec83d178a103c562483d8812102c56b483b8f561faa41ccd9f05ae340a41bcc2305ae30fa41ac087023e46b2419c44f08a22a122f7c5ef159120c605d80bf0f5920be0bb90e4903b30ac1628c5690370b5c677462d8356433c07b83768b670f9421d41b9890e13a200bc0170b6615ec0dc81bb0c5a20bc40d884b06a2221c33a8f731105206e0be828f108920461d98c96802f06e40de801711e6212a031c06312c9201e2a492ce8ffb1f340b847ef8116187c1174793856a3ec2306c2c71b19141605f802a8667) (q (ReplayFast.packedGroup 6 0x1342537c71d147529ae28c921a94cb3bbc76484091dd5296e12f923294af0d341194a4187e63b8a51ecefd1d9e0ffc77549f981be06824fac1fd156d21364268a86936326c455b490992320bfc48449298aa624a24f5c2af13f20ac24f4d1950511274651e8a0b09fe280a2e3d2590b8d043e08784ea8cff1c8c14b86528a2f021c11944fd8cfe145a0f0c1e11eba112a0cec4fd0a0606720edc72703b5123e2478998936307dc589498795920c2a48dc08907c1226618e866686830d044c348559bba2612413c6c5212d1a363468da11ace08046df468d904e081c0fc8e1e8bdf1fb48ac90a288371a341ad41ed83aa07b41b2cab70835018e2f68062833f0d940cf85ef138d209e70381fb1d8114a63ea85288ed70644046876a876f126c7ad437185662bda0a7c82706e2053c79e83b91ec90dc642a83b706e11bc601b8c0a8d530ef4812462b8c5630aa12bc6370de109161b181a084830fb4650423f848208fc12282571b111a566558deb04ae3ca212ccc3504b231e2069c7630056034c090454187c627ba1d6cbc907f63f0a1a4cd29058e3a2a0e6c1cd039616bc00983e2867b242c1a4833d14010d0e1a1834512350a364968540849b0b34126428b83320eb2129c03b00e5093e04390e884771c6c3544237810210ea10bc3f11f0d02d644c9026813302d404c823523c102d604c8235051a08ec01d821716d6361405a824e842f02641468235046e26c411d893d0076084444d82170ca61cac92f86f315ba005c129865500ce10f481a80a717ae008c05287bd1602058482587d700f63fc429684df05161a523e0c7c10d5508ee146823b049e09568e791b4849f0a344d88099046a085c329872b1cde2b74281925e816b0c241098059016908ee04c8fcd042208ec127825515b9270e77b83bf1d9902d6109920b0e1202d212ac25104aa1062146c099051926f606d886093731b348de49b1813208d4374428b846e0cd414581a913b22d444e846958d2a231a4d6d02721a1268e2c49078933b28344c5c675141510663508cb280c7018c1d5418f8832063a4bfc06103d523ce36d897e849f31ac12a8ef88133093c4c590c30172026411a91271fd223ca383c36705023ffc02e8706932301740f8489580362252385cd8b058e3302127c98b0e1642dc39587270dea026411a8fe9000a44641278fcc931702645e945838e42160a4bdc00507a51c1e20d81f083c312fc225417d81ca00aa04cc09921fe02643838e5503ba0784861805d033209cc0be8237046a209400c835a8e0f026487f8706912b004444a48e782fe14ea43ac87514651c1e11a823706aa0d6c0358707228a01c452d809890871e7c64a83c105130a2442189b891b3169c64183bb191920466e383c31b9d169e1e08810847b08f46e183bb1b9d08f61e083b31bad026611a823d013200fc1068b070501159646c844d11cd09460a485a6813308f41288565041a02622b2c56504a208d411e827302fa08dc1aa8227007e019c3b180188acb159411e486b808a2daa128c235047a08dc1a989910632159443590a304a121ae0ee823d0aca08d44c882518d622a7c4bd82fd04a115960ec8236813308d411b834f20e63fb48a28099008a20244f7856508e90266139817d1fca16bc04c886b046125fe36e82d892f725dc12a8bcc92ef31ac34f8c6e92eb487c6a2496b982a308c1f98c1892d312f425f8ece92cb12ec6894941897e12f47b149278bda0ea234ac6bb0d42249a348c6950d22172211ec23d0d620c2411e493b88b225022c5c61b05b108f611a8a9f12762d2c11e88ad0d4e3f3211ec93b046a2a7c11b820f21da01c44558fcd0a06140411e8aad023a107c2c5835a9283116c46f493b846a085c88f423d847a28c2475c7290b41222e03a8f66911305dc5824669835619a2383c27302fa09e411388888b5337cc6e583b51ba9094645f829913d508f614c88cc846f08f411b82351fd108f62d4823d046e084412882c90e0d16a611b893b0b52195485b872b041a4514238470f93c20bf450545a98b5208f411a82371fda1c3c49d803f041a3f948a285ad175a250445583b51116095479b45a9847a23ac1648250847b08dc11a81d30b5e02644b285a911d6262c4b482c9047a1a8456e4969a36a1d5a4b2c235046e074c04c80451795250678b825518e91c3e787825518e51c1e11b893b1cde1c3c383493f8106030a383c93f04aa3cdc3838f0e927f31fc63983c118f5243e48786a10d463cba49ec6fb0e1a194a1bac3751e1a0eec780488b911631fa49dc237046a248e0388fe8921f3b0434f8ebc91d7084411b423d9cb208f479b48a78cb627ba44dd12923690ba62f982e884a71c8c5be865284a3226c129825118e1226e63182551d85092e39086e0846f092c3858236912b00743e7489183260a560c58172849f093c14a85c1929e254c27c894a849f2f84468423982c605640d04237846e08e42e0424d859e332a125cb83046f092c12782371cb609343858c80911f06ac7f8488d85ae3412445cbb518e522263b1861c910f10ec23a42398472094c6c44885841e4362441c11f022e1852440c11f022e0682374c07123c107ce04186e8816b1c9c83280b5083607ca43fc615014921f63e681a090f7035c015487980aa34ea43bc877187e173461e48778ba6176465d47378ec6) (ReplayFast.packedGroup 6 0x371a533c363055d292610f88d68857016c1e7842a948f3fc430a87cd0d6923a652385fd14910bc600282f1228a03120e4c1c9169d1de618485388edf4a4c46941c9824a0722364c76f0d92235a0e4c77922aa16b40e446958d2a23a42228a668a7f14fc54e482f905e0ac231cc89f0536245a14ac4390c720a523adc75b23c5235e36c827e91ab235c22e845911a92ede5db82d5058e3a125dbccfd0582348a3b9c0131fed060e0c18772976b1ca43e04a43948649aa516c947145a230a5d9c125231604425d8c09d16e3027c0154af9a1a240545a746918d221ed2516c29b141124ee8b08a2d04860a6c3214779824a45543b7877904fd237649d88dc864f064c0c5816e84ef0a043b7827f0e0a1bfc36c80d704ed0b8e36c8ffe832f0b8c1728327032e0682494c3630b8d242e6df869f1b75171e2e3890a91bf141421d48dd9252237422188de954b23dc22e8aa48a0b02ec282460b81ee182a507c865247e283a289c6f70a251ed63da830a952b14042798a9494331a945b84495892a0aba507caf924d9057e0af8155034127de50c89cd13ee445c5074bab8d3e38b25d4c69f174d2e968a78fd30cda29a2193c1a1064e2c7a5cfc2b10c192e7600e8b189443405c555496392c62882544d221202a0c2a426c84d0491168e55885a293f727ec408410995120b040844a899d0a0b146dd4245848a0aca426c19d10992a061db860c90972a044258a8890cb219416982d519952e6e1fa840d1f192e6630d903c972b058c0ac848488fb11f432a4b8fa4a228ea4f2c9e505fa287a5c6c3ff07da3c0a484c90911f911f623e8470971332841f98c8c970f11a48074b85835e1cac2cf4b83859e0af46784b7d839e1b824c4c09913112de6348881e8667020c1994b7781ae199a5b8c42903412dbe7828f1907e63ca211bc07b046d25a625f8c1e8ee71dcc44f496592d225946834b6d810a0f923b5c1990ed52d9e36c81a093cf279c5b3840b081a3bf25b3cc71081231b25b2c4690cb52d7616082d519dd29065b28b5d081229022fbc6fd0bed2d967698efd07e23b9a5b1c48d15552d7676783f71d8d2ad630a80a293cf3b4c767840f18c923b655a89468b13162424b48e591ca279c47684f511e9079e31b81e696b70af46c74b599cea0b146d14b558dca09aa5a9c6370fd52cde59b894693cf13fc27888f08f2b1e5476989e71d912d4648f859e96971a7c7724b4989920e025a3c43b08e52d0e06d82b296472c8c73b4b39820e2b248c281f0966f0c0450542f58d220bd2388cff50e212cb632080c1050d2cae2e885d71dfd2c9e1698eba96470b146d445f3a1a2139e80a8fd509ce13a42f992069643037c198488d911a368258fc0db05692c76612814319792c6e29284ce962f103c63c4a75897225aa538c4b5043128d650585fd141117b62f683aa915f22bc1de8fb893f70f046f448e393f60cec51a486590ca36e240bcca70c191c5640b871511c524a622e8a7091c72eac7b5840719151a5622192be889f129425c8ccc889b113c22688f708a229d2226c44d08ca238a12ec929152d096e3ea891a84b337b42578cce848f1a5412c825b04ba36e211fc247047d2bf61628e9094f30b8c18d81a0948712d42528f068c1b290c30646cfa3de2bf22f6c6cf0bd927e68c58436937b06444de416582ca056c0d0451d89aa147426845a982c2055c0d0444f91f62a942278a7881b7036c4fc444b8fa6402c8f041e183c212f4225423d847a16a2571c31b02b60d5a4bac1f71c6917fe2ff8ae292d725ac4ba83fb081a34b258ac5d322163eca579c26b15e609c2589ccc9058e364a588c099040a0baa2c5c58b07bd2c3e8ac82b5064609b2585c4d109aa2ef428c922c848b037c06d82450561147628e849e960f162c1f24afd9b8e2cb461a461797f613522c5c6170b152bee10482031bd12be616082d31b29150e2a18af78ba62e12579c21d06ad29f653e8da8874b035c1d24aed94fe0ad2574ced915cf2b9c76883b31db52b9e1dd83c11d892b3601c8acc924b152c49245ff8c0217fc51b497992f208140fb8e1e95c717fc4a84add884a474c5d646ab8e521aaa56dc50917e2103435e4ad98e5211d228ac51522e92b5e65881431aad2b4683c8f5a959f33d47b246f185362332019c0330de12b3601880351829079e0f387b28bff17fc2fd8952876f12841db4acba4ee00bc61c4a918ba22a441be4a859c5607fc7b249bd831205ba48ec10520111f468c6891c80170eec00546598af61f42247c1ab0cb10d0e1a1848e928312e44a04629833626f2230c4610c511fae8dc87ea93bb02644ee42838b5e0a0a19fc5bf067d1dbe00b876e8543026415049f580922a124d8c9f5136121ae130886a8d8f0f34855466b813219aa24ac6c70929127628c84c30b5e0f9401085b109392b1e00b802a958b005c2e4436583aa0d92007c1b3001d002e2e7800a94cb038490441238132048a3caca6507fe1e52532cee707d23bba10cca6509720862560c1ab21321cda532cf63097a34ca51eca6514792afe04180870afd25266028948849b09348d84ab591860a3c4e4484580262112558c2d30582366a557c9cf15aa275a551c26b14fe08ca546d1b312312a1691f85b11fed299653283fd08063b4a53fc26b063209c253ec2051dd924465108347122129ce2b9856f0a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93a53ecd5f14fa34d41fb8d2c971300ec2c2424f849e05c248dd043123605c24edc03d0241272e0028110851b272c4ed828c961b1a8c5d04197832e091254dc5b10b5a2e74586414582ea0514480453f953612dc29f4a9b9b92129c662436f82ee46948ae409b86de026a265c4cb153516762ce859f0e5611ca349c69316092d9e238859308e52d3e39589dc845f08bc20d4033959a00ca5a1c26b16e6088c1ab4a95952a3e92590cf591e8a0fdc7aa417b881205ea54aca9524923d9a54ac40b081232d2426c12305c64782279c2d905ca1aba06ed07920f60374090424989e6289a0cec84d0492067454a4afb80623eca1c7cab716d20e3c5ef49a7934e23b256bc20f22892b0e00a801d00e52a9e02a80c2934f0dec4a444878326121a22ad02d205e431a229c45308a9051e60982d7185905160a2814715ad05166918c7b028a3cb2231c463087e269a4dbcd4d05ae37a24d0cac30709219e4338db6933f2d3c6da4455934211644cf445388a611544db4a9b963e0bda1a0c3411331003e029800e94b7296c1ad45f7a21e17da54cc7af02412a5e2f187c094cb1b144abc7250dc123a68d78a6516091ec64ab87b111d12a3e04483e28bb725645d945d58bb6173c2ea8f6c94e749cc48643238646036a10bc409042d28d68cb8eff040a36ca489c91317121cce5cd83fb1e990a1e8688287165a463a1d6c3ad0e65261e4988c8d1976102465b493192623db42058fa29263103c2068f6892273fac5cd8cba87cf0384044852507cd23de3b187ad02410a3614689ca8d27484c5d6869320c519ee2e7867a91eb16c41c248ef94fe47d455148b18bfe28d2374c2c71b3919ee34f867a8daf1c0c37045c19686491c59044d3851223bc44b428d9bee07e472341b7851a06dc54c84fb152e2a6c5474487833203942824051823a1954243805103d31c8c4ee405189a2121c5be84d300a2008c36b849f0b62074c498405189aa11b4269856f16fa134424380170dae486c2e081ab16fa202c8d380710f6a01a40368117061607a457d87cd00a20d5236bc071079e261a2e0c4870dd1134e26a84d1090e11b42ae86e906ce2d9a243c48716fa13442698ca70e46469c3298b9304ae1ed2245ce7d058e3462243cb7d09aa14c4268846908da10f4405893d090e023c2e0809d013e05640b681630dae18dc85b8361168a1ecc3898ca7091612c40568bb71162108494c48b1916223dc33a88f491632f6446846d789aa005c3b180691729170624384d50b8218dc55c86b48b8311b45398071168224f45be84690616041408f8484890f469c5be84d509a211a425083af002e121c0a0855d035622cc653807100d201b418587b50f9a1fb4310887b04d6475c37781e70196172c4b581c3058e1b5a243cb7d09a21354236843d05f215bc5ff8bf9090e0324038830b17ba17040d389128b8317044588aa7051e1a7c4eb48b19162234433a84f911ed2f7603681e696cf047c08b806d14e62fe45b34b7da34e14ba2fbc6e10bee2df25e4c11f022e2e7e01d8ab496c701b40154afb83562fea56ecd61081a308255fcce7081a3032553c28f155e274a53ec40907e63502533c0210916043a444cac9111128be04c8996940307748a249a587262192084c1091fa62f2a4c8c355173d14d62a4853490c3299c430498d81322632499d0c313220a02489c919122a13e44894931823e023c3df8c04925f0b1473a492d95f629f2473c8e7142924ae14789d6916f066400c453f894633320bec7cd02f914d629a8a2e8a7b14fc49689310a7a24aa0a5c53b02fe052a458c1b1116d152e49789330a962a9a095c0af02550fae07783ea91332afc3d6487b84f224fa257cf2b095e348a419cbdd05922fca3e8c2a7179100260ff80088a7f152c29f47b7879e2b72228c6f308a10cde0d787d0861f0cdc18746198aba2d8a0edc5bd03b50a0e00b82828acb186460341bf837e21ea028c36300a1114637f8898868b1edc4a7425185f20942066c0cd068a15921c9c393193222c422889a4868b11944194337866e0d145004b2185662c8415849f993f22cb260cc12305021d5a605c45b253d301e13e9246980b045c036887e980348fc7e981050c392ff636c87ab8f563ffa5fdc0690cb12fd614988c087d7075455b83ea97e70b346de488d911a0b3416482cf1985223644682d305aa33025f7d18717db01b45f3c0690055182e2b3860a964f2c9c16482cd1b712f8e92086a3254d2c9e5938da897c306a49294bdd9f7a3afa5eac47511ba09325c1cb831ce51dae3b582ee96972d2c7704bd385fe22fa06dc0db055d2f2e5e582d305aa333a29fc5530a7d2f3e051807d00f6046a1cec39d0c7a10ca5e6c12f01192f2e69182d71b7529de7fe84350c7a0eaa35bc0590d6d29b6791869f1e4d221e443847891f30084072848d07c923be1e1879e91c3238422e844514ed238647c844311c1236e46d845d088a29b246dc8ef0886236a5e4cfbb0055235646a802f006a30d246acccb0062306a22bc45711a92f1e1218a3891bf355c2578f988797005c1e588df08e92f160ef87b2910f0f2c4434bc381b221b2348c479029d0dd6348830a83470dd40d18f0896332c342dc8b1897833d6c5414bbf88aa4622552c4d10a6d23ee552845908b623ea5dcc50508712d3e16b8d1895fb0a0429c4a9d95fa) (ReplayFast.packedGroup 6 0xe22228c45105ae3082228c451009632a42018cb709922e8a228cad304820b5c61082c5059a0b4c62f8c6f18fe168c26484c708a216c491c445181ae11448ac852b0c42046a2d1c60f058a317c44480d700964aec5d1865d093616c451086211801090639983f307f62e7c64682411242168c16b8c0718412e8e16282d318be31fc0b5865c973f1ccc1f9822b0b4606dc5cec2d71a6d08ae2d182d704552d5e0518b73014d08ae2d1892104562d5c1698d2696af2c0c87a807d00f622041668d14965f130c8bd49218e660fdc1fd8cb7036e1ccc1fb8d5d05ae168e2d1873307ee0fcc7b483ed1f26143c6fb45a38e660fec1f989211b9e32342d181b71a6d168e39983f307f632342d18d9692af159c2af863092431ccc1f68921048237a41f685e12182353416a85a31e4d248639983fb16ae143c8bd84c919a62cbc16a8dbf21ea01f403d8881059e36c2349c3d109862c14349842b12ae10b4490888696f70b547974b578a1e30f2399cb7b1f022d5c6508733173a2e7c1668ee4973f2d5c650873316f63e0408e850f1a860b5c6ef4b57973e3d342048f89036e2d5c6a14b9f973e06dc6a14b9f96f63e0416b8b9d8a1e377a5bdcbaf087a09042018f8904562dec6a1422b808e13240b4822a96f710f412083ed08063e245abc2d71bbe0b5478f85a384ca2f5a120c5a3080e09022d1c5a319512c3e2bd8c4694cf174493c417b87fe05ea523c01514cd0db6014836c90f70f3c523470382022d5a019c37900650f7605d83dc80bb017443d44518e0611423d5c1f10b7206ec2d687ab03d5037e06f8b0e96a3005c5fe4b2d8aaa313a344c6890d652b46047842091db2b444768a0695a3354c5968ad114192cb62c38a9a95a32b444c548ed91da354c12a8d53082223b257cc55521192b4647682551aa52a6e391847c904f18d423846c1a12e1c8c41386c117b9297e07b873692e309c41a148f580820f4447a8244907f20fc27c867512e1295e0838b9e9413012c26390ba87fb0ffc1fe83e91f15270e5f98954875313ac27485f107511ff60d587fc8c7b281c2328a088bbf177c6f485d11b8d177e2e985df1ead16f601d830900e511562508ad0873b09c452b826a870f10dc1c386550ead0e1e31e8433000a195431e8ffd017610cc1d1839d086e0e1c1b98211023a16dc43885b905122f2c551845500760d2c0514387886e0e7431e8ffd086617d41d180bb06e606640c585bd0b6e16b410982f5038a1e6c1c388711aa64a0415589c317c5295625c88de94a32a6c4164a47884a2eb24d8ca510c4629524abc0170082016c4d0842d020e06bc5234929a2f24a0c89590be924b1fc47fc80069243130c8d440398072174c04c820513e2442493c48518102005c01d8b9d249d20be1398af88bbb23b401f80b3158617723dec8ed0bbb2d4c516449582ee20bc87284948b470fec7c044118e5610422a9c5a30aa6152449045a3924a297a22ac30305610e3e5ba8da4850f064c0c5817080bf4344596805f050d08ae8f980fa836f00a43de4195922e4a5444f40438052010c5e74029811e0d9c1b18703127a06542d180290bba24a40db89570006470c94085c7175106de0c685a30df605a42cf4029805207042d186fb031a167c0b480a716e61152014c08f032a0adc1158003032a0a7c25a818d0df6168c2cf8235032a0a7c0e081b700521d4c7f989df05d60f0493d838e8b47168c49e819b0e120d9c371800309d6470c398d27f250e13e494046e381b21cc22d1c5a302ce1c0c38686fb0e1221422d1c6e31362065404782b70b451b8e1b3893d0df61c0c371927f0a921dba4d8c08f032a0adc49e87030df60d9c49486e324fe1dbc2a48b7b05822e8a494c08f032a0adc132822a836f04744d84195927a0d9c29c80710df606345a891c300860e0c001819b0e061c3437d81950e12131c26484eb0dbe14ac07b892910a206dc5d14b798e1a1bec1b3841b8ca614e2115c22b032a059c20d47b781021eda2e4d0cd220a434a0f2c5c903ca2de25b1c88909352c7613e826a926706ac00b806d00d2045c0b287fc8173005c0cc80bd01722d5c5b147c18356005c5f7453f8356005c0b9817500fa04b401d8be6894714fc16582b919e6128c67d42ad8356005c1a588b32132027c3b141db8d620c240ed8b7d0fa5076e0ed81310696291419741db835615a4098836308f60c2400b81db0b7e16c415687c10e4e1f4c1a588b321322dc20edc309035615a400f8b1d06960c6409191e10fa6076c4994b1d835615a400f82b3061204c40b78a45052e008c1b091b50a7115a608e86b08957005c255432b82622e9419545658866159421a4543963a359a0cbc569032d07ee01881fb0a85311e09a90748a9f153c2bc4c39800a2b22613c199007621fa60fcbad029d262604c8989145e140c4c942ab85564a0237cc4bf0df113761df84dc95ef026457b84dc980f0f4448f4c0580b2094a0c2c5d3030a2f925fdc11d21b92fe628c918a97e70d1c47e4aeb8e461f4a4e3c30b15d6329c4e343c988ae0f225efc20d04e11106275857b088226f2256c53f09591b5e373815f1f821b5a5eed0b704652f668879112976f23744324ba1879a10ca5abc0ef16ad2e763b18238852b0a5481e40258dea00925cdc09f217d2e566d383f31b65267e169899e8cc7027439b424f8cc6)) (q (ReplayFast.packedGroup 6 0x177204dcd151da20ebc1f98ee501363bda0bdc1f5009a001470a8e2d1c6a05ec1d989e282f701343a781f51c2a17744f181b719ca38b472585d701360fcc71c409b896e086a026c1f5000a082410281ff013606d40bd804d0e9e31040db85dd1c2e33642e681d11c1212dc1f98e0d0437020410d404f95861ef2026c00303ea07fc04d8205009a3094441804f06620f446b785090caa0fb46b6885f0a710ed6091828123c10cc6027800303ea07fc04d8205009a309401d807300aa047465e8117023e0adc2d4830d85aa25e2027c00303ea07fc04d8205009a3094441811d197a047c0028209036a05ec5f8804f17d60fcc6bc404f8006174425b803706fa1e2c7fc803b1ad6179c10d80730b0a013c3cb8399082a135c26c83e71ae1086e01d801703c701a401580cb043501360fa811d000a082410281ff036a05ec04d81d1009a31346228c0d188612e434f86490bce00dc548404d800607d40e8811d000a082410281ff036a05ec441908b0156078c0268cdd05aa38620f1c1ff0c920c32026c5d5007e00140f180cb15860f4c026830d9c420b54673404d81320c340268cdf19ae1a7c36a85e70c261ffc301430d896e086e0e181410d69078e00b802b11ae01a447641b5813607fc04c81f5223a06d40f1811d03a23fa46248e4519c62a1413082650df219246ff8e1d112a1e3a0dac1f5000a06d204dc1ff040a08240fa8005013605ec0dac1ff040a07d46b98e33076a0744715417b87760f046b58e0b1aea388a04dc09b011e07fc10281f502f606d42a181d10436050c55f8cdc843738642068e2082f707fc10481f5023a1d3c70b8e110bba1ac434f84810caa0f440bd41b58436026c04781ff041202640fa81b5061a385c2ee864900d20dac4808331122d0dae0d58658866309b432a846907a2196c1c8430d800607d4047809b036a00140e88fe904da07cc2ee83d30f8218e45ec846900a2463432d8573101106d604c82710369086e047803f00822b6a0dac901064e112a04dc08f03fe081410481f5000a026c6b28509223a35ac08e86490b9a0eec2f38cbd081a2fc402084b90d3e180c3fc87cb20d20b1c6b88d630cde038c576880d1099026e0ff82090136385c42b817b881a382204dc1f503fe00140ec91d703a2172c0bd81b506621c447158e230c92184c5d5836b0bce0eec30187f11fe61f9c04d821b0cc238a41868ca71c050cc68eb85af03fe000c08b811f081a10041fa840b1c8238ec72482a18d4a2864962888082f737f42068e00818f000c37a86fd0e0a0cc45bb40a982f63e0c1f88f94807345d43f785648013349c01c8d191a52002491c917b0b5e02a468d8d23018e130c0058d20818f00e468c8d291a4a103c1fb8c131a3a4a741af90208153002400180391a32183c68e83d1247216b459d917b1a520fec1fb8c130d263492004cd291a3e191c01c8d190082348c1e1800900b61b1c1e689a103ea0e0c26b84a10d3e169494285068013347c69183c31a52191c0048cc30bb2346c2f380a90d3e180a054c5e706d634a401c8d190fe202a467483d907da100c68e8d250712214a054c7f11ff2002466182050bce0f0c0048cc31a522bdc1f6870d000d002669380091a3e013601c850f1a31002601c8d19009a02a466d81ff1a5219242e6873b0fe21fec7f98fe70ee2002467480391a323fb41308c13018e0a82054c0391a3208340e840399a521c2405480591a5200e410683c718260fcc3b0841b1a390f1e2068d288073330c69380a91a52192401c8d1b0bea21ec37d40a999b634a469385e90152346c1e38cc30cd60fcc3a987551a3a3fcc7f38735001213746748b3f1a3d0f1e6948d270c92336c0ff85d70ec233a41e3873b0f7f1fc43b6cff31fce00223b0cd29081a21ac60940a99a5219240ff83b500a602a453382750fe233a47fc879707e61c3620a865b1a391c261ff8d1e8df70fcc68e441ba52e16b42d78a2103dd0f1e1e38d26815302a453343c78782348a1b3c21d0d910d8e586876d1b590afe5cf8dfa856f000c0238ab4853f019c035813483372dcc35a8270831b18dc4d54029904e11e2001c70d0df60d9c20d802903360d9c1848071000623b449e8d868053066c01486fb031a1c241b38b79061201c400188ed127a4a04438850320c6475493f419b856e00a41b186fb053e2adc0ea819b0e121acc1e384ed057d0d8e7f68028857f000c01485e10e1a1bec0c683672472194c8038730856f2adc0ea870d0df60d9c109841a80532de41b3802900e223b2014c76100510a7e1088b8080530a7c40c8363011e00a415b8b03057e2dfa1b1c363174d1c06033806b00550d8e14f8363011e20621b1c099156e0d8c1b382b715a62dfc01489df0f7e2da413282750e0226025d1c5050869295694b826c8e2307647b68e630422047469c80051e863d9c1dd869f14aa38bc0ff82750e22480a52ac21114a20b1c74d4a21824a40f2490c47100a211d244ac613100247723f0c6d51ecd12f625e8a548e6727644aa828f11a5182629b8b531291168e44a8072893b179c24e8b150fe2000487e449d8bce0eec30444518b4632b42288c3d06f23f8424e8adf09422c041d790c1184232cc067865f03a20f3464b84d909061eec3cc875f041a312a24ec451093a30f22d1c451187a1f8424eccb70806143c6544389893a) (ReplayFast.packedGroup 6 0x480437a80ed0576004400d806700b2102c39b881f02a20bec4f342bb8356167407686390b3e1bdc379905b002e1b54385812105760414080908700761f5c015843b013a01fc59d85b906e11c2e00b80f502260a8231cc1ab002e066402a80bb153103b60d5859d1566164c0a08017023a1c2c0c98055017610a40b8803b0c72196401581f5042208d4065877b1b9a29f401a8be50eb2404c4a080ec8e17045c08e8ab303561674900895b0b2619bc09681330e1610947e3918b235e16bc2df84d523ae115438887b10e1a261a388c01700d6019c150470d908e168c134470b822e2acc0d5859f0dee167421d870900d600122c9c1ab225e010437d856322f22e44196859d0dee045c384859300ce02fc0da843a8b2706ac89785630df6133c02091790b3a0cb408b8709235e164c8d08b01002e0a8421480c110ba21c41444709802e10b402d82a08df703dc53d46f98ec60682124c9e50a020922237c5590ac6005c0d581070f4e03bc07a846f00aa14141d492630b721a3c92546e98cf228ea196c0170356158c8bc8b9101ee1e4431686f7024200ec08188f709aa0f442ce89a1046d0c6618c832c8dab041c0d589db05411b0e33087d88d83041c0d78425085223a40d0449180561244439458b85b21b0c2c546bd8e2e1d2a357c059042518ae0918fff0ead0ee63c483b8897b1c2c162881a895324040d288a8877312f446f84a91aa1081e476879f0f0e0ee444b42018d5e18aa0fcc20103f2081c72546af8d5e07e41038c4a840337ec1008d788d5f30f41008c248007000c52b469380061a4a337c003110112ae00184aa8cd7000c499466980062142333c0031105198600188688667000c19946598006309a31cc0031711132e00184ca89e7000c27941978006065a30ac00314f10c8e001832281b7000c06d45c180061702309c003113117fe0018ab482bf000c0af45f5800628622c4c0030b1108e600182388bdb000c2f645d58006268a2d4c003163d169e0018b0682cb000c0b245a3800616a22c5c0030b15018e001806281a7000c0694585800623ca2c0c003124d15fe001897e8acb000c4474061800601820f9c00303e5150e00186ae890b000c2424509800619a2237c00308dd137e00184de8a0f000c33344dd8006185226bc0030b0912c6001858088f7000c7f8444b800615fa20dc0030961102e001847a8237000c08d42d980060b620d0c0030341100619c800887e3000c199823287cf004c4d94341807a197219ec33d06810f66183878286830d0448043c7916217fc4a343b580062f221b4c013004207fa118c01304610cc61a5821d04d20c6610581c7038a0d9a186c07108e506b60dc8bb281e706b42b1909901e62dc40ba42a1800606ac43e4291a25e178a118c0211491086e0d7879a83ff2f143f541fd8e562be20f1c04d03ea1ada0dac00300820f4491c917b108a16142d783e50d4a2c6a0d9d1d70b623fa401f8ac30b46235c3828297043a247418541438caa2372067c003007e005c0d5804f036e044c3d7833304d9026e89d88dc809f005c560404d800607d4026809b023a047c02781b3019e2fc4542803f23ae12e42d88143036a252416382d500a23a6478691590b0906d601f811d16a639540108ac30156076436080510f8224447864143809e07d404d80cf150a013408e81b309722fc401f811f000614dc29c82c705aa134474c8f0d194e05dc07186d914f1033e04d8d75009a04743cf8003009a07d404d811d009e06cc6ba911d028601040f180cf023e001400b888905aa25e43378ca702ee038c5b1921b1076456453c84c3219a11ec04285050185033e0fb84b903ea00140da8def019e197c26c84830f761e64950875e8287026c6ba804d023a013c0d9814303c70b5c6bb414383ea026c6ba911d009a047402781b30972045c08f814303fa078c3cf41fd8006050c020809b022e047c43f8143009a026c6ba811d009e06cc131830c83c7000c2d8804103c609a48ac847b03fe16120f1c00310fd050e0fb809b1aea07d40fe814304d60ed20a1c003009a026c0fa811d009e06cc6ba85b10b5e447425c81f30286078c1188aed003a2b0c0ffc73d06fe195429b41fd809a026c08e8d750f3d078e18c86e88287000c04d81f30d7a013408e804f0366047c04c897904e2050c11890b5120106ce0fa8d3703a24992027c09b023a01341bc804f096a2b3a027c09b023a01340f18add000601340fa809b023a078c9328d59000a34f41d98d61007e33942f581b306f207f41b480171106422c055804f1a4e33b40348613058200ac68080e31aaa197c8ed875e83c707d402681ff03c644748458b7a83c707fc1bc81f5009a00140f183b3036a422c16a81a283c7000c0ff809b110600ec1bc81fd002e078c027c03b03ea013a0ffc37915b6013410d800303ea0014026809b023e475c0ff85af06f2045c594891305220a84498429186f2475c48981fd006e0df43c58ff91896325c65d82910ebe10244448cad14d632da148c2c71d6a103462f41ff83fe086c1d9840d1ef1086e1bc8d7c83ff169c65941fd8b96475c3bd41b592ea375a0bdc6550521026e0fa874f03a2013404d8eff03fa392a04dc09b009a05ec0fe8e2d081a312a0bdc09b009a422204dc04d036e05ec0fe8ed11dfe2cac04d817b03fa1d3c0fa800515d2))) (q (q (ReplayFast.packedGroup 6 0x416c30689570cb21104038819d1795128e3918bd9242a194a11cc211015507c623a88a683670c24055416584f2059436f406180c207c2055c0ab02071f4c57589dc817320f400b8891210e00ec15040ab86a22f64055853901ea03bc36c8351221e1b5c08187b28157128c80f8351004a443c52e86e7035642645ec801720b615d418581b3013e0664034802b015602e418582e10c1902e602688a5031e2f2a055c117047206ac0cc80ab222a2bf441685b10b5a221428680b9000a20820d9c1ab213222cc89182710f8202cc0d944a386a2443c0d59099057626f4459918704e209b4416803f0b5e1f3c1f84485820a0a8210cca710432250425d8d5688df0ea41d3414d80ee05320cbc1970c1907264d681c8885f005c1e7803b0ec61ad400c870908e10c16212805b0609102e233855907c10ede2d5859705b10dd69278669003210a4238437181b22bc2196c4c714f50cae261912e8643253c14789d2860b11c42d585970b01085e2e6804d206d01de10b8076857706dc04f804e852301b403487af0e6d099e6d48c2b080e36ca076cda3081a36ca06ec009097212ba067c2af17a20ac2063c2411f2d030e26f8589085e11cc31b860523fa126200cc1ab018e28a409986f3256e033c042801901de12aa00cc019231a031c061928320b615641e884d50521033e06381330ab228a4379852b256e006494184670e52030c0d587ed0aca0c2c19680dd0b7e40f428440c7819e00640d58267020e031c0b2859f15661bd431240c78032099c3a880ed018e02141f040ed84ce041c34784ed01860012063c267020e030c06380cf069600648c680ed05761e9c034830522f214da15dc267019e06ac07b82ba81db099c06781ab094203b415dc16b210a4b042cf40ed8032099c08380c3018e033c1a587a700d20c1455980ed05750c1631283cf05d21a2c4e342bb82da27ba133c0cf00324634182856302d605b4133832100da0cac42490d50dee0dc485f85af0b62125c5b687c717420aec25c84a51a8d0dc64f78f5b010a4ab2195d17b0c4229d4064432184ce0c142b180c7019e05ac0ad80c3069606ac3f680db09be3d6c56f83210d620bec25e4321860a0064067816b02da19aa133c3050ac6099a182d201060a416c33b86e8860b0064559826701ee0f4426a42678032030c8c68536819f00640388305003201a413380c7023a033a182c01900d2031c8c6905b002e03cc148c5370cf22f1a133c267036e031c148826885770c1447042918032031c133809d002e027c034804f0ec614fc11c856300e24b248c68291043a09e41109145057603b480c873d10922f2c507853709020c1627a88da8577178c5da8375061618c480a8a810a6d0a4600c8071231a14e2133c271018d079600b86d9043e1be2076c5590ac600641e8858d0dea4352063c019018646343e940c380e2006202fd123025e1f0200cc05f169e017c061905b06aa006402f80c3023a03b42b1859320b60c3c1d08aac8187017c00c811701da158c2c981ab0c3a19647858b4f0fa601ac10782910eae03043649163114d017e0768267007e06ac02f819904d6079400c811701da059413381ab00be06642ac8593108a00440638f610e5642dc06140c7a31614e406080c683cb099c01f81ab01da017c0f242678356006408e80ed00be0664459807309ae01640ad82670367475c2d781b30a2e09b2133c0ed0356017c26b815b03cb09c40ccc03b02b2135a02fc019022e047407685590ac6164c82d830904221c4402f8f61018205bc8c5819102da23b454192810ede0dec1d085010fc106464b582d7065105be8f3826a80bf03b400c81170e22019c10885590b26017c0b6816f127e09aa0b7c74d04d609f403180c788e627ba02fc019022e1c44033801700d61f3407685630606084408e8593035605bc242826904fa087402f80638e56194a02fc4730c1a21944f583b70d29006607681ab002e017c0cc80550c72048400c893f02d205ac136806280ff01cc13380170166300c063876a80c7018c0d5805f0332048400b80550f5e1984076816b0ab211bc2b1921d02d2164c82d807f061e290a03fc05f00aa06ac0cc812101ea01cc076816b002e006431c893f0326164c534832b0d960c1437e866d1806178c0f2406381da158c4c6405f80be06ac07682bb0e1604842ac856308de137c2c9806300fe0ab45e085310b8a10f47ad89f680ff018c5a7875680c703b415d806303561c2c0908101002e00ac02f819100fe2ae48618be88323017c076819100be03b42ac874d00c6005c0d582bb0e1604842c88593114d018e076805f0ab2164c009803b07c2018c4f781918b2e42dc239406381da0aec38581ab0242156401f806b08de04142b184df0b2647844a482ad01b6064202fc0ed0ab211bc7b0805f00d6176c29c405f9ec206ac07682bb0e1615642b1846f09be164c03190d514ee1bdc8c5843900be2f02031c0ed0576018c1b98072857334ac1dd8d3683231aec25684a3057220d467e406381da06ac15d870b0242040400b802b1ec2018c04e807f0c55018e076859703560aec3858121032211bc2ac905b002e448c1b884250bda018c190859086e3164c07682bb0e1615642b1846f0356137c7ad8121020a27945748bb311d90aee00b80110036040c0af873681db164c0d580170b3e) (ReplayFast.packedGroup 6 0xd3e02d834e871715ec1c5803b0e6d16ae418828a8b3f01c40e84591823a24b2285c6610f5913860828936892701a403681348817115c5f141a797c2069c48a42bb82ba285c35483c31da106ee0dd80590e7a083415f81b7115a0f44196804107061ac448f815d0df604643d686130cc209ac29482bb081611e48d4882888172ccc1a1835b0f0a318a15dc1491dce3bf4779850b136905760ae840b24723be47668591057600ec8ff90288577057415d92390817195420542bb89c23be476682bb08120fcc2498ef51dc2493c1ba840b16ca05ba2c8cef918d6057420384e124723ba215dc40b1df219540ae92390b223b84270924f04ca0aea2c8c3f31d99102e2c8815d08163b3491c8041217e3ba48bc8ef9080e0fb4635929d1dc1102e2c88ef906f20fcc204849309c23b8477a8081249e102c1ba4591802e05742c8923908f23b3477c84e107e63b840408291249d1646774845711ba124c00b815d008242fc1e685910b5610d45d180bb0b3e47ca2d5c041002e4a740408a5e8b3f005c52f459198d6164477445938f4a28fa2c8c4071df10ede23383b68b1b02043ca458984e2040a237c42d08dd160625c88588acf101c228416582ca0132231c4631155149e2938aab2539141e31a8a8a863b0b6418e8506832f065c4464565961216b459d451791422f4c4684513808e2d5a0fbc33305c5014e02985eb03ee266a072c01501ca1c0c09a835687af306c697840d1a9d0afe1ac83d7057e183c28942bf857e0f441ac8b0105ae36cc6d383fb1855144e91c83d102ba45ec2618b0105ae36ac6d28db1001636ca1fcc64904810f5e15f917b099e1ac491c85b522f60f4458080410c5a0fe43b1909307ae0f440148479234e48e40ae85af22f6010430783e5223212343e781b287f30f4458088ad06b20f5c045826b12020b5c42043d787ae0fde16b835887af36bc61583f91b4d0afe02083d106b2143c80890ef0b6a0afc1eb808105ae36bc6d383f71b650afe28783d1202216b487783750d26130c0ae8b3b06b20b5c15f8dab1b66002c6d243599a2e145c1ac8d0d0ace341c8bd85131a2a130c2b28c108acf345c2068c110076145c1f98d0b0102459492790f5009d148e1e783048a2f145c6088d13081e345a28bcd130a2e341c2048d168a2f344c28b8d0b07ee345a28bc3591a1a145c57a90208a2f0d64686860f1a12345468985671a2e1b4c2b285231a221ac41dd869f14c61ce432285168acf0d641e88d0c86b334542b38d07087a345c1f684031a16344c1c48d0f1a221ac41ac456787fe345a2b2cd0f1a2e157c684800b1a21157e91c85ad22f60f443db8b3b0d26133a2acc23110bd144e68a85131a2114d603881028a2f11e422b8d0c8a270fec2068407081e342c6838d0d1a260e243078d0f001634221acc69f1a1a0f0c323800b1a1219541e68a608207040c3e983590e4e42dc8f0437b86f6496a1acca2f0cea1432058c0b10e7e0d62286c0991331142622f87f289f31c64537430d861a1e9227ac4f91df50dde0c3837686430c844664491a162019424844f38a2a07aa272c017020e418c090805b108a1f6225dc2cd059e33421e2c38d0bf20f12257c35f0b4d12b629a88e289471c9c3299129076a128c04f809d0e4e194c31a903b002e12b45538069022e0a82256c727003211f2251d1b52252199c893449f88e2106e42280190d690f5e52f86b4872731941e08c6e869f015421d41b391da0d3c27b81b286cb0d5c53f835a869f06cc27d8a32862721bc09f42a7972a368a127c023014d08e62148aa6845302a459042279256254a0f7c7d30a72087413441e991fa078619c894483bf1c9495441d380420a9c11941b394462814513416586ca07ba0a1c43d0285056644890870e2105564de83270e2102ae02c82a0804702ac1a88bd9004629745418159004a468c18940ab804607a43ab40238156008c0b281550366110407780f516a61b640ef870a8367059489b815482cb06ac01180ab06a201ac289913503fd055601181590156005c2dd815505023ffc0ef88b682ab02ac0ac802302aa1b9c0d590730ce2059412784410b5e16fc0e981b30f22127c1098fcf083506ce0558159004605543738165088206ac127822903660f5c0f08aac8367005c023873682ab06ac0118017026244541a7822702aa05cc5a287ae82cb054c07780f50db2112a0aac6c51125008e0d99121036608e421b815502ca159c0ac905b11ba2c9c56f89ef008a008c43586d9221e3ffa11cc55f0e8605a6092874c82ab157c05581ab00d608e40b4815501de12ac0ff86d903ca19043a6808c847302ac0ac806b02ca013a0d9c0ab02ca01c45ec907082cb02ac82d81b300e206342c286db0dba157c82d8471024a45145d985db09ca05920d9c6dd02da0d3c1a885670abe1d048a0874d03662b7c4f741b3a0b605ac5ea8159a0b6047411c81b306a20d3c1c984a3095a45040ac86dd0db6237409184f3112d05660ac811d088202aa256c4a3072602ac82d8ad708e9128e1c981b306a21d5a220ca93035605c40c98710872706cc1a881e88367056408e8327137a1c44055415982b20d3c0d983510156008c18182ae836706cc0ac8351094608e408e905b01321d5c060839320b106ce0ac81570cdd056637381590cde1b9c0b1802514ba08e40d9811d0156)) (q (ReplayFast.packedGroup 6 0xc5611a820524220fb40c28ed6845708ac77f42fd876a1ad403d807d08960b341ac4295814e1ad4422807b00fa112c1da82fd05290c4625a815c852b08d414a42fd876a1ad4166884500f601f422583af014e08d49278359000a2e7c1028649030a3b541f98ec4852b0b341d781c11da605741ac84b7146a0baa13dc2cf059a3352123c8d918b909164e082fd13ad08fe57685bf154508be15e8c28840f1eac13f41f78f3a057209bc33512e101d64458075097234e2068c2cd164502fe3938ad88113197c25284d9090500ce135810280631c9c7b0847c805f141401580891ff900b605f8431070e0eaa003c6b1006607dc000869b000e00b41d783d1079a2354068802f040e00c460e8c21182e308c43b84d9026d081e000823f048e09ec10384d90b9a04de32385e70ada0e62017c0d1000e00cc0fb802d079a0f4446a869b006a00bc11f824704f6081c43b84d9094e191c1ca40d1a4ee00d4565402d805a04dc5be8472805b00cc0fb912f005a005c2da8505026e001c5be803303ee0c1c25084cf247211e42d685b10b321aac2b0928b104a09143c080d1040e08fc123827b15960eec26c89b0826f2df401688d50b260a5c1848a8a800f00cc0fb85ed000d026e1a1835b0071001e188803303ee0a5c5228b7d000e0b64394809b019b0f4423c409b8e5204dc14b830702ee2df4000802d0d3623541178017013610545dc85b5075e1e1c3cf88390bce0e5c2e786470ad9026e06686790899001e01981f7052e1bd414a85d5062a0c1c0bb8b7d0d3616d41d7803303ee00b485f85cb11aa1e1c3cf88390bce191c30187f11ff2001c20a809a862b0f442da4295806607dc5be84c3045e0f449008478845f00cc0fb84c3251e235409b8297060e05dc5be802d002e23745dc843901c212340c581710a7a20e42038c3a826f00cc0fb8a45026e130c7af4137860e00cc0fb82970aea1a2c343872102ee2df401685d5092e44bc8bd88d50b360f348bd81370042008c85f88dd0b5e18348ba839d045d09ee61f802f19a9091e666802f186d08fe669802f1879081e618802f198d034601a803124ee303460e8c0f1842034460b41f7959a30bc0178cc4811302240d041eb820607ac1848a9e83d719d42868103060602640a1814705f2008c29a84a91156114c28185950fba20544c289950bf615f20a3c099132503e600b80f90f5a03c40fb41438e36265209ac9bf135102ee26c849c807304d408e81351aea02ec01c814307a219542e1886511ba45e40cd809904f5050e09a8d75017600e40a181470caa21948bc80990336118a0a3c143007204d46ba80bb08e6018c5b3819b0245050e09a8d750176050c2388864826b1ac401c814707a204d426480bb121e06dc32a88e11e5223840f54147960200e409a84c90dce02ec48784c7008215ec0a3801b00b60164357886d0d1a25844be896f12be0e3478b86d31e25051e01c8135121e1324263804100e61b9c2bd80f700ce03743d6861306da14a4137823f062a20ca09ac1350b3e223209acb01111903ce2cf8b00817702ec1e88655079a01c48ba8538817700e4020857b028e2c0458485af0b6202ec0788831089604743c98139027a04d41f2834e8177091c58480f30dce16c4580888d023e045c103884501760ccc181866f04de04e44c8420796122c0444680f30072133c2d78147040e01042bd8295069e00ac071860c852b047c0208429036a0f9433780670fa9091e0798b090b5e2c040a380390af606dc44684cf023e045c26e82b7048e22441af85b281e703cc5848b01007213244468009040e16bc08f81170bea0b5c6e08c2d07f636da079cb0100721324020888d040e2cbc0a3857b06ea157c1a78693022208dc2de9127014603cc0d98bca828f081c91c8641040e109c37b8039008217841b58073108a0074014908d0ac6166457c84c91682135c09f8aa1028e0fec43342078082081c14a87050dee1bfc3208297080610140628072880b006c02a88790b4e19a429344038072081c14a90110bc2190437b87050082131c446836b00e6199c1da84af10f10dae14b80c4852b081c9138039161216bc32a829506d601042bd8565021e1bd458081b72276115c432436b886640841af924e852b2c242d792270af6130c263824708660a5492742478082016c7288564840f2c0401c8655048e1324004820706d60b5c6dc436b84e202642294207961200e402082470992223426185b10b5e16b40d7913b022e1bd437986f709d62a2c59d830322ea09c42e08206848f091c1b58f35080e31f21b5c403080a3202123cf2903d72c5c79240dd80ce142a01cc1eb036e44bc06e91c50d62243c2f083cd07a20dac11a823f048e00e48bb85c511c10dae89780dd238a1ac448785e107a2170c32a8271137507ae56f888d01bb04746ba80dd12f20dac89783d10012170c32a807112ce03ac47f40dd86d635d406e8307225e0f4402c820f023a07ac27987a52076144c138809913490dae06e8307008213c402c811d104a0dac2d68fa889e335d44bc80dd225e0f4442483cd0b861954038811d12e6259c1888bcb09e225b206ecd75225e0f341e8811d00e217e42e2860d16c6037429b45f9a25e04746ba83cd07a217e448582d7001117e63068bcb10ca22245b188e501ba116c54345ed86121b1a2dac3091585) (q (ReplayFast.packedGroup 6 0x38c65381770db2185205dc72f112d02260bd8035009a24b405d8ccb01120b847e24089925a02ec6f28e311bd201340fa805902060104841863f0f66032c6f585cd000a374c2f386b7075e0c2c34d86030fe21ee444b80890e5e378a05dc205136d014e01e81be806b1f8c0298f5702ce321c01a8435053a371c108839704be3d6472f876701750e5e2288ec8853b09cc14e4167886a0e5c0b3826104c6371c782811d0905059e21a8035072e0be47ac821102ce09a21cbc4351d920e5c132845185923c121cbcdc7059a3b22029c053072e3c146e3845109070b44697445180a610d4228839780a610d41cb89ef04d6478c53f8a9c872f014c7ac8035072e0be40b3c20f086a098c72f8dc71eae17340fa80991c4e1db43a98be505fa059c697439780a6371c76482cb036e34ba029c39700a63c121cbc035059208447644035800a00d40a783d311d9014e21a86ef04ca097c7138f591eae321c3b38e5e806b00d40298211006a014c8ba91d70b5a0f4c1cb85dc80a7120c294865500a514a676482091ead120e79d8273006a053c7ab85e703ea083471392031fce1fc410b8f588177083471340359e76005c04c8dc7090600d40fa80671eae177c0a785291d9214d4697836d0fb23d4c7a886a7017514d67ab80990fc60612294c0991eae04743f181851a5d00d632a8dc7006a3b2410180538fc6254201acdc71eb217641398f3b0132047469780350a52014c713452989060f4c6024483a2ea120c21acf591eae195421a436784fe14e20c1c5c706ce060a293c3570b8e068a0fec35703f913ce4e28bf513f913c610e89b889d71ac45f1928089c700ac19988d684a311cc94641b9823200f408e80170cc210a4069416b823a00f408c8113158601cc02c807f258e138c3588103069a06e4128816a83732ccc0398059211e0d3409f81b9009a1442271c119158601fc9638b33007a423c08e86e7099211e422b86b117c6053c505413f9586135c422813e898b325425a82888917122c16084c4898f295413444c585aa33ca260c61f0b1d0af615e8d9881db03b461544bd99263dd41fd8f6e896f1e5404089ec84bb152c2a9850309f60972258c8fd051e227a257c8dd207a08a2247c0990c962652238cca70f69000e0d7800286270d3488840f5866609aa06cc10700d6123c07a80d908de1d2483142b780fe28220fec5c70071055612b804c81cb01fc0aa409b8d0617ac271408b966e280438740639602005c08e8117023e2c24020912f0caa469c40585af16ce11c437582b70e5642340318fad165e022c033809b168609c455180e50055022e580812308e206bc00c88451586127c020917b09ae07f418940838106022c21d44ad8326441a237c82b096203ec06c846e894f01fc220449da3ae0c1c2d68824892f15cc2858bfe891f01fc963447d8e4e11f2242c8230a71120e453826a88c700f4229c07f0cb911461388b7300fe40b2226c83f12a510d632483f1813226521f5c14907d31ac44a9439588a232ea068cb2301a2420218ac4bd059a0e52163c435170508ce0d28095062907960c680c483af2dbc5c68f2107d23c3a0c7c07f2219057e09080690a15054e00b876300d22a9c150405f80fe017a05cc07f017205d209ac0ad15a20c9a07bd2b5147503d60108bc281df22840eb88b481570b1c16a8e8880ff04d407b83eb015601fc07780f5035609ac138815308a612aa07bc0f7015604d40a8c26902ce09aa07bc0ab026a03bc07a81ab01ee07940a8815304e103de0af844d01ee03d40d5846302ce120c85f85af009a0fc4119811500fe03dc00c81ab0666041408386b1031d120e226898e88c711348f1815f015604d407b801908c602748f485c9004616bc2df8b9b247e13042568ab088c704d4055827088a7079419981050afd057e055813501de03dc3328b5e8157113409a807f01de03dc07a801903563fdc0db85ad0b5e0474055815f020a2b9408386b1009a063e0c7816b85f60572055c44d00fe27d408e80ab214606dc0e889e70d620bea055c0f500fe3fdc2d680ef002e2b943be80aa82bf05ac0af826d0db20fc2226c135069611340db826c889b04d409880ef0356088c2554251a2a6207a09ac10300ff04741b9807e814306a4468407f81ee008c07a80190356005c0388067022606dc3d7870b091e0ccc04280a1013204d400b87cd022601fc0b58b5510110286476825102ba2744050425193ca19e45c74149829209440ae430f87820572052c045014a01ec00b80a7107a2dac011809923fe128c7f6880b089a3c2c520816d14d20c3c75b444d890a1e720a5c45b02950ff6166903881530ff4054443585922d7220bc3cd0ac90dc62628370863b064c18e4027804e291a1e5c3cb08f110562bd85f6808f011c494414b812a052a202c57b0fa1100e166892e83f307e431d439d831619621cbc3af183d0c8e25a8968863b061c19141bd837a184a176c86105da0c721cac2bd059e32fa1c6d1751faa27e2117c81d059a08ba1bac54920ed015e395917b0e7a015c84984c921190dae95e90d486a70d540118352862b188c35e42fd876a06dc1fb42e795ee479420b89248457029c35a924f076a08d403d8845075e0a541e886c7086a0bf401a82cd04560b9c7738ed51dbe08145cb42e78d8e08d40e083151dde3b7451a82e70309) (ReplayFast.packedGroup 6 0x33404c806700ae057405d8828802306ac008807f02420ab408140118caa0acc03f82bf026602f442282b300fe005c01980110e6d00ce1298073072200fc3ad80328267015c05e9223019a211415981ab00b2301435b839113da10a455e81330aee11ec22740bd817a095c034801700da1f340d5807f05160a4409087ed15ca46ec7ea85ad0dda20b432a83d10b6e2ae44818316817b005c159815d0d6202f402b8023009a1132159c89b035601fc86582fa84df06ac03f90ca817b01fc03480bc84bb4514911420b89aa08644f241b580ae488c31a8655002e019c0da81b7037210ec40485ab225d06d68d3911900d6015c9118635002e0a2c21d81d504160e0c0da420b80ae488c31a828b0876005c03581d5249e469c88c81b5160209ac041918b099e123438041d5894e08dc39b41b580ae488c31a9113019a493c4c38a9500860eec1e0825d1e7d05f602b92230c6a08dc35a81b7007605ee00b8736819b11f402bc5c50e56033402b90b708da2c043298213035e2e144d7891f0241033639580cd234e194c9058b92819b11b400c817b08d6127c0be872b234e194c9058257103e010c0668516831701ac0d7806701a505f6236872b0ca610ac071417b88da06bc2358337242617c4272414585f62ba209bc2f90d4e482c4a94115994a04dc61a811519520f0458884b5022904de6548115026e0f046524137819e04541bc813712f6010a09bc11506f20ebc3d0814e8237082c528411582ce306c08a82d7186904560798c8681f701fc96140e395d2010a067c071008503364848095048d02f614586d48177005c053839d0da901864c48144809718e436a401f829e0f4c02140158d62047400f8007240211e435883090a72007c358830903a2005485685150a52225a00fc6b106120744003801f0a7e144c2c4401f80821ac400f806906120744003801700961ff43bc8af3213615d4579404b803e098c35883090cce045c02083d100d200540039201002e17fc0be82a1052e1de40e880c10502237405d401f8d62001c90081ea802b1ac400a80d70096001c9008017060e3f4c1b782af0b7e007c23a8505052e046c1e5813907c9007e00a804b01ae01fc07d830903a20c1c003920106f2005c00f817b02ce20c446e401f822a01fc2ff8fd30b7e035c157801f06660c740df811b017a29fc923401f84de040a00ac007003e1ac41848177099e0ee429b40078d620c24003801503160bd200ac0070d62033418388f5023e1ac2003c6b106120c1c0668b7d026e076c01181b506aa08d421a81d102da001c15885b903560abc09680610cda16c42df801501b61e941bc869b019e0e1430c83af052e0f345b6843311ba47f40448863136e12f457f8b151996038c6b741b5819a1ac4183813703b60ac433685b10b7e0abc0d580db0f4a2df421a830903a20c9c8088fa90c320a5c1e68b6d08662eda09bc0cd0d620c240e88307026e1a1c15882b323e629fc08141378f4a15bc3588307019a2df418481d1092a4a7409b83650b8609c41f840cd852e46d4358830903aa0474066811f03690336358830903aa0a5c06681af05ea0f442f68b4685eb064c1e8804109ad0756358830903a20de40ea8167112d07560ea87a5052e1ac400b856911ba2e841c485ed0872010424341d5923e1ac418487a503a2152a045c8ef04d6088c8fc40438a6a230c18c863d140e0bd40ea870f0086282c4f088ed02ba27445028489081627cc158898b054a283473b802308ee243453981270115102e17a88ab11da08544ce431985ea07543878043141622ac51688ed002e00640d7890d063242cc0ae821b088e03643d3421b802e086c4a1913c8633006438789e113e629cc4c582a5024e2834045825080870bd4516804313390bd61b98a2c8507049c19c8a1483ab28b445588ed002e075417a42159cfe1d120eac3031459022e8a2812503aa08545a682da80870c240118535115623b40458043038a082c58082310506451405184730a81010e045840b004614d445588ed008611cc23c80030c8a45b2021c02323e614d445588ed06320c0c157802300864a342a5c457112d102e505840b0cee280a205c535083e11e447685351156022c505841f08ae083c2ac80c70d3e1f1a045c5351416022c20f8479081512de88781fe85eb077481981050506071c17a408b8a6a23b489784b701161c3c2399139206621ac45344b7a25e14d45018023115623b400b854b0aa647cc5a0806b03fe00ac3208473096d154e4f6839108e611e418285571765152e4f391f31f4e43bc4b2453591da18dc889903b133911fe210817f08fd113e0ce815c84b3113c12c4529887a164a275c9fb1bc9132610c853689070f7c1f085af0ee5118e3118a3a8287050c4cb410b803a042c1d444518482456a1cbc6d90f9a068203cc0791d59059e01a8089072e059c08e8be282cf15a44a9820f02ce0ebc2b48953009603cc02c8113023211440ee846301a2453c0df84dd14fd118e025812301f20e0a228c65509d5059e08e80f308a2059c6f44451823a1ac44a984510c9219540388a6088a311440798dea88a304741668eee872f022401a80f3023a0e5a21ac4c908c50e5e3588be3053b084c4a94167859a3bb2044c03502ce02220bdc11b060e1f0a0b3c1f503a21642044c03510ae0222071c5811bc6))))) (q (q (q (ReplayFast.packedGroup 6 0xed401181e50612006439641e5861207920b2d0c708e9007e114801f12362e640b2885e83cb0ed40ff809f069605b40b0820b03ca168418182b10a8616fc2d880c50c82476425741e5876a07fc1a5820b049e07941818542849f4aac1da420b876a07fc1328263004605b403f81610416431c23a8125255d082e44b85a111f619d48b841ff876a05b486381ea83b309047d04017802e2fb20c5c0170315075600b8396839f005c38040d9802e03620e5c017092d057e00b815e81bb005c06e41b5802e2a5a017c017005d065600b85aa8313005c2854183802e124a0c0c0170d8505f600b8bb082cb005c2484163802e0a420a2c017054104ee00b829e8273005c47b4133802e2ee2095c0171769043e00b825a81a7005c069410b802e1f6207cc0170fad03ae00b90f281c7005c3d640cd802e1e6a05ac017039d02ce00b876280ab200c15c83b3078234f2027c195150613cc07584008057033401540498072068a015c0b50092015401580b30132013c0718057234e009c40f911903660574014879c809f010c05a806700920154015828b007e02cc299827f050a048c887804f043a07f429340e380864a0448782c902ba21c428187a724fd02d6024805500560a2c059804d007e21140e580610716270c0f48bd9221e121202ac0b3005600fc10891d71aea047c05a87a1158616c426b830b15920152024c049019b1ac405ac0b3005600fc10891d71aea047c08b85b50f4216c426b8e8100ab115428e8608809300fc05980491e1608448eb81d9023e045c1328ac30b62235c26b80df0a720c2c8d382f6809300ac14580b3008603cc05a804900aa06240d7828524fe4a04281815d0556228c34840b5808602cc01991a7103e02d202ac1230e0a01240c480b304be015417884ec80ab02cc015828b04fe1c1440f80e2809300ac1bb803f0166005c09084d70ec6012409182310189012601f802b024204041bb828b0fda11ec05987eb01c500ae01f80b300920334015807316c2015412f8366805703cc01540e3855621c40ae402b80ce012408e8119036e00fc00b80e301f21c544f783710cc200ac069843102160e9a07cc0b301c6047435882f10086044c4518067019a046403f81b7007e005c23780f901ba1ac4155928102ba0e4c5a583fb0291038e021814f021e0dcc071410f819a012408e8119022600fc059801705de40c415484530bde20c423940e38092026408e8ae9007e02cc071810f04be1e72087c277038e1e72071c11d15d20aac066c049023a469c90580b3103e01fc02180b5816a2e4c889802906b502d63d081d10289012605a804917b205ac0e386e71692005c02480b3007e01fc08e80b517b205ac03380250232044c0db826d06661f6408781bd038e1ac402180cd114611bc15d8959055503365ec8043029e1b9c20a859708f102d60248043023200fc05981231fda30245ec80250b5a1d5c8a287eb083a02d2024c043023a01fc02481030d623fb41a1890f0346009c54f4049823a012435880b3009a03c408c8113007e005c0668061121e019c01484e325010336059804d023a01fc01f89c3038e00a40c1404980921b94021811d023201fc089803f016620ac0398029038e060c45781a308de3efa05ec195067213ca05ac14f04a211da055d0d1042501260248452810f1c8c5c3858a8107020c038808700462d0439e8654810f021c01180ab076a0a54251836312a502ae39190b700462d044058164810f093c1328bd88107008c5a08253153619fc208407d84ca417410680a510d6306203bc48f1da5012e79b80391e1a01dc206804b18fd01de01c8f371e4e0ffc7864061921e0fa2025cf3708123ccc1208081205e0024047804b05ae36fa025cc7f1e6e21ac72c81b7001212fc0228241081202048ff8f330146058c28f8a69059e02ac760811b0ab2387c13a89cd0aba0f9431085bf0b5100a601381b5002e195402b80292226488c405802700d6019c00885730ade05f43ea83dd0ec600ac3d6817907b623e430b8b0106ca066a013c0570c9a0334911804b2226009c8688655228a06cc20b80572446109406680c902ba01dc0478875232604ac122402780ae488c01384250ca9009e03580670022015c00b80270ae615bc3ea90f10dfa438a013c05724460e8c02580cd0c9a01ac04c801700c22c041c185ab1ffa009c0dd8212804f0e0c58091a72536009c0ff879c80c3012c0668a41101206dc105404b80ae488c066864d0132004400b81050aa215ac34b820d222619542168425016a1c0402580610896060403e82bf148101f632685512226004402b92230caa10942b5880b041a005c21680b50e020264066869700960184871853d020a060422584ba80c301f4043826a80970414053835b009604ec09c856f067a00e4404404b814e112c0c080608023004403880cd0067015c00880710066012c1378655002e02643ce922300d6019c038807f0e1210b42128101020e1d8c5d890d1009e2f3412f8212809700440388057244600cc008806b00ce01c403f8057002e18d406680bd0caa1cdc02581d506d2020c04e816f0a1e06cc16791aa817b00cc0088071013206ac03f80cd21961e72019c655017a0044033807f002e01ac01987fd057e148c1c840bd802201fc03882bf01c500ce008807f00d6005c331801100e2) (ReplayFast.packedGroup 6 0x56c01785970e4a06dc00c8f4f084a04ec0fe8808805f04cc02d802e82b71c940158057035e11cc0b0859d01a22b8c5934159967617c43594085810a19ba0a9c67d17b5051e394869b231a4a2418680c4820f0e6c08381ac826b040488180b682030954208409f82da14c403f817d013e040409a8144828704243584131804a15d2097c4751a7d04b60368152824701fc29f40fb80fe05ea001c0190005036e0428238818b039c240408b818a02da035c45906e9011e023929c80cf09ac06d808a8067042401183af00924abc1d78049021203ec18181230066045c3888193025e00640d5802300d6019c396833101820754096832b075104be03f8441003e063a096c02b03562c240b785ad0b6209f406d86990e060b64261851a82470ebc02480fb0606042400c807f022e00ac388806708f2053c0918a4d24260ea40bb889682470ebc060843124fe4a04281845724f903ee0848023075e03ea084c30901cd03ee02481fe817319d45e340638cea090a024c0192446012405c815b0cde00ac013816d0086045c03f80c100c60c0c035865501161c244f440b996fa02e407d80192446045c01d87090ca903ee05c807f0356448c8c390b5064e26f4097802b039e016c1858697102e06ac54485f3075616e426540b98032488c31a807f017203ec8918327095a2bd421c40fb81722c0400c9223009206ac80890ef0b620d7c2618199160a0c0c2ed81b3021102e603f80b90616010c10881a300aa0b4411e40b98032488c31a804900fe06ac05c9123230e0c9c09784ad0876186c84b8b2515922c2a05cc303009206ac0cc40498092063c03f80fb024605d405c809f025a079c05b412380fe01240ba84a3061603ee024807f02b1012603f801f088201fc0d58123003e05c402480fb0e4e40ec015826b0f46194a07dc123003e012403f830b005604c437a826b028603ec0a3918b1011051e56186b7070216c448e414389aa1adc0a1413180fe0c2c02490b703560a1c07d813109aa1adc0a1870505ca067a0a1c471099d04c603f830b0092006409190b7149e00ac4228ac3033a08fc144412386a6012603f81ab026205cc00f8170804f02640138103061200cc091911315dd00ce013810303d600641848a9f0eae02644ca8071041e010c8a285fb04a20d0c1ad804a804f1ac40138033020602644ca8049004612a40d88071028e2a7c0218503028506c60248a9f013200cc081841f155a01c402180ef0a0207740fb4143828e02640a18a9f008606c484f85088363040c04c804301de17ec0ee879d10a901262868675153d00ce3ab8027820601c40218123236a009c019911306b60d0c024416580e200aa0b0cbbf008505560ae83fd0579054616782cd199d053600c8341024100b6216802c824f25dc351841881df00ac10940b78a7202dc031867517b21cca05bc0e7044e2342037c3d108a1018e03180ef00de039c14788d1004602da077c06f0046039c07780b7044d03be037802301ce22f433a88ba80df14e4031806f02aa444a037c06300de0a3c07389d7016f19d4399406f916a040c0a8806f069a234a037c06301ce14e40a888d106020cd403788d30e46230445f80ef054a0b6c3ba877f22a2294c0f6804c80df039c29c806311a2053419a83571182049c03789490fca0c847b08a4f231a23140d88043088e269c31780b7087e18041e2406f9182293c20f81b10642444c03790c882a3039c33a88d0829b12c444e406380c602be073895311fa008c4ae406380c602bc190412b88d21952057c8a1127202bc07389530e3a14ea031c06300ae14e2031c0e712a6257407385390616254c19a8103069a2514093806306421f944a48a4f129601bc88985bb0ab62532031c08301ce254c7b0918d149e107c021894b129213ec450806306f5039e5be853916fa053435881b501ce040c0a882210bc601fc0b0812b03de008c5e381e502ca056c0f882790cdd07c600f8151228a07c20b2c3a102ca2a920a8c10302a205bc0b040e78d620a5c073849d0501039e5be86b1036a008c5e381ef03ca040c073849d009907be0da8103148a0d820f2d2a30676251414d88c0836b053408181ef148a0a5c0f287210b061c1c110825f0369079614b8a4503de0794358810315e60d5c12f88230502064c08d8a5a83df040c35881e504da087410f8b7d04e22914125893b093a013403041e5876a1ac20b2c1ef102d058626a84c882af110c462414d8d622df408f8014803b0abc158801d23ed036e06d827d0a8503ae464829b1449039e29c821f04be01860e8895100961924787802b002e0184798811d096a0d241d28536817f039c05f802b003e219205fc02b01ce0932056c2fd054d01f6053819b003f0ed400c80ad003e488c1da815700fa0304337407d876a007c251809900462bbc1da801f094602fc056807d2446469c0b6807f0696027c04e80b30b4610a421680eb0366053487784cf194e0a22056c071017e007c23483cf234e10f425183b50046055c0b6807f02c2023c845810304c6027418587ed223202b41e88aa7216e395438982e100a2086414488e51096286c2a48420817f195400fc3b502da01fc0b081e5020614e4131809f013a049410580bf11d6237400a801e817f14e409280bf02c908a63788a30841707941da802303ff2f1c33a848083cb)) (q (ReplayFast.packedGroup 6 0x2aa2022c009084e08b42ab8474807709c4013401d94fe0072017c02f003e00ea00ec2e1003900ee20f802f04c6002405b80c5024a002402088dd17c500d60148268805f00ec014802316ad00a60178029083e002401a8265005e04c401191f300ba022c05b804504c22d0458780a300f64734443847508f208dc1cd873100ae03f201ac009005e008c8f9805d016e071c1328131011601141308b41161e028c03d91cd005200d402b8ffd016a077c46e8a6d250101760178261008a4a941714057804612dc00480bc806b00bc132804504c2008c5a08b0f23e6473401481b7046a16b42dc85e5070e2d4405b81f5056a03cc0eb802b001212841d78fd911ba00d4063812f006e17441be878b0f1a3fcc39a860707f239b403c8f82805f05940174041801211d2017c00901720312014c1650023002406286770a6d0026017918d005204ac08e80110caa469c1e889210a5e0024064845112d61a7c25c8a1e805319540088009005200bc1e891a7072201bc0648209026d0046020801080a301b4034810f0cde47f402440118cb6004402e4049810a005a008c01123ae16bc1f18a8f010900460148483010201cc0248335005200bc01f8057002201a4087880b0caa469c44d83cf2232020c03481cb00a214ac86e818109aa126a040c073005e01a40088057234e226c04081cb0107021c87f808a810300244f3407380520742024c0490cb600241364051868a145c48484f911cd012601481cc808304ac017c02f0092015c9118635005600a40048027016e444c579403186220002017c135244600a401789cb016d00be32a802900a200f40208135244601cc8c5861f022e047c0048429005e19bc54a809d0a4a00c480584e7099a0672039c02b00bb0024135802680a300a4039805915862d4c05b4009805200ec004884501460024024c049002100262518009002200a40db828b0ed2430c05b400982560ebc01d80830052199c32a843d08da0f4400f86b5036e449c0a080b300d2005c091812d028a032c85b871321f60c2c040804d00ba0b8426385cb00a200244b1867701ed002600483a10386122a040c0291142027c4a74029805202940084029819e0ebc0528029010102961088071014a0202014c029014d0296024807c810301c40409103014a083c12e40a58052009a04ed1e3027a462a040c02700e200a404e8071008602040b2827104d6444c32a8049022e047c08e833306ca07f40e7831f0cde47f421689e8813b01c4080808102ca09ac1389113101619540148049022e047c1998357039e0c7c33780db17ee2022040c6350202495a037c451048201bc1f7839480ef35f492781d8808f011c00880010456493c5ca404780020de4023807708f2058c04e810280ef00041bc8019008f08ac92782a68003001c02380010f2a3b446d182051da61924000865512a2084c02c8035080e319407c803500ee3b4c6d1840718ca163432482fd147a05bc93d851f23162fe430c86bb143900066d180991da2081476986490002010c574805b000a084c05587e907220bf4217809d0175000659e8ed1075e0f3c762815d0bce2dd40c287f10ff61fdc3fa83591ff21d7440288010d3a27c463280010732136476586e31d9e12cc3698b310cf5011e00380471da60204729802b075e02941068e091da217a406a40a592f600aa040c03513da09840528076808f001c023886b036e00ac7698ed1079e3b142f383af1ca6020470480d58f7e085a040c059041a0a2c05b90c30f560494082909308e9011e003802b1da605741e78ec51da201c405b839113ce002c7658bf90a3205a2003c0f30082035406c80dd000e03ec040804681f70fb45a54047880e049a003c0d9008e010400380fb0256141a07dc6512416015c8bb400781f604cc00388e082672acc46e40fb8d8e45d405b40818102493a023c0d501b20fb40ae804701f63b941e184070086319c32a86b1079a0bf4470836b22e103ee06a815d01f6033c1e1856681f7493c0208081810203ea023c3ed1b4e099c02386550d6245c206ec167236102fe1d780be81b303540dd821307a21ac40dd815d057e247c0db86c7065a00b458285110402103c14640d581aa3b9c06c83d1057e29ec3588149037603740fc895281b33bbc06c81331dfe1b1c76e85e702ba0f0c06a8ee71b66174c03486b102920fac0fc8b3902760e2477984a509b241a447887c908ba464209dceef156645c4095917682671adc0fc83ea81b301c47778eff02ba0f0c02140d59dfe0354777815d078603640fa8db30ba6010c1e68edd0bce0b9a06cca3507d503560dd86b1029207e414e402f8d4a17d496281a0805b00bc22581b7023a06bc0168ab30b3a10a40ca8a7b101100b60d7803d005e135c225811d00ae00ac08981b70032247c06a80d9029a04cc01686b1062e10a4946814f149504ce239816101a1035648f81af007a00bc26b811d005606dc06e8316805f047402b802b036e00f40d78019005e44ec846847301aa05ac0998555027e21bc081413380e6423c2b88521069e0444894808a81ab00bc846891f023a064c01581b70316198418b402f81aa064c08e8113036e00f40d780190dea1bdc392872902b600bc2cb8133087619840dc81cf00b2207c33082fb13ce1d940fe85af027a0f92099c1af007a044c06a86f7023a) (q (ReplayFast.packedGroup 6 0x3a6201ac031019600146e7802d04060002018c019006200240278035005a02e406e829b0bfa231432788ca806b00d4045808700ba02740408095034a02c2027c031009e014405b81af08ce0024060838d086e1fb404c918b0306112407d4051805a0a6c00480e72571013e23386b5244e190405b403580a20152018c031006a0024027405188ba055a027c2430cf202f2018c035035e00245968063006100d60d7800900ba00d45968675006100d6004805d021e051c3398030805b00b44a78009006900b601680ae806b255433a80b8805b00d40f0802c806b00b419a805700b600d2016c05700a2040445081a9006a016c4a2802d00ae014401a804f00b7015c4508101043a0a4c49c4057813224d2028c0b900a20d344ae4051928a040445081a9009e00b6011802d12a9013e4a2810111421c7c32b88fc80530b34014404796b2100c5ad404584f60fdc6d9403f80e20402016c6b900d500ae34082ff0bfa08ea008c15d00020de402d8ae68013002408e928d21220024016841f0aae06dc002917b08ce416c1f383e1062d002694690910aae00442338047004201a4004858500e20ba4015801f000a107c8bd8190805718841ef84c100a10046002928d083e45ec039801100061b040c84011a51a424400280090b321c940088121020a18a418a4011a51a4244023841f001216640a18117003e01cc002917b0b0a06442fa85b70b7e1a64181801080130024002c005005500260238057009e4a3484880450e0a166420f905b08561aac88c805f0322007c01f80090159017e848928d0aae166420f872520b63d6c06184df0932008423383b5163a47f202bc04f251a4244022804717ae0642027d28d083e45ea023d28d083e45ec023928d21221664392804f00e60304320802b032d013e82d800500ae066c053804e80af42449468045004a0eda027c96b06ba0eb2023c41f14ca416c0274035806a09b201fc4dd0d6900c6468808520fa015c01f8a3b11a202140188a3308ca011c48c8b350fb61ea404c89970a9a028c2318233012a104c4ff811507aa1b3409e916f09e201040c6817905da451202bc03f147623440428031146611940238919166a1f6c35f854d0e3e023c546847e808f00fc51d803114660284468808508ca118c2a488070fb61ea4407829313ae011c2ae8f9500da010402b808f08260f545dd8111219a0e7c4ff817d064a265a02bc0470aba021401888d1007e28ec51980a1100e0a4c4eb87db101e15242318cb9012e265c55d89ff01ee15e2023ca1f010a00c4468803f147628cc05088070526275c3ed880f145e2aec4ff80f70a9d00fe0188a3311a2021401189190526275c01f813d14b20a644cb403f810a1c7c46889ff24ea195a018c03113fe02144688019123208cc3228a3a806f02e405281dd0c6500c609e86cd006228ec05c80a5145e13c401b852d06de07742ac40378aaa19e450f40318aae0c4c5174029859e334a010c00500420d8c03880b880430b3400bc01706b20b5c01081f50002005c1ac803700620ebc0028db30bae0df43c6873507fe36a46d883cf0c920e3a010c001000a0de40108da9008e03b2010c001087a0de44bd4017807a000400280690226046400b8db3058a39ec22981bf02be137477383f518e1005e08c811300d200f400b813909ba00041bc815f0721005e01e8453036e0004002840d045d00160028922801304144f24005800a01c40084005800a002403481bc8013001412f803f002e01a4163800903e62b1a004c00504be005c16380f309a20084070866f0052097c02f8071016e087413c804d03d2002200bc0f3067e0e94002801704460ad2002c0f3007e00141d280570422046c46b80b680af0014079802900ae0cfc06f80f3074a01c4145801702460234377861700c1015e00280f3074a00a401f807100d2038c0c489f5109e1b6405b4005817e001402b40bf817e01c405b40bf807e02fc10681c704ed02fe03480f101c61b64171812b0e0a2fea02bc071051602dc0348fff040e1c1486e400580ae001410880a98cea0372002c0f3023a135410885610ab6001405b83d31766010202bc2110171015604e8445011501260db8e311996012405f8089019e0402024cccb1bd60b5402a804906f20b5c1f984091bce36e46ed91ed0d9d01566a78379009234fc1eb8409249e352c0b6886480930de40248d3f00aa0f5a024c4bf0056031c1bc810f00ae0b3c7778f0b23ae00a42d789ef0e2a2ef435280210091015e1bc840d022a00a407d8f0b22ca029c31387950d6202a40b68a5d0d42015a063c379136e2ca406380558052459200ac109005a1ca40d786ad02b200ac00a804315d208f41658054825702dc118821f0f5501868c581688013002403040eb801203aa093c009255d013e004804e802b002400a41258012086a091c00906cd043e0048a1c820300244a840fd80120fc207dc009132903e6004842281bb00245e340db801208a206ac0090791032e00483c68193002460540c580121dba05ec0090a6d02ee00488708173002406240b580121cc2059c00914250296004928081470024396409f8012275204ec0091421022e00488ce810f002448b4085801228da041c009146102060048a2a80f7002445c40798012241a039c00908e501b6004847880bb002451c40578012) (ReplayFast.packedGroup 5 0x16400a402d859a0fda015c30f0001006e0e0801a804b34dc3538d32804707044cf401b898a0bac64a401386da03d2007c1f50005002600989d7001e002433a89d88027003c394802b016d003e4e9800f066a22d404f80310e3e050c01a8351069a241432b89c4801f003c4e98013116a027c23281a9011e1b4400d802f03b624142a68347166a40fc3ef817f2419003e009800f0cf22732007c013005e00c405b800f17be1842007c9d3002600bc4e0802d016e0c24368801b0062419401182a301ca241404f88b508ca2cd43ed86bf0fba1ddc3e2854d0352216c1a380e902ee48844e780ff0d0a0b7c00784f71025003e07f8c7b21c2026c0488093001d008e570832f030e0332009c01313a6276404f871f116a271401182831209004e4ec8131014a3f2c01889d30262029404f88b508ca06a405b8013138209143408025139201044e780b5155e13d407f86490fba3cc43bb82c105b900962fd8c3280271b140098303020a009437082f3021a101402981c5111901063628489212a04a41128ac506fe41ba015c30907b21a24002929a803703144e2801b005601ec03c845b21bd00ae4e2804100562412020cbe1138a1ae4321806a803722d401a8587016e116c184807100fe0014036824c8027004c00d8223161d00d601789d8806302644c1402f8da2049a016c1f5016d00ae2328746803305440ae4015863640c48a7400381ce000c00a80db0059005605c80310e3e005400c802d005e231c27f804109de1f7440a802b006a22fa020c5450a8e234c011889e806b00c400a88c7005a17f401a8c39119100d618084fc805f00b414d8030802b02e4001802d01b600540178019005a0de41e88088805f00540548031005a17f401a8103016e0a6c017810722d6232201ac0030082040c0178b28806300c4042809901f600d4043804d0cea0172026c02f0c1500d604280030106022c05988e705aa052a018c10f0cee021200cc0030032032404140198192000c22e88cc802b000c01680db002a000c00c846501f1006600a81a9005a02e418080cb15aa010c0758c3302a6118200ac8d11186000c4668503013222a4065802d002a232c00c889f0cea136c05b88d3042a230200cc8d1060200644614015805a0c0400188c3002a006601980d4802b00b4180808b0006233422f81a715aa477c33b88c90cfa43c405e400381ce00c4021801500620064065803500060de403b898708a22ca41d983051ef2103464b403580620064065802d083601348688379048e10341d88076802b00d40188014806b00c401681e30062032c0168035009a047469b80051b9e2b0c02c82c31632)))) (q (q (ReplayFast.packedGroup 4 0x46e5400b808600cc03e4001801606dc00081c10075002e0008099001e0b4c01c802300160ebc1d082ea8017000416981c10072008c021804b07822f2a000c01100160de408e82cd00010036089811d0029002e01681c1001620e416b82c5001a007c607400d858a0032005c02d0022006c00f83cd07a20ebc04c800f0382007408080fb041e29fc1358ca70eb61f1c03782d70d3e00842d287fb0eba1a7460e800b182d008604c81c1106e339c0fd8d60803700b400f801a803b0b5c89f401b805a00440e08b09004e16bc2d88a7f04d60ad41588ac303a60b945c5401794fe329c08f830300660d5c03382b10dba16c426783808023007400883af002e0264007801a802f005c00ec11d0039005e00883af0132003c00b82eb003a007c191840d00e900760108010802f007400f8011002e0b2c69c800f1a6e192401f401d804a00bc00e80fc804b00441d78099001e005c1658d39182a176457d87550e6a34dc01291ca802300440e0811d0062210c02140318022009c08e801f003b070453f826b03221d6c107801c805f2e7432482d71a7100460e0802f005a044c08c80270086004c08c807f022600f40e082cd008e0ff400883bd0272034423782cd15d100be0e0802d0226005608c80150026009a00ac0d7007a114c08c80e30956) (ReplayFast.packedGroup 3 0x5c4f48839003e183c1fd802e802300ec135804300462cfc00e400980760044004901100da0c542d884e12125002601d826b04e2004406c8143008a0c5400c8029101a192401a810f099e01b400487a70041004601d802b0085003e01c802500220efc007402b804602ac3d3806c801300ec03685970f4e2be4018800880470014011401b8056006a012c3bd004900ee0388002800300040244039800213aa01ac00104b100260928008806700041b140318bb60022017c001162500b600086ce804b00044084023800208f2010c2730175007e0008ef0803b0004194401b800236c200ac279001100460008df2801f)) (q (ReplayFast.packedGroup 2 0x34c0e4882f0029001e000811d007603ba000c005000e00ec0058000800f00ec138800f00020024021801709a50006004803b00860044000800f06f20064003400f807600240078042802300441bc800700760024021824d003300a41e18018802300b4004c011001200ec0054011802200ec13880090086) (q (ReplayFast.packedGroup 1 0x10c011811d0226016400d8119056e0034009813909d200ec02181430066055401b82488013001400380010076019401e811d0226046400981bf0216) (ReplayFast.packedGroup 0 0x27000600140038271036e0002003c005000e0024000803d0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30834 : (runProg 6 (evenMask 217) (s30834,get4 s30834 0) p30834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h58 h68 h72 h76 h88 h90 h96 h102 h108 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have good : Claims4 f s30834 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R (R Z5662 u32 32) u96 96),Z979,Z979⟩,⟨(R u38 Z1937 38),(R (R Z6684 u108 108) u118 118),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2667,(R Z7305 u118 118),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4544 u32 32) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),Z5842,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2105,(R Z6990 u118 118),Z2105,Z2105⟩,⟨(R u63 Z3025 63),Z7580,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5077 u32 32) u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1409 26),Z6156,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2256,(R Z7104 u116 116),Z2256,Z2256⟩,⟨(R u127 Z3255 127),Z7688,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5315,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1759 u102 102),(R Z6442 u118 118),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7192,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3593,(R Z7800 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,(R (R Z5737 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2001,(R Z6898 u116 116),Z2001,Z2001⟩,⟨Z2755,(R Z7351 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4773 u32 32) u72 72) u96 96),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u24 Z1208 24) u32 32),Z5868,(R (R u24 Z1208 24) u32 32),(R (R u24 Z1208 24) u32 32)⟩,⟨Z2136,(R Z7013 u116 116),Z2136,Z2136⟩,⟨(R u58 Z3086 58),Z7605,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5153,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1482,Z6204,Z1482,Z1482⟩,⟨Z2330,Z7122,Z2330,Z2330⟩,⟨(R u127 Z3291 127),(R Z7710 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5379,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,(R Z6514 u108 108),Z1799,Z1799⟩,⟨Z2504,Z7227,Z2504,Z2504⟩,⟨Z3654,(R (R (R Z7846 u108 108) u116 116) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4168,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,Z5766,Z1082,Z1082⟩,⟨(R u38 Z2032 38),Z6920,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2852 127),(R Z7381 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4838 u32 32) u72 72) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u58 (R u26 Z1295 26) 58),Z6060,(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2158,Z7041,Z2158,Z2158⟩,⟨(R u127 Z3152 127),(R Z7640 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,Z5220,Z671,Z671⟩,⟨Z1510,Z6254,Z1510,Z1510⟩,⟨Z2358,Z7148,Z2358,Z2358⟩,⟨Z3417,(R Z7738 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z864,(R (R Z5432 u32 32) u96 96),Z864,Z864⟩,⟨Z1832,(R Z6560 u116 116),Z1832,Z1832⟩,⟨(R u113 Z2535 113),(R Z7246 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4426 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,Z5786,Z1108,Z1108⟩,⟨Z2048,(R Z6969 u118 118),Z2048,Z2048⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z7450 u116 116),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4881 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,Z6110,Z1369,Z1369⟩,⟨Z2212,Z7061,Z2212,Z2212⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7662 u108 108),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z711,Z5290,Z711,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6312,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2386,(R (R Z7170 u116 116) u118 118),Z2386,Z2386⟩,⟨Z3500,(R Z7757 u118 118),Z3500,Z3500⟩⟩,⟨⟨Z950,(R (R Z5598 u32 32) u96 96),Z950,Z950⟩,⟨(R Z1919 u102 102),(R Z6620 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2577 113),(R Z7270 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z988 24),(R (R Z5714 u32 32) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1941 38),(R (R Z6704 u116 116) u118 118),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2671,Z7333,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4552 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1183 24),Z5849,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2112,(R Z6996 u108 108),Z2112,Z2112⟩,⟨(R u127 Z3049 127),(R Z7585 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5116 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1440 76),Z6170,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2295,Z7109,Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R Z7692 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5363 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u102 102),Z6456,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2466,(R Z7200 u118 118),Z2466,Z2466⟩,⟨Z3620,(R Z7812 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1065,(R (R Z5742 u32 32) u96 96),Z1065,Z1065⟩,⟨Z2007,Z6904,Z2007,Z2007⟩,⟨Z2775,Z7356,Z2775,Z2775⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4788 u32 32) u72 72) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1274,Z5872,Z1274,Z1274⟩,⟨(R u58 Z2142 58),(R Z7019 u116 116),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3096,Z7614,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z622 15),Z5179,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1493,(R Z6214 u108 108),Z1493,Z1493⟩,⟨Z2343,(R Z7126 u118 118),Z2343,Z2343⟩,⟨(R u127 Z3296 127),(R Z7716 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5401,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1814,(R Z6528 u118 118),Z1814,Z1814⟩,⟨(R u49 Z2518 49),Z7231,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4242,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,Z5772,Z1086,Z1086⟩,⟨Z2036,(R Z6927 u108 108),Z2036,Z2036⟩,⟨(R u24 Z2872 24),(R Z7393 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R Z375 u4 4),(R (R (R Z4853 u32 32) u72 72) u96 96),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z6072,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2180,Z7045,Z2180,Z2180⟩,⟨(R u127 Z3163 127),Z7645,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,(R (R Z5261 u32 32) u96 96),Z691,Z691⟩,⟨Z1520,Z6268,Z1520,Z1520⟩,⟨(R u38 Z2362 38),(R Z7153 u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3455,(R Z7743 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z906,(R (R Z5454 u32 32) u96 96),Z906,Z906⟩,⟨(R Z1844 u4 4),Z6580,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2540 113),Z7251,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),(R (R Z4516 u32 32) u96 96),(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5821,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2062,Z6975,Z2062,Z2062⟩,⟨(R u113 Z2953 113),(R Z7469 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4886 u72 72),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1376,Z6124,Z1376,Z1376⟩,⟨(R Z2237 u108 108),Z7071,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7668 u108 108),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z715,Z5296,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6338 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2395 u102 102),Z7178,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3525,(R Z7763 u116 116),Z3525,Z3525⟩⟩,⟨⟨Z961,(R (R Z5604 u32 32) u96 96),Z961,Z961⟩,⟨(R u38 Z1925 38),(R Z6636 u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2598 49),(R Z7275 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u68 Z1010 68),(R (R Z5729 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u38 Z1946 38),Z6889,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u49 Z2706 49),(R Z7338 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z249,Z4680,Z249,Z249⟩,⟨(R u24 Z1189 24),Z5855,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2122,Z7001,Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z7590,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5141 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1467,Z6184,Z1467,Z1467⟩,⟨Z2315,(R Z7113 u108 108),Z2315,Z2315⟩,⟨(R u127 Z3263 127),(R Z7700 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5368 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1772,(R Z6474 u108 108),Z1772,Z1772⟩,⟨Z2477,Z7218,Z2477,Z2477⟩,⟨Z3637,(R (R Z7825 u108 108) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4008 u32 32) u72 72) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R (R Z5747 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2016,Z6908,Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z7363,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4795 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),Z6032,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2147,(R Z7027 u108 108),Z2147,Z2147⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7623 u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z5189,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R Z6226 u118 118),Z1497,Z1497⟩,⟨Z2348,Z7131,Z2348,Z2348⟩,⟨Z3318,(R (R Z7725 u108 108) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5406,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1819,Z6540,Z1819,Z1819⟩,⟨(R u113 Z2527 113),(R Z7235 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4276,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1090 24),Z5776,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2040,Z6936,Z2040,Z2040⟩,⟨(R (R Z2906 u116 116) u118 118),Z7423,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4857 u32 32) u72 72) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1305 26),Z6088,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7049,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3177,(R Z7649 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z702,(R (R Z5265 u32 32) u96 96),Z702,Z702⟩,⟨Z1546,Z6280,Z1546,Z1546⟩,⟨(R u38 Z2366 38),(R Z7158 u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3467,Z7748,Z3467,Z3467⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5459 u32 32) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u68 Z1857 68),(R Z6592 u116 116),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2544 49),(R Z7255 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R (R Z4528 u32 32) u96 96),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5832,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z6980 u118 118),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R Z2961 u122 122),(R (R Z7486 u116 116) u118 118),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4892 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1389,Z6132,Z1389,Z1389⟩,⟨Z2243,Z7096,Z2243,Z2243⟩,⟨(R u63 Z3247 63),(R Z7673 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z719,Z5302,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6410,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2399 u102 102),Z7182,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3551,(R Z7777 u108 108),Z3551,Z3551⟩⟩,⟨⟨Z967,Z5645,Z967,Z967⟩,⟨(R u38 Z1929 38),Z6660,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2634 113),(R Z7281 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5733 u32 32) u96 96),Z1046,Z1046⟩,⟨Z1983,Z6893,Z1983,Z1983⟩,⟨(R u113 Z2739 113),Z7343,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4710,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u24 Z1198 24),Z5862,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2131,(R Z7007 u118 118),Z2131,Z2131⟩,⟨Z3068,(R Z7594 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z5146 u32 32) u96 96),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1478,Z6194,Z1478,Z1478⟩,⟨Z2326,Z7118,Z2326,Z2326⟩,⟨(R u63 Z3267 63),Z7705,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5372 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1789,(R Z6488 u118 118),Z1789,Z1789⟩,⟨Z2495,(R Z7222 u108 108),Z2495,Z2495⟩,⟨Z3644,(R Z7833 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4146 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1078 24),(R (R Z5751 u32 32) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2028,(R Z6912 u108 108),Z2028,Z2028⟩,⟨(R u127 Z2846 127),(R Z7374 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4810 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1290 26),Z6040,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u58 Z2152 58),(R Z7032 u118 118),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R u63 Z3128 63),Z7635,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5211 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1506 26),Z6244,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2352,(R Z7135 u118 118),Z2352,Z2352⟩,⟨Z3326,Z7733,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5413,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1824,(R Z6552 u108 108),Z1824,Z1824⟩,⟨(R u113 Z2531 113),Z7241,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4326 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1094,Z5781,Z1094,Z1094⟩,⟨(R u38 Z2044 38),Z6960,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7441 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4876 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z6102,Z1343,Z1343⟩,⟨Z2191,Z7056,Z2191,Z2191⟩,⟨Z3201,(R Z7655 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z706,Z5271,Z706,Z706⟩,⟨(R Z1550 u96 96),Z6300,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2378,(R (R Z7164 u108 108) u116 116),Z2378,Z2378⟩,⟨Z3493,(R Z7752 u118 118),Z3493,Z3493⟩⟩,⟨⟨Z939,(R (R Z5463 u32 32) u96 96),Z939,Z939⟩,⟨Z1885,(R Z6610 u108 108),Z1885,Z1885⟩,⟨(R u49 Z2548 49),(R Z7263 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4536 u32 32) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,Z5836,Z1167,Z1167⟩,⟨(R (R Z2082 u72 72) u102 102),Z6985,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u58 (R u26 Z2984 26) 58),(R Z7573 u108 108),(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4901 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1394,Z6146,Z1394,Z1394⟩,⟨Z2248,Z7100,Z2248,Z2248⟩,⟨(R u127 Z3251 127),(R (R Z7680 u108 108) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),Z5310,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1712,(R Z6430 u108 108),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7186 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3578,(R (R Z7794 u116 116) u118 118),Z3578,Z3578⟩⟩,⟨⟨Z972,(R (R Z5657 u32 32) u96 96),Z972,Z972⟩,⟨(R u38 Z1933 38),(R Z6676 u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2653,(R Z7288 u118 118),Z2653,Z2653⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z981 24),(R (R Z5710 u32 32) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u38 Z1938 38),(R Z6692 u116 116),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2668,Z7322,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4546 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),Z5845,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2107,Z6992,Z2107,Z2107⟩,⟨(R u63 Z3035 63),Z7581,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5086,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1428 76),(R Z6158 u116 116),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2259,(R Z7105 u118 118),Z2259,Z2259⟩,⟨(R u127 Z3256 127),Z7689,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5316 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1760 u102 102),(R Z6444 u118 118),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7195,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3595,(R Z7801 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1057,(R (R Z5739 u32 32) u96 96),Z1057,Z1057⟩,⟨Z2002,(R Z6899 u118 118),Z2002,Z2002⟩,⟨(R u38 Z2767 38),Z7353,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4776 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1235,Z5869,Z1235,Z1235⟩,⟨Z2138,(R Z7014 u118 118),Z2138,Z2138⟩,⟨(R u58 Z3087 58),Z7608,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z618,Z5155,Z618,Z618⟩,⟨Z1490,Z6208,Z1490,Z1490⟩,⟨Z2338,(R Z7123 u108 108),Z2338,Z2338⟩,⟨(R u127 Z3292 127),(R Z7713 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z758,Z5380,Z758,Z758⟩,⟨Z1808,Z6518,Z1808,Z1808⟩,⟨(R Z2505 u108 108),Z7228,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3656,(R (R Z7849 u116 116) u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4176,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,Z5768,Z1083,Z1083⟩,⟨(R u38 Z2033 38),Z6922,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2855,(R (R Z7389 u108 108) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R Z4849 u32 32) u72 72) u96 96),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u26 Z1296 26),Z6062,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2167,Z7042,Z2167,Z2167⟩,⟨(R u127 Z3153 127),(R Z7641 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R (R Z5236 u32 32) u96 96),Z688,Z688⟩,⟨(R u26 Z1517 26),Z6256,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u38 Z2359 38),(R Z7149 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3420,(R Z7739 u118 118),Z3420,Z3420⟩⟩,⟨⟨Z887,Z5440,Z887,Z887⟩,⟨Z1835,(R Z6562 u118 118),Z1835,Z1835⟩,⟨(R u113 Z2536 113),Z7248,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4428 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1110,Z5788,Z1110,Z1110⟩,⟨Z2049,Z6971,Z2049,Z2049⟩,⟨(R u49 Z2926 49),(R Z7451 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4882 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,Z6112,Z1370,Z1370⟩,⟨Z2214,(R Z7063 u108 108),Z2214,Z2214⟩,⟨(R Z3226 u122 122),Z7663,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z712,Z5292,Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6330 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2387,Z7175,Z2387,Z2387⟩,⟨Z3505,(R Z7759 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z951,(R (R Z5600 u32 32) u96 96),Z951,Z951⟩,⟨(R Z1920 u102 102),(R Z6624 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),Z7272,(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z998,(R (R Z5715 u32 32) u96 96),Z998,Z998⟩,⟨(R u38 Z1942 38),Z6884,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2672,Z7334,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),Z4565,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1185 24),Z5850,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2113,Z6997,Z2113,Z2113⟩,⟨(R u127 Z3050 127),(R Z7586 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5127 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6172,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2300,Z7110,Z2300,Z2300⟩,⟨(R u127 Z3260 127),Z7693,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5365 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,Z6460,Z1765,Z1765⟩,⟨Z2467,Z7215,Z2467,Z2467⟩,⟨Z3632,(R Z7813 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1070,(R (R Z5744 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2009,Z6905,Z2009,Z2009⟩,⟨Z2806,(R Z7357 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4789 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1277,Z5890,Z1277,Z1277⟩,⟨(R u58 Z2144 58),(R Z7020 u118 118),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z7615 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z634 15),Z5183,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1494,(R Z6216 u108 108),Z1494,Z1494⟩,⟨Z2344,Z7128,Z2344,Z2344⟩,⟨(R u127 Z3298 127),(R Z7718 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5402,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1815,Z6534,Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z7232,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4270 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1087 24),Z5773,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2037,(R Z6929 u116 116),Z2037,Z2037⟩,⟨(R u24 Z2875 24),(R (R Z7395 u116 116) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z406,(R (R (R Z4854 u32 32) u72 72) u96 96),Z406,Z406⟩,⟨(R u26 Z1302 26),Z6080,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2183 u108 108) u122 122),Z7046,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3165 127),Z7646,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z693,(R (R Z5262 u32 32) u96 96),Z693,Z693⟩,⟨Z1534,Z6272,Z1534,Z1534⟩,⟨(R u38 Z2363 38),Z7154,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3458,Z7744,Z3458,Z3458⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5456 u32 32) u96 96),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1845,(R Z6582 u108 108),Z1845,Z1845⟩,⟨Z2541,(R Z7252 u108 108),Z2541,Z2541⟩,Z3730⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R (R Z4522 u32 32) u96 96),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5824,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2064,(R Z6977 u108 108),Z2064,Z2064⟩,⟨(R u113 Z2955 113),(R Z7471 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4887 u72 72),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1381,Z6126,Z1381,Z1381⟩,⟨(R Z2238 u108 108),(R Z7077 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3232 63),Z7669,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,Z5299,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6344 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2396 u102 102),Z7179,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3538,(R Z7764 u118 118),Z3538,Z3538⟩⟩,⟨⟨Z964,(R (R Z5605 u32 32) u96 96),Z964,Z964⟩,⟨(R u38 Z1926 38),Z6640,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2610 49),(R Z7276 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5730 u32 32) u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z1948 38),Z6890,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2707 49),Z7339,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z258,Z4685,Z258,Z258⟩,⟨(R u24 Z1192 24),Z5857,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2125,Z7002,Z2125,Z2125⟩,⟨(R u127 Z3061 127),Z7591,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z5142 u32 32) u96 96),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1468,Z6186,Z1468,Z1468⟩,⟨Z2316,Z7114,Z2316,Z2316⟩,⟨Z3264,Z7701,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5369 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,(R Z6476 u108 108),Z1783,Z1783⟩,⟨Z2478,Z7219,Z2478,Z2478⟩,⟨Z3639,(R Z7827 u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4018 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R (R Z5748 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2024,Z6909,Z2024,Z2024⟩,⟨(R u127 Z2837 127),(R Z7365 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4796 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1285 u90 90),Z6034,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u58 Z2148 58),(R (R Z7028 u108 108) u116 116),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7627 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z648 79),Z5192,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z6228 u118 118),Z1499,Z1499⟩,⟨Z2349,(R Z7132 u108 108),Z2349,Z2349⟩,⟨Z3319,(R Z7727 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5409,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1820,Z6542,Z1820,Z1820⟩,⟨(R u113 Z2528 113),(R Z7236 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4298,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1091 24),Z5777,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2041 38),Z6939,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7424,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4858 u32 32) u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z6090 u116 116),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨(R Z2187 u122 122),(R Z7050 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u58 Z3194 58),(R Z7650 u118 118),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z703,(R (R Z5266 u32 32) u96 96),Z703,Z703⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6284 u116 116),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u38 Z2368 38),Z7159,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3488,(R Z7749 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5460 u32 32) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6596 u118 118),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2545 49),Z7258,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3739⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R (R Z4530 u32 32) u96 96),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1129,Z5833,Z1129,Z1129⟩,⟨(R (R Z2079 u72 72) u102 102),Z6982,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u58 Z2977 58),Z7567,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z492,(R Z4898 u72 72),Z492,Z492⟩,⟨Z1390,Z6136,Z1390,Z1390⟩,⟨Z2244,Z7097,Z2244,Z2244⟩,⟨(R u127 Z3248 127),(R Z7676 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z720,Z5307,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6412,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2400 u102 102),(R Z7183 u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3572,(R Z7779 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z969,(R (R Z5653 u32 32) u96 96),Z969,Z969⟩,⟨(R u38 Z1930 38),(R Z6664 u116 116),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2635 113),(R (R Z7284 u108 108) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1048,(R (R Z5734 u32 32) u96 96),Z1048,Z1048⟩,⟨Z1989,Z6894,Z1989,Z1989⟩,⟨(R u113 Z2743 113),Z7346,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z268,Z4716,Z268,Z268⟩,⟨(R u24 Z1201 24),Z5864,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2133,Z7009,Z2133,Z2133⟩,⟨Z3071,(R Z7595 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5147 u32 32) u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1479,Z6196,Z1479,Z1479⟩,⟨Z2327,Z7119,Z2327,Z2327⟩,⟨(R u63 Z3269 63),(R Z7707 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),Z5374,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,Z6496,Z1796,Z1796⟩,⟨(R Z2501 u108 108),Z7223,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3647,(R (R Z7835 u108 108) u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4148 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1079 24),(R (R Z5752 u32 32) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2029,Z6913,Z2029,Z2029⟩,⟨(R u127 Z2847 127),(R Z7375 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4811 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1291 26),Z6044,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u58 Z2153 58),(R (R Z7034 u116 116) u118 118),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u63 Z3136 63),Z7636,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5216,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 Z1507 26),Z6246,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u38 Z2353 38),(R Z7140 u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3378,Z7734,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5415,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1826,Z6554,Z1826,Z1826⟩,⟨(R u113 Z2532 113),(R Z7243 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3699⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4327 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,Z5783,Z1095,Z1095⟩,⟨(R u38 Z2045 38),Z6961,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7442 u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4877 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1363,Z6104,Z1363,Z1363⟩,⟨Z2197,Z7057,Z2197,Z2197⟩,⟨Z3213,(R Z7657 u116 116),Z3213,Z3213⟩⟩,⟨⟨Z707,Z5273,Z707,Z707⟩,⟨(R (R Z1552 u90 90) u96 96),Z6304,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2380,(R (R Z7165 u108 108) u118 118),Z2380,Z2380⟩,⟨Z3495,(R Z7754 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z940,Z5486,Z940,Z940⟩,⟨Z1911,(R Z6612 u108 108),Z1911,Z1911⟩,⟨(R u58 (R u49 Z2549 49) 58),Z7265,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4538 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,Z5837,Z1168,Z1168⟩,⟨Z2083,(R Z6987 u108 108),Z2083,Z2083⟩,⟨(R u58 Z2986 58),(R Z7576 u118 118),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4902 u72 72),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1396 26),Z6148,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2250,Z7101,Z2250,Z2250⟩,⟨(R u127 Z3252 127),(R Z7682 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5311,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1723 38),Z6434,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7189,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3579,Z7797,Z3579,Z3579⟩⟩,⟨⟨Z974,(R (R Z5659 u32 32) u96 96),Z974,Z974⟩,⟨(R u38 Z1934 38),(R (R Z6678 u108 108) u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2664,(R (R Z7290 u116 116) u118 118),Z2664,Z2664⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z983 24),(R (R Z5711 u32 32) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1939 38),(R Z6696 u118 118),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2669,Z7325,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4548 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z5847,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2108,Z6993,Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z7583 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5091 u32 32) u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1429,(R Z6162 u118 118),Z1429,Z1429⟩,⟨Z2263,Z7107,Z2263,Z2263⟩,⟨(R u127 Z3257 127),Z7690,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5341 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),Z6450,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7197 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3596,(R Z7808 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1058,(R (R Z5740 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2004,Z6901,Z2004,Z2004⟩,⟨Z2768,Z7354,Z2768,Z2768⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4781 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u26 Z1236 26),Z5870,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u58 Z2139 58),(R Z7017 u108 108),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨Z3088,Z7612,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z619 15),Z5156,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1491,Z6210,Z1491,Z1491⟩,⟨Z2339,Z7124,Z2339,Z2339⟩,⟨(R u127 Z3293 127),Z7714,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z760 15),Z5393,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,Z6520,Z1812,Z1812⟩,⟨(R u49 Z2509 49),Z7229,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4210 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1084,Z5770,Z1084,Z1084⟩,⟨(R u38 Z2034 38),Z6923,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2859,(R (R Z7390 u108 108) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u24 Z363 24),(R (R (R Z4851 u32 32) u72 72) u96 96),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u58 (R u26 Z1297 26) 58),Z6064,(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2169,Z7043,Z2169,Z2169⟩,⟨(R u127 Z3154 127),Z7643,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,(R (R Z5247 u32 32) u96 96),Z689,Z689⟩,⟨(R u26 Z1518 26),Z6260,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2360,(R Z7150 u118 118),Z2360,Z2360⟩,⟨Z3451,Z7741,Z3451,Z3451⟩⟩,⟨⟨Z902,(R (R Z5443 u32 32) u96 96),Z902,Z902⟩,⟨Z1839,(R Z6564 u118 118),Z1839,Z1839⟩,⟨(R u113 Z2537 113),Z7249,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4470 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1119,Z5819,Z1119,Z1119⟩,⟨Z2050,Z6972,Z2050,Z2050⟩,⟨(R u49 Z2932 49),Z7461,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,(R Z4883 u72 72),Z455,Z455⟩,⟨Z1371,Z6118,Z1371,Z1371⟩,⟨Z2235,(R Z7065 u116 116),Z2235,Z2235⟩,⟨(R Z3227 u118 118),(R Z7664 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z713,Z5294,Z713,Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6332 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2390,Z7176,Z2390,Z2390⟩,⟨Z3517,(R (R Z7760 u108 108) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z952,(R (R Z5601 u32 32) u96 96),Z952,Z952⟩,⟨(R Z1922 u102 102),Z6632,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2594,(R Z7273 u108 108),Z2594,Z2594⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3842,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R (R Z5716 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u38 Z1943 38),Z6885,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2673,Z7335,Z2673,Z2673⟩⟩,⟨⟨Z244,Z4634,Z244,Z244⟩,⟨(R u24 Z1186 24),Z5852,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2116,(R Z6998 u116 116),Z2116,Z2116⟩,⟨(R u127 Z3051 127),Z7588,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5138 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,Z6174,Z1447,Z1447⟩,⟨Z2303,Z7111,Z2303,Z2303⟩,⟨(R u127 Z3261 127),(R Z7694 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5366 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1770,Z6464,Z1770,Z1770⟩,⟨Z2475,Z7216,Z2475,Z2475⟩,⟨Z3633,(R (R Z7815 u116 116) u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z1071,(R (R Z5745 u32 32) u96 96),Z1071,Z1071⟩,⟨Z2010,Z6906,Z2010,Z2010⟩,⟨(R u63 Z2814 63),(R Z7359 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,(R Z4791 u72 72),Z300,Z300⟩,⟨Z1280,Z5914,Z1280,Z1280⟩,⟨Z2145,(R Z7024 u116 116),Z2145,Z2145⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7616 u118 118),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z5186,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1495,Z6220,Z1495,Z1495⟩,⟨Z2345,Z7129,Z2345,Z2345⟩,⟨(R Z3316 u96 96),(R Z7723 u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z788 79),Z5404,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1817,Z6536,Z1817,Z1817⟩,⟨(R u113 Z2525 113),(R Z7233 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4272 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1088 24),Z5774,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2038,(R Z6930 u118 118),Z2038,Z2038⟩,⟨(R u24 Z2878 24),Z7413,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4855 u32 32) u72 72) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z6082 u108 108),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨(R Z2184 u108 108),Z7047,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7647 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R (R Z5263 u32 32) u96 96),Z694,Z694⟩,⟨Z1535,(R Z6276 u108 108),Z1535,Z1535⟩,⟨Z2364,(R Z7155 u116 116),Z2364,Z2364⟩,⟨Z3460,(R Z7745 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z912 u90 90),(R (R Z5457 u32 32) u96 96),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u68 Z1848 68),(R Z6584 u108 108),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2542 49),Z7253,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R Z4524 u32 32) u96 96),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5825,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2073,Z6978,Z2073,Z2073⟩,⟨(R u113 Z2956 113),(R Z7472 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4890 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1382,Z6128,Z1382,Z1382⟩,⟨(R Z2240 u108 108),(R Z7079 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3234 63),(R Z7670 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,Z5300,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6404,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2397,Z7180,Z2397,Z2397⟩,⟨Z3546,(R (R Z7766 u116 116) u118 118),Z3546,Z3546⟩⟩,⟨⟨Z965,(R (R Z5606 u32 32) u96 96),Z965,Z965⟩,⟨(R u38 Z1927 38),(R Z6644 u116 116),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2632 113),(R Z7278 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5731 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1977,Z6891,Z1977,Z1977⟩,⟨(R u49 Z2719 49),(R Z7340 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4696,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u24 Z1194 24),Z5858,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2128,(R Z7004 u108 108),Z2128,Z2128⟩,⟨(R u127 Z3062 127),(R Z7592 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5144 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1470,Z6188,Z1470,Z1470⟩,⟨Z2318,(R Z7115 u116 116),Z2318,Z2318⟩,⟨(R u63 Z3265 63),(R Z7702 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5370 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,Z6480,Z1786,Z1786⟩,⟨Z2479,Z7220,Z2479,Z2479⟩,⟨Z3641,(R Z7828 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4034 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5749 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2025,Z6910,Z2025,Z2025⟩,⟨(R u127 Z2840 127),(R Z7367 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4802 u32 32) u72 72) u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1286 u90 90),Z6036,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u58 Z2150 58),(R (R Z7029 u108 108) u118 118),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7630 u116 116) u118 118),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5197 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,Z6236,Z1500,Z1500⟩,⟨(R u38 Z2350 38),Z7133,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3320,(R Z7728 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5410,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,Z6544,Z1821,Z1821⟩,⟨(R u113 Z2529 113),Z7238,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4300,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1092 24),Z5778,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2042 38),(R Z6944 u118 118),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7429 u108 108),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4864 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z6092 u116 116),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z7051 u118 118),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u58 Z3195 58),Z7652,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z704,(R (R Z5267 u32 32) u96 96),Z704,Z704⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6286 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2375,(R Z7160 u116 116),Z2375,Z2375⟩,⟨Z3489,Z7750,Z3489,Z3489⟩⟩,⟨⟨Z917,(R (R Z5461 u32 32) u96 96),Z917,Z917⟩,⟨Z1871,Z6604,Z1871,Z1871⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z7260 u108 108),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,Z3741⟩⟩,⟨⟨⟨Z194,(R (R Z4532 u32 32) u96 96),Z194,Z194⟩,⟨(R u24 Z1130 24),Z5834,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6983,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u58 (R u26 Z2978 26) 58),Z7568,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4899 u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1392,Z6140,Z1392,Z1392⟩,⟨Z2245,Z7098,Z2245,Z2245⟩,⟨(R u127 Z3249 127),(R Z7678 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z722,Z5308,Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6414,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,Z7184,Z2401,Z2401⟩,⟨Z3574,(R Z7780 u118 118),Z3574,Z3574⟩⟩,⟨⟨Z970,(R (R Z5655 u32 32) u96 96),Z970,Z970⟩,⟨(R u38 Z1931 38),(R Z6668 u118 118),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2636 113),(R (R Z7285 u108 108) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1051,(R (R Z5735 u32 32) u96 96),Z1051,Z1051⟩,⟨Z1990,Z6895,Z1990,Z1990⟩,⟨(R u113 Z2744 113),(R Z7348 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z281,(R Z4753 u72 72),Z281,Z281⟩,⟨(R (R u24 Z1204 24) u32 32),Z5865,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2134,(R Z7011 u108 108),Z2134,Z2134⟩,⟨Z3081,Z7598,Z3081,Z3081⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z5151,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1480,Z6200,Z1480,Z1480⟩,⟨Z2328,Z7120,Z2328,Z2328⟩,⟨(R u63 Z3270 63),Z7708,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),Z5376,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1797,Z6500,Z1797,Z1797⟩,⟨(R Z2502 u108 108),(R Z7224 u116 116),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3649,(R (R Z7840 u116 116) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4152,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u24 Z1080 24),Z5762,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2030,(R Z6914 u116 116),Z2030,Z2030⟩,⟨(R u127 Z2849 127),(R Z7378 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4812 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u58 (R u26 Z1292 26) 58),Z6054,(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R u58 Z2155 58),Z7037,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u63 Z3140 63),(R Z7638 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5218,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,Z6248,Z1508,Z1508⟩,⟨(R u38 Z2356 38),(R Z7142 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3395,(R Z7736 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5416,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1829,Z6556,Z1829,Z1829⟩,⟨(R u113 Z2533 113),Z7244,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4328 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1096,Z5784,Z1096,Z1096⟩,⟨(R u38 Z2046 38),Z6967,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2912,Z7445,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),(R Z4879 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,Z6106,Z1364,Z1364⟩,⟨Z2198,Z7058,Z2198,Z2198⟩,⟨Z3219,(R Z7658 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z708,Z5274,Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6308,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2381,(R Z7167 u116 116),Z2381,Z2381⟩,⟨Z3496,Z7755,Z3496,Z3496⟩⟩,⟨⟨Z948,Z5503,Z948,Z948⟩,⟨Z1912,Z6616,Z1912,Z1912⟩,⟨(R u58 (R u49 Z2550 49) 58),Z7268,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4540 u32 32) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,Z5839,Z1171,Z1171⟩,⟨Z2084,Z6988,Z2084,Z2084⟩,⟨Z3018,Z7578,Z3018,Z3018⟩⟩,⟨⟨Z512,(R (R Z5062 u32 32) u96 96),Z512,Z512⟩,⟨(R u26 Z1398 26),(R Z6150 u108 108),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2253,(R Z7102 u108 108),Z2253,Z2253⟩,⟨(R u127 Z3253 127),(R Z7683 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5312,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1736,Z6436,Z1736,Z1736⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7190,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3589,(R Z7798 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u24 Z975 24),(R (R Z5660 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u38 Z1935 38),(R (R Z6680 u108 108) u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2665,Z7297,Z2665,Z2665⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z985,(R (R Z5713 u32 32) u96 96),Z985,Z985⟩,⟨(R u38 Z1940 38),(R (R Z6702 u116 116) u118 118),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2670,Z7332,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4550 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,Z5848,Z1181,Z1181⟩,⟨Z2110,Z6994,Z2110,Z2110⟩,⟨(R u127 Z3045 127),Z7584,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5099,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1430 76),(R Z6164 u118 118),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2266 u12 12),Z7108,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3258 127),Z7691,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5352 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1762,Z6452,Z1762,Z1762⟩,⟨Z2454,(R Z7199 u116 116),Z2454,Z2454⟩,⟨Z3613,(R (R Z7810 u108 108) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R (R Z5741 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2006,Z6902,Z2006,Z2006⟩,⟨(R u38 Z2773 38),Z7355,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4782 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1273,Z5871,Z1273,Z1273⟩,⟨Z2140,Z7018,Z2140,Z2140⟩,⟨Z3091,(R Z7613 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z621 15),Z5170,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1492,Z6212,Z1492,Z1492⟩,⟨Z2342,(R Z7125 u116 116),Z2342,Z2342⟩,⟨(R u127 Z3295 127),(R Z7715 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z762 15),Z5394,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,(R Z6522 u116 116),Z1813,Z1813⟩,⟨(R u49 Z2514 49),Z7230,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4212 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1085,Z5771,Z1085,Z1085⟩,⟨Z2035,Z6925,Z2035,Z2035⟩,⟨Z2871,(R Z7392 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4852 u32 32) u72 72) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z6068,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2171,Z7044,Z2171,Z2171⟩,⟨(R u127 Z3162 127),Z7644,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,(R (R Z5258 u32 32) u96 96),Z690,Z690⟩,⟨(R u26 Z1519 26),Z6264,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2361,Z7152,Z2361,Z2361⟩,⟨Z3452,Z7742,Z3452,Z3452⟩⟩,⟨⟨Z903,Z5451,Z903,Z903⟩,⟨(R Z1843 u4 4),Z6572,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2538 113),Z7250,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R (R Z4472 u32 32) u96 96),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R Z1123 u88 88),Z5820,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2061,Z6974,Z2061,Z2061⟩,⟨(R u113 Z2952 113),(R Z7466 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z459,(R Z4885 u72 72),Z459,Z459⟩,⟨Z1375,Z6120,Z1375,Z1375⟩,⟨(R Z2236 u108 108),(R Z7066 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z7665 u118 118),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z714,Z5295,Z714,Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6336,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2393,Z7177,Z2393,Z2393⟩,⟨Z3519,(R (R Z7761 u108 108) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z960,(R (R Z5602 u32 32) u96 96),Z960,Z960⟩,⟨Z1923,(R Z6634 u108 108),Z1923,Z1923⟩,⟨(R u49 Z2597 49),Z7274,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3847,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z5725 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z1944 38),Z6888,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2700,Z7336,Z2700,Z2700⟩⟩,⟨⟨Z247,Z4638,Z247,Z247⟩,⟨(R u24 Z1188 24),Z5853,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2121,(R Z6999 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z7589,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5140 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,Z6182,Z1452,Z1452⟩,⟨Z2304,Z7112,Z2304,Z2304⟩,⟨(R u127 Z3262 127),(R Z7695 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5367 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1771,Z6472,Z1771,Z1771⟩,⟨Z2476,Z7217,Z2476,Z2476⟩,⟨Z3635,(R (R Z7824 u108 108) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4006 u32 32) u72 72) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1072,(R (R Z5746 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2013,Z6907,Z2013,Z2013⟩,⟨(R u63 Z2826 63),(R Z7360 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4793 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),Z6030,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u58 Z2146 58),(R Z7025 u118 118),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7619,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z5188,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1496,(R Z6222 u116 116),Z1496,Z1496⟩,⟨Z2347,Z7130,Z2347,Z2347⟩,⟨Z3317,(R (R Z7724 u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5405,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1818,Z6538,Z1818,Z1818⟩,⟨(R u113 Z2526 113),Z7234,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3682⟩⟩,⟨⟨⟨Z88,Z4274,Z88,Z88⟩,⟨(R u24 Z1089 24),Z5775,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2039,Z6935,Z2039,Z2039⟩,⟨Z2880,Z7416,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4856 u32 32) u72 72) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z6084 u108 108),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7048 u108 108),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3175,Z7648,Z3175,Z3175⟩⟩,⟨⟨Z695,(R (R Z5264 u32 32) u96 96),Z695,Z695⟩,⟨Z1536,Z6278,Z1536,Z1536⟩,⟨(R u38 Z2365 38),(R Z7156 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3465,(R Z7746 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z913,(R (R Z5458 u32 32) u96 96),Z913,Z913⟩,⟨(R u68 Z1851 68),Z6588,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z7254 u116 116),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z183 68),(R (R Z4526 u32 32) u96 96),(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R Z1127 u118 118),Z5826,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2077 u102 102),(R Z6979 u116 116),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z7481 u108 108) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4891 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1388,Z6130,Z1388,Z1388⟩,⟨Z2241,Z7095,Z2241,Z2241⟩,⟨(R u63 Z3238 63),(R Z7671 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,Z5301,Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6408,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2398 u102 102),Z7181,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3547,Z7769,Z3547,Z3547⟩⟩,⟨⟨Z966,(R (R Z5607 u32 32) u96 96),Z966,Z966⟩,⟨(R u38 Z1928 38),(R Z6648 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2633 113),(R Z7280 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,(R (R Z5732 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1978,Z6892,Z1978,Z1978⟩,⟨(R u113 Z2738 113),(R Z7341 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z263 38),Z4704,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u24 Z1195 24),Z5859,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2130,(R Z7006 u116 116),Z2130,Z2130⟩,⟨(R u127 Z3063 127),Z7593,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z5145 u32 32) u96 96),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1471,Z6192,Z1471,Z1471⟩,⟨Z2319,(R Z7116 u118 118),Z2319,Z2319⟩,⟨(R u63 Z3266 63),(R Z7703 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5371 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1788,(R Z6486 u118 118),Z1788,Z1788⟩,⟨Z2494,Z7221,Z2494,Z2494⟩,⟨Z3642,(R (R Z7830 u116 116) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4038 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1077 24),(R (R Z5750 u32 32) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2027,Z6911,Z2027,Z2027⟩,⟨(R u127 Z2841 127),Z7370,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4807 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z6038,Z1287,Z1287⟩,⟨Z2151,(R Z7031 u116 116),Z2151,Z2151⟩,⟨(R u63 Z3127 63),Z7633,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5205,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1505 26),Z6242,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2351,(R Z7134 u116 116),Z2351,Z2351⟩,⟨Z3324,(R (R Z7730 u116 116) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5412,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1823,Z6548,Z1823,Z1823⟩,⟨(R u113 Z2530 113),Z7240,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4303,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z5779,Z1093,Z1093⟩,⟨(R u38 Z2043 38),Z6959,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7432 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4865 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R Z6096 u118 118),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2189,Z7053,Z2189,Z2189⟩,⟨(R u58 Z3196 58),Z7653,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z705,Z5270,Z705,Z705⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6288 u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2377,(R Z7163 u108 108),Z2377,Z2377⟩,⟨Z3491,(R Z7751 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z922,(R (R Z5462 u32 32) u96 96),Z922,Z922⟩,⟨(R u38 Z1873 38),Z6608,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2547 49),(R Z7262 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4534 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1155,Z5835,Z1155,Z1155⟩,⟨(R Z2081 u72 72),Z6984,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u58 (R u26 Z2981 26) 58),Z7571,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4900 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1393,Z6144,Z1393,Z1393⟩,⟨Z2247,Z7099,Z2247,Z2247⟩,⟨(R u127 Z3250 127),(R (R Z7679 u108 108) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z723,Z5309,Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6416,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7185 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3575,(R (R Z7788 u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z5656 u32 32) u96 96),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1932 38),(R Z6674 u108 108),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2645 u116 116),(R Z7287 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1052,(R (R Z5736 u32 32) u96 96),Z1052,Z1052⟩,⟨Z1999,(R Z6896 u108 108),Z1999,Z1999⟩,⟨(R u113 Z2745 113),(R Z7350 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z290,(R (R (R Z4757 u32 32) u72 72) u96 96),Z290,Z290⟩,⟨(R u24 Z1205 24),Z5867,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2135,Z7012,Z2135,Z2135⟩,⟨(R u58 Z3085 58),Z7601,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z5152,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1481,Z6202,Z1481,Z1481⟩,⟨Z2329,Z7121,Z2329,Z2329⟩,⟨(R u63 Z3272 63),(R Z7709 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z755 79),Z5378,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1798,Z6512,Z1798,Z1798⟩,⟨(R Z2503 u108 108),(R Z7225 u118 118),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3652,(R (R Z7844 u108 108) u118 118),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4160,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1081,Z5764,Z1081,Z1081⟩,⟨(R u38 Z2031 38),(R Z6915 u118 118),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2850 127),(R Z7380 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4827 u32 32) u72 72) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1294 26),Z6056,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u58 Z2156 58),Z7040,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3151 127),Z7639,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z5219,Z669,Z669⟩,⟨Z1509,Z6250,Z1509,Z1509⟩,⟨(R u38 Z2357 38),Z7145,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3399,Z7737,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5417,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1830,(R Z6558 u116 116),Z1830,Z1830⟩,⟨(R u113 Z2534 113),(R Z7245 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4358,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,Z5785,Z1107,Z1107⟩,⟨Z2047,(R Z6968 u116 116),Z2047,Z2047⟩,⟨(R u58 (R u49 Z2920 49) 58),Z7446,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4880 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1367,Z6108,Z1367,Z1367⟩,⟨Z2210,Z7059,Z2210,Z2210⟩,⟨(R (R Z3224 u118 118) u122 122),Z7660,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z710,Z5275,Z710,Z710⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6310,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,(R Z7168 u118 118),Z2384,Z2384⟩,⟨Z3498,(R Z7756 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z949,Z5507,Z949,Z949⟩,⟨(R Z1918 u102 102),(R Z6618 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2551 49),(R Z7269 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4542 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z5841,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2096,(R Z6989 u116 116),Z2096,Z2096⟩,⟨(R u63 Z3024 63),Z7579,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z5070,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R Z6152 u108 108),Z1403,Z1403⟩,⟨Z2254,Z7103,Z2254,Z2254⟩,⟨(R u127 Z3254 127),(R (R Z7685 u116 116) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5314,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1752,(R Z6438 u116 116),Z1752,Z1752⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7191,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3591,Z7799,Z3591,Z3591⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z5661 u32 32) u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z1936 38),(R (R Z6682 u108 108) u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2666,(R Z7302 u108 108),Z2666,Z2666⟩,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30834 ok30834)
