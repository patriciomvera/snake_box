import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s23705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877535123947578) (lf 57349) (lf 57349)) (node (lf 8633913991695749628042) (lf 981870487116922908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057755) (lf 860288693830090772) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 97864319909936) (lf 3285391) (lf 3285391))) (node (node (lf 9731940491) (lf 79171279847440) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651925158) (lf 138549740404832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564517) (lf 12818743344) (lf 7852564517) (lf 7852564517)) (node (lf 3326269) (lf 8707809069770579001418) (lf 3326269) (lf 3326269))) (node (node (lf 1677910035) (lf 864776894657298456) (lf 1677910035) (lf 1677910035)) (node (lf 680003) (lf 963872580610654266) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 81367081844744) (lf 16040714415) (lf 16040714415)) (lf 3277173)) (node (node (lf 1269903) (lf 1080980466318344216) (lf 1269903) (lf 1269903)) (node (lf 8929188018558074372242) (lf 1080977167783559246) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846250171) (lf 81367887282196) (lf 16846250171) (lf 16846250171)) (lf 878301993364799516))) (node (node (node (lf 1597579) (lf 1080969474624847936) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 837769597523804214) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718556701) (lf 105014769303588) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178773) (lf 990902974870536240) (lf 3178773) (lf 3178773))) (node (node (lf 11745239183) (lf 1080956279210246160) (lf 11745239183) (lf 11745239183)) (node (lf 16711688377) (lf 864786792409727022) (lf 16711688377) (lf 16711688377)) (node (lf 2040037) (lf 4698136636) (lf 2040037) (lf 2040037)) (lf 3293511)) (node (node (lf 84626873552489231146975240) (lf 119858042454040) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 99740291233317385855918146) (lf 9298276008120105762874) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852679219) (lf 97864319909896) (lf 7852679219) (lf 7852679219)) (lf 3539327)) (node (node (lf 4362346513) (lf 864783497901375516) (lf 4362346513) (lf 4362346513)) (node (lf 7852433429) (lf 9150666042126304673878) (lf 7852433429) (lf 7852433429)) (node (lf 1153060609606910172) (lf 1062930883168141332) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 107214867333178))) (node (node (node (lf 2617319431) (lf 116561319559252) (lf 2617319431) (lf 2617319431)) (node (lf 12550856883) (lf 927847087629516864) (lf 12550856883) (lf 12550856883)) (node (lf 778319) (lf 115455096930340) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 990893079265837112) (lf 3178789) (lf 3178789))) (node (node (lf 10805715085) (lf 8855274904083629555728) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998078634) (lf 1116988373153349678) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16846266603) (lf 122610311200836) (lf 16846266603) (lf 16846266603)) (lf 3391835)) (node (node (lf 1286173) (lf 100060658843672) (lf 1286173) (lf 1286173)) (node (lf 51132458639373) (lf 8855401031261475225664) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147479) (lf 945832893064970252) (lf 8121147479) (lf 8121147479)) (lf 1116999919636250640)) (node (node (lf 1315106069256880132) (lf 819740899189112860) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5839052823) (lf 122607492284424) (lf 5839052823) (lf 5839052823)) (node (lf 2105535) (lf 129749620228132) (lf 2105535) (lf 2105535)) (lf 864786796906020910))) (node (node (node (lf 5033517067) (lf 136352529055840) (lf 5033517067) (lf 5033517067)) (node (lf 30239992635415) (lf 963886879764824148) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876131) (lf 105014769516586) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 990902974870536252) (lf 3162419) (lf 3162419))) (node (node (lf 14161436819) (lf 954842292282884112) (lf 14161436819) (lf 14161436819)) (node (lf 1564847) (lf 1135007169977614390) (lf 1564847) (lf 1564847)) (node (lf 16980484331) (lf 1004423676739420234) (lf 16980484331) (lf 16980484331)) (lf 3539297)) (node (node (lf 121506572181645) (lf 981890277923356696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1974417) (lf 117654187327564) (lf 1974417) (lf 1974417)) (node (lf 8121147449) (lf 76970512121868) (lf 8121147449) (lf 8121147449)) (lf 116561319460888)) (node (node (lf 8486322021408760414342) (lf 954848888547278876) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1549291054145634328) (lf 12818743304) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8658034785) (lf 7785201700) (lf 8658034785) (lf 8658034785)) (lf 837769597188259894)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080966176089964602) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15839084684) (lf 1116978477548699676) (lf 15839084684) (lf 15839084684)) (node (lf 51133398294557) (lf 81370236354580) (lf 51133398294557) (lf 51133398294557)) (node (lf 3383707) (lf 909828284765110320) (lf 3383707) (lf 3383707))) (node (node (lf 10537246853) (lf 756690508969115664) (lf 10537246853) (lf 10537246853)) (node (lf 1515577) (lf 7084369475098456277038) (lf 1515577) (lf 1515577)) (node (lf 1958119) (lf 122607492431922) (lf 1958119) (lf 1958119)) (lf 3440961)) (node (node (lf 3691175955) (lf 85768349646872) (lf 3691175955) (lf 3691175955)) (node (lf 11953868503918561476612) (lf 1135009369000869946) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13577380161132323242032) (lf 1062930883167813640) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3449251)) (node (node (lf 1564823) (lf 1080981565829988376) (lf 1564823) (lf 1564823)) (node (lf 6241820755) (lf 9150548947436481200212) (lf 6241820755) (lf 6241820755)) (node (lf 68727732084797) (lf 765693308298412052) (lf 68727732084797) (lf 68727732084797)) (lf 89620667269148))) (node (node (node (lf 1409359877) (lf 1135014321366990912) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664260750) (lf 100066833203254) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 139103053766869) (lf 122607492284452) (lf 139103053766869) (lf 139103053766869)) (node (lf 3424537) (lf 129750157590576) (lf 3424537) (lf 3424537))) (node (node (lf 11745222791) (lf 783705505100316688) (lf 11745222791) (lf 11745222791)) (node (lf 33539064487979) (lf 1080959575597350958) (lf 33539064487979) (lf 33539064487979)) (node (lf 16712081577) (lf 12818366532) (lf 16712081577) (lf 16712081577)) (lf 3359055)) (node (node (lf 3959644179) (lf 138549740404760) (lf 3959644179) (lf 3959644179)) (node (lf 129207314768011) (lf 105559559340096) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315731) (lf 4563894280) (lf 16846315731) (lf 16846315731)) (lf 92369916657680)) (node (node (lf 12953329821) (lf 981877088213221404) (lf 12953329821) (lf 12953329821)) (node (lf 121510330785941) (lf 1117024657037197408) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105000063196) (lf 81371645640724) (lf 139105000063196) (lf 139105000063196)) (lf 117660831776854))) (node (node (node (lf 11208417415) (lf 117658683703382) (lf 11208417415) (lf 11208417415)) (node (lf 16308986035) (lf 1116998271979421760) (lf 16308986035) (lf 16308986035)) (node (lf 12987084341976450695200) (lf 122610311200804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309861) (lf 8117477220718175928376) (lf 3309861) (lf 3309861))) (node (node (lf 5570207763) (lf 7896071233846752313360) (lf 5570207763) (lf 5570207763)) (node (lf 35738222026781) (lf 9298276001523035996206) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040943787) (lf 12818743364) (lf 16040943787) (lf 16040943787)) (lf 3539291)) (node (node (lf 51131384569869) (lf 1080963973643681816) (lf 51131384569869) (lf 51131384569869)) (node (lf 1695823) (lf 1116998268757999680) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 76970377740300) (lf 7986667575) (lf 7986667575)) (lf 95668450738200)) (node (node (lf 56628540203047) (lf 7822257242551085383708) (lf 56628540203047) (lf 56628540203047)) (node (lf 135254830145686) (lf 12818350088) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056383) (lf 101159633616932) (lf 2056383) (lf 2056383)) (lf 954858789453594670))) (node (node (node (lf 13624254603) (lf 1135039060579942512) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855654) (lf 1117009267095699540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892515) (lf 105015306240048) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 129749620408388) (lf 3359031) (lf 3359031))) (node (node (lf 15944596496389) (lf 8855401004873196158992) (lf 15944596496389) (lf 15944596496389)) (node (lf 96718788228421268288241696) (lf 9150539923744552026166) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135039063399416036) (lf 990907379560972370) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178861)) (node (node (lf 990878240020267148) (lf 1135012667535654936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102158438002440724053245970) (lf 1117012562409111628) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140754200477880) (lf 1062926485121695756) (lf 140754200477880) (lf 140754200477880)) (lf 10939531288)) (node (node (lf 1400875) (lf 1080949679992700956) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357895706) (lf 76972189581324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657838145) (lf 801731996492890150) (lf 8657838145) (lf 8657838145)) (lf 100066497495094)))) (node (node (node (node (lf 1335429) (lf 105558217089088) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 9298275991627431346204) (lf 1433647) (lf 1433647)) (node (lf 53332555767885) (lf 1004413777510744084) (lf 53332555767885) (lf 53332555767885)) (node (lf 3326217) (lf 4563894320) (lf 3326217) (lf 3326217))) (node (node (lf 1140973575) (lf 702640713149677584) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023577) (lf 837765193303277614) (lf 66524816023577) (lf 66524816023577)) (node (lf 16577781927) (lf 101161445654584) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 12282159239) (lf 95668786282520) (lf 12282159239) (lf 12282159239)) (node (lf 47834057990151) (lf 9298113878533520130106) (lf 47834057990151) (lf 47834057990151)) (node (lf 1657395039200706608) (lf 4026826760) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3416479)) (node (node (lf 1318945) (lf 1135026961187029016) (lf 1318945) (lf 1318945)) (node (lf 64327135158341) (lf 1117009263874277460) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366077) (lf 828743699323617300) (lf 68727329366077) (lf 68727329366077)) (lf 107212853477404))) (node (node (node (lf 2483134469) (lf 136347495530563) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446959) (lf 864793394311331898) (lf 62126769446959) (lf 62126769446959)) (node (lf 138553297944788) (lf 14965768228) (lf 138553297944788) (lf 138553297944788)) (node (lf 3440925) (lf 990889782341763122) (lf 3440925) (lf 3440925))) (node (node (lf 26939175854093) (lf 8855220860888101011472) (lf 26939175854093) (lf 26939175854093)) (node (lf 94902964506261946789871642) (lf 8855392014166615818286) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925227) (lf 111057050353732) (lf 1925227) (lf 1925227)) (lf 3539279)) (node (node (lf 12550643867) (lf 95662612267032) (lf 12550643867) (lf 12550643867)) (node (lf 1053962173196812426) (lf 927847082797678656) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867093) (lf 7785185288) (lf 68727597867093) (lf 68727597867093)) (lf 878304191582781456)) (node (node (lf 319523) (lf 1134999475544096796) (lf 319523) (lf 319523)) (node (lf 14295908500) (lf 105013292728328) (lf 14295908500) (lf 14295908500)) (node (lf 1007735) (lf 990873289667346452) (lf 1007735) (lf 1007735)) (lf 131952670957680))) (node (node (node (lf 1188959098322862084) (lf 1117010368419266646) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416606357) (lf 119858042454092) (lf 12416606357) (lf 12416606357)) (node (lf 942183) (lf 7785406500) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 4698177596) (lf 3162411) (lf 3162411))) (node (node (lf 10134659219) (lf 927820693310636048) (lf 10134659219) (lf 10134659219)) (node (lf 1423205656265465884) (lf 7600923349557583544374) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 9224444023324234301610) (lf 122609103093830) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342685)) (node (node (lf 85837127663781805736280076) (lf 954865381221548056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12322920488879339945998) (lf 9298276011418640646208) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130743) (lf 801717707270930444) (lf 16712130743) (lf 16712130743)) (lf 107214866432024)) (node (node (lf 127005338443943) (lf 9297996768450533867548) (lf 127005338443943) (lf 127005338443943)) (node (lf 8120967255) (lf 111057050353672) (lf 8120967255) (lf 8120967255)) (node (lf 1958111) (lf 4563894308) (lf 1958111) (lf 1958111)) (lf 107214061436974))) (node (node (node (lf 13624369291) (lf 783705503086870544) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 1117010366607327318) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990851) (lf 12818350128) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 1062960569982206020) (lf 3506487) (lf 3506487))) (node (node (lf 10182981046450943836164) (lf 1116971880478933008) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140750441922744) (lf 1135007169977778230) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449927727) (lf 122609640308818) (lf 7449927727) (lf 7449927727)) (lf 3375473)) (node (node (lf 221199) (lf 119852807847960) (lf 221199) (lf 221199)) (node (lf 118211795902611) (lf 138546787385420) (lf 118211795902611) (lf 118211795902611)) (node (lf 8255135803) (lf 8117477196528920117260) (lf 8255135803) (lf 8255135803)) (lf 136350381572120)) (node (node (lf 12550791339) (lf 8043735265026314502172) (lf 12550791339) (lf 12550791339)) (node (lf 9224371956933029675210) (lf 122604942295052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018097) (lf 801731997163995174) (lf 17249018097) (lf 17249018097)) (lf 1116992774085738550)))) (node (node (node (node (lf 1335431) (lf 963877535526600768) (lf 1335431) (lf 1335431)) (node (lf 61026049810471) (lf 95668786692142) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332555702301) (lf 1062930883168428052) (lf 53332555702301) (lf 53332555702301)) (node (lf 3457297) (lf 111055641018416) (lf 3457297) (lf 3457297))) (node (node (lf 5301723143) (lf 864783497096069136) (lf 5301723143) (lf 5301723143)) (node (lf 106115288719529) (lf 9150422825756193669166) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711999657) (lf 990896933730746424) (lf 16711999657) (lf 16711999657)) (lf 3260741)) (node (node (lf 31337759285257) (lf 11274911768) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027736550504384708614) (lf 1116994970223116346) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1974509) (lf 7784923144) (lf 1974509) (lf 1974509)) (lf 3383707)) (node (node (lf 6509830173) (lf 1117024657037197336) (lf 6509830173) (lf 6509830173)) (node (lf 7852499029) (lf 981902372954128470) (lf 7852499029) (lf 7852499029)) (node (lf 114852675792889672658288700) (lf 81368424349716) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107214062026798))) (node (node (node (lf 4630814725) (lf 113262784675918) (lf 4630814725) (lf 4630814725)) (node (lf 1369155863667154990) (lf 1080966176425508922) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 138553297895580) (lf 12818366500) (lf 138553297895580) (lf 138553297895580)) (node (lf 3408159) (lf 101162854875192) (lf 3408159) (lf 3408159))) (node (node (lf 10035244966473436872716) (lf 819734302119346192) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 94905178124557991190806554) (lf 8855401021365870575662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8255266891) (lf 115455096930372) (lf 8255266891) (lf 8255266891)) (lf 3342675)) (node (node (lf 12550627467) (lf 95663954444312) (lf 12550627467) (lf 12550627467)) (node (lf 59929625469003) (lf 8855392024062220468288) (lf 59929625469003) (lf 59929625469003)) (node (lf 13724918087124272316500) (lf 76969035464716) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 981891930814890000)) (node (node (lf 1400995) (lf 8855220867485170778140) (lf 1400995) (lf 1400995)) (node (lf 5839151175) (lf 6375637000) (lf 5839151175) (lf 5839151175)) (node (lf 2105595) (lf 4026925092) (lf 2105595) (lf 2105595)) (lf 138549740724348))) (node (node (node (lf 1138699) (lf 1117012567442522202) (lf 1138699) (lf 1138699)) (node (lf 1458324) (lf 138549740404812) (lf 1458324) (lf 1458324)) (node (lf 1892581) (lf 105014501081126) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 7785185340) (lf 3326251) (lf 3326251))) (node (node (lf 12013723795) (lf 1080943082922934288) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 963870381587398710) (lf 516143) (lf 516143)) (node (lf 13429788193594314408012) (lf 129749620613190) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3440993)) (node (node (lf 121506572230797) (lf 105558217064472) (lf 121506572230797) (lf 121506572230797)) (node (lf 1071978770998050958) (lf 1080980466318344268) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 8707691942095406694412) (lf 16577781943) (lf 16577781943)) (lf 10939367448)) (node (node (lf 127005875364007) (lf 8855301932278463594524) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510256153) (lf 122609640030216) (lf 6510256153) (lf 6510256153)) (node (lf 8658067569) (lf 129749620391972) (lf 8658067569) (lf 8658067569)) (lf 1080971124630487086))) (node (node (node (lf 42333143965709) (lf 79169937670160) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617327796375) (lf 1117012565630582874) (lf 100617327796375) (lf 100617327796375)) (node (lf 7852630117) (lf 115461539381296) (lf 7852630117) (lf 7852630117)) (node (lf 3506491) (lf 1062970465587003460) (lf 3506491) (lf 3506491))) (node (node (lf 14295474325) (lf 92369445945368) (lf 14295474325) (lf 14295474325)) (node (lf 1597507) (lf 7822284280641524072506) (lf 1597507) (lf 1597507)) (node (lf 16040943823) (lf 120959097798748) (lf 16040943823) (lf 16040943823)) (lf 3506545)) (node (node (lf 1319055) (lf 138546787221528) (lf 1319055) (lf 1319055)) (node (lf 120410953375891) (lf 954876377143345230) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980598971) (lf 8707854071681992327180) (lf 16980598971) (lf 16980598971)) (lf 92369916755996)) (node (node (lf 15772115115) (lf 9298113862040845713436) (lf 15772115115) (lf 15772115115)) (node (lf 9224371956382669815962) (lf 1062972117002059788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 93463052255274) (lf 3162371) (lf 3162371)) (lf 878307492936286266))))) (node (node (node (node (node (lf 155653) (lf 981891933633462330) (lf 155653) (lf 155653)) (node (lf 15906201741) (lf 9150566931048665137180) (lf 15906201741) (lf 15906201741)) (node (lf 53332555816989) (lf 828743701672427540) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 101159096746032) (lf 3293443) (lf 3293443))) (node (node (lf 10537246859) (lf 1080943082922508304) (lf 10537246859) (lf 10537246859)) (node (lf 9076653869361651925142) (lf 1117024660258488432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778560549) (lf 1004403883919212594) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 8707854105766852788298) (lf 3350935) (lf 3350935))) (node (node (lf 1677910023) (lf 85767007469592) (lf 1677910023) (lf 1677910023)) (node (lf 1663171) (lf 102261024456762) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 81367887151112) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309941)) (node (node (lf 1564827) (lf 1117009263874179096) (lf 1564827) (lf 1564827)) (node (lf 8929206032956583854226) (lf 1117005965339394126) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846119099) (lf 81368424153108) (lf 16846119099) (lf 16846119099)) (lf 837759151358033948))) (node (node (node (lf 1597587) (lf 1080971125838446656) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 864791195288076342) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718491165) (lf 12818186276) (lf 68725718491165) (lf 68725718491165)) (node (lf 3277077) (lf 111058459639856) (lf 3277077) (lf 3277077))) (node (node (lf 13892722831) (lf 1116985076229275664) (lf 13892722831) (lf 13892722831)) (node (lf 16711622825) (lf 9150449847353957941294) (lf 16711622825) (lf 16711622825)) (node (lf 16711983273) (lf 120959097602108) (lf 16711983273) (lf 16711983273)) (lf 3342663)) (node (node (lf 1269787) (lf 11275075608) (lf 1269787) (lf 1269787)) (node (lf 99739700883462732043010058) (lf 927847081589702720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 101159096745992) (lf 7718199347) (lf 7718199347)) (lf 107212047581200)) (node (node (lf 6509830161) (lf 92369446338588) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045637) (lf 9298276023513268551766) (lf 64327672045637) (lf 64327672045637)) (node (lf 140754468946156) (lf 81371645575188) (lf 140754468946156) (lf 140754468946156)) (lf 105564391891008))) (node (node (node (lf 4764803079) (lf 1080980469741125716) (lf 4764803079) (lf 4764803079)) (node (lf 12282388627) (lf 954868685393788992) (lf 12282388627) (lf 12282388627)) (node (lf 1827035) (lf 122609640030244) (lf 1827035) (lf 1827035)) (node (lf 3195173) (lf 1062950674377506872) (lf 3195173) (lf 3195173))) (node (node (lf 87970662170764) (lf 9150422809263519252496) (lf 87970662170764) (lf 87970662170764)) (node (lf 1126004372998078618) (lf 1135002771931267118) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15906726091) (lf 129755190755396) (lf 15906726091) (lf 15906726091)) (lf 3440987)) (node (node (lf 33537051025429) (lf 927841584031383576) (lf 33537051025429) (lf 33537051025429)) (node (lf 59928551661581) (lf 9150548936441364922432) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 990868890009763852) (lf 8121147447) (lf 8121147447)) (lf 1135014318145765392)) (node (node (lf 1315106069256880132) (lf 9150404801462079504412) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135254830145746) (lf 105015708942344) (lf 135254830145746) (lf 135254830145746)) (node (lf 2056439) (lf 7785021476) (lf 2056439) (lf 2056439)) (lf 864786790463569966))) (node (node (node (lf 9597722763) (lf 138551552344160) (lf 9597722763) (lf 9597722763)) (node (lf 65424633258023) (lf 981901278274338900) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925351) (lf 909832139498405930) (lf 1925351) (lf 1925351)) (node (lf 3227955) (lf 115456506216508) (lf 3227955) (lf 3227955))) (node (node (lf 7748434236364146507923) (lf 8855391997673941401616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 9150512902146787754038) (lf 1581121) (lf 1581121)) (node (lf 16175177957) (lf 1062960575552520266) (lf 16175177957) (lf 16175177957)) (lf 3162467)) (node (node (lf 720662262378037388) (lf 105559559241752) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16107815056) (lf 1080981565829988428) (lf 16107815056) (lf 16107815056)) (node (lf 8121131065) (lf 909804095509397516) (lf 8121131065) (lf 8121131065)) (lf 117658683621400)) (node (node (lf 8486322024707295297670) (lf 963856087936237596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1794139) (lf 7785406472) (lf 1794139) (lf 1794139)) (node (lf 8658034753) (lf 945866977925742628) (lf 8658034753) (lf 8658034753)) (lf 878304194132918326)))) (node (node (node (node (lf 1106053) (lf 1116999922454822970) (lf 1106053) (lf 1106053)) (node (lf 15839084684) (lf 1134992876326617116) (lf 15839084684) (lf 15839084684)) (node (lf 68725718605901) (lf 122605479165972) (lf 68725718605901) (lf 68725718605901)) (node (lf 3178761) (lf 990893079265738800) (lf 3178761) (lf 3178761))) (node (node (lf 702640716170477700) (lf 6862891436130552741904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953558553) (lf 8855256906177794457646) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023655) (lf 1004418177570586674) (lf 2023655) (lf 2023655)) (lf 3473729)) (node (node (lf 5838921751) (lf 1080949679992307736) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 927843784262795322) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1657386792662171696) (lf 81371645247496) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3187075)) (node (node (lf 1564815) (lf 1117010363385823256) (lf 1564815) (lf 1564815)) (node (lf 5704933445) (lf 981901273442500692) (lf 5704933445) (lf 5704933445)) (node (lf 68727732019293) (lf 828743699055116308) (lf 68727732019293) (lf 68727732019293)) (lf 107212853313564))) (node (node (node (lf 2483101701) (lf 117660831105100) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664227982) (lf 1080963977402253366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510733455517) (lf 105015708942372) (lf 121510733455517) (lf 121510733455517)) (node (lf 3490073) (lf 97864320057394) (lf 3490073) (lf 3490073))) (node (node (lf 13892706439) (lf 7822203192758487072784) (lf 13892706439) (lf 13892706439)) (node (lf 67624059232299) (lf 1116988373153185838) (lf 67624059232299) (lf 67624059232299)) (node (lf 1974441) (lf 6375915588) (lf 1974441) (lf 1974441)) (lf 3408207)) (node (node (lf 6107389979) (lf 819750793317302296) (lf 6107389979) (lf 6107389979)) (node (lf 1053962173398212802) (lf 1080969471202000960) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315699) (lf 7785119752) (lf 16846315699) (lf 16846315699)) (lf 107213659176976)) (node (node (lf 12953329809) (lf 92369446502428) (lf 12953329809) (lf 12953329809)) (node (lf 14765695186) (lf 1135039055815114848) (lf 14765695186) (lf 14765695186)) (node (lf 140754468831452) (lf 81371645657108) (lf 140754468831452) (lf 140754468831452)) (lf 119858043052122))) (node (node (node (lf 91269532598407) (lf 117660831187030) (lf 91269532598407) (lf 91269532598407)) (node (lf 16308920467) (lf 1135012670488936512) (lf 16308920467) (lf 16308920467)) (node (lf 876645) (lf 129755190755364) (lf 876645) (lf 876645)) (node (lf 3326245) (lf 8707773031077955321912) (lf 3326245) (lf 3326245))) (node (node (lf 5570256915) (lf 864770299735310352) (lf 5570256915) (lf 5570256915)) (node (lf 68723839311931) (lf 837769591349788726) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250187) (lf 7785406532) (lf 16846250187) (lf 16846250187)) (lf 3178845)) (node (node (lf 85835946946058649289785356) (lf 1116992771199516696) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 61028197556295) (lf 1135012667535917120) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130803) (lf 909804095509233676) (lf 16712130803) (lf 16712130803)) (lf 107214061027352)) (node (node (lf 10847144907794593103878) (lf 837755299040804892) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510272597) (lf 6375899144) (lf 6510272597) (lf 6510272597)) (node (lf 2023663) (lf 101159767834660) (lf 2023663) (lf 2023663)) (lf 963877534318641198))) (node (node (node (lf 11476787339) (lf 1135043458626453624) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 1135023665605214292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 105015708942384) (lf 1990891) (lf 1990891)) (node (lf 3408183) (lf 7785201732) (lf 3408183) (lf 3408183))) (node (node (lf 46731190542357) (lf 9150548910053085855760) (lf 46731190542357) (lf 46731190542357)) (node (lf 96718788228421268288176160) (lf 963870382258569270) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1957999) (lf 1062964968028889170) (lf 1957999) (lf 1957999)) (lf 3244397)) (node (node (lf 990879889489035404) (lf 113254932774936) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 102158438020455122562727954) (lf 1135026961187029068) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056315) (lf 909804095509413900) (lf 2056315) (lf 2056315)) (lf 13087014936)) (node (node (lf 10994520702000933650442) (lf 1116978477548535836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510733439179) (lf 860288693293219852) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050873) (lf 91263492030502) (lf 17249050873) (lf 17249050873)) (lf 963877534855512118)))) (node (node (node (node (lf 1597573) (lf 107215269232704) (lf 1597573) (lf 1597573)) (node (lf 26941189349415) (lf 864786797241565230) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725987057749) (lf 945860935041040404) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293453) (lf 111055640952880) (lf 3293453) (lf 3293453))) (node (node (lf 3154255887) (lf 9150287701274697891856) (lf 3154255887) (lf 3154255887)) (node (lf 12953526455) (lf 7822257252446690033710) (lf 12953526455) (lf 12953526455)) (node (lf 16712081639) (lf 122607895085112) (lf 16712081639) (lf 16712081639)) (lf 3178821)) (node (node (lf 14429642887) (lf 100066832859160) (lf 14429642887) (lf 14429642887)) (node (lf 12027736550504854511682) (lf 963872581281824826) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194349) (lf 4563697672) (lf 16175194349) (lf 16175194349)) (lf 3506557)) (node (node (lf 2214830105) (lf 131948912312344) (lf 2214830105) (lf 2214830105)) (node (lf 46734814781461) (lf 1135023662652194900) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329235005) (lf 828743699860488212) (lf 68727329235005) (lf 68727329235005)) (lf 1080953531236483100))) (node (node (node (lf 4630618117) (lf 136352529055820) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688721) (lf 102265856294970) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510666338460) (lf 12818350116) (lf 121510666338460) (lf 121510666338460)) (node (lf 3490077) (lf 1062947376379822130) (lf 3490077) (lf 3490077))) (node (node (lf 26939175854089) (lf 9150368766067990708240) (lf 26939175854089) (lf 26939175854089)) (node (lf 94905178124558541550665770) (lf 9150539919346505515054) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315742795) (lf 122609103093828) (lf 7315742795) (lf 7315742795)) (lf 3162451)) (node (node (lf 14698127515) (lf 954858784151683096) (lf 14698127515) (lf 14698127515)) (node (lf 51132458688581) (lf 9150512907644345892928) (lf 51132458688581) (lf 51132458688581)) (node (lf 112434676557187077582389332) (lf 115456506216456) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 878307490117713936)) (node (node (lf 352291) (lf 6862972507520915324956) (lf 352291) (lf 352291)) (node (lf 120960574963860) (lf 81370235961352) (lf 120960574963860) (lf 120960574963860)) (node (lf 1007727) (lf 1062930883705405460) (lf 1007727) (lf 1007727)) (lf 131954482937968))) (node (node (node (lf 1188963496369373188) (lf 1135024766928781398) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12349489300) (lf 11275075660) (lf 12349489300) (lf 12349489300)) (node (lf 942187) (lf 14966226980) (lf 942187) (lf 942187)) (node (lf 3244331) (lf 111055641018428) (lf 3244331) (lf 3244331))) (node (node (lf 10403094675) (lf 954842291477512208) (lf 10403094675) (lf 10403094675)) (node (lf 532543) (lf 7822284278442500816950) (lf 532543) (lf 532543)) (node (lf 1941613) (lf 115455096930374) (lf 1941613) (lf 1941613)) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 102261024309272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12322920488879339913230) (lf 1080977167783411788) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880279) (lf 828739301813977100) (lf 16577880279) (lf 16577880279)) (lf 105564055535640)) (node (node (lf 100616656707719) (lf 864776895462899740) (lf 100616656707719) (lf 100616656707719)) (node (lf 6510272537) (lf 122609103093768) (lf 6510272537) (lf 6510272537)) (node (lf 1958079) (lf 4698177572) (lf 1958079) (lf 1958079)) (lf 1080959575597105187))) (node (node (node (lf 13624500363) (lf 819734300642705424) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 1135024765116842070) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990819) (lf 14965833776) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 990907372917112900) (lf 3359035) (lf 3359035))) (node (node (lf 10537312403) (lf 9150666003643397701648) (lf 10537312403) (lf 10537312403)) (node (lf 1153027620231119008) (lf 9150666024534118629430) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449731119) (lf 1062970465587003455) (lf 7449731119) (lf 7449731119)) (lf 3441009)) (node (node (lf 86441664369572614215221262) (lf 6443073560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605361361107) (lf 1117024657037197388) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980599027) (lf 8707773006888699510796) (lf 16980599027) (lf 16980599027)) (lf 136347495456792)) (node (node (lf 11745452171) (lf 954848889352650780) (lf 11745452171) (lf 11745452171)) (node (lf 8191345281055680184474) (lf 945860934504169484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018049) (lf 990883183661121574) (lf 17249018049) (lf 17249018049)) (lf 1116999922186387510)))) (node (node (node (node (lf 1597575) (lf 981891934036115520) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 1080959579355742254) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057693) (lf 105013293514772) (lf 68725987057693) (lf 68725987057693)) (node (lf 3490065) (lf 120952453627952) (lf 3490065) (lf 3490065))) (node (node (lf 5301985295) (lf 92368641032208) (lf 5301985295) (lf 5301985295)) (node (lf 136902151184567) (lf 9297996778346138517550) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892521) (lf 122607895478328) (lf 1892521) (lf 1892521)) (lf 3293509)) (node (node (lf 1677893641) (lf 113260972589080) (lf 1677893641) (lf 1677893641)) (node (lf 98531217821735768159698950) (lf 1135009369001033786) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2105585) (lf 93463052107784) (lf 2105585) (lf 2105585)) (lf 3408255)) (node (node (lf 2214797329) (lf 1135043453861691416) (lf 2214797329) (lf 2214797329)) (node (lf 6241820693) (lf 1080981565830070358) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672121417788) (lf 909808493555843092) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 100066833752118))) (node (node (node (lf 10000375941) (lf 1117005970372755534) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 1116994973444538426) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 111063492804644) (lf 794719) (lf 794719)) (node (lf 3440927) (lf 101159767932984) (lf 3440927) (lf 3440927))) (node (node (lf 10035244966473436872712) (lf 9150404794865009737744) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 102816351084699) (lf 9150548926545760272430) (lf 102816351084699) (lf 102816351084699)) (node (lf 8255266859) (lf 122609640030276) (lf 8255266859) (lf 8255266859)) (lf 3277145)) (node (node (lf 14698111115) (lf 1080959575597105176) (lf 14698111115) (lf 14698111115)) (node (lf 51132458688525) (lf 9150539929242110165056) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724936101522781798484) (lf 828739301008506892) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107212048171024)) (node (node (lf 1466531) (lf 9150368772665060474908) (lf 1466531) (lf 1466531)) (node (lf 7986667603) (lf 14965571592) (lf 7986667603) (lf 7986667603)) (node (lf 2105591) (lf 4563796004) (lf 2105591) (lf 2105591)) (lf 819750800632234030))) (node (node (node (lf 2885787659) (lf 131952334995552) (lf 2885787659) (lf 2885787659)) (node (lf 1507476) (lf 113260972736590) (lf 1507476) (lf 1507476)) (node (lf 1925349) (lf 1004418176765280294) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 111055641034812) (lf 3359023) (lf 3359023))) (node (node (lf 14161207443) (lf 1116971880478769168) (lf 14161207443) (lf 14161207443)) (node (lf 1581247) (lf 100062001201206) (lf 1581247) (lf 1581247)) (node (lf 13429788191944845590604) (lf 7785406534) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3473761)) (node (node (lf 88521223348365) (lf 927847081589604376) (lf 88521223348365) (lf 88521223348365)) (node (lf 1974479) (lf 1117009263874179148) (lf 1974479) (lf 1974479)) (node (lf 16577650871) (lf 828739305035202572) (lf 16577650871) (lf 16577650871)) (lf 5100822552)) (node (node (lf 6715398561535624495238) (lf 9150449837458353291292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8120868889) (lf 120952655151112) (lf 8120868889) (lf 8120868889)) (node (lf 8658067553) (lf 7785185316) (lf 8658067553) (lf 8658067553)) (lf 1116988376039227438))) (node (node (node (lf 9887580933094851559428) (lf 954842291477086224) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135801968418983) (lf 1135026964140097626) (lf 135801968418983) (lf 135801968418983)) (node (lf 7315693637) (lf 120959097602096) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 120954064437316) (lf 3522875) (lf 3522875))) (node (node (lf 14295408773) (lf 783712100156669976) (lf 14295408773) (lf 14295408773)) (node (lf 565315) (lf 864793389479493690) (lf 565315) (lf 565315)) (node (lf 16040943791) (lf 122610311397468) (lf 16040943791) (lf 16040943791)) (lf 3539313)) (node (node (lf 1564833) (lf 1117005965339246616) (lf 1564833) (lf 1564833)) (node (lf 133605361344659) (lf 8855392031758801862734) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315739) (lf 990868891620835340) (lf 16846315739) (lf 16846315739)) (lf 107213659275292)) (node (node (lf 15771984011) (lf 8043744272225569259548) (lf 15771984011) (lf 15771984011)) (node (lf 1810525) (lf 105013292859412) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 990885382684377130) (lf 3187075) (lf 3187075)) (lf 102265520750650))))) (node (node (node (node (node (lf 90119) (lf 102265520914490) (lf 90119) (lf 90119)) (node (lf 1392780) (lf 9298140883638609985564) (lf 1392780) (lf 1392780)) (node (lf 51133398294605) (lf 1004403881905946644) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326211) (lf 101159633616944) (lf 3326211) (lf 3326211))) (node (node (lf 9731940485) (lf 1116971880478343184) (lf 9731940485) (lf 9731940485)) (node (lf 9076653869361651826838) (lf 1135039058768003184) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1941733) (lf 105015306387506) (lf 1941733) (lf 1941733)) (node (lf 3375425) (lf 990907374527807570) (lf 3375425) (lf 3375425))) (node (node (lf 3691192343) (lf 954848888546885656) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 1080966172667117626) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 81368424022024) (lf 1974385) (lf 1974385)) (lf 3342709)) (node (node (lf 1826971) (lf 1135023662652096536) (lf 1826971) (lf 1826971)) (node (lf 8929206034056095482002) (lf 963886874932985940) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9298289549712696230074) (lf 81371645378580) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 864780749122306076))) (node (node (node (lf 7158066364012550996100) (lf 1116998271643877440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 100066833039414) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 105181121531399715726983244) (lf 6375735332) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3293461) (lf 115456506216496) (lf 3293461) (lf 3293461))) (node (node (lf 11745222795) (lf 1134999474738790416) (lf 11745222795) (lf 11745222795)) (node (lf 136902151184553) (lf 9298023799943902789678) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876137) (lf 129755190755388) (lf 1876137) (lf 1876137)) (lf 3162443)) (node (node (lf 3959660571) (lf 131952670539800) (lf 3959660571) (lf 3959660571)) (node (lf 99740291233316286277107722) (lf 954868679756578880) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577880275) (lf 101159633616904) (lf 16577880275) (lf 16577880275)) (lf 734172510832263184)) (node (node (lf 6510092321) (lf 954855490448949276) (lf 6510092321) (lf 6510092321)) (node (lf 64327672045589) (lf 1117012562409160794) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754468946140) (lf 945837291111743508) (lf 140754468946140) (lf 140754468946140)) (lf 107215269986368))) (node (node (node (lf 4765048839) (lf 1117009268907638868) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 105564391342144) (lf 16308953267) (lf 16308953267)) (node (lf 1827031) (lf 120959097602084) (lf 1827031) (lf 1827031)) (node (lf 3227941) (lf 101162854940728) (lf 3227941) (lf 3227941))) (node (node (lf 1204243) (lf 864770298393133072) (lf 1204243) (lf 1204243)) (node (lf 1126004372998013082) (lf 9150666020136072118318) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906726059) (lf 129749620613188) (lf 15906726059) (lf 15906726059)) (lf 3473755)) (node (node (lf 33537051025421) (lf 954863182198259736) (lf 33537051025421) (lf 33537051025421)) (node (lf 59929625468941) (lf 9150566950839874437184) (lf 59929625468941) (lf 59929625468941)) (node (lf 7986896951) (lf 828739301008605196) (lf 7986896951) (lf 7986896951)) (lf 107212852920344)) (node (node (lf 1368103) (lf 9297978754052024352796) (lf 1368103) (lf 1368103)) (node (lf 122060220809366) (lf 101161445556232) (lf 122060220809366) (lf 122060220809366)) (node (lf 2056431) (lf 97864319909924) (lf 2056431) (lf 2056431)) (lf 878307492130979886))) (node (node (node (lf 10403029131) (lf 1117024659922944112) (lf 10403029131) (lf 10403029131)) (node (lf 65424633258007) (lf 116559507619924) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990887) (lf 1062954526829281322) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 111055641034820) (lf 3277107) (lf 3277107))) (node (node (lf 1220629) (lf 9150539902853831098384) (lf 1220629) (lf 1220629)) (node (lf 35738222010417) (lf 954863183003811894) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980517101) (lf 1062972121162809418) (lf 16980517101) (lf 16980517101)) (lf 3309923)) (node (node (lf 990879889489084564) (lf 1080969471201902616) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728595) (lf 1117010363385823308) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 945832893065232396) (lf 16712130745) (lf 16712130745)) (lf 117660831105048)) (node (node (lf 12416524455) (lf 981870486714155036) (lf 12416524455) (lf 12416524455)) (node (lf 104575551798932480008470554) (lf 14966226952) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8657969249) (lf 115456506216484) (lf 8657969249) (lf 8657969249)) (lf 864791194952532022)))) (node (node (node (node (lf 1138821) (lf 1135014320964337722) (lf 1138821) (lf 1138821)) (node (lf 15839084684) (lf 9150666010240467468316) (lf 15839084684) (lf 15839084684)) (node (lf 51133398229021) (lf 81370236370964) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211529) (lf 1062950674377408560) (lf 3211529) (lf 3211529))) (node (node (lf 1171471) (lf 7084252365015470014480) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 9150404811357684154414) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892519) (lf 1062954527366152242) (lf 1892519) (lf 1892519)) (lf 3506497)) (node (node (lf 12282159251) (lf 1116978477548142616) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910645915652) (lf 954865382027067450) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132323242032) (lf 3221520392) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3219847)) (node (node (lf 1826959) (lf 119853210615832) (lf 1826959) (lf 1826959)) (node (lf 7852433491) (lf 8855419056655101018196) (lf 7852433491) (lf 7852433491)) (node (lf 68727732019261) (lf 81368424251412) (lf 68727732019261) (lf 68727732019261)) (lf 963877533110681628))) (node (node (node (lf 4630585349) (lf 13087014988) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 1116992774421282870) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 139103053766813) (lf 122607894986788) (lf 139103053766813) (lf 139103053766813)) (node (lf 3375389) (lf 97864320073778) (lf 3375389) (lf 3375389))) (node (node (lf 13892968591) (lf 7895990169053459496976) (lf 13892968591) (lf 13892968591)) (node (lf 32439015923739) (lf 1135002771931103278) (lf 32439015923739) (lf 32439015923739)) (node (lf 2039977) (lf 14965850180) (lf 2039977) (lf 2039977)) (lf 3457359)) (node (node (lf 10537361555) (lf 837765192095219736) (lf 10537361555) (lf 10537361555)) (node (lf 981897982089117834) (lf 1116998268757835840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 111055641018376) (lf 16309182643) (lf 16309182643)) (lf 878297594512916496)) (node (node (lf 105563922071696) (lf 1080956280015552540) (lf 105563922071696) (lf 105563922071696)) (node (lf 120960574963860) (lf 1135043453861691488) (lf 120960574963860) (lf 120960574963860)) (node (lf 1056891) (lf 909808496374530068) (lf 1056891) (lf 1056891)) (lf 11275624544))) (node (node (node (lf 9739988966106397196292) (lf 1080981571400237142) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133602945163411) (lf 116559507521612) (lf 133602945163411) (lf 133602945163411)) (node (lf 942181) (lf 129749620613156) (lf 942181) (lf 942181)) (node (lf 3162407) (lf 945857084602859576) (lf 3162407) (lf 3162407))) (node (node (lf 5570453523) (lf 9150449830861283524624) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860061) (lf 9150422830154240180278) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846250155) (lf 14966227012) (lf 16846250155) (lf 16846250155)) (lf 3244381)) (node (node (lf 85837127537679366701088780) (lf 864793387331960856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 43435743043599) (lf 9150666030031676768320) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 990868890009862156) (lf 16712130791) (lf 16712130791)) (lf 100066497314840)) (node (node (lf 100617059377319) (lf 8855274910680699322396) (lf 100617059377319) (lf 100617059377319)) (node (lf 8120885333) (lf 14965833736) (lf 8120885333) (lf 8120885333)) (node (lf 2023647) (lf 1062950674377408548) (lf 2023647) (lf 2023647)) (lf 981880387217866798))) (node (node (node (lf 13624270987) (lf 702640708586242064) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 117659019247702) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925315) (lf 12818284592) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 945866977925742660) (lf 3424567) (lf 3424567))) (node (node (lf 10182728842672787832836) (lf 9150566924451595370512) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 96718788228421268019740704) (lf 1080963973644025910) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7584211023) (lf 115456506216511) (lf 7584211023) (lf 7584211023)) (lf 3260781)) (node (node (lf 270363) (lf 116553870311448) (lf 270363) (lf 270363)) (node (lf 120410953392339) (lf 131948912312396) (lf 120410953392339) (lf 120410953392339)) (node (lf 8389615707) (lf 1062926485121712140) (lf 8389615707) (lf 8389615707)) (lf 131952334995480)) (node (node (lf 10994736874783047434250) (lf 1134992876326453276) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733439131) (lf 105012756250636) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050865) (lf 91264028901414) (lf 17249050865) (lf 17249050865)) (lf 107214598307894)))) (node (node (node (node (lf 1138823) (lf 927848738507571264) (lf 1138823) (lf 1138823)) (node (lf 61026184060971) (lf 95668786528302) (lf 61026184060971) (lf 61026184060971)) (node (lf 53332555767837) (lf 945837291984273428) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326221) (lf 120952453562416) (lf 3326221) (lf 3326221))) (node (node (lf 5301739535) (lf 783718703803252752) (lf 5301739535) (lf 5301739535)) (node (lf 12416639145) (lf 837765194645454894) (lf 12416639145) (lf 12416639145)) (node (lf 1974503) (lf 105015709057080) (lf 1974503) (lf 1974503)) (lf 3195205)) (node (node (lf 14429905047) (lf 102265856147480) (lf 14429905047) (lf 14429905047)) (node (lf 12027664488512300269574) (lf 9150548933142830039098) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194349) (lf 111055640756232) (lf 16175194349) (lf 16175194349)) (lf 3539325)) (node (node (lf 2214830097) (lf 136347495694360) (lf 2214830097) (lf 2214830097)) (node (lf 64327135158293) (lf 9150666041026793046100) (lf 64327135158293) (lf 64327135158293)) (node (lf 68726792364093) (lf 7748461254658811691028) (lf 68726792364093) (lf 68726792364093)) (lf 1116999920441557020))) (node (node (node (lf 2483200005) (lf 138551552344140) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446929) (lf 954865386858905658) (lf 62126769446929) (lf 62126769446929)) (node (lf 1135028616763703452) (lf 6375899172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3522845) (lf 101159633649720) (lf 3522845) (lf 3522845))) (node (node (lf 26939175837705) (lf 9297942718657935556624) (lf 26939175837705) (lf 26939175837705)) (node (lf 94905178124558541550665754) (lf 9298113871936450363438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742763) (lf 115454224400447) (lf 7315742763) (lf 7315742763)) (lf 3277139)) (node (node (lf 12550627475) (lf 963865983540641816) (lf 12550627475) (lf 12550627475)) (node (lf 59928551710789) (lf 7896161332227578953792) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724936103172250681444) (lf 666609714691473420) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 927848735286345744)) (node (node (lf 417827) (lf 7084333436405832597532) (lf 417827) (lf 417827)) (node (lf 14765695124) (lf 122605478772744) (lf 14765695124) (lf 14765695124)) (node (lf 974959) (lf 93463052107812) (lf 974959) (lf 974959)) (lf 136350717468792))) (node (node (node (lf 1188963496839159814) (lf 119859854442586) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1507506) (lf 131952670539852) (lf 1507506) (lf 1507506)) (node (lf 876579) (lf 1004400584578973734) (lf 876579) (lf 876579)) (node (lf 3260715) (lf 115454224400444) (lf 3260715) (lf 3260715))) (node (node (lf 12013707411) (lf 963849490866470928) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 864791190456238134) (lf 516155) (lf 516155)) (node (lf 68727060930637) (lf 120952655151174) (lf 68727060930637) (lf 68727060930637)) (lf 3375457)) (node (node (lf 86322065875085) (lf 1116994970222805016) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040714443) (lf 981901273039798348) (lf 16040714443) (lf 16040714443)) (node (lf 16577880247) (lf 7453313345080875483148) (lf 16577880247) (lf 16577880247)) (lf 107215269134360)) (node (node (lf 127005875314855) (lf 7822284264148849655836) (lf 127005875314855) (lf 127005875314855)) (node (lf 8120885273) (lf 115461539381256) (lf 8120885273) (lf 8120885273)) (node (lf 9445859000902036996286) (lf 111055641018404) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1080959579020197934))) (node (node (node (lf 1155085) (lf 837748699420622864) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 119858042503258) (lf 101717107859607) (lf 101717107859607)) (node (lf 1597603) (lf 111063492804656) (lf 1597603) (lf 1597603)) (node (lf 3391803) (lf 1062964968028782660) (lf 3391803) (lf 3391803))) (node (node (lf 14295408787) (lf 9298239956233342550032) (lf 14295408787) (lf 14295408787)) (node (lf 140750441922720) (lf 9298276005921082507318) (lf 140750441922720) (lf 140750441922720)) (node (lf 16175194319) (lf 1062970471157170268) (lf 16175194319) (lf 16175194319)) (lf 3457393)) (node (node (lf 1319067) (lf 131948912148504) (lf 1319067) (lf 1319067)) (node (lf 133604958691475) (lf 1135039055815114828) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980599019) (lf 8117513225325939146764) (lf 16980599019) (lf 16980599019)) (lf 136352529055768)) (node (node (lf 15772016811) (lf 8855392004271011168284) (lf 15772016811) (lf 15772016811)) (node (lf 9224371956933029675162) (lf 1004423672578670604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248952513) (lf 93462515286058) (lf 17248952513) (lf 17248952513)) (lf 1135014320695902262)))) (node (node (node (node (lf 1204363) (lf 105564055797824) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 1116988376374771758) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725718556749) (lf 122605479559188) (lf 68725718556749) (lf 68725718556749)) (node (lf 3522833) (lf 129749620391984) (lf 3522833) (lf 3522833))) (node (node (lf 9731956875) (lf 954855489643642896) (lf 9731956875) (lf 9731956875)) (node (lf 136901614297257) (lf 7822284274044454305838) (lf 136901614297257) (lf 136901614297257)) (node (lf 16712081637) (lf 12818350140) (lf 16712081637) (lf 16712081637)) (lf 3342661)) (node (node (lf 3825410069) (lf 116559507521560) (lf 3825410069) (lf 3825410069)) (node (lf 1663051) (lf 9150666026733141884986) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 101158828245000) (lf 1990771) (lf 1990771)) (lf 3441023)) (node (node (lf 4362346521) (lf 783718704608559132) (lf 4362346521) (lf 4362346521)) (node (lf 7852433477) (lf 1117010363385905238) (lf 7852433477) (lf 7852433477)) (node (lf 139105067180253) (lf 945837291111677972) (lf 139105067180253) (lf 139105067180253)) (lf 107214598897718))) (node (node (node (lf 9933258885) (lf 1135020368882270286) (lf 9933258885) (lf 9933258885)) (node (lf 11289920813158002606098) (lf 1135009371954053178) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778331) (lf 122609103093796) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 909828284765208632) (lf 3490079) (lf 3490079))) (node (node (lf 10035244966473436856328) (lf 7084387473004291375120) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 138001260044443) (lf 9150566940944269787182) (lf 138001260044443) (lf 138001260044443)) (node (lf 7181262891) (lf 120959097602116) (lf 7181262891) (lf 7181262891)) (lf 3293529)) (node (node (lf 14698373275) (lf 1116988373152940056) (lf 14698373275) (lf 14698373275)) (node (lf 59928551710733) (lf 9298113881832055013440) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936103172250566740) (lf 76970511859724) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 1080971122617221136)) (node (node (lf 160531180961796) (lf 9297942725255005323292) (lf 160531180961796) (lf 160531180961796)) (node (lf 5839151127) (lf 91265840758792) (lf 5839151127) (lf 5839151127)) (node (lf 2105583) (lf 115454224236580) (lf 2105583) (lf 2105583)) (lf 837765199141748782))) (node (node (node (lf 5033271307) (lf 131954482479200) (lf 5033271307) (lf 5033271307)) (node (lf 1499191) (lf 1080977171541786702) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 105014501474342) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 7785201724) (lf 3244337) (lf 3244337))) (node (node (lf 12013756563) (lf 1134986279256686608) (lf 12013756563) (lf 12013756563)) (node (lf 1564859) (lf 1080963973643862070) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314358860) (lf 1004418179181199434) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3490145)) (node (node (lf 121506840682645) (lf 954868679756480536) (lf 121506840682645) (lf 121506840682645)) (node (lf 1695889) (lf 1135023662652096588) (lf 1695889) (lf 1695889)) (node (lf 9150697582724241866934) (lf 76970512056332) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 13086851096)) (node (node (lf 8486322024707362447522) (lf 9298023790048298139676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8120967193) (lf 122610311200776) (lf 8120967193) (lf 8120967193)) (node (lf 8658067521) (lf 111055641034788) (lf 8658067521) (lf 8658067521)) (lf 1116999921649516590))) (node (node (node (lf 9887797105876965343236) (lf 963849490866044944) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135801968418967) (lf 131952670539872) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315693605) (lf 122610311200816) (lf 7315693605) (lf 7315693605)) (node (lf 3244349) (lf 129750157590596) (lf 3244349) (lf 3244349))) (node (node (lf 954848892909928580) (lf 819740897712504856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 581699) (lf 8855301948771138011194) (lf 581699) (lf 581699)) (node (lf 16040911055) (lf 129755190820972) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 1826977) (lf 963886874261880856) (lf 1826977) (lf 1826977)) (node (lf 8929206034056162730178) (lf 963883576398102606) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315707) (lf 81367081975828) (lf 16846315707) (lf 16846315707)) (lf 783715955829489692)) (node (node (lf 102816082649227) (lf 963856088607408156) (lf 102816082649227) (lf 102816082649227)) (node (lf 53332555817045) (lf 122605478903828) (lf 53332555817045) (lf 53332555817045)) (node (lf 3195139) (lf 93466273480746) (lf 3195139) (lf 3195139)) (lf 107214866579514))))) (node (node (node (node (node (lf 155659) (lf 107214866743354) (lf 155659) (lf 155659)) (node (lf 1933482) (lf 1080949679992864796) (lf 1933482) (lf 1933482)) (node (lf 68725718605909) (lf 105013293121556) (lf 68725718605909) (lf 68725718605909)) (node (lf 3482023) (lf 101159767834672) (lf 3482023) (lf 3482023))) (node (node (lf 10537279629) (lf 1134986279256260624) (lf 10537279629) (lf 10537279629)) (node (lf 9076653868811560468630) (lf 1135043456814514296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6912794663) (lf 97862910771250) (lf 6912794663) (lf 6912794663)) (lf 3408193)) (node (node (lf 5838675991) (lf 963856087935844376) (lf 5838675991) (lf 5838675991)) (node (lf 11953940565911115702338) (lf 1116994970222952506) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1657395039200723052) (lf 945837291111350280) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3252619)) (node (node (lf 1237135) (lf 117654187327512) (lf 1237135) (lf 1237135)) (node (lf 1744981) (lf 8855401042256591503444) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 747678909788897300) (lf 2072701) (lf 2072701)) (lf 878307490923020316))) (node (node (node (lf 872488965) (lf 1116999922857476160) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 954863187835650102) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 105181121531399715726983196) (lf 105015306240036) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3326229) (lf 120954064437296) (lf 3326229) (lf 3326229))) (node (node (lf 13892706443) (lf 6862972500923845558288) (lf 13892706443) (lf 13892706443)) (node (lf 1116998273120780456) (lf 95663954690094) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 2040049) (lf 12818743356) (lf 2040049) (lf 2040049)) (lf 3391821)) (node (node (lf 6107144219) (lf 136350717116440) (lf 6107144219) (lf 6107144219)) (node (lf 99740291233317385788735498) (lf 963875879145537600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880243) (lf 1062950674377408520) (lf 16577880243) (lf 16577880243)) (lf 878287698908119056)) (node (node (lf 10805813393) (lf 963862689703706652) (lf 10805813393) (lf 10805813393)) (node (lf 64327135043605) (lf 1135026961187078234) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153060609606910172) (lf 990873288056537108) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 11275624524))) (node (node (node (lf 11208351879) (lf 981902379597906006) (lf 11208351879) (lf 11208351879)) (node (lf 12550824083) (lf 1080969474960392256) (lf 12550824083) (lf 12550824083)) (node (lf 1827023) (lf 120952655151140) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 1062950674377523256) (lf 3260709) (lf 3260709))) (node (node (lf 3422724115) (lf 7822284257551779889168) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 9298239972726016966702) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943819) (lf 129757338239044) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 33537050976269) (lf 100062001020952) (lf 33537050976269) (lf 33537050976269)) (node (lf 12249124504285601153036) (lf 1080969471202164800) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986798647) (lf 76969840869388) (lf 7986798647) (lf 7986798647)) (lf 13087604760)) (node (node (lf 30239724199943) (lf 837755297698627612) (lf 30239724199943) (lf 30239724199943)) (node (lf 1108007568553951382) (lf 122607894986760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056415) (lf 101159096746020) (lf 2056415) (lf 2056415)) (lf 95668450983982))) (node (node (node (lf 11476770955) (lf 1117024662070427760) (lf 11476770955) (lf 11476770955)) (node (lf 93694038668630720082395158) (lf 1080980470076670036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892547) (lf 105014769909802) (lf 1892547) (lf 1892547)) (node (lf 3309875) (lf 115454224416836) (lf 3309875) (lf 3309875))) (node (node (lf 15944596496403) (lf 963849491537641488) (lf 15944596496403) (lf 15944596496403)) (node (lf 96718788228421268288241712) (lf 8855392018564662329398) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16980484325) (lf 111063493148746) (lf 16980484325) (lf 16980484325)) (lf 3342691)) (node (node (lf 990879889489084556) (lf 1116998268757737496) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 102158438020456222141603906) (lf 119853210615884) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17249018041) (lf 990868890010025996) (lf 17249018041) (lf 17249018041)) (lf 119859854393368)) (node (node (lf 12349415590) (lf 85768350040092) (lf 12349415590) (lf 12349415590)) (node (lf 104576584825608357357961242) (lf 105012755988492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 129750157590564) (lf 8657969217) (lf 8657969217)) (lf 878307492667850806)))) (node (node (node (node (lf 1204357) (lf 105564055633984) (lf 1204357) (lf 1204357)) (node (lf 1933452) (lf 9298239962830412316700) (lf 1933452) (lf 1933452)) (node (lf 68725718605853) (lf 909808494965243924) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293449) (lf 101162854842416) (lf 3293449) (lf 3293449))) (node (node (lf 1140973579) (lf 702640711807500304) (lf 1140973579) (lf 1140973579)) (node (lf 66524279136281) (lf 7084387489496965791790) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040911015) (lf 105015709040696) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 14429642899) (lf 1134992876326060056) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115943859833552900) (lf 8855392020763685584954) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1657395039200722992) (lf 101158828146696) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3391869)) (node (node (lf 8191210140627507527822) (lf 1117012562409111576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5704933397) (lf 1080980466318442580) (lf 5704933397) (lf 5704933397)) (node (lf 68727329366109) (lf 81371645476884) (lf 68727329366109) (lf 68727329366109)) (lf 89620667432988))) (node (node (node (lf 1409392645) (lf 131952334995532) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622097) (lf 1135007172930797622) (lf 35737416622097) (lf 35737416622097)) (node (lf 139103053717661) (lf 12818284580) (lf 139103053717661) (lf 139103053717661)) (node (lf 3391773) (lf 945853786067976242) (lf 3391773) (lf 3391773))) (node (node (lf 1187857) (lf 783705506442493968) (lf 1187857) (lf 1187857)) (node (lf 67623924949035) (lf 954858784957300782) (lf 67623924949035) (lf 67623924949035)) (node (lf 1117024664420122792) (lf 111063492804676) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3490127)) (node (node (lf 10537361547) (lf 864786790262095896) (lf 10537361547) (lf 10537361547)) (node (lf 1053955576127045770) (lf 1135012667535753280) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1126035163082014898) (lf 115454224400392) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 878301992559493136)) (node (node (lf 303139) (lf 1116985077034582044) (lf 303139) (lf 303139)) (node (lf 120960574963860) (lf 76972189384712) (lf 120960574963860) (lf 120960574963860)) (node (lf 1056879) (lf 945837293393559572) (lf 1056879) (lf 1056879)) (lf 13087604832))) (node (node (node (lf 9739988966106397196292) (lf 1117010366271782998) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929061901273685835922) (lf 117659019165772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876647) (lf 12818743332) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 8707854095871248138296) (lf 3309863) (lf 3309863))) (node (node (lf 82814444134824463330082835) (lf 9298023783451228373008) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 68723839311901) (lf 864791189114060854) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772246187) (lf 111057050353734) (lf 15772246187) (lf 15772246187)) (lf 3277149)) (node (node (lf 85837127663781805736280084) (lf 102259682131992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12322920488879339946054) (lf 9298239982621621616704) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712130775) (lf 76973598965772) (lf 16712130775) (lf 16712130775)) (lf 107214597963800)) (node (node (lf 96218610196615) (lf 9150422815860589019164) (lf 96218610196615) (lf 96218610196615)) (node (lf 5839167513) (lf 6375915528) (lf 5839167513) (lf 5839167513)) (node (lf 2023615) (lf 101162854842404) (lf 2023615) (lf 2023615)) (lf 95668451147822))) (node (node (node (lf 11476885643) (lf 92368640606224) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730988573316399126) (lf 1080981569588297814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1925283) (lf 6375833648) (lf 1925283) (lf 1925283)) (node (lf 3473719) (lf 990902974870536260) (lf 3473719) (lf 3473719))) (node (node (lf 10182981044251920580612) (lf 1080943082923098128) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115624272032) (lf 1116992771199860790) (lf 106115624272032) (lf 106115624272032)) (node (lf 7584210991) (lf 115461539659858) (lf 7584210991) (lf 7584210991)) (lf 3285391)) (node (node (lf 270351) (lf 117653516156952) (lf 270351) (lf 270351)) (node (lf 133605092925651) (lf 136347495694412) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615675) (lf 7748542315054057996300) (lf 8389615675) (lf 8389615675)) (lf 131954482479128)) (node (node (lf 10994736881380117200906) (lf 927827291588378652) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139083) (lf 76972189843468) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050817) (lf 91264163119142) (lf 17249050817) (lf 17249050817)) (lf 1080963977066709046)))) (node (node (node (node (lf 1204359) (lf 954870336271843392) (lf 1204359) (lf 1204359)) (node (lf 25841409253391) (lf 954858789789138990) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725987057741) (lf 1004418175557320724) (lf 68725987057741) (lf 68725987057741)) (node (lf 3375377) (lf 7785119792) (lf 3375377) (lf 3375377))) (node (node (lf 5301723147) (lf 837761899331797008) (lf 5301723147) (lf 5301723147)) (node (lf 16711622839) (lf 8855274920576303972398) (lf 16711622839) (lf 16711622839)) (node (lf 2040039) (lf 1004418177973239864) (lf 2040039) (lf 2040039)) (lf 3227973)) (node (node (lf 963870385950048390) (lf 105564391079960) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027736546106338197510) (lf 1080966172667281466) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974511) (lf 120952453365768) (lf 1974511) (lf 1974511)) (lf 3359103)) (node (node (lf 4362346525) (lf 138546787385368) (lf 4362346525) (lf 4362346525)) (node (lf 6241820741) (lf 9298239993616737894484) (lf 6241820741) (lf 6241820741)) (node (lf 114852675792889672658419804) (lf 828743703081713684) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 95668787241006))) (node (node (node (lf 4630683653) (lf 963883583041880142) (lf 4630683653) (lf 4630683653)) (node (lf 1369129474381430800) (lf 102265856458810) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 138553297944732) (lf 14965833764) (lf 138553297944732) (lf 138553297944732)) (node (lf 3359007) (lf 945857082320977976) (lf 3359007) (lf 3359007))) (node (node (lf 10035244958226898321416) (lf 7084369458605781860368) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 94905178124558541550600218) (lf 963865984212058158) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7449960523) (lf 115461539381316) (lf 7449960523) (lf 7449960523)) (lf 3293523)) (node (node (lf 14698111123) (lf 981880382318559256) (lf 14698111123) (lf 14698111123)) (node (lf 42336231399437) (lf 954868680561950784) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681428) (lf 666609718449569804) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 963877532305375248)) (node (node (lf 1368227) (lf 783712103512260636) (lf 1368227) (lf 1368227)) (node (lf 1761367) (lf 12818087944) (lf 1761367) (lf 1761367)) (node (lf 115457138689183988937637950) (lf 101158828245028) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 136352529449080))) (node (node (node (lf 1188963496839159812) (lf 1080983768276009050) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12349489300) (lf 136350717116492) (lf 12349489300) (lf 12349489300)) (node (lf 106994141370981130044981282) (lf 122606687060006) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 120952453627964) (lf 3309867) (lf 3309867))) (node (node (lf 14161191059) (lf 79171280273424) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 8855301946572114755638) (lf 516151) (lf 516151)) (node (lf 13429734148749317144652) (lf 122610311200838) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408225)) (node (node (lf 121506572230805) (lf 1135009369000722456) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893197967) (lf 116554675683404) (lf 13893197967) (lf 13893197967)) (node (lf 16577781975) (lf 8117396131735627300876) (lf 16577781975) (lf 16577781975)) (lf 5100560408)) (node (node (lf 100617059360903) (lf 864776896805077020) (lf 100617059360903) (lf 100617059360903)) (node (lf 8120967253) (lf 115455096930312) (lf 8120967253) (lf 8120967253)) (node (lf 2105473) (lf 115454224400420) (lf 2105473) (lf 2105473)) (lf 1080959575597277230))) (node (node (node (lf 15944059559947) (lf 864770297587499024) (lf 15944059559947) (lf 15944059559947)) (node (lf 135802102669479) (lf 1080983768611553370) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929278100447367282850) (lf 111057050353712) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 115456506216516) (lf 3440955) (lf 3440955))) (node (node (lf 10537312389) (lf 9298275985030361579536) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231119008) (lf 864793388137316410) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194287) (lf 1062972122370768988) (lf 16175194287) (lf 16175194287)) (lf 3482023)) (node (node (lf 1319063) (lf 136347495530520) (lf 1319063) (lf 1319063)) (node (lf 133605361377491) (lf 1135043453861691468) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599003) (lf 8707809035685718540300) (lf 16980599003) (lf 16980599003)) (lf 138551552344088)) (node (node (lf 12550758539) (lf 9150539909450900865052) (lf 12550758539) (lf 12550758539)) (node (lf 9224371956933029609626) (lf 1062926485121916940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1157563659344281792) (lf 801734196187250730) (lf 1157563659344281792) (lf 1157563659344281792)) (lf 864793393975787578)))) (node (node (node (node (lf 1335435) (lf 107215269396544) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 1135002774884286510) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995575837) (lf 105014500835364) (lf 51132995575837) (lf 51132995575837)) (node (lf 3391763) (lf 7785185328) (lf 3391763) (lf 3391763))) (node (node (lf 9731956871) (lf 92368641196048) (lf 9731956871) (lf 9731956871)) (node (lf 12953526441) (lf 7896071250339426730030) (lf 12953526441) (lf 12953526441)) (node (lf 1974501) (lf 6375899196) (lf 1974501) (lf 1974501)) (lf 3162439)) (node (node (lf 3825410057) (lf 117659019165720) (lf 3825410057) (lf 3825410057)) (node (lf 50033081294923) (lf 9298239979323086733370) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679251) (lf 4563795976) (lf 7852679251) (lf 7852679251)) (lf 3506559)) (node (node (lf 6509830169) (lf 837761900137103388) (lf 6509830169) (lf 6509830169)) (node (lf 5704818709) (lf 1135024762163822678) (lf 5704818709) (lf 5704818709)) (node (lf 141304224653533) (lf 990873288056471572) (lf 141304224653533) (lf 141304224653533)) (lf 102265857007674))) (node (node (node (lf 1105927) (lf 963886881576763476) (lf 1105927) (lf 1105927)) (node (lf 11289920815357025861650) (lf 105564391178304) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778327) (lf 115461539381284) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 945857082321043512) (lf 3522847) (lf 3522847))) (node (node (lf 9731956877) (lf 837748700628860944) (lf 9731956877) (lf 9731956877)) (node (lf 855786745484361882) (lf 1080959575597514798) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16040960235) (lf 120952655151172) (lf 16040960235) (lf 16040960235)) (lf 3359067)) (node (node (lf 8043618171440365453450) (lf 1135002771930857496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 59929625468997) (lf 963875879816708160) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023543) (lf 909804095509135372) (lf 2023543) (lf 2023543)) (lf 1116982327450206224)) (node (node (lf 160535408844834) (lf 7084369465202851627036) (lf 160535408844834) (lf 160535408844834)) (node (lf 7986667591) (lf 6375735304) (lf 7986667591) (lf 7986667591)) (node (lf 2105567) (lf 120952453464100) (lf 2105567) (lf 2105567)) (lf 864786790262095907))) (node (node (node (lf 2885902347) (lf 136350381572192) (lf 2885902347) (lf 2885902347)) (node (lf 65424767508519) (lf 1117005968560816206) (lf 65424767508519) (lf 65424767508519)) (node (lf 1876163) (lf 93464864096298) (lf 1876163) (lf 1876163)) (node (lf 3326257) (lf 945866977925742652) (lf 3326257) (lf 3326257))) (node (node (lf 14161240211) (lf 9150512881256066826256) (lf 14161240211) (lf 14161240211)) (node (lf 1564855) (lf 1116992771199696950) (lf 1564855) (lf 1564855)) (node (lf 16175177963) (lf 990902981514461258) (lf 16175177963) (lf 16175177963)) (lf 3514795)) (node (node (lf 121506840682637) (lf 963875879145439256) (lf 121506840682637) (lf 121506840682637)) (node (lf 16174932113) (lf 981902372551442508) (lf 16174932113) (lf 16174932113)) (node (lf 2039929) (lf 945832893065166860) (lf 2039929) (lf 2039929)) (lf 113262784528408)) (node (node (lf 8486285992611741450374) (lf 927827290380402716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1549304248956272724) (lf 129749620613128) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8658034801) (lf 115454224416804) (lf 8658034801) (lf 8658034801)) (lf 1135002774548742190))) (node (node (node (lf 9887797112474035109892) (lf 981863889643962384) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7010591510958326464662) (lf 136350717116512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564549) (lf 129755190755376) (lf 7852564549) (lf 7852564549)) (node (lf 3277117) (lf 1062960569982206022) (lf 3277117) (lf 3277117))) (node (node (lf 1237015) (lf 837755296490422296) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 9150449853951027707962) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 81366276538376) (lf 16040911023) (lf 16040911023)) (lf 3228021)) (node (node (lf 1269911) (lf 116554675683352) (lf 1269911) (lf 1269911)) (node (lf 8043744303020015894674) (lf 981897974907617358) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846250203) (lf 828743699055018004) (lf 16846250203) (lf 16846250203)) (lf 819744752848519196)) (node (node (lf 129205167055019) (lf 9150548916650155622428) (lf 129205167055019) (lf 129205167055019)) (node (lf 53332555817037) (lf 1004400583371014164) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260675) (lf 97860561813552) (lf 3260675) (lf 3260675)) (lf 927848738104918074))))))
set_option maxRecDepth 524288 in
private def p23705 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc33f46cd8e0e1b3233ec7070cf91976383865c88af1c2c22b45f98e1617e2359c70b0d6516de39085b68dcf1c6c2db46e58e3e16da371c71d0b6d18fe38b85b688af1b8c22b463d8dce115a31dc6e508ad05ce31e81728c6f18fc0b9461f8c7605ca302c63702e5033e30f80ce8013181400446038c0600222ffc5ff001117f62fe80088bf317e400441c3835e11e40e142b985aa0ae2158c2d505610ad616a82b4856f0b5415b43e7887a0f9a1a7c441069d0d4e220835286470bfc191432585fe0c92190c2ff06410dae180836a930f0b744c34e9d88863a72179c2db05e53c4616e8f109e3b068c7794ec38bd23b0a781c4bd1e053b7e1818ede9dc714b47714ecf86063b3a75ac47d1d693b561818ed486330bf418c4ecd88863b3274fc2e11d3d18262168608844f0b84113422d85c208b21acc44706b10fc622183f0865b0c0c196432b86060caa140c2df05010a1616f8284850f0b7c143437d860a0df2163c2dd058d0b0616e82c0857f0b7415f41e1836e07820eec1b703b9078e0db81e2870b0c141c2437f860a0dfa0edc1b703b50f2622283c8878f11141e3427f85be09fa141c2df05053a4e0528e92849f06ec127420183720802197c303065d0cc6181833087070c141c143c3888a0f0a1e2c44507890bc616d82f085df0b6c17743f988860fe21fac44307e90fce22183f287ef110c1fb447588ea3c72755c1a91ded3a962228ea48e130b7c75544dd836e1372314c7090c5118e631c81729e8700dc186466d8e1219b27a0c1f1057d3cfe09881629e7b14e479dc30d0d361c0a79cc0c70c4d3cde0d482f484471754111818e9e6b06ec2bc8573049d3cce05480a500490c3617d830c8fb304e43ec4da5871a0e841ce8da49e6315dc21685a49e5f0b840508e9e9e5b065c1648f2b824a053a511c1990dc2053c31ac6910c69261e2bc82c0879b0f6c1eb83cd130d244e5118917051a244a511c291051e288a794c48d095d0e3e6d4838f1ced189e17d803701de189c1864f1b9e36249a793c30507613c7e78f8794825f04bc04181629e4b17b427285a29e4711142ab83c89c4b387c6c783931c493c864b382c912a93c7e41382c910153c76233801b03c10b0e16e82c28cb312d402d845703da1b9c34186589e3729241458a2c9e3304e41624f178922123c2ea4f1583e20b0211ec1b504793c4e1198aa287030c1406b83809e2315e41614f0f965a27ac1648b0685e717bc1794f0d860a0e02307c6d30c1d3c2e0db848d03b90876049821c858b0b741624f0985ba15e4162422b85c208aa6bcc2db03520bba6b9c2271ae313fc27d847686130bec1844d699ae235a46b383351af135a66b88d73066635a26b9c3391ae335cc6b8833f1ac53c1e6c5811b1a393c162ec85989cf30cec19b8e789e0706cc03081ee9d7f11ec187469b8da61a6a36ec0c9006a0e547538ea301dd189636986248c4f1a7434186268c5f17a4164819702560b5436a86d70dba1c6438886df0ce618bc3468ebf029e3a1c11d80e50512095a780c485091a3b5a77fc5e509de3bf636d8efb8dee1bd42874ef989de0b64119809304353bde2f782f49deb17741744ef3887617942244ef183560bd22d5c087010616ac02380249ddf11e401581c09ddb11e42c884da9dd719443204ee99dae17ac2ea4ee78aca159c2ea4ee580c207b2330c70b0cc139f608d8d8c9bb33764240847d1cf937666ec84791bb53b8e070838484d70b5c13546958c1a1a52761c2d31d853b86016830a849b009474a824d05053b7e034832c8cb71c6432d4edd887611240a68edb8dae3b66388862e9daf15d42b9847683bf06dc0ef4ed580d20cba17bc2db05ed3b4e2bb842d0b4d3b4609383e89d9f01a41984ecd8af60dcc1fa4ecb885a16a2764c43b034a3b0c2248ec78d1a3b1636f86dc9d8706941764ec180763a2c0124ebf8ae204ac15a416b814206ac061416982d205d40b54319890e011418c4ebd83823aee028870d8c861836386860c9d731bac3224eb78b1e0d1426d43a58b1e0e9429d4eb5835e00c40e14eb38966135a758c4b509ad3abe18584db0d2e1bae38386ea9d5b164429d4eab8ab6045414146a58d4a1c2c3494ea9872a03240784ea78902070a752c55b022a0f1a751c6470c471bbc3114ea182f205dc11585cb05093a7e27b822a9d3b15dc1fa4e9b86063a6a26ec48d03ca09d402481e089b3137422584d89d37133c039832e9d17034c068818e84530b8411446b5888e14041ac45ab82aa056c041818f01a21ad22d4c5a90b7216aa35ac1b7011600940aa815b1d151a8636986a08d3f1c2c35245fb8bf61a7a328c70b0ca1180630086b48ccb1804332422585c20892326c70b0c99194e38386529d331b6c30cc6f70c313a5e087811300493a56088810d00490bd616d82f48c1315dc09983f485d70b4c175460789de179421e80930346112436a86db0c12181c35f86190dea0fa405c833d0a193a4e2e085bd03e608a24c5c3d907ae0f2c4c54e3d9c7a390419b8e489c7b0cec1a08e3c96cb25dc5b783d316c9392e7498e4b068638f2749c33d066e390a748c1790302059a0e0c1af03811f662e085b903ee0b12396c72d10461ccc11987c48e5b1cb43ec822f0e793a3e1188235114d1cb611882350e593a360238e8b8092063a744c231046a22ca743c1a505d1) (q (ReplayFast.packedGroup 6 0x8ac809c5bd05e92e8e80780a103560bd42de822b08ea0bbc14485f30b76067c0b5806703723bdc04283dd14222bd45bb810508320c4c36c866d04da15245d190119d2e0f22807c1ab201b0a7c1774ec180ce06e47604b9f87aa2e7a7f7c1991fdd402e14781050a8609b2804c3d507b62e12803c2d50ade13b431f4e838ada3b92737cd690e3639bc1a18e82a00b0f745b240db81be036c0c7500394722a147c089ac940b105c20c83ff140940061b683c29fff3ffc20b841b12053ffe4bc8419121d3ff607c81629ff7105c20c841113f13fe6082810715b13fde5b7897307b62d5a7fac13105893fce15b86750d0d3d360d28f4c9ec715c47b14ff183423be42f3865b0d0a0bb27f7c1250ae2100c15b8fd19fa205427d7c1950bb201e47d74fa18c7e3e827c4c079032a3e247f6ce990171040e09881028c6307c4162461d8bca068c30e46298152075c11540b386da0f1a058c12505aa0654059814b016202d430f8629024102ce318862d0c52181405981209faf14047eb4feb83323e227f4c56d0b353f9e119850c9fcb3f440a74fe39fc228242118b6e9fc3106c20b89ea9fbf1ab436d4fdd822a0f22772c5db1dc93f6e799822a9fb30c1418183f2811b13ac0464fd7815a08aa7eac6370d613f4e09b818e9f970a6417b85bb0b7a3f2a31ac63502a13f4631986788e2b04942b7871502a13f3e0f982289f9b0b543398605056a03fc11d82829f8f073411382250b963f1a7e5c1cd1f9308ac7e3c18705093f160f88f15815a3c5230ac6150d393f0e30186569f8316040fc82c49f330b747cc4f4b834a3d2a7dfc13d05853ef6075814c9f170c4c74c8f8a9f771b0436b4fb985d63ede0a88fb58c661a327d9c09501713ec67be830c8c3b13b404a861c9f5f13547c94fad9f0e07c417a817502f23e0a7d5c5c51ed519962fa8ef0820707c478441018206040411e86650bfd3ea60f48f7f824a3dfa7d3c4d3041d3dfe1668f7e9def06ac77b4fa58266059a7d1c6c10d553e86378850c9a9b04c478445a78b76170c2d34d4b9a9a35241998d4a9f3f154c2ea4f9d863e3e6e27983509f3315f41618f978a4e17527c2c1a91c4317d417a421b89e6086a70cc1311f0901fe019807e867738841a0833b1c31388670d83371c413e562c082c49f27024c277861c9f2307c47b581811e113e3e09282c902a13e3616785dd05d5115e0ca8f89059a115a7c5c093045e02e27c4c41b0bb60c4a7c3c1f10b7216f416281811ed53bfe1198efe9f0b07c47c1cf6b0b8a0b127c0c1251eff15bc15b4511839a0a140c38e9e811b02340b885109efb192c34e4f7b8ae20c7c1f44f799d2a0a127bbc58307f11ba6271847689e30214040802488af15bc09282d50836176c0cc843b0daa1b5c3398ed90e020adc15a814f02a2166c2cc8ea100b612d429080c700f2135c37486510cc2115c0f6823d0a8e13c431f4f75846a3d2a7b9c22f01263dba7b8c03b01153dbe1758f5101713da627782311ed13db60508f6b83e208a27b4cf551ecf3d14286471389aa176421181270ada0c7c2cd871307d11c562cd86358c6a1c527b2c12b0ae20ada7b1c12b07d13d8610082089dcb3b941894f5f891a077a7aec13307ed1c4e34187129eb704f42c183f69eb303ac0a745af8b960f22288c2b703d208a2285c5110b5e142a7abc19906253d560cb8f538bce0baa7a8c61b0d193d3e05082289e9b17a41754f4b8bd20bac763cec706253d260a88edb06253d1e2bb83f69e8b1a3c37d4f4186263cf676286f89e3713dc1144f158a0208a2712cda51c493c0630086989deb15b41f34ee58b361c0436b4ee183520bda76ec485095d3b460b986e48c3b02e4286861d0df53b2623f8f3c9d7f12147944eb78ada1b7a757cdbb08fe370a753c4f7044d3a862cc84790b3516ae01d85aa84470b84111465983661962317c4030c5d093616f824c9d0f0bec757460787fe181a6b9c2e11ae539e60cc8edc922700ac75e438f9b4a0e3a1d2c47907491c8623c8eb68e3f0b4c764471d85ba3d0238dc33d1cf1087616c821c8e330b8478a471792263c6a388c1b71e011c3e1698ef48dbb06bc36e470b85f63afa383c2fb1dc11bde25e8ee48dbf10f476846d382f63a82363c0351d4d1a4624081c0889317ac2d241bd835e06f2176c2d305d9086e16c821a83df06cc0f741ed836607b2193c2ff064d0c4e21d844885fb0bf4189426d85ae09b20e5c1b1039509be16b826e84d30b5c134426785ae099a159c2d5056506fe0d781be83d706cc0f5423f836a08fa1b4c2d31d0d0ba616982e885cf0b4c173430b85f60c2a183c2fb060d0c3e17d830e86030c041b4431585fa0c5218bc2fd062d0c6e17e831a86cf0c041b343e5887a0f921f4c43d07d10d4622083508c6f1a4431b468f8d221a3a33dc6910cf51876348861c82e71b7c0b946338dbe18ca357c6df0d5d1a0e36f86c68c371b7c30d462b8dbe18aa004c68300111a0634186808cbf1a0c32f464b8d06192a30ac6830c29184634186108c071b4c30146bd8da61af2309c6d30c251ade36986b68deb1bdc37a46ad8dee1ab2067c711019d1c06388870e8d831c4436046a78e221a9a33ac7110ce918fe38c863e8c0b1c6430246bf8e321afa354c7190d5119ce38c86728cd31c6433446ef8dde1c02367c6ef0d9d1aee37786ba8cff) (ReplayFast.packedGroup 6 0x11fc619465d989e08e611c84830902332211cc65d04722f841cf8fb09827003c00e808a97c300e40e086490d3640ec609838b0619197611c865d180d1b7628f8eac8cbb00d481d8cb70382191c37786410d66032466483950a3e40f436e4239a0ca11ac22e825117c22fb4647803b037e190432286510cba2fac6308c9d009a08e40578c71046f084c1728236847331c45f58c61193a01340d885c104260b9410386f7047232bc2828c5d00d213a4798808a97c340ec5f08fb092570a34148892a97e701341728213207d08e6109823897d70b74170905897c30e741c58cee976f0b7417084c520b1135e0df8eb909ad2ec61198235125d19fe16e82e118d5013660f8bc3009a19fc5d88039005a2eda5d8cc4f09060704324860f05be0b8424681e3007e2ec40298be09763047c5f0467f978632a46198bc9005619fc0de468188d6080233fc6490c1e046608f905c81db031c0648c27207630fa026cbc305be0b8424681e3002a00fc005867f009a11fc0768c39176e2fec0168119074e417434a830c81db03b408f811d176103b623f80390382192434d860f00a641045d8404d98662f246388c07090200ac08c81c10c921894307804d015e02d45f6808b02821b740768cb7018e40ec642467f97860b7c170848d03c6005401f800b0d0230cc5e48c71090200ac0e086490c1e19fc5f580af016a2fb40b0808a8cff12045e4802b0382191c33f86490c1e31c400a803f001632f45f9811f009a02bc045814118f232725f9c481179200ac0e086490c1e31c401f8bed016a2fae08f804c8d030b7c170848d03c6005401f800b1e1607945f5868107460e448348ce88d0311fc5f9802d061a300434e80af0c961a0464a81c1184602d45f34c95811605040e08c2f1846311463cc2e50b260b425f9c47f18f12fae23f82df05c212340f18017002a00fc0058f0b03ca2fac5f98161011602bc6008c799f622eda600c02d18012fce23f8bf318462edc5f3802d016a3006186869500a12fce23f8fb097d711fc1c88beb180200e40e086490c1e2fcc8348bd498d7083c10284c504012fce12a903b17e6416c63c4c01a0d230fa5f5c38702c203f25e1c2df05c212340f18015007e002c78581e51856323c5e1848300720704324860f00a22fac057808b05be0b8478581e5178630ac01c848303821924307869b061a2fac6008161072e3262600c2df05c23c2c0f28bc3185600e4241848d03c600fc600904720852fae64a8c6b17d6010c82d506d99fa0e8c67a461f8cda187a835c46309d141a681d8254a0cf419c12d4fb180723ec2833c25520cb0b7416f906381aa093a830c23504662a7282fc4c31da93ce61d38f38a0bb010c029505b816a014282cc0670401415e8298206a0ab00e40e086490d360c2a759c3351d65414e16e82e1200b133c039820096cb2d945b0900512dd41365b2904d12dd41464bb904fa09e2b7a5b2c3b716ca0f441ea8972a09f0a2c1478b2ca09b0f745b0504b931e0ffc4ca4607825615c430348e787aa0f7447348eb91d622141e988f0a09321cc1468876a08f183c08d80528c07180c3244c5d89863b3a62cc01501150c1e01c8483060d307e60f8c59090631727d8cfb10381317601c81c10c921a6c186839d18b941161f58ecea08719240e05041874e0c3281fc2df05c20b6c544ca89051e24ba81ec53906030f54180503b85ba0b7c81cc0e10a5a093a81bc4c309d12b5e5a6828f15ad40d601a80ef1d460702819c523019a0c02818c5c10b9e15a2817c1c10a7240b63778646a057148429c4fe789de3f9a814c2d50ade18fa334c6690d093df62f381a1046a3dba2dbc68f0b6d0c1e1838f7d03813e5e0dc81b7044d14ae2958f96a04f15bc2cd5025804a3ccc7e75023806a06f2303c2330c0d408603c819502a13e6e04d8f9a82db3b14341831302da0fa280fc02b0902404e029870d8e1a07027f0c5eb0ad13ece04e809f00493d467a882ec9f03049415ac56f05692e7e2ac8286962f176c200831295db068c7d949ff8a92042c1364997854a2b320b5c1ab014205ac80982288cef106c0a8416b83562c540b58ef7014206e40f48067201e40540e2866513fe3f8404380851f5a0bd417785bb052611d44cb8ba91756281c58b89930cee2bb24cbc997175a13545b749979f02265c80f8e97173d3e0626a89e716062b6c4b98677859a3e04805866d0ced407e80f89969fc33bdc0b58075201e27fc0438fad03560bd42eb8fe0a03f0f245cf4fe195023f84491501d88461c527f0c9ab146e064c38a842314a527fe0d58b150cca02840b590150442403c03a8ef713fe3f840cc8929124a176c20d901b0e2a3dac48a501b89aa24627f0c1ab162a27fc0b5900f010e23e27e8c1ab05dd2e8e241830c962b0a84566c5f305ed27fe80e83dd1746176c0cf81ab014205ac0339015038a403c0f481b900ea199404380851f5a3f8417a82ef0b760a4c23a8acd1386041418986d90cda09b42a4901113fd2b367f0819f20362b3426a8b07024a0b347e84acd8bb6067c38a8acd1fd6041436c866d04da15248088b148e2b0b3438a501b963a0b3480d4fd19fa23e0280ec1ab05120bba80dca0d163a106c7c081251fa12e8e0b5901b010e2e8a80dc1ab0bae0bd25d1c1ab014240540e28ba320330a4c17750179d2a00941218282a02b))) (q (ReplayFast.packedGroup 6 0x2a4a845c3dd14f92bce148828b15e542260878382a10f0904788508584823c440bf82869e77041479d45fd8c1a17f2841c3dd122d0fc61fb83f1026e3c32763c5e91d8e0da2383c29f0e0d2e1e1e98b869c973a2c08b4d598576063a386c02b0e1934b606e818e9a37392c6ac8d53066a3552363cd2d1a3634c43638d04a103121c18d470b866a1c2a83fc13d026a0e0a83ec11505092a4e2438a92a0f7065c83cc2cf0e1d41de36086868c6b049c31a8fe8a0eb17142de85a282a7106c7f58edb02a541ce1d38306a0e32ea44cc8ba187a62e82837c04903c128ae4928a47051628aa823d047172941a64928a6707b229f282dd04713322e541ec8ba8a09b259c5a483d9167509d602482748cd3178c0ce8668a08f411c4c983d71301411e1ee83db171d1a862a181051da1193e1ae85028633193c350831884eb09d40f04669a01619a417440298052344a821c18701851c1e0d582f680fb184c03e4435870e10d234ac02d00a21a54383504182620b0a81fc0a1044940f636d86f50a0d40961108502a02705d40c080c2a013069c0b1435586aa3b527f8c45d08b209c432f8017049d16ae0db85aa89af11f426b46218a4618827f6cf9720493e4e1198f929edf06847b7424d88e20932743c47b1d0d3f4e2a98fd29d0710047414677833219da7b4c5e71ed13dce0d08f729dd70e747ea4ee389123baa267c3cd099d3ab60d18ee293a3100c756402f805e27427eec2351fe13e7604d8f9c9ef704ac7bd4f7583463dd2730c1111cc13e061668f809f1b065c7c646f783661bda1b4c5e906d118262218608896b016c0f6c4b503d93f5623f830c9fa711cc23890109f73156c7ee4f8f8912122c2ea4efd88563bf279dc54304d53c0e0f88a9c9dfb0db47764efb803a003c060815f01153bb609983f49dd712fc24284769cc3074c1424765852e0a8c0ee47638ec61d9423b4e57832e06840ce886c90bf157c826484f909e0f4c42f4e53834a06744ca4b9d973a0cfc19a8e60973b395c19c8e529317066c0cf88f0899f262c4ca898b079e2e72216c4cf00e610b419844f989f211da771c23301263fb478e471f8bd21c7a767c4431fa53ae61d0839f19993ab60938ea983320542751c1971f1d2d7e146828b132927f622284430832100c5af49fb888a110c4f189fb07fe27f26a5c40112f11b1e0d786c71dd61bda674c6a10c9103be75180ee9933039412940ef806a03ba64ac1b304261bda63cc0412025305e1828ee304b12ffe60b8beb17fd313e03a820897e70ea45f946158c2a0c2a625c9eb08062dba622cfd506a130fe222844317f530ee22983248c030f748044317808a121c18b45ff8c0217fa55acb3d172e08c455a434b869a0d2c7684c39888a110c5f54c2f81f20592615c5c70b7e169210dc09b0435309e77e83129847307c1764c218bca3bf478e4c1f9df61a2a386c70d00ad072e10981ca97f7035c1c24bf3888a110c1bfc0d706fd2fae1828ee297cf110c2238be189860caa54ec583027a0b12475c2cf059a253219dc33b1a95239e47388ea952701140e549d1828e3aa24d9c57707e11c0e261832e8ddb25b41ee8b568d6f06bc3634667899e0cc203ec05d067a01f2331c13307f1197e13881e08cbb15e42d1465786860c2a329c5c30b76168a31ec1f702720afa310c0cd047e18840e0463b859a14ea311c38705f5188633086408a73065c7dc44b1890600e40e041c9809a06c416e82e10392071c31e85f909620164100430181da0962003c007047d0bee2418fb0800703b46198be7185e309c17d8bfb189e11fc290839d000630848298bb717d630ec62584b1066a1644776853b0dde1bb2001cc4f073a148423f803b185e172416e85c105520c0400180c5019a30fc29c853b0e061a6c187862102c203e42d28b108c4330bc15485c905ba170407e83a9188a16944e88419163514e616e82db0b2631140b083a913920b3c57c43018552148411f86670cc6198435b86530dfa14ec2c88593189631147818c3b18ba0f8c1f5836b187d0bee072825885cb178c176423989a6081a11bcf3b0a7503c6144825481db08e46278239207619745f38c3301da41945fd82dd05be093c0628c3f0722147c0788539006e08dc34c830c846f00dc3118601060203ba078c03707223cea076d03b187e0e4428f846b17d6308431d8c4b01da03c429d86fd0d660dac1f18ecf1876018425e8be081e340ec61f839108d62fac610824b08e2013416e82e11846084c6178593188a03c40308c3b18ba08dc16582cf152610ac4d9423785ba0b8416d8a8f153a0b3421589b481e3013410982fb037606c416e82e105b608dc54782cd136a0584041808917f6009401b80f1007e17e43104237809a084c17282cb059e30ac0f582510cae2fec312803701e103b631d8c4b2076001c0768bfb04a230ac617846b17d6308461f83910a3e08dc29c8bf3184508de382865f0dfa00ec5f58c21009a17240c18be1097a30ec0348c5d07ea058404580af046e308a5f0c65117d630845f0804c8c7711ac5f58c21207630fc1c8851f009a12d431d8007185e164429d86fd0ca22f865f081ec8c7711ac5f58c21096a40ec61f83910a3e30bc2c8853b0c761bfc35b86eb06d6307c776463b85f601340d8863b090e30e260fc3e3066a3b3c61d4be18426308a32ec2390cba) (q (ReplayFast.packedGroup 6 0xa245ce907521920954125898b044a08140e784f0931708840f343698a2a425c729850109fe13dc2e285bd06d228244ca8ba910c22e0c2f39075219241845b78b190b4a0b2409283fb05d21a343198683029e3dec0758ba520e22e421b4c5150142425c729850109fe17142f48369040e089410284d3039e01d4042808113162c743ca880b1e3e43e44194b1d8b8a172c01290c90496096406b852e9317262c54e802510b220cc41d83ff063e0c4c1a386a70dad0da628a81f10bd2394c2e285bd163a0da43468ec5062644261fd85a4963b17a427b85c50b7a13ac2d185a509a60fec18986db0dea141c50682c91639239e47391078a2a43fe0e68b21852a079a577c1f11fe9239e473851509ee121484c498b826a0b1247bcb5f15dd239e28a84f70b8a2c8444288f3119a23c447b88b71316179c8838ba10d1a239c1ec8ec511ca0c4c58b90ff1dfa23b2883c2cb040e07c446150f986d210647da8ea29643145405084f709d62c845a48b51169a176c87289db165a3fac26a903c9643145459081e70442081a5ced0f90ee92c8628a84f709f6140484b80a10512079481f81f103e62c84060820e964343944e78e5309d6172c06180851daa40445b08b651742179c346868b1d8a1bd42838b9d09aa0fec1898bac939f2c8416582cf139d2c8650882c91641435e4c1828b15d13d2686b90989e273c4c46d4b13882e0c4a558c5d30ba213241008b1300d6063a45dcab1046a22ea738c4290b4139be7bf86791d8a3faa6b4c1a31e911c6e6b48e6f0e360d141a08e709e9301e420c8f48a20b06e410251039f9a1b527d4c0f902d13d662108f58911b19cc7d4488b9116223416688bca1bb135481350618b8a16f42d285cb1f7e092486e852e91170b2c167888a918f41844638b38a20306740c9888c956322ec1178ac6918f08bc55848ab918e238c11888aaa13312fc2744907a132241a467c3dd0e4522d645a88cea19312fc840c4e708ed412638085969e272cb41178aaa968303841c145158b7a427c28a4ab9a202081a54fc5c50b9623d612090c9058522ee5a782331549145628a84ab119101160229080916f22ec8248291051e22da45dc8cd110a0a2c45d48ef8026008404548b5916a08c447a48c99d1223a41ee8bb0915b23bc46488ac91d32a7c47448ef91de08cc1178b40953f3c4c11a910891df2a7c11a8ab891d3441447748c9919208c44744f13968e08bc55f4e89a2063a245a6822f15893a267448f12a207440c4794bb1a20e2ec443b823110e144261198aa0a20f2594441822f1275441645782311195440e74488cc95770f4c55d50c387ba430a880c0670115007e06b83aa8023004400f808a98b3002c62c50ff91e223dc20d8892a1fb03cc0b148fd92020a3447e50fb8fce0a343a750f9904e0a2c3f9463d848218f287bc1e90409438612282549743179c1744b1380de439a57dc5e305d1145658985151741275e4eb8afb059a2d2a4e3c2cb138d437621983a904b1436606b80fca0e317142de84290b492e865898b99897e0d74244850284cf04141334b61a0e22d845d0899296270d842de8b130e0e2ada5b0c3dd07aa2e6a589c35d1732174c2e285d10b7a172c7c790d90a060f24042808108de3a5a55bcb1316c22adc86e8ba187a226225b0cb1316c22e848704b1396262adc86e83d112be08c449a4ab787ba0f5455b4b1396c243841e98b12a1eb08c455550f384622b0a741c4d51d0543c626a8ee4a1df17842f18b46a1db274c26a89dca1d7027c0254af38086244a4a4c949051a259256bcaf315ad3aee0158ebb037943a60d28199033e2402730ce61202d439e2648200940f281c4eb50e5834e021c061504382ee410a870d0e11331435e22c90d68033006400a800b03a63a5402550e3969e27641668afca1c3259c118893ca1bf08c449850dd9326258c1188938849b398412650119f96404286dc9630326275a589cabb04622d0a55bcb13156d43662e985c50ba216f47c785030992082286ac19902a5281e86a8a06a1af116c28150d5846226da4ffcb3f13fe2b52857c423081e2d9a34ac47b0d292e6623390ae865f131c1974b6197522d241188ac096272e6c1188b3e95d72cfc5b08b9916fa2bac58985e30a8642a2869c06500c6063a868c4191499433e1e8897ca19b3eec7bd50cb84823c44864c17f0505431e36983b0a18b007407e50c187ba4302861c3d5156d43061ed8b36a17f110481450bd883239e2820c24920810dce2158372a1770a240f347e78eaa0a3c3f350b9836e079a85bc46508d6140a854c4411ef615c485440b1888204140584ecd88523b327dfc2491f7d077e14182810222077a85ac36f078d42ce0ba82f4a16305fc74e50af88da140a856c241058542ae0db81bb050142a636086e69fcb122425744fd9f020b340928fe489f313f427c4eed84920b0a1b9c3731dd9429e0988f10a1430a540e690a0a14b0dbc29750a3807603f2850c24505013f2e18283c28da706ec182852d08ed0a6614c8fcb039a1b4a84fc29f05e142761228282a13715c409583e6a13310641895097837206dc81f509586de0f0a844c3c921120f0a7efcfdf1f39424e7bd8fa39f463e72159c56f056542461ee8a568e1309043844115822a0a1a511ca230625423e0cf819b113d42362f08a8294e30f4c53843198632) (ReplayFast.packedGroup 6 0x6847a880ba943708d448345a1892e128476b437b8bd6168202bc54f079101561bd83f88003015c0008054912b225450d88a1045e291a713ce27072e387a455c8c711552256877823504622252877ca130466226286dca49114608d4541422d836e08b2867c1a10ba50bae0d082eaa19b3d4405c50c982f20604043900921fa03dc7d950c1885e16a285ac495093e3b5a7b3c49d09263b5a173c5e71ece0b9a854c48508c6130477384ae8c07180c0de4c278bca066461350a1933a26b411889a0a13b0b2c4cf50979342292c1668a3093af0b2c50748df91be275a84ac5e50bb62d3a7d7c3a705f53c661198fae92fb07dc78c44c9899225f25c4c16117112b462698ad0a0fb066c88050718aa642d2830c5df21dd41362f7909ea083155484e503d8aaa428279dc28f1e753efe2c18fbea05b154c84a4eeb805a3baa1b9c57b06e540962be90409e83156c83e4355898e0d52622c4411889040608281009e7b08c450a48f191e22dca798c33b16c9312e7078db71c0a2da61ce82fa91e32db41ee8974909f312c5b4484991e22e423b4c769109e1dc23b4cf310ed20f544244f3187ba0f443b14b9997320e741cf8d8e9c9b39344d14eaf96562c1416489e89c9b28cc1648a3e9bdf01bc15d80dd027d230e4618d709b5f29fc53683d5124536962de85c50b490e3e1c78da5073e0e2c6d74b1d963a2e3a3b6c3d90ed936d6816853c9a6705fc1fa46cd8d9a1a5a5c5c40d08322e2a13ac36104e92e1e05080c296bf0b24581448f891e077258ecb1d130226261e58988963b0f645c3495392a62d22286c5e51e821432538cb5f148929be537892707a2247a537c3dd14e1142628489068f6709044c3448987a629ba13ac5c50b7a16941fd85a3097e134c244827506d213ac2e59043220a08141ae83c912fa140c87580a103e6030c0c88d331b6a2c743d98ba50f5d36d607d803c9a6717142de85a507f6168c26984eb20d22e9453289231a270f3c5364ba58bca40f41894a25a10a0a9a4bec48f20491bde48c8a3f05162892363ca3f0e3e294a2e9cf530a133d1428442f383560bca13ac36120ea09d427383690b7a172c2b48fe487db285c521823114cd09d625f835d040609d481f850309ce125c6f742758ba602fc2e880c106d2123c13a818f097e0d742818211036e0d5410184e7010e02040428587015e17142de85cb0b4a3f942af829708ea078423b803f002e1474830813f08520fb407e83c70dee2e9468982fb0d8d1bde75d8db50dee00b47648de11bca36141dc811b12f91bde6ed8d330ded36d61c78da507163792697cd2f054d1bde6da86f71ba9293e52783d31231391648c8a57052228fa6cacd931b2e0e446ca4e3f81920e4c3134e0784b6272c12a4def86d23f92699c5370cab1bbc32a4d3184b634be13882589a33005c0f04d139a2633fc68c80371d91341e0168ec89a0b3abc24084831c3d307e2739074872b0e541d383931c990e5672283951c7d2e965d28d051a0e0e446854ba5974a0e9c1c98d32974b34c41ca8d2e973b148429d4b999c3e0e846c64b8980760ea486c4b5f94fa08c450c4b41948a26ac1648a36963717946134943851a250a58cc5bd0b9615a2575c043008237ba296c52d16812b4623d8dd886d30da483a48f78592201a473c8e711ed270e2f38c1f1ea926362018b5491270a3c56847e78fce224a4a3d04d11fb43044e148f7a1d2436a3f3c29111f91c1e0d2819d0ed11bee5af88f70522251a37cc7e7173919ae2e285cb0a5d18063f688390f2220b440388550a861034854436996320284872866b163208141108b211632140433582051d3607c411080a109ee16f438384d3015e172c061904303ce06442568289079218041b48b6516c20cec28583fb0df21bec762868f120e3bcc5a449078bce0bb2300c4f709d618045b28b610bbe141c37c8ec512a60f741e8890692a72cfc1ea89628c03140427b85c50b7a13ac16985e316c2133c28386f90de23b1488484eb062618048388aeb087e0f542a0863f12a615c44c646018c0225fa4ffc48320a9270e4e189628de70a3414889408cd72c6484b850109fe13dc2de870709a602bc2e58075010a0204101903f038a07340e78b1d095a07947e5866b06d22e7458d466b8b963f2c27587e716c2133c2ef85070de61be43368ec5170619ac87488e713fd2e0e2e285bd221119ae189884120e219aa3f3d0fb05221f9a58dcd1d1c0a36dc70384830086133c600466b907221543b5882d0fda0c7c80583470d4e19aa58cc4e51731282679e850a9397035407e49c387ae25723a6c291051a1d32479c633029514262f3850891e32e241e9898291db3d147a945b18b620ada1e6c601079a433c4bf48e7a1d206740cb890891bf237c16582cf1395237e58d82c91415233607083b0918707c412489869127270c145890c904b07c410343698a2a239c1b488cd0e7e2d2428a84f7169a140459985e512ce067c412882709fe17142de907521921694596906107f60f6457f831316761b5483886bf1ef62d121b4c8e70a2a140427b8e5306d2040c39f88f311be23c446d88c30bce17142de85a51e620fec47690cd06251cfe05090e486d3441c72988e706d222dc449851511e21cfc3a084ff0b8a16f483a85a521920fec8308ec70592230a1b4c8e706d21454050909709fe)))) (q (q (ReplayFast.packedGroup 6 0x263c33b8ef71eda252c790890c929719dc4a58999131e3bdc4b38977020602841158927039a26546548ec7083224324c7c94b1332330c33b4955888a3e7a4a5c4ab124d19de4a588850cee259c4938235095626624a5c94b121b1cfc486494b9336265408180a119ae08a233bc99b132a176c7d689550cee1b5436b86731db21c0465b890d08360b340928f7f204e3aa4461c1e90ee7134c6274677932a19dc65b890c8cef3fac4cd46598a56093a30cc45d09d1151e60f88c282072654081899b197a151c27b89990bca16f427586590a1a0c4c26986db0dc2186434787730cee259a3b9c1031336151c27b89990b8a3d4c7c682cb121a2bbc4aa46778206266c2a3850112f616f479b8ef1121a221466b8c4f15d919660cc81a5121a3cdc4b341038a8e13dc4cc84eb1706040c269850d034606944428ef712cd040e32c890d170613dc4cc850112f617942de84eb1da6263c4bb8351020625521a8c31f0ae204ac7bd83e90d8a05bc35683508cb306642a384f7133217142de84eb0cb2143426985a28cb310644bb45478a8e33244cd454789ee26642de8547110a08d44b3909f124d151e49384f7133214044bd8cc1121a335c81f8feb0dc21a3c36b87011db21b5420d81990bca110427582110ee607344a5854512aa3eb44b382cf0e1e274410245458ce6106c2b781251efe0b3481490271d4219dc2a285470cb1335e0f481f11cde2552660c4f7133217142de8f3715de259c4aa8e53046a3304165856f110a3b940438fa6999313dc4cc82751987221411a8967209a249a660c4f7133208d44428927132a32f41b4899a997b105c4bb4cb79af20a7c4934ca992ee259c0d28ca91de61b6c37a86d71db232da4e8c96700ea021c3f38ea313a22554781898e996f259c118893d0142179c872835d0fce25ec276850709a620944aa8caf841e01d47514ca992ce0fec20884192096435c3f38c9d826603e40d38164817b2b5c4cc40b7816e05bc05e4c8f85ae041431b4c8582fe0b0a63ec0951ef931c61ff831f07d131862aa8245050d0fa61898fbb07d130ce1648f55024a3fca603c2a112a12fb62f982a505e118963128983130b17cc15082f08c4b189448e49518bea0bc23aec57d1dd9189614f862510f61d74482897f0bc244344c2841b213e17d44c08f1d0dae1c045f68951059a39bc81381e904712fb6312887b1f5a3bfc4994625835618925e4c1ab16292a4e2ec90dc9413282478e475d83521896177829f12390e561ca8d948c27204c40780248a471d743ac802489b71264251847689af170c16144b39c96063a17fca3f1e7a295211ec52d04a908b624284e903d7118c22d84ae839311a423084ae836311bc23084e8829311b422f84e8825f06e4116407d85be0434696802f8aa20a0a003c007040e31c40178bed036200bc5f682e105ba40146578007198630cc75a803100fa1922017c00719860b8416e9005195e12cc17f807501da32746198301190a11f40df86410c961984017812f067232f45e4802b171232dc29181c8825f31c40038cc308fa06fc32286eb05ba0b6c26b84db0462161c2ca8cbd02c243b403dc2cd15ed00be0268c33000e330c23e81eb037d001e64e8c7105ba0b840038c7d098a080c1008bed152630cc0188c7d037a1904324864b0c4a184c0178c85025e01ec0a08149197a198417082dd200a32bc17f90c50752332465b84810a42072606681c9047901ee619803105c20b7463e9005195e017403d81b1816a2f22097c2e105ba31f48028caf00ba0bfc02681b102f60b7c16d8c07025e051c063807b0bf208bc0e389be805f0b7416f903904a232dc664802f180d2a4e638800718fa080c5f6825b186600c46478a93190a08ec12a4a9385ba0b7c81c9065196e332428e838d2225001e6198c9d000e31841018bed009a00c40de81eb8c8219345498ca8800f30cc0f4820500ea03b464282a91992120429081bf0c821944330800703d531f6026821318c131260ce81a111012fd67a885a297bb27845ae841b16ad01466248cc100a2120c5ee90550886111c76f8ce10a320cd467b4bdd97ba335c2418039088e3af41b1405197ba33ec2408bf519ae00c40e086490c1e014405a8c7c99af010c66b40e3826e038a88ec1a7010e059a88cc13b223114e603c8538a23704f42c182c2a23304dc012432986da40b480083c50b86155c0bf8e9708ee0ca41fc51178aee0fe27bbc13d1eed443e2bd857f08ed43d687a8b729e0311fc78050c5801a4312648c48b0aa611da25ec399197d0c2e019910f0d4a0c2a030c441087a018425e8326990f321c1288c9083df0c840f78424a22b005c07e4c1999d62e2460c51138ac640ba887c441087a443a888c6990d760f82212c43d08761092780c391061a3c041b3c43d087e147c1b344258b1e1092190c441087a12cc19043e182360f82887c05d064507be34f86ca8253010c18a405f8ca2017c0f781290bf108f6291823ca21b17bc178510b89660c92884c02700a13af60578ebca20f106c1678f749d8f0694763510185be15442ea50fd8a7e172c13681c504551ba626f86e88ccf01cc3334e8d9d1a078a87dc1e104ee1752817c481205d149629485250ba943e62a985d50a520f1a877c48d03c1420607980f71e6515362a6854b08ed3d4627090809dc317cc1508ee08177) (q (ReplayFast.packedGroup 6 0x3b643808f9d1f36206c7bb87f90cee0cf48134475903e06642ed8813084605042c3802100260c0c182873301161c6c18984370dae3ddc76c912b0ff10d4640982990f8a3c641ae873285330a642c2835102d61e1c4148475104619ec33c87f90ade204c26a8d63103d19e633d8351053216140b5882908ea208c88988150f0e008c00d802100260c0c1828f770cf2206a33dc475053216141a8816b10521e1c22f82cd0ff23db484c88248cf31c4c3094351853205ac1a8881b0aee0c0c18283f902ea19ec14c82751e9e080c5c343518cf60d44272882286a3444c40a88130b0a1e1c40f8403053213b42f283510cf21fe233dc023003600840098613103e444c40a85850f0e106414c86790ff204940cc8361104613b42f28ef30dae3b641a8881b106a10a440b8199041e01d47de87548cf309d47b645858e7e0a6223ac36105310a6e181871b10250a66894829b053211d42c2877b0f220f745f687948b0b3b8412e801b08ce0c146bc8f37053e16ec0f08f21078e449c3d483d10f6d11d63a28d79053e1d1a14cc29b225211d414c82931af21dea23ac7811af20a7c3ce427784ee078214dd1290b0a0a6c1fd84750cf619e4182872f0fea218c75283d310a51cbe39787350fda0a643d74735859a15bc0ca8d631fd6082e73784d30dae07a476c820b00ea19da397cfad0fc60a643d046798cf63eb414d819507f6444c00d846706060c1412e82d7020a1cbc33c87ff100e110404a8feb0daa1814091812710060fe42dc85c5213e0bd40f08cb68cf30fec889867910721cc61ee83d3107643b441b4679824a041416b81950882025430281730c5a19e433b8f7f00ea43da397c195107a20344318441012a049464786e11e3a0f744348c0710d519ee14d91130cf602543af467ba2261c9c7d6829b032a0fec33d87770e9e1d442b782cd024a412c14982f10ed61dbc2dd91031e3919ee88987271f5a19ec09287508e4f11043af467b8cf61b843bb8feb0ed519ee16b825d1f5a0654238801b08be11b423383050cf618dc07f810b0e4e07843bb87510ec63dfc1e381e90b96089a393c47108be11b423383050ec60f1c2dd909e8be73a6478e4475a25217bc88682f502f2448474f81e5052611d22a4c53f0c7d0a6e39d801b08ce0c1446787270a921cf42f98743221a38840bc8e9f03ca0784752829b0e6e0f443a045f39f5a1cc473781e91e3605e47104549919e1c9c0cc91130e6a0fec27685e506263b1485987410be6444c39a8441060a3eb439882d50e721b9429f908b05ea1cbc0bb8549078e1cda859c5e507f6233c393819922261cd41898ec509da11041828fad0e620b5439c86e50a8615043978ea50e6d1ce618183050ad615bc2b887430e7217bc85983f8a1f705d417b48cf9dc2233c3a05019835240622c2d12921f61612433d12d10c21794433512d8bbe178442e512790c21dac1ea884a959b06a456650fb9f0a44822c2d1290042004c04585849fb30c141d5478b87a61d122c2c20f0f16444c8968584906b0c0c18289b28b0b05242fa84f71f5a0b84238801b08da119c710895102ea05e40be8fd91d3e161487d47fd8ade0b346b1478ba25e3eb418191330e36082c41a878b0ffa449c4165133829244c62fa909ea25f444c107912d89ca0d8a895c0790ced44a689084ab0f49449e0f48e6ea24b438c40d51238482095240cc3c51031409e1669026a2430d8c889c5012225447e3fc856d1eee206a889c303015a0d623ccc4710046096c12c8297049d1cae395822f0f3143b62a78fca89eb0c0c27a8358a1c704cc7ec50dd84623d2a422c3dd07a64374422854f107d43761e98fcb107d1ad605686b4a1af0904017508b85360bc2835c12d01e60592832c1a902c9415626a850ca0970a4c4a84709852e1c22776ceed14a9405611a8a449fe7167c2ce85d49ea73d4c44d4f9f9f3e29f26eac2cb204d27c61ff8419082227c26b1c41b03323b9269fcd631a7e00cc6ea4d63806200e46b14fbb882e10445354fa7849e094a7cfc89f046628627aac4bf098217527a9ca3f045e285279ec41314b11e5e3d18729045e1e5a79cc911046621ba790c177030e405222cc45920d53bb651f823511353b4e5248a3b05962a1a75ec1f10409356613c8d5893af0f5c4eb4eb58b3e0ed2754c5511fc1396625f84c51e9d2c7e4918a7f07b629924ebc91d07ba29a24e6d0e313ae27341678b1e93af0b244eb48ad915a3a241ea8bb09ca705e42de82289c9707d41034b9b87b22e6a6d7c86f122e08d44924999821e26626d3d08b1505368e7448bb107b622aa6cacd951b320e746d14d95873e0e8472c4d739fae3a6a696c235148533ee4d589af07ba23e2537ca6f1b5d33de50e8233114533865298cd7a1222462664c5ef0cb9330e6d483991b4d33061f58436997b11fc79c463988d618e265bc179045532a652983dd1231313e107895d80ce081a312c62512b9307e272820697070e2c17d49d1814208aa4ccc54f078d0f9e09383e68ab706642018312822b156c08a463983ea35ca1f7ce9b04110d5e26583ef066101b603683570659033e0678638932b147c817498f882a1c7a30fc1050c3e3cea4a5c19500f23e4a446c4230e2a19dc269862d111a081a486c28b0462142233bc125059a054231ac40f0c690f9e0cc84031de63eec1f341038206) (ReplayFast.packedGroup 6 0xcdc18486930d321a7c35986ef064a442c2258453096e12e40648ee50a66398a064c199087e0e1c1fd83b907760dac65080c90196053c316863f1cba176c29943bd860a0ef230bc303060a21547bb8429100e20b443182cd069e19e419b83bd9caa0ee4728435f84d610f4093868306be212c41c8107a2261f4416c876b020e064c1ae873b01260d6c302882d10ba185c03c823301710d7e341826b07f6066439c83bd10a220dc88987cb06be0b3c1648853100217ac2bc8f250b46213426986a989de08c4286435fa2261f2c354873706be437442646a9a2261f2c1178f4a877b09ac341873907a61cf41de875f09eb444c3a543bd87a60fec10883bd0e861aa43af84f501461c8a27ac2e3060613d41ac85cb1fc20a2438f835d0e591d0e2f48199024e0fec511874181ca3c9a33cc3051aba0ee46af43bd812617a41698199024e10f41c383bd0c0a1b542ad43bd860a0ef41e086788e7b17a40cc83fb10760d7488987410fba20cc03c8f8a8e730fec14c86c107a6008c00d802100261d2c3af835d0e460d6c29186b10edd1b0614c87cb106e0d7439b835b10562134358c0791d591aae42686650e6d1aa616787768d07049c1f1814104d60fec21b826f109620b41f482990fa21dac0c9809a87d30c7c1a78127032e0b24403809b1d7a1f421a7c303060a396c1dc8e5e84df049c0cc826f063311c4011801b08be0084236846700261d8c291831f01361d2c14c85e906260fa436a85b30d521afc1a783b907c9026e18f82d91f3a13cc04d86ab188a1b041de83e484df0664093843d060a0f4c428882b07620394137829905361f2c1508f9d01363aa43588c8f0fd509be18f8199024e17a41898e790daa18bc03c86a910021cdc7cd82751eda1f2a135c3fb06060c147528fcb078a43b429f85bb0b86172c07f817f02ee061c1fc835908ea181c135867104de216441d86830f2a20cc430831f06311a0e8768305078a061c1818fcb0b960d6441d817f0b860fe442c853f01fe181c13586710d5e1a0c1fd88331f3a3dec3ee8aef10151b661ec819f108a10bc58b886a84df0c141e2817702fe1b641ee83d70ec209bc7fe874484df0fec0a0826e8db30c141e2817702fe0fec3b583db10823ff4137461f863e3ada303c30521da3a943a787f307ba1fb223ac2890c0d0c66762868308e909be1378305078a061c1818fcb0b960d640bf85c307f23a941ee87910fda20b442a88390326049c16b8f3b087a187c338809501361a0c39d87d11ef63db4403426f860a0f140c383031f96172c1ac817f0b860fe407f853f21da3a941db80230036008400987670e9e1dd43af87450ed6148c0cc81270bc20c7c1898c710db21b542d9866d0d5209bc7ce8319069d1cd687683db07b22182399c303060a3cb439788011eee211a397c197024e053a37cc76707a6215233dc031132919e6733830505f6377a32ec1850ba9184e2a882808c1304c415f460785ee1be22d6c2751e9d165e120828104fe170c642458588fe30021a8c3ff21250a6e14d802300360084009835d0c26161440d83511052165c0bf88350852205c40f8305079620622c2c815103e0a6c1a8882905321f1418283ff063e3e7484986ab0d521fe436086d508ea1e1c098911d010e10bc40b83cb2086206223ac6df0b5a156a14dc81f06a220a42c2883510360a6c03a829908ea208c3e287330046006c01080131d5a0ffc3094585853601d423a88230e660a643e283fb1d5a207a14dc81f08ea208c39982990f8a0a6c1fd8ead0e660d4441483050c0e206c30485848c0f1ccc32e83e305321f1423a88230e660fec78e86d50cb63be40f483511052204c21986071a9a1fe232ec351105210bc2c2c81300f21e1a14dc47510460d444148305106a0a6c40d84d30b0a0ff41d5881688eb008c00d80210026184c23a872e8b2f0c0c182911688eb165c1fd847506a220a42f682990f8a139433c881b212619743fc467986a220a42728299004211b418183050cf5165e23a83511052139414d447586a220a401080130116139423a90c1102d11d623a882707ae207a23ac4a90f490d4623a881f06a21e1c1fd8401224911d623a84d3103e176c1a8878705321f1433c859708ea134c2c38299004211b4181830508623ddc10082068cf73ddc7b0459788ea0d443c382990f8a19ec21588131036135441187350e660d7c40a8fdf0b2d1cd623a83510f0e19ec40984d5104610ac40d881f0bb60a643e281a30e720c4a33dc47509a6207c2ed83510f0e0a643e28679a1c60a6c40d80750cf61ccc0d18ead0626208c36a86a90e6a204a23ac8130cf2208c1a8878705321f1423a90e31036165c39cc6d50d521cd67ce872f86b6205223ac58708ea0f8c21883510f0e1c6e07c8f268b2f207c20b85db0e360c4a23ac81f1026105c2ed83510f0e11d4181830510363ddc21588170e5e0c4c36b87010b2e14c4413873502c21e6239ac299004231aa397c81f0cf2208c38dc1a306c21cca33cc5870a0a0524107881f0cf20fec2c2867b86a2021c3c346798a0a207c1a887870b0e438c40d84010b0a0524043829a8b0b0a643e284ef0a0a1ccc39681a30a1911d618183050ade447a1a8c58706a205241ad858486a311d42c2835106be208a2c2c81f0332176c409842305321f141818305102a0c4c36a86d70d52))) (q (ReplayFast.packedGroup 6 0x8c04d8bc90535026e00d80c907a61dbc1fd81a51de61b5c76c800900ea0c0c1828087069a3a8c3a88f770df2049c18c40218ede01d41fd87231d5a13d41b14013803603240a780090042004c04d836b0115026e00d80c90ed6025c42e831100120fec1ae8023028e021c1a68193019613544318ef708520a6c37c8127063e026c13a87d1069e3db40a240cb8ed6006c0648009010e0d340c98147062201d41fd8303060a032c7bb8429100e218c2ec87148197006c064814f0df20c7c06782fb0195051e00d83bd0191025e00d80c9094e025c083c3d107a61dd2011c8390e621d7a00dc305078a05dc7528fcb0b7643b400481070b960c0c0c385c302fe0fe4011847506060d6404383631c420a6c04383030036119c0a384ab03c20a9c115872b1c0a382419a8e0c828f05842728f270861041e7e585c306060c141e2817f07f216ec0048437020e3c2410185a2820f43b401080090026022c1b088671f9616ec77888e705360c141e281771d4a11d403a83fb020e1a341748f1f028a0c4c1ee86d70e8a1d4476c8ea2828b23dc3c841079d8a18cc18987911d46201a064c0c9053605142f78107001200840098ef10115051608380c90536002403a8145015e1aac42588530bb61e340cc83fb06060c14415843709aa3ddc38a8800828b041c4778008820f00240b0884b1e4e0172064c14710960324429878d04d6157c00483fb0042004c02e84290116211c1ae826f106d03263c6846d08ce117c2388763033a002403a8305059e212c02e83b101ca054a051c3d906450176238845f08da119c1888145107d002600483110192002402e80978696218202ec0c90012028c02e823b07f6025c217842910aa1e44093843f020e095441c82a107d20a6a04bc0090146025c2538148819300241e580a3012e117c23682f909d20324192834c8193028c004809708be11b417c84e907a60f441e583b707f60c4421483270e4601e4064432786ba1d7c1378766864b10bc1af42f98012028c28c80968533179c118850e81470ef40044097860a028c04b80cf067a0a646b240a3860a028c19383371aee0ee46b6429987723582067c303060a033a04bc343066a025a051c3051cea0ee4734409786060c146b583b91add002605190ed0012008e011801b0042004c04b852282db13b45d24099908a210204bc82d07ba20ca004c0a31f96172c1818305078a061c1ac817f0b860fe430382d701fe43b4752805d07f60be404b8867013205b41e08141032610dc14c886110b220ec2ad831f0daa34fc35f800885330504181830507f208ec1ee883910ba13b47888600813343b4192409780ba028c1dd81411f96172c1818305078a061c1ac817f0b860fe430382d701fe43b41fd82f908660e1c1e08193012e218442c883b063e34fc00486c50d7e1ab436a8f9b06261f742f48298812f03fc18183dd10aa20e418f8d3f024e10f40c982d705f2002436186c50d9219b4356863720163e6c04a81c50fa23cbc39d4009824e06d436f83e50b6603348198c450d72025c04c8008878306d417c83030ed61dd43b3875f0e4e17840cc8127063e156c69f86d50d7e18141f28097013203342ff9032877743b40b683258e6a1dac191c3d70ee905b67e585cb06060c141e2818706b205fc2e183f90c0e0b5c07f853f21da0fec191876b0e8a1d843ba87670ebe1c9c2f0842f063e1ddc2b6816d0ce21b94279874b05320a3487e4323860a0f1411d832307ba1e44420817702fe3ff2191cfcb0b960c0c18283c5030e0d640bf85c307f243b41fd88610f2a216441d86d90daa1afc7bd82c31015028e42580a3107e11c422f846d08ce0512051c26b0e361e3402e83fb0606157c192829b0776214c214884b108e20ac13785e9106e0c8c39b80a304ea0d621ddc23b059e0c141d8825501ca0a243998fb520f50c9638d878d0abe0b8c1dd885321ee0c921ddc3fb0852212c423826f0d810c9642585870f1a0c0c1828e6f10023ddc21b426b909611c422f846d08ce0c9202ec26b00ba0eec0a3878c864b0c9442841478e36051a1dec02300360084009882d07a6148a1ddc14f00ba0d341b583d30ec2017438d834c86d71c6c420435f90820f4c3b0434d8f161e42193c303060a3a041dc8e7e80bb017419383d106970f543b5432780ba09ac238845f08da119c425832587ba1d8a191c429108e049c1fd80790e8239e202ec26b00ba051c188c14f10820c264228760829f0f2c1e7876a828f11c422f846d08ce20fc425814587b21d8a02ec26b07f60c0c182835f00ba212c42381991eee10a440088530e8213f202ec35f070e185c02e80c9860a03241dc8d4105f63592064cd6105f634f202ec38706060c14064805d01960bec067ce6d07723992065c303060a37741dc8de280bb032c1dc838700ba374c33d8e6a80bb0174019833706121a4c34f83250896114c7648fb11bc1032e1c383050196377c17d8e66819701740a38145033210fc18283bf0782032c2ed80cf00660cdc17d83091bca1a4c764869f1875033e02e83051bae32d473b80310b121a44817864108a61a7c1a5832681970c140658dd71cee00c42408db50d21032e02e843f05f20c14019833706121a4c34c869f0dde0c94191844b08a61154188834d0a6617e467680ce819306641c383fb060a0d3c02e83bd0066) (q (ReplayFast.packedGroup 6 0x1c421b4c0091dd10d7e0048ed6869f002474a434b80123a5a012c00900490c9e0048476864b163c26c431f830619720dac45d03690c662ee831e85370e6414d43118816187a185c5dd1ba90a662778298855f0cdc18542ad8aee39c210cc473043109ae14b90d684cb069462441378342286a02ac13700a9098e2f4909484c3002410880f11e65097e16b86a084af066451141b588ca431a080c1b50201093617187e68473064c7ac42198aaa093210ac41f17150726055804a825f0a2c3344011825e0c9c008412f825e0c94008812f1d5607220a2c5e50289072600881bb01e208440e4825904aa03e414482a3112a0edc10c82150f45086642d876d1085085607881b90431072600881bb0392096412a80f9052a251c078821103720edc6d1905b042a086627782390a1108563a6826b0fe1004600883bd037203c410a881d10420fa4277820709a60f045d24215837606e40978987042a0d3c10c82c9071108660dd81b9025e261c10a834f0bd20fa421d83bd04320eec07882d9036e1e0c3c982a9055613bc11882071bd2134c7d0825f0a11086610c80110fca1e8c0db8b2084330864131877e843306ec0dc812f130e0854164834a842b06e4097826307ca08543bf8011183e1f9407887ef04620cf43f4421587ca06ec0dc812f130e08543c1821900221fda10cc1bb037204bc4c380f1077a2024118833d0ff508561dd80f1036e086412b82151bd5095e0dd81b7043237c41dd82ad07ca06e4130820707d204bc2728257220a0c4403a8785078220840a88edb1de509860dd81b7043237c41dd82af055a0f9418c85e9036e315c02683e9087604bc07882d9037208c412b9105040e0ef403a87b10f2620bc1b4841902a237cc31685491fe508661dd83e507d209940788217043210ec09782d903720ab41308c1f06bd0fa60d281a303321e14188872486bf17a42f085e510420d7c43243e5837203c43c78257040e0c441de84d3103a3da442d43c18f0a106440743bd864a04ba1ddc12f07763bdc12b43bb87821e8c09781b9040e1394882807507820eec1f283bd05921de21f2c3c1077603c410881b90f1e29c41648df487830eec09780f103720f0440e878f0592081c6fa84e50462216a1e0c3bb025e03c40dc9105040e134c27283c10f0a2084407819909de10645d243c189a601d407881b7034a0ef4164879309de08c485d8508877b04bc07881b91bea08c43c9882f1fde106442b8dfb085237f4421839d1bf10eee0dd81b9025e261c3c18805037606e409789870fee0e260cc81bb037204bc4c380f1040e134c27287fb10121064354426b85160a343b8412f825e06e4103846108de12ac274426581e206ec0db81b91bee37fc1098df0825f04bc3d1826b025e03c416c8211037606dc0dc87b90f3e0e242ee83bb0f2e1ca46f58c6f1bea37fc04981a1063e0864156868d0d0a05cc81480ff04ca14fc143879a8777441403a85dd010e1e9c3bc819711190ede383881d033e1d4a1c4c7b905961e7a1a5c2630fc109ae3dc81bb03720afc098812f04d61e8c167877884d704bc0dd81b9057e04c413587a30f561de42ee8197069504be188812f03760952097c29f025d0bde0bb82f686d706a47d2412f825e1eb407881b90e521ec43dc8233034613bc1b58ead0ee614321b5c4170f4d04be2fa8f3704ad03c607881b7037240fc097435f83760a8412a426388e606ec230846f036e11a408a8263052e1da2131c1bb036e0454239846108de11a43098768825f03c4097835f06c50986157826104c63b421afc1b703723a9a1a7c78f059220121a6c41b1e950c8e0d2850c863f0b2c175412f815a140409740f1863e1f040dc83230efa065c07887df0bba0b3c102834b00ea1f343e3826b111a1ef2078c32501e10d2e0dc8207040a134c03a863486470c8c3e740f18f9e03c43be8323837609643a480f907b21f22078c0f106121ef418f87c10faa179c0dd8197024a0b2412c825501ca0a24174868d0c660d2a078c7df063e1f04078877d059e065c0dd832320f21a34319825901ca0d343de826b0f9a103c397434d863e1f041678197024a0d2e0a5807522090c8e18f87c1037606dc144874905220a2c1a687da81e306ec07887df06961ef42b7831f0f820b2c3ea85e703760c8c12c80f90e921f240ce870f0d0e1c042cd841d0f8d0d3630987ba869706ec0dc8608867b10647a54327810e4412192c1b9183d0c7e18f877d0e923b843ed83dd0f9d0c8e26a87c6863f0504008c1b9062200441024319836e37aa188c1b91dee19940d8820684d704f41354309837606e44c342c38b8616ec87d82c2860b00242a343038012168217cc29f1af10b1e0b082b380d23dc214dc39d071a39ca137c399072e0e2473b426b837606e42c182c684af0044882415387f20fcc2bb8438829f299c696889c8293179c6114147890a13a20a2c1a31f25041e0218eba819f15e479240cb9c7a355a064c5c30b49028e2fe805281370a440ce8a1a813308c41468ec2812f09d44e8405d83d208ec1594023852241ea010c24104ad006e1668f2a8027412436b4009860a002400d801307560c22009c01b002643b4051401b860a004c00490ed0ed621841ed83ab0131004e009884b00123f64188401380123f6402e4009812e006c064800900260f4c083802106ba) (ReplayFast.packedGroup 6 0x1ca600e81168e4f40e41d84725851e258a391ca8d051624f238dd01320111c5603887028e2300442f684670b451246008818102f211c40b14277892209da383c15308651be60e2804d031e0d3c26746e98bd6168a36fc15f02b2063a36cc44304b11b2623a83688d8b092412a46c386b20d8a360d0b708a51ac606a802481df03bc81146ad88ea1aae13a8368817b2b5c4a480bc8d532ccc1458ae2890311f42408db28d4313c41fb42bd857a080209cc139026a0092341c485206d19ee145829115bd19a654e852c8cc31364808428384820a0a0fec1fd02723e0a32fc049008e063a32cc3a906fd18ee23f8f428c4f15e42d2445f852a117a1e0c0c107810e261c481468bab088487345d18ba2047c08d8d7e8ba3343c08e8cfe837f11f40df404f809e3d522e6c04f1fe5171e0278d588967013c25945bf809e196203ec04f00f914ae02790f88a4b013c869451f809e1492267c04f1d1911be02790a8888f013c8804445809e3e3a221c04f0a550f0602783c081b7013c06d43cd809e3e62111c04f04450f2e0278f16876f013c1db43b9809e3b9a1b4c04f06d108fe0278e8a846f013c2ea418f809e063a0c6c9630796257a0c2c185031a29941e98a60831b0f646894185923a247c1e5892282fb11d42b440c7940a0ee2028c2cf1d8d013e0278051018e05f41c3811f05f63334063838705f6407c0218cac82fb173402882890b7e15a435540cd8a3e08da063cbbb00a20a242df84450b9a15a462984cf08de158c6838c3680a3031c027cbe5019a2eec222804f176a0e8401a83cd00a2148428f86a080a340bc5dd404f819a013c0288bf317b2147c1c6817d17762f3401c86a882fb11141e640cd97760e1c17d8bcc818f111c0c286ab070e1b0422380c704a203940be8185088a133c2f080f9031a1b146148c37186203340168eeb1d9211fc34986990cc21acc377823f206618ec1ea83d112110636222818514de111426785d1031a0a7c0f284ab05f61ab463940c7818e061422283b10bc1031e0278051030a2fcc22180c717fa30dc08d8cbc818f0614221804f00a22fcc22284cf018e046c2e340c7830a111426780c70b8f0bec60540c78902111426780c72069110e22284cf18720d9461482fb0cf509c622e84ae82fb06142228443089a147423785210a3e1b2436c84cf02361ae40be8385018a189c341417d9916316c13885bf02fa079417a82a6830b171c0c2829705461ac4361844d0a3a11bc290851f092e1b2436c811b0d721b7c6458c5b0376197c3b285ab002e19a412746df888a110c61c83851a32315236cc44508862ffa364c04f00a22fcc1288c8a8d631ac4360c6c118a51b0e2af86c28d8b013c0288c4317e62ff2361c6b11a0e30dc015902e8d830bec66646b1809e014475c86b1199a30741c58bf319e11ac675c804f00a20e741c68c0b17e632ea223c6b1185a111c64984831c7e325c61c8c9b197a320a358c6b118091ae60158c788d63013c0288bf3192e30b45c18c928d5b08ac55b46ab888a1782354cbcd1d922f92350c44508862f045f58bd88cf30d0c4ff466983fe0b12200c401135119962408b9c88df147c2908c43187230a2223c11b023a2f1a027c04f07f605f40c28c2b185e111a027c46f009d101e07c906487fb29642008a50809f013c22183fd16ce2dc42038b5688df0fec61543fd88de104c1fe8b6a88df2d742008b5488c7352c4b84447809e110c1dc8b7116ce103c4f343b9868a27b420089e4868b100c20d8b6a86570cac20a898c865727941fe89e0809f111c195834508c632cc1b180af19a22f4c021802d072e0ee4608811b009e184434e8ba318790ee61a284630cd2339419583fb0b8e16fc1dc8c3f08d616940a343b988c60d14195844719a20d8c0c68cdd077211bc872866488df118c1a28cb319a233741dc839707f611141d58b8488c70ccc1958447179a0d8c0578cad00863aec61b434597ce0d12195c46f088e110c231832b0cd21464672446f8a320ccc19c8cc688c7118c235846f08c219e2341c51f0a4219ee65d8c39191119e61a2866919ca0ccc6634669867e0ce465943458886111c76f8669198e0d145f84669867e0d045fc466593fa27ea17bc4170e3d0b0e47588ff05962402141c293058623d414185b905ed197620b8ec68c7318e449983dd156518e61eb83d9127918d658f89d70c3f29a41ec89268c2f08bc50c4237890600e41c882368a1f1a2c37a85d909de143a309c4ef09f9182620b8f4a8c0f068c05c460389aa1422300c195084644aa2ffc4190d6117f67d183108bf313bc0a445e1879a133c42445ab8942125c19345a18bca3d5a2c1c13d0b0642b22cdc4171de516262f785a4815702ac012454d8012194a2a4c08901060d2a2a3c36d016610a4858453f824e3bd483b907a88d311a4246804b004914ce2bb85a28a47176426a8fe8835f06bc30144fd882e4152004c0091ea113e60048fda89eb002431c44db8012136a279c00917e913c6004910e8653002419444d98012324225cc009223112de00490c888ef00247b3447580121532238c009210111b60048f7888cf002485a446180121ba200cc0090031117e0048e6088ab002427c445380123b8a225c0091fd90fa60048fb287cb002480b43c180123b021dec0091ae10eee00484f0876f00242d543898012))))) (q (q (q (ReplayFast.packedGroup 6 0x7ea376c6ed1fee0f641eb8976907b2cb459483dd12b120ee4be82c1048e0b14012817f0302012a3d5c1ad0a4a022a3aac75510dd1e2e0fc83268ee70954831825a83f7129c0fd4755922e08bc488475181e60eda268ca49045e28720fdc1fb12a21c5c1f7cfb914dd07ee31a8011093e29bc28b8ce106b61d5407d80f906520fbc24a83610022127c816832705663dc40fd875109a20ea423387aa87df0fbc68d475592a21254008849f14de40b4193810f1f72081c0fc878a8e9b10cc3a681528ea31d441e142c391be0b0c1ee875485870b0c3b989690592255a3aac9cf0ea920e607c825a906f343441ac2fb1a3d20ce38b8555050920be43788a305222262416cf95064d20ae08e8f0683bf077c7854829873a0e7c6cb48179f72205a413c6e90b863f8229ec0d9049d14de11f90a2889b14f42268536904706744834585808616123a7c0fb0e9d12fe27784be9043197c7af4817a0de015a176c90705da41845d44755902e2bfc1668b5087371d541cd481f89aa409a40ecb09165e0b244f647dd903a1f7459e82cd15f108062668200903b1f7416782c91621013e02781469037153c13a85eb060608da10ac21513e520665998aa3168a424c57f4817939e276a403c95f07a2259a0b1c17f02c512e625c83f88f63009406cc0d90f611cc607c8634819738f40658807066635521e7c3cf163904b616f834f1d9e063c096843686631cc4198481592ea2d8c1ea8b72899736e417d8e10898f131c26583b903d5204e79c89248f2317bc3c84731898e1cc2407c1a71e7d2036277850886d300441b4480b81aa2332100c579040120265278a528b5f16bc1b848079c7a354a402cef1054d1d1e16f874690073a6c10248018bd605f23ffc4970d911fee27085550ff309d42e647418e82292a3fbc2bb0d031a0412747f58aa20f923f9ca33147e0b2c52c47cf924a1f3c52343cf879e26244c943cf879e2e6a3f8caab154e0f7449844558b961714297845484e3119413847ed8fda292a3f7c2cb146d1fb61188a1e8fd70ec41da83850852051a3f4ca3514860b2c53547e7948629ac16789a48fc31f8471347e584ea42621ccce17073238523f1c205098a051a3f0c39d0732386a3efc2650a111f764e489f9059627523edc3dd13cd1f5667b8a828fa321e446d83dd11ad13a672c8f4f04ea13a23e7c29115051f36314844a8c3311ac30c46c190f2236c1ea88d48c4f387c71183371a9d15f612082c082c705dc0b143c1817e0f02287c2350a1d06ce0ce81b28a27144c360438989820e221a2c4190689148e2058522860b0c2418244f99f2e13e227ac45b09e906d623581b483fb15f43d040a5814a07f22bdc5ef0c4d01562bd8054879707141e541b389de243202fc1b300bd0c8e27683228f9708d486745c785be171a25fc419184d11be25f846e87cb42ac1f247a59b1638146db8faf1c1d1cee39d87a513e51f2620c841713611f1e1e185e08f8b03e47b84755872e1d521cdc39b19851f0681c81f90da51d561ce87548f7b0a5c01747bb94d2290c148891c8f73291453f829112451c96635809d21c911b6855846c86a325844a68963125e0d444ad46fb8df61c923dbd0310d911eae3d58e411c9e0cd472447b181ba063a3d7c973129e25e473789028f0b1e1448e47ab818e1df23d4cd250686349a3d3c7a90f4d1d063a089288f53425c16782c914791e9e4d8909d13411e9620f842317251e8e09a83ba8f430924160479f8b5214cc21943b3876609623cec34b078d037e042808106961d2487583c501be0eea3cdc19f12b11e6603782008e773fec39d479781b60eea39dcbdd082610544f644b7896e4392009c5db00260c4a196c73b046d01c6038832c8f2b127c19347939b720c1c70847918aee08da3c7c0f301ee00923a8c5c30ea10f2e02683ca8f1b0ffc20c89a88a57105c295428785be0d3c012818f01ba0a1a381c0250e0601523c5c2a71f4d1e1e4918a45051628a23c2ca430516289a3c1ca7312520f4c5404781847e03f2204c32b16ce2d5c20489e6865727c4195477f8efe268c20889a48eff1054868477d94ea10344d5452b884626aa1b8c52b1e460c9a087c10f06e11dee4898dba8ddb1bb45ad4779869e0a9a3bbc34b069e15723bac4190e3d1576245855c8ee70b0c4874771888609523b7cb570e3e2c923b6d0510cf61bcc4ac467b8cf6413a08ec11d023e34023b5c19b11211da626781e686e30dc41e247678b0215f42d547659272430c5604763946e15bc54047618c722aba3afc47f09062b446f34755873636c23a9c639155e24e41ed8ac0899f1234267475189a213623a7c0f500490ece81c83b28e530054394474d8a3e3c320bdc17b0316030a09fc7490a4a04fa3a5c273046d1d2606080bf031d1d1e2aa82368e7b0b841138229008e1cf20f0c04703c11d167eb83628e8717ac22345f189ee084407882e10be211d411b4741851628ba29fc9ab14a6291453a84230a7d1cf61e581e088630de4218473b92aa155c193418d831a189459a83d3166d06360c683d9079e2cfa39cc8db10f2231409788b88e4b2b543928b488e6f067c43b4735823e0474684467b8cf60a3c5674733967226041458ae687370e7c1d0839b1cf515562ac8555064d045e08b85248e63132c11b41ff83fe0c9a396c18f12aa045a395c4c5064d) (q (ReplayFast.packedGroup 6 0xf247a38beb075609bc10a80aa822f1114327878a80e7018c0bd806b090a01cc2b2849704ea0da2039d04302f6121475f8edd1fca122c79189d10b9a01ca055c3ed06761dba039cc6b040a01cc055406b80c6079403581170612080c784817f026a43ac1dd411780d6018c809830909361d74004406b80c601ac39f80870e49007e00f83b480d7045c24d806b0022002424281e500c6080c81f8085010212b405784e106ba417c33085e1070e0eac1ba83bb007e2adc5b28d05106a0ccc6dd411780d6018c08b835d20bd045e2cf849b00d60044004848506be07940318203207e021404084ad09c219841ae850300aa0e1c00880af111a00fc55b8d05106a21a46dd40558866015438190eb02fe06243a6406b80c6410c25681e5040a1364035809701920f24055cab71e6101ae0f2820509b2126c0088009090a018c1ae9013208605ec25684e109a60a241fd859f0b5e025c289851f10aa239c55b8b6516c202ac4a9880d0ec9018e270801100c601ac2bc8ff5214e080c08b815f049216aa0afd0a705ba121476e8fe5091617341288168822f01ac031801109364094004406b822e018c00884e109a60a240e485670aca0c0c2d58449085e01ac03a8203010602240af816102b23f4c18085cd09d607f42028895079e1f7c0c641fd89ba088c410406b80c6045c00881c906061124102842d06c61ad4635806b06b213ac44a8d05085e0fec27085ab0a3a157c0a0858709a60a240fe8265147e0cdc31382d10a6a19f437f41fd912a41a42848ba51489072600884851d7e3b747f2836302ba020c044877903920a9c0128243173d05767eb820518d61364125411789a6121427080630022126c00484ad0022045c04180890cc2054c12c81b50bc1054e07c85e0822f07941b18fd7095a081463584d900d60d6428a84eb0512369421789470fbe416a031c06302a6004427085ab022e15e410187a0822f018c2bc82dd02a60ee41b185010022138408b85aa82a7054c0318edd09163afc512415383ca018c0088363093600240a9820303f9054e0048fd7022f1d747df8249022e05fc12c866b0b9636941e48658822f081442d8fbf0965018e08b84e1090a018c14b8fe504e2054c609801106c63ee42f087eb01f608820a9c72d06c5018e08b815318b243bc60982030022138424284d3080a0a9c18184970b5606b422483fb00c622548518b9902b9088615986e482a7045c102801109c20d8c39683030b5606b422482211fae0ecc6358729205a10cc1bb815284430a247858bc304420ee2396c205090a3afc7f284d91fae216c1ac44d99ae64012259c66706b1045e14a8116876708141b18fd7200a31ac558824b80d60d6208bc01109360024242835f035a092c6098c59076612cc21080c90b82223442b81168967004424d800904960ecc0d6848500c7018c0da825880c7167c62c8c13002200241af82511ee20ea4032806310c219ac2e7872c8767304c85182592072149c25687c6849706b4008849b001212141af81e509c2081412584d90842369406483b30b82215c07a80fb0965136612581ad0022126c00481e5036a081400484e1090a096407a80fb0752218433585cf09b212ce27c8c6b0f32005403584b28497004424d80090e8a369410284ad03ca23ac01e8259049640e427c838f200a22ac19d86ec8e8b1384219820503ca23ac12c90390e8a054e802879902a523ae0f290c50e8a31aa472c1cf004923865438a7f083626ba1bec37d071d0f461e883dd1269233e52b85ff143923364c0887b046a189244ec8e5167608d45ca47e9846a2c923f0c16101f21f843f443379a8e384419b8e129133384470b839d09950c161828f9091233c5433386b4911b06d43a7825890b706e40c0806b18d63c441238251007a029a0abc15710b51ec60e2804d0372087c0e781f30f61222662e83588667300468b83331a2920d6489883490d7020c04480248ea30714026875090d3300468644059e2a40fc1b1432b9802344210ac32b080a0852433caa704622db2432d0f31755218e17d8e1a8d430e041bf84650d412186004835f0a5d217669c82fb1a91206611a88e08ea7251c82d82310ea5123e08d8e3e83b7076c247804706b11b96053835886a313bc37240ab8e3e20641ee8350814f029c0554857a14a06d612881b48efb1e343be40c98b760322173c4ef05cd0f1e42b83c682bb29948348a091139055e0ae8157031d1fee16f84e70ff519a612c8669071d21662228edc88430044273835f0b490a6e14d8421083e296214dc9b1083a268a137c26f0535102642c8906842b0cac10a84088fdf0a9c294cea50bc10e2e54087ef14890b0654e852d05810a6e14d8e7b07163a12160c2c1057e14a483f44058812101420f8a0087e704cc1f9473b8e762f7242dc00b222902de03c80b690b33d14285446f88de051a42bc5c30b96173c19646698cd240e22c0cb2916be279a2bec5810af9215627883f890a7294c79e8a4c8f170f343c5882c90a338347028db70cf23512426c35f0b4520b61e6882c90970d847a9484995d20a2c59d428f851e0a445694847914a226416588968227044c0e4484582c23dc2421c89911120b3c452424d849a26fc480828f13b5004e20b801280e33c2454e807090830654440483f834606644364401883610020fdc5190956) (ReplayFast.packedGroup 6 0x37c26cc36100a9037e0f28295040e126c25282590f8200441d880df0bc10fbe41b8aeb07de1dea266c79d0bc1132e79a85a289870d2c875431f90ca2d2a13ec27d135d0af6333818a80df01bc18f84cd057913063af8dd88577036415d85be897f0bfc259ca71217a4282237cd291d763742132c2651e9626845098a47097e28fa230c3030dd109964d58a19148a099453e44438776410a132c4ef13850336066884e844f0994113440d84ca10340cd88ca88670bec6e0443194fa294c26a8a80885f226c45084d51149103e207841b14e910b60c9884083f307e4103440d84ca089c4b141b5836a0944032840c836b10b400883b104b206d481d8495093e145c28d832703f213343a59038885b0194103440d841e313c3e28258880b07347eb43ef95d63002113c1a30e6d078678d81e1044d0f4672b8900877b2ca446b822f154d0ede4a1895a876710ec21f844116f90dfe7f183b716ed0dbe4ac8975046a21e2063c52b076626c2055c0ab018e279c505840b1401075676a880282ef40e40ea86d280cb05dc0fd806482ef0194255837f00ca05dc1f782a682ef38840bb85f509be138c0088a6f1e460f1c230836f0c690ede7f18a1108322eb21d9c41915010196032837f894e0154008837f07331384273880086ff096c58c84a704aa035430c8497090a0044178837f06c61b0c102803b014d0e1627086c886ff130c3db9036868b3ffc484426184c21aa2055c345015501c674d807086ef01bc3fb437586c21f921b4c2970fe90cee2ab83c2866f021c4074333802213d2184c1bb0d610bc60dc872a85df176c2a2413f818204fa168c1b70df10a6e184854c850f0044279427d94f2100c53f426f890a03ea0b4c16908ba0e02130c291112509363918aa284970bc472982ee848b3eb43ea41d9833e20fa0c3c1cd1e81019602a806481ef09841de822880cb019412d80f90c6a09540ec825b00ca03cc07b8011030e11941229025049a081412582d103cd09363a881e6849731ac00a81e303cd08f631481d70b9611b20ecc06504b607643f141fd847a14a20ecc75103ce08b20d6c233117905e60e2804d076d02961ff899080cb0294116806500aa443208bc29b0e750296032829f00ca0bc412d910d05de16f40bc87e305661b0a032c05504b6029403283ee814b019402a825504e2029207dc49b064d033620c83ff1405019606685f700aa1864833825b04aa0a1c07d8065022e1eac3f1411784fa013a032c7e30c3203541278f71040601947ca8146819b015400881d9022e081402a825b019a03ec1c3825501aa06b4625801103ce126c1688009205a22b20d6c205035a1db4125885d11920d8c3d88fd6822f015412d80cd01f6095406a80111ee2045c0ecd0e1030f126c004411780ca080c78481170f56015412a8729030e40e42a983c2819b139c270858700aa096c12a80d50022428c0fe81d90b3e126c369826f019a312c466889d07ba251c40c905a819b1bec3b6824d049610646a18d671af603346ba42d183e62392143c25b1c0e00ec3f140a581aa1c5c1278c4b112a02940f88f710409092e45b80790499088e71c8e351b8e033471b422191b608d45b941d989ce13842aa90cb04b6438470390c5001200ec63584ff03b23f220fec25504b6035486290a30cfe08140f3849b064e09242ea844283b707340f340aba15e02aa0e4c2c913e9063646e8b2f046a2dd20c5c6b503b5061e0458c1300ca093c79a82c4830b08d44e9416986fe04cc350415f9d5e0b241188a9082bb219c59441359afa0c1c6c6410f8882401a06bc3ab003e0e12039c8bb116901ae73e8d1e80c70b24587405580aa01cc02a8063021e1164043807500d63b742378301022e035c07a8999030901ae02a84ad0bee0794031810f052a021c0088075018202fc09a806b0bc20c0407a8116826b0214040834b20220f1402585cf0f2d043e02a8073026a018c1018055028e13047fa8485213201d4087856705460a5c1dc873d000e0c04001889502c21f841cc82fa821f01540318135011208b414a85f7090a426481b801106c60d640bc81870316029c035906b021e10c41e2413580aa04d4039c2db00e504d60318055090a051c84c8c13098204d408b83b8826b018c02a822d028e00440f284f5052a13042429099206e080c09a815d070e0d8c46483590996060416282c282bb304c851866911561cec4318dbe826b10e421b8387153a0b0c46484ca822f01d400383010006188c85140ab96e210345d3409d8eca02741e8893c813b1d948618aba80e70a7c237406b8c32157402740638fc6015602a85ef05ea018c77b8179053e0a8416d84851dba3f94245879111120d8a031c05500c601ac6d280730af63bdc0ae836280e712147948389089101ae03180550bde0b6c2ce844505423b72031c29f00ab1384242806300aa1cfc04390e5002205ec809809d1d2231ac2ce859f022d015602a8073002201ac03180ab06061122055c011010a020475f8edd0ef2122c87580c1017e0a1c153405580e6018c03580ab04ea167c2ce801109c212143a38f0b002216742cf848509c21d1c042808100ea0d7482f8661100a15941dc85ab060203b402a83a90a5d02ae101848509d101ce035806309c21214144817b2086404c03983090af23c2478881f1022e16ec2cf835d1d36))) (q (ReplayFast.packedGroup 6 0x1066c280411b6636a460d867913fe0bec69b8335070e0e3c1cd8dad00d341141f5846b00da0e0c77d80da8083010402a8d971b5236142418065015e342c08f870c8083010469b825f1b6636a433c8d84808336146d48d8f04be36cc6858505090200ac0e086450dd63acc6d686410c9a17ec0348d87008236ac24383170396035a034cc1b0a0a097c2408db31a1600ac0e086450dd63acc6d6806913fe0cfc6d8835706aa146c11b86490c1e0d8405282771b5604646cb40d786923a6c6c440a5838a013462c804700921b7a02cc45506b100c6088827e800f118c20b80a4800701645c4800700ea000c25886490d36120c01c805902c203b42e485c10306035c06c8031194e18841548c67176e414c67e85a319ce0fe421a870a81b30e4417d40d7800e01d400184b10c921a6c6778eeb17a9016603a80ed000e000c01c8059190231a463d83a30d22191c37786650b2631b202cc0d700b2328c03a80ed19f217042e485a505c20b6c06c80730b22095402a8cf481b3021c65185c10b92169416e82db0f4e095415182c281af17042e485a500ea000c003805905c20b6c06c810701ae0c7c0438423140d035e0038107067e0b6c170805900ea000c2e085c90b4a0b7c06b841908222ad407c8345138a26f44ee81b3141d041e0038075072e11ba06cc8e900e6035e2098417060d016612f8075000e000c26084b10c82191432886eb20ae01641fd80d680b30d84282804d00b23acc67a8c7f108a019c64a8c6480b301346718cdf18ea211402c806718c6084c0f640d780ea000c00384b10c8a1bac32386ef098203b428280d719fa323483686650b26329206bceb3067e0c947588ce720a6319a065c0cb1502102c52940cb87fe0ff2064c0af019202bc1c382fb1a1e372c2c28dce8193372469281071c75009606c853d004a09e4292407186da29ba00fc189090a138403884d900220214040835d017e075400f83ab0cc209543698beb08d205fc7a3407186c201540c4817d0192369406b85b90bd6410c809835d1d6a0eac1e480711d9a2f840658b6480e30d74809801102b23bdc1b0800917f612341fb89d100e22adc6a28e031c1638141a0815e81af06246d2801109c2121421085a508ca17242bb904306e2035a0bec4e11dee12140c48011079610840be849b20860f1a1e5c1890022138477b84850bd6410c1d583c709361b4c12a43c7890a0d8475f8832831306241e5859f078d0f2e0e2804d0b3a167c1b081e510b215943fc43c7838a01342ce83cb00220024196c2750ee106262cf832d09b2139c00884e102fa0622196c36100aa079a0c4c25b04ea167c008859d075213842738a6f078e062419644cd9f561c621cccc59041d057e294815f059213320afc94f00f701ec72682a309fe3c3a03dc529099a0b241cc8f0f00f62074008815f0b52194c29688bf04b6083c627808517120f543ce8b008a5b01ec40e87111d5e16a41fd8af7052204dc3468ec51e3a2c0a0afc07b103a1394757806509a60e647878af7052214a40c9852d02be2034548452d84ea139c27280110b5a27440f98f29039e096c3a786ec873301ec40e8011073201ec413881c8a53240c29489e307a61602294c07b103a14a44f5854f1fc20a8c726452b8bce0b4c14685430b6e04da294c7db120514762f5879e899b1334787895909ff0f742c044cd80f6207400884cd0dd2139c27084751fc20a8c51f44cd80f62074008830280f701ec4e389d280f70b3c03d44af874e18ea0dec3430d2900c66e284af1aa200c426686490379133670084af1aa2348405a860f1c5a010c88444af84b234842578e331b8a38ac2418e2d0086244c0578064895f38ac6e289ff17060cfc7178b891c61128e008854902c5119e12d81590b52056427f4271802212da07ec0fd02b216a41388161049e194c76590c100220964296808301121332127c0110bd61264251884c817302e4303840c804b00940e9824e84e3083c0acc011096e019207ec0fd010e019410380fd1d96021c233815911220d8a100c01108c1056607e8eab0b5205840ac8ecb2182020c0438467112a09c410086e884e33aac0f59059214e14b471287bb0f4a421c15340fd81fa121410741a780ca083a07ec20f08ce1474257848b1fca09c40d3806501fa419c2e6451d8022083c2708475034e3f8228ac065104d144e03285a888cf00442338f2489ff0584107437da1120df20b3c44109da059a187c6cd061d13d60bd803e81a303443a443e9807e1de43a4427783ca09da07ac4ed0c05030e27a84ff01ea144c00883e903560bd406185bb01024042289c2a114dd140e28185e52119140e53e85df14fd13fe150863489eb136401d820e89e7165c37b407f8066185403f44e9846223b414c44e384620a647a28f4c8987130c594819d12e5130e0d2879a88df001c1838002880338141838db687df0fbc4d58a8114da0db420743ef87de106c2018a7306da29ea1f7c9a713620db4200432b885216a212fc36100c9069e272805482cf025412f414d832a01e40a6403f854600fa07ec1a72026059a01fc36100aa00fc10740dfa1d61d3a01fc36100aa037c14f81e5098202fc060823f002200ec1b080af0102021c1dd80fd007e0e1c26183ef06562adc41289d104ea0b0a195c46f05f60caa26fd0f51659037e15184d9041e) (q (ReplayFast.packedGroup 6 0x1ec047802f023e076c0af40e38516067403d8361011e0364036811f05d21a1433980e3207e07a40f880ff07ba08e207fc9eb16ee3dfc58340e3851601ec0828361011e0364036819d05d21a2433686870e021a343198685038a04bc133826d13d62ddc11d85b51062047c0508211099a2c1c0e58b6e81b301ec047802f023e00440ed815f01b216b404b817703d2035c0e281cf00ea0eec12780e31206274c09789ea81c709743b68361023e043c4ba89590206253c1128ba10a860494344868d0d0a03ac33686330ce603fc085826902963d944b7823b01ca25c41bc80e2821f09743b683610326041441e812f021e2c1c09280ea821f2e840d740eb8d121a1433686730b6209b206cc08f023e00bc03d81db02be16b404b817701ae073403a824f0eda2b2c4e08acf15be065c57d868d0c663a8c058c3fb0b5101ee04780b1023e09fc182815f005e01ec14a804d041e313c7b880eb00d102c6147827f011e01b40c6818500f600bc08f81e51fae0ccc0a382a3104a03641b7815f053a02c457b8b2d165623145918acf024a15bc0b340b180f60a2483d8685021e08d40cd8b5301622c12087c8b9117e236c46c88d10a86043a14ec27f005e01ec08f81e50666051c14780eb811e09fc0c2836f01d60784072811f104a1c9c12c428f84fe01ec14a802e84970a540c34225832e2562109c02f023e0a742a88511028601ea047c11f02d6047c017829f12a2023a0edc0a1002208920d7cadd025e2dca0aec21304a5050e7e381cd1316274203dc07b005e047c047c2f9209a427c749824b03ea051c1078f7104b501ee147811f02ba0dbc017811f0022023c03d81cd030e40f419988d509b60f5446d407b811e0dbc03d8121005e050c39c408f805e047c0ed836f011e048433d419b959e08d456e408f811e2b741b78b2b005e047c032882500f604845b9812f028707140f34121895a00ba047c18506de066c017811f046a2b3c04780b503ce071403284ad104a2cb403d8af720160494338811b11e5023e1b7810505ae08d440881850336343c5e281af0ce218ac04781210286348a0d7c02f03ce07141b78235201612b4596408f833618ac0b98121011e024407480e7035d0aa640a82350d8106164f48185111d0a3e12d802f03ce09fc08f802f0022073c147878f08e23f3a147c4fb08ce051c146c751041d09fe255802e84732c0c4f38f7f16e107865ac87e911a505760328824805f32a4017405188360142017ca57094e295c0ae811f02d60d841468081010a078452c811f014243944d1806d14ae08e4529827f032e0b3c0088feb1d8e1b5437086f70ce61a3c1a7802e84730d8408f80a121ca268c4ac81931656078452c806d0422294c13f823900060d8408f8f6d0b9616f40278824851b07841b08a59023e028487289a300da295c10890132086130c529827f06261b5437086730d1e00bc595895904723db42e2863084730c4c36b87011db21b54339815f15ee15bc09287fd1cde3e0433b8ea11e0a08e425a8655205500be16782e905121bdc017826b04763e04519427f94a6268c20d8a588467035c2d441e183c209d400181e114ae047c00889d1091a3d3c0fa84a10d9107861198a57023e004477684f7093a124c23b85f10e8607d40f0423394ae08cc03290748467000c886801106060ee20aec9851dd9047e08f815d046644c45294233823e08cc4c28cd68467047c898815d823e05744c288f082bb057408f89850fe105760ae82331136047c5f687d082bb047c0ae891914a62614848415da01e047e08f883d04fe057408f84df07ba437c478427f84fe047c41e427f86c209fc14683dd07790a3608f8f1284ff24c4117887884530a8c89142278006093c13a84e709320e1208fc4ad10960bfa020c39d073e0102034cd991b02000c08f8da113fe2e0c17d8679067e0cd46ce83871a6a367c0348d9a823f019468180af1b32360424182270e1a047c6c8422583e208a411281cf0b8a3af43d182c484f30b641a8427783e20afc0c084cc84c309841478945051a1892130c8491305069e13083b712f5036606c907d07a105ee0bb81a68007000c0bd81a6800701d4001830083bf12340ef426f86c22492124c19705c9089e12f8054844710644fb4215863611441d240d3a146034606980d11825084e00183c08417089c20641ed833210b20eac0dd06ed035e1b080d6839710ec17741b9802220ea096c00f025906ce76182ec83130044416418380221e2a07bc01101ed05f669d89ff1aa505de1b0820f01ae081208cc41b020f3fac10587fc81f70a5401040ed894a03ea06cc193032a065c43b40d7898a051c13a81b9098a080c27380d701b205640bd803f2086404c0f38389091a0bc41ae801f1d3603b42dd83c90bc103b62d2851f0e0d03662f5847509ea15a206bc4e7040613140dc817b0ffe080c82184e714de18d4791907105e102965a7841b13b10136272805500ca056477b84e709c2161c02690b9095a09bc0f390e104aa02943b6817702be088a026c06502b23bdc27284e709c20dd400880d7038a123475f804d0709035e008809705fe03640af8c6d1c06035c72240d9812e0bfc00882dd0af213cc06b88590b3e382c00f8215153a3d6c1ae8e9a81af125c35640a5891a0954124800880db01b42f385dd16e901b659585d9165d) (ReplayFast.packedGroup 6 0xe6c1da835d16f100e65ed833f17bd00ce0198c35039600cc01c8c09074210fc21d86b70c921af41f08bca807301845c4803880c3072c0158033198a11e465c806106ce1acc37e86dd193d011635b8c34806700e40e5839d038200cc5c4804500ff0bec5dc4045873a00b478082fb188100ce02281cb027e00cc5e8807f181d04fe0168037176500ce1b081cb073a10fc21d8f011faa1a6435d83df0ac600cc03f8c151806411401f813e838300e402281c117a20b1c019cbb303960e7401b843f087612bc78086930d322f5c2fd86bb07d641141ef8edf0ac62f145e78033177a07941ad813e8383072c775807f0d2617ec09481c0808b072c1ce802b038600b403f80451e0230620e1c02b17be0cd40118bbe8383333c1638c0c8073001401c8bee80ff0e9c21f843b22223baa022c1cd0d4a1c2a01cc00517d2001401c802b17ee072c5d78eeb0d3a192c0e14033888210fc022400580560014662803319b200ac0e5839d1faa1a4c2fd8222800b072c23c8441087e00145e58cab00860c54351864b004e070461a4005839611e421e843b0066080c1a181e1055e1a643678005199e0e74212822519a9001601981e10d2e1bac34985fb039611e415783430406110421f831505fa04a4002844f17a201fc74387210282161c6608bda844b0fac5b3422382522f7a109c39d0395080e0e580331e0200ac67581e10d2617ec669812917ad01861c68cb88057019401580d7040900ae0e582030426317c6128bbf00561a44320869f00c231dc0de905e8427084c032422186ba296a109c441087a10ec0de8b7f0406097c0de80551fa212140428081010e2a74008844108760ecc5c089ef16622c2c1a583c504620b2419490d91b2a025a0ffc6171489072e6288ccb0906072c5f141e188f6195a094c441087e04a20e5c1cb19b5073619a8320839700e4220843f008607046748314837b0d74032417d81e6029a05ac85102fa02d46a98d3b05f60e746ad40b58f5206f405a81cd090619e45798e46837b37241a18dcc82fb05f40e580b503c237246e58dcd008606f20f0c9ff039b390c71d847d15e5072e69289ff1a1d053e0d090cc825f0fb40a78211012d03c6150910c81a31d842568a16814301541074097812e03440788a1714ca293405090e5025e269448e819d06c2299c2f382e308323bcc36b86e10e021a3c17487bb0f0a072c53584d50a461ff453185831469072e0e687fb0a3904be4d282e30fce0b241828a34812f072c06882e3025e076c13887dd02ee025c04281e51c0d04be0e580d106c243fc13881e10b5a025c06b81c5049e0b8c13088e720b61bb45d0868d1d8a07fc1098ae5025e2e42109c3dd04463bca0ffc97f120a106477941e183960344256827103b643fc1b0905b05c60984473873b0dda179c5d0868d0d0e3b143808ef313e62e4c40f8b0c839712b43b041af8bb24072068c1af01a22f240e541cd846616b20e5c4ad148506be31288fd02d60f7455740d1967605ac5594003800603420cdc0030659063e0018780804b000c012418d80060fa201fc003007d06260018536830f000c15d418580061da20b3c0030709055e0018156809f000c027414b80060cc20a1c003103504fe00184c68243000c355411f80061b6208ac003027d043e00184ce8217000c3a441038006197a07fc0031d9d038e001844481b7000c06d40d9800608fa069c003046d030e001818e816702cc1b68d32811f030c38d408d883606647f58edb0ced01ee27b83cd093e12540ff818880db000c069402f833e064c4f340238046023c0854023805e047c03d83610242008c376806d16c901ee090811f005e023c011827104420dbc1ed82a903c201b6032801101f2081c25181f520e203b202ec23b1e75008e090810301c603fc03d8361011e0364036811f00ba043c16a8115032604940a18acf15c22b7c7fc8ad90ade008c21f85410d1a1a140b990290ce602320a1c103011e01ec1b080d901fe038c02e810f022a064c036802f023e10140e689d109d6052c33986750d0a059c59682e90512050a0b3c2d502ce2cbc5918b270ade11042a086e682cf0a4457d414b80f6047c01781cd13a2172c81f81e9021e023c1b080d901fe038c081805d022a0494158823b052a0a0208ac06d005e047c4f489d313da27044f589e3033a10141488afb087e15044ef90070d09043e02e810300f600bc08f810f039a40fc0f88b0707aa2c02087c0e300f600bc08f81db15950176071807b005e047c02e81db005e047c1258aca80bb06140478103021e038c07f807b06c20364036802f023e052c4e9819d05d2270434281cd022a19cc02e903e829706140478103021e038c03d814b02cd061607180d9005e047c1258ae082cf038c047802f023e092c567414b805e047c83d86850ce63dfc0f4903f039a2b7c1ee8ada821f00bc08f8289030e19ea081c0e300f60d8404780d900da00bc08f890312ea25644a0897905a610140e6821312d640fc081844109da07a40f8894f0ade3dfc33986750d0a1b9c83d85410512061c4b740e3811e01ec0718903044a03644bc895906c203fc036802f023e076c4a7810f095a040a087c36112ea09742a186f3021e1a145d0410f8ce6047c7bf81e91e2a3d3c4b584eb217d038e04780e30217048441e40e3805e03fc25680e281ff)))) (q (q (ReplayFast.packedGroup 6 0x1d40f88145126101fe4b5835d10f200044b9800700fe01d4055407f80be25644b9800112f2014c4ba80231e9a143c49886850ce61f2c2d9803503d217647b78171009b0adc781894e806b00d4055807f00be130c4ac897300a625d4011832312d61434277804c815700044bc8973082625b41fd8fa880ff134c106803580be25640298975000225e42ec807500fe021c43c803501563dcc02640ab80ea01fc000897900a625d4043803510f225cc2ca8ead009900d643c805f12e600044bc805312ea008c4b5803515da16542f9407f80ea017c261895912e600044bc805312ea008c055896b09da0c8c30e85d3082621e403f896c815701d44b9805312ea3c544988145010e21e202fc05f201e246202fc973000225e4029897510f202ac7d689311dfe3fac78e802f08263b8402f896c815725cc0008979129e02ac01787af0ffa230c04640ab9af20a7c48c405f80be2d92051c13104821c7203fc00112f20b2c167894f005e03e419b404d9e2a24c2000c04d0146000403f8e4512b2008c2d483fb0e3e25ca000c07f0001009e87090cb0ab20a6a000c00100a625cc43c80ab08ce028c4ac8975009a02cc0af8825004e24c2059c0b11ee900063ac822701461d64000876d02ee0204042845f0b76170c02685a2800302bc0558023009a383468e80010c1a190c0df8db68157038c4b980a312b20a240118ec30d1a3b1402989750bce156c4b8898f12da1c7c1fd80ab00fe25da055c5770abe217c05580b30b760ab2051d04d123101fe3ac804d08c1017e1fd800706da0eaa029c4ab1231009e277895903420b4c4bb85e30046009c14c84e902921bc414485610cb600b477c821d055607142cb894e804f13bc049895903420b4c4bb85e30eae1d6c011876d128204dc7ee80bb029e01fc346868500b612ec013865b043a071c02980a30c16042402f8042835f13540d741b1941a0a4448541a7839628c20cdc03b02f50566032800986c200220a3c1e7091a078a09ac4950f2904362a88a9f0482165c7b681de81df3f842f585c309160a1a071c0fd005d038611b81350f2616446e090731c39035e10b8042818b305c1d8409784be02aa014c097130208c43124017802e43bc06b80c5095a12ac2e88dc91a1e088c0148dcb20ba184434e830d08f602ac6e640c581ae088c06280df01dd025e04b88cc81bf088c2e8811b05f6349206bc39501c2094a01bc291130100d64ac897510f231f44b54029806e00d401440cb8bd60ab203ec75108e208aa036c0110972198c62c4055819629440e08a7a809f214c00ccfbb15021074532400980ca09c403280ab00aa006422c81b101ae0814042800900ca12b406b8b19039a1d9c89181dd0371002603280d7040a02fc0428081037a417c0608075015612b40368055003211640d8861900121dcc2a88369069e01f4142823d0216045440b8f490246013c1c485d707e2096c07284bf01be08e444c40ab80da00642fb805500ca06c430c80d7037a134c0a3822d009e09c40f3820511ce0204042877701c62a742be80ab0aba0f1416080c90df6069c0b680bc81c702fc060802504a901b602a8fd100c9006602a8018803f0434221401984b601940ac80d7040a007c036400980ca015400c859f0b3a038c008819b001100660328055047e056421c83a9086e11640d884850d0621547e8817f027606040918f7709e2186422983fb0ee61d3c00c8edd01bf03943d380df0ee61d3c22381d70bae0994850825714e108fe02a825a8473057c3e488de83d71984808856503d5022e045806512b908de6e183071c3d08ce494901b12490896167834c8447364c6bf882905f50856165865c8427083c627808908bd080e4948291149507fe14481fa8063074c01841ef849a24ac544402f92061f6c4f581ef0426274c48181ff13d2279c011820313820a2c411868d1d8a00bc2f289eb0f120f4c1ec89e313c2153c2508fe106260fec05580b306da0cec2784213930a27aa101c9e712060f4c7dc89e283ff268c25489ea83df0a8c4d141e183fe227a0e6c0d71e9d072e48a828b1441070e01f81e681a70d5406941c1882e29d20a5c5e3029d034e06984f1029505e601d80d502f2272a0b9c023080104fe139827b03cd04a64a9880707a60f745a14005800a09e203fc0050a5501860028fcc808b00143714043800a05ca01cc0050c0900ce0028636805b001431f402b8266101a002c1cb0066001425e8213000b00cc0028061005a0bec01581cb188e04fc6264005807200cc002802b039610f421d8bef198a32fc2c7807f1962010c32086cb084e050415980451811010e0028bef039600ac6628033197e01fc658858f007210f421d81c1084e05041598c09008604a438241c1839600ac66280610da2192c0e64043839617ec0158cc5006632fc0308c091956110421f8043042901860308bca8253192c022407f867207ba030c1cb073a01fa01cc03300c22f2c015803880c301840198129181207040158cc5039600cc65f858f08f2070c382864b005633140e581cd9dde30d20e1c53b089a14842b18c86838300cc09484bd039504a609481c0827f11fc09f412983960e740e58eeb0d261a642fd86cf0252335419f8424838300ac0e58eeb0d3a192c2588c4c80732efc01c8022827f0cfc187842480c3039401984410876) (q (ReplayFast.packedGroup 6 0x3e40b18057018902be05780d30022019423040af9b4e2492056c0d3114229545238a85059e050409380af204218b433986bf0622297405685011e2a3dac0f4900281a729f413780d3148e2f2406140d394fa09bc1ee80d3009903ee1ed804c81a729f406980110012295400c8ec704022a1416784b71359034e171826f051228ac2a88fe1150a0b8c13889ad00a228ac7dc8488815f02bc44a8a4714aa177400c85388197152c239845d08ca048428a40c7801600540eb846c810f3a3c54b822f11810166253849f092a097c1b084ab0a36145c0438207054e022c17a8f85041e313c02c81751826060c34082588117022c10740879f72129c2558a6e80b3146c28c84f706c20044255820f189e081c0fa8135023e01647b8402b810e083a010c19500f206ba00cc0c701fa0064063802107f600ac02a402181a6105c06580c707f6015401084a7018e0fec06580d3082e0154010801106e604d42bf8efd14dd008653e8431113e03e407d8a45046a06843e5850907160a24010878681f729f42778a1901f63c0c1c540fb94fa13bc50c80fb02073c0c51b40fb913e291453e82350bba0bac342867301f23ea412c807504763df40b882b481a7031c1fd80d300a903ce0d4813306d6021c0b240d381f21e0c1b683ae8197015402780c707f63272063c0c701a603cc1fd877d083e2994289806d1246064c2bb80cb0892248c02687b901f606f408140cb9246064c065804d0f720d7408180fb81f63a72081ca5b06c229f452285e7124604f409d8b4105d21a3435780fb13660c7474d832f1f363d3c50c40fb86da0f5453640f39356034e1fd84190f1a1dfc2bb80d306f633ea069c8f900ca15dc1e989a706da0fd44d9835d0e29030e1ee804c8063090407d863d006200ec09c84d707c9029e211907b059e3eda045c0870076022a043c751010e0a8c02c408781f2020c043805900221e3c255836302261782043c03f00b3021c05385670aca129c0b08083002200ec2508497202203e4128836301a605a40be8058814f020c0ad8155002200ec08b80c30206004401d80f3014e127c1b141038206020c008803b01f217847c281ea8207020c0ad8155002200ec153877901f21e3c7dc810318c20e043f741178696054a084c00b0479038e14f825a8157060405540258376009206bc38706f9033601186c6803b007409640bb87de045a059c23105cd02ae0ba8186811f139c0b3407b807e0a9a02fcf15057a3f5a026ca7f006b017c4d7807b150e00d451d804d150615bc16681990155013602f89af006a28ec092807b150e0b342ed8361011e228a01aca57009a295c01a8a1d00f62a1c02f89af0f6a228c2ff809315063e2426880651c4207e40ba875d0269013603d805f06c22a1c4d78199150600d450e84ef11c213545d2403580f62a1c02f88e1135e3eb45248035059e0d84451804d1e9501ee02f807b016602ec06680d71492038c78181f104fa1c7c3d9871681c701ec05d8a831146017c46789ae81af02ec45180b300f62a0c02f89af1f5a233a066c24521b502ee059807b15063bdc52480bb04620c1450e40bb9dee292403d805f135e066405980b903661a1432d82751eda287405d82751eda2874344866d0d1a02e477b8a4905a6249c0f48f09130e1ecc091823b145a099c08280d68177086c1ae8a5e81733bdc14480270e2d02ce30f8a3b14ae01ec54180b314923bdc451805f135e17fc20c8a1d0b421b5488686bf052601b453c8f631ef60c7452f818b1fad02ce02f89af024a01ec28182c914ae106412b8ec701ca0a2412d407b80f618d2047cd6914ad01ee03d8a490bd213942f6805f135e066415680cd14f2033c189862f147501ee1b08951036a18d2036c5770852162202fc08f149201b407e8a8700be287403d860914ad017e0478a49034a01b402f8a8301fa2a1c27784fd14ad023e04788a300da017c54180fd150e295c03fc41709aa2822036c05f150603f454387b500fe3cdc6bc85b90b7a023c45187d503463eb451d82930ade01940bd820700ea01f404481e914ae105c26a859b0daa1b5c33986a704b20d1c11d9039063a0ae4036812b14f1023e6bc8087011d02ae52b80a9882e43c203fca831492436c118873f1439017e07e8a8706c23e144518a4914ae017c268807b03fe197203dc7b51da609dc70c8247015221ac248405f81fa2a1c52b8f85149207fc17b40538bb62c4a026c0af21b61ed40f88f1b03023e1c03d4035950626bc5248a8714fe00d426a8e4500a100d654189af14922a1c53f82cf032e3384741865d0ffa29e438b85831475001e12d819b1c0d00064b980230002001c7ff805f12b225e401782cf1e95001e000897900be256402680350596253c0f88931000e130c4b9805312ea3bcc77f827110f10136003805f12b225cc0118f4a800f00d40f4805f12b20b4c4b9805312ea00044bc85d900460fec003841312da01341a484ed1d363d741f98f5b0ad60db44a7896f05963d3434686850d5e19cc01682b7077e05c41a9404d800225e44b9841312da0fec02680751f510136000897900fe162c2ca8973000e04cc1fd911d0046017c4ac89731e9a1a14339868d0c3600d40f4800112f2014c4ba88790172143c0b8804d126101fe4b5803500be25644b9800112f2014c4ba835d10f201fc16580ab129e) (ReplayFast.packedGroup 6 0xc0048825005e1e9c4cf856f0151007e4d888e706c242844ce84ef09fa00ba006c00900622f2401a8a4b04e2239c00e800d051200f441287a7003d00f65258a1f0fda17e2006c031179200d4525827111ce007400687a7104a287c3f684ef029204343a0400d806a24a40188bc914960074001827109c6287c006874107b23b1c1e98a6b07f602ec1d5400d8022154400640358006106c01a82cf1e96008c0018035059e3fac36d86f504e200c45e488e7003a179426a80a90b66141a01ac0031fd61b6c37a8031179200742f2835d148228fc27684d50a0d00c61388003003a00d41b0835d07ba23e47ff8233123606640b6401f80063b1c20c841514b20a8c0b9401d86c2014c0088177017e030404280810012081c00f81e7091a00740ed803105a200de0ea8254803b0d84029801f03ce12340bb8081010a030405f8075003a000c807826304e2239c4e6803706263b1c36b8ed9095a02f40d890ff02a2048c168403786c2014c13880031ffe0f74256837e803f0d8401f8052803b000c1b08053201e09c44738b4f12ca276400880a5020e2bf400f82a30039007e0bb8009040e030403a81db00060d84807826303ce00c4087812303aa326473c401d87ba2d32001c3610006403c029800306ba05641038e9b041e01d40d5900f02d62c5413889ab12462a040268a1914a6296c0c981af07b617f451b8a6514ea01c47bb4003803a000c522401d80062a04001803704e20d844d582cf003a007c21880b2803f007c00182711356007483d86870e021a3431982cf006e00f478182771c06384453a840f0a7e09440ac85230e5e0e4c070403d803e00740018271135600dc3b18a37186607a478a806114a5007e00182711356007483d86850ce600dc473836114e205644128a371efe07a41048075035e294a00ec0030f5a00741b082890f0e154402e8a71001b031c00f87bd2082090c1dd803d001a07cc25080f680bb000c13889ab006e0d847c6868b0dea10c4285401d80062914138803700060d8400e8a7104e200dc0018a810f7226ac83d86870e020b3c1ae8a5b19c21c4c2118a93020629d200ec7b911ce0d8400e84310a1100762768220802f1354017400384e212b400b803f2172079c246806503c6007c02e8177017e0304001801d01fe036c1d681fc80bb12b400b803f00ba01960f381d30df601940f381d30df6027c00580c104e20d84064818f0ea61e9200bd0ff0df600fc87f801104e2079c0e780650776000c00b4065812e02d201bc06506c22d1c4c984ad17520f6c1488037007e0322047c0a9005d021e07c8b3c80f71d0416581a6807b0da4024803c80cb0d84029406180321c7c491806114b5018e77b807a80c3067407a405d80220eec0bb405b80b63f0c25a404983360c22020c0411b060e846ed4047810e2a3c0d6808715f9010e0db848d00860d7c7928f0b008e010c7548f28808f07947af815901fa011c1b08398808f07940ac81b7091a010c1af86e91e51010e021848508ba116c83a8653009207941078207189e011c82c4049890a16a4107820708b6010c82c821f189e194c83a845d01fa011c26e8ff104b2066c0018845089604542148156808f1dcc3148d3103360f92021c48d08ba010c2eb87d9090a194c2bc845b0dd2332406781b701fa2094107820700ea03b47af8f0b00160124023901118b202e4060810b11ce171c09181df1a5e03945b284b316c202742fc8128808715e4143403780a60254021803705120b8c03289f5024e238c00889810e6604842a8811f0452231c5878499059204940308b970bd6032c06c82868087049c471806513ea06544c084ad172a018c344866d0086017405380ae808712b45ca80630d1219b4346898105a62e5c047812711c601944fa819500ba0a54021408f9302049c471806513ea065402e80eb00872b9c082808f0085018e2f182e3024e238c03289f5032a092483d82e91156018c5cb4065971e04ac057812700ca2ce40938117022622ac07e8825172e0854587412b9dc2416a093c271024e0a240958fd1167104ae4c0829100a612b45ca4127824e2ce45e4905a824f0f3c0938b8f130200440a183dd1729049e5c789f500a22e5a031c30500c5044e17b80fd172d029e03c80a681d7049c0298981095a2e54148811301d62c3a093d10d1671044e23389f5022603f40e48e0282270b8c09782950282001a075d08702fe09ac823408f811e025659c898520b5023e0b7817111c6024c068809516f63f145878fd7038a3c540f4812713ea1404089825d05c60b24399801101d61c3c57d8b97172a023c1274127822e03f417c8b971672177416580eb05d10486049809501a210145bd405d824a049c5878b8d0b06446c02e8ae6806f00dc5ca4061834215bc18c80610d09047e00882890522014c5ca8fc7207a07d426d4117851235e459c80110e6626041488053172a15440ac8212822707447eb40b3948a02cc50c40dd83da07643b540d98aea15cc26d40d3830205d406c80dd04b102be52684ad0dd902b60ac82008113441c0174083930a030a02bc08901060da2029d069124a369c0578a8501a6228453e81a314aa006402986d70dc23b643478057135a180451c8985148e02b47c68a771e06225202bc01101f2045c53b80c50226152402b411781f210ac1da411387c6))) (q (q (ReplayFast.packedGroup 6 0x2914841802c803704942ec841b003500b6026802d015a292a016c159018e014c02c8a3e804b046c0a6401f87ba24ba002c01f000a00d200fc02d015a018a002c093004a00b403180e30062040c00080ef013e00fc77986e10d1e05640028081104a012c05980990eea00dc1448026800b00740718031020603bc04f803f1de61b5435f8ec50bca017400f85711ec6426c18e8365007a001435a804a812700b4031803f014217bc84f800f02f500b604f8001007e038c018815901de01742c384d5012610dc3fe8cf301023eb4074802c814302941eb80a081df017400f80e30062100c01f402d80ba007c2b680e3013e1794018855b07ce1b541b2802d007a02864c28034807b150c2a080371d4a00f202ec03f020a04340318121013e038c01880ef023202047f58ec50836176402584ef0b0600dc02e8bed006a150c00280a10b1a2e92050c105021a018c09080e3006201740bd8075053e028412d412181c600c401280b30449043601f810d014a02b41eb8034820b0004082806302b23c0c0408121004a17bc299412181c600c4081803f0832027c77986d71db205646574105807e038c07780311e06046404040e989de012a071c0e301fa018a071c03f01263b8401a80e307ae0292071c0f90126038c02e4093800200fc20b809f09aa009407486d70e020c2c0408093013e012c27780b3007e041408fc4fd000103a604f803f020a166a073c0531f5a016451940578852169c2a3403387ba015a00dc01b01ce095a00bc01700b5006e78e86d71db2068c01980e9003504762778b1a822f2fb400341158a9e4002086c1590655021e20184ef1841015e07e828900ae021c6bc8b50810f03f402b828905162bd44158fb902a5015e144815901fa2b3402b8b4b05162a0457885510219015e02b8289159a03f41ec80870239015e07e82e300ae12b43a0405781fa015c7dc878280af15440ac810c802b005402b820e82270a8c0f3828d04b5016626a805a808f0164023405380b2014a084c059046500a602c8028820f016421840ff80b203fa07bc05901ed01ce02c8072820301643e740c780b2031a060c059018102e602c80b88167016405940af80b202ba055c0590155027e02c809e81eb016449d40f380b22b12017c059005d03ae02c8a9681cb016455f40dd80b226e206bc0591515035602c87d681a701643e940c580b22aa2048c059158d003e0ac832b012200ec12d80910076003c06985ef02b209640628fb90995034e05682a71f720312048c15901fa000a00ec059003901de02c87cf09aa080c4cd405b9c3a38a41ce843280b301640fd40118022096a01cc83d095a28fa019c41b1e3a1b5c3808ed90daa19cc37085db05aa409c7c081250cee15bc73780770b32148408080330072024402d40cf80320ff200ac0150211031e00380c6817b05643cf409382b22092024cc4f009101c63ae8fc100e100ae0158059012500ae003802b01a5024e003804d0126254401540a181ca4352049c007009a03ac1ee810680d3000c107402b81e60f7407a4009809a0f744884007894e001c4c280bc800f03540ac8009005601a44c280d5094e0a5c12c9039000d01a600480cf15dd00260508093094e2614060806902360022049c0d502b2209414b80a1130a129c3d385eb0dd2194c299857304b2035c0498f34814303540ac84a70336000c05040d584aa096c06a819b02b205ec06e8111851a000a087d01500c1037658c84f88127202c097403385b2024c019406b97320bec68f8ded00d61ae2001c0031571011e00180468117000c06e407d8006022a008c01100f9043600882128217000c3e2410780060782076c01101d90416001820a8207000c0f640ff800610ba07bc003119101ce001807281eb000c40940f380063e7a077c00303b103ae001875481c3000c42140db8006211a06cc003105d034e00187d4819f00443b340cb802216aa064c0031ee1031e00190da8183000c6d740bf802211d205ec003112902ee001888a8173000c45540b580063162059c003176102be00188e88157000c74440a78006423a052c00310f5027e0018882812f000c45340958006226a042c003112d0206001887480e30044193406f800622a2032c003115d018e001888680c3000c44f405d800621ba025c00310e1010e00188b2807f000c440403d800621f201bc00310e500d600188848063000c436402f800622c2012c00310ed007e001887e803b000c1b1400d885603ca004cd111a562da46944007871e0ec4097400382f6001c008800d000609c405f80c11dee0214040800900c606343bc80d3077600740c48d3100950076042800d0006001c004806304ea3bdc0088081031a034c3e6877902b216a43298271085204540219084801305641008002800f007412a825b01aa000c1798011001a09c40bb80070776002410385a9085237bc08581110e2e032200ec003019603ba006c009040e00241078c4f0386030404281e5001a007401b8184803b1ec412a400d810a030405f8003004e08640e9802502b9000e0018177010a002410380c1038600743d8800c803b0d84001900f095a17dc1ae8177010202140048207018202fc0e1849b09920b44037800d027e02aa006c1c303ca0952001c271001a00c45e48003003a007c138800d136200c45e488e7003a) (ReplayFast.packedGroup 6 0x3c247800a800b001402040099fae0022008c2110171003e0028dba801b00146be400b800a36f2003c29f000100160008159000e001410781e700760442003c15900fa001612c8001000a0564003829505462094725903901da149c12883b10f8d001612d800703ce073c00240078002001c0ac84c104a20a5414f81e500d6313c103849b094a00343e0880b071e02e2003c001000e096c0f381590519001e00081e7091a001c0f1800b02b201a2006c1d500e21a02003c25b03ce074c002c15900910006000800700a6004c0088159001e3b8400b4001800a030c00040058022003c4d58ee1001e00444d59019000200140078013002226ac07d8a65009a06a403080530bb2029c07c8107001a3eb479f800900ea3e4a006c10701f228a42a182d700c2014c2ec876304b208ec79d866f0cda1bd40228fe709da002452d8d79001a017a009c00500250046002801100272a0400780830001004600080a702b2003c02980110046294c04a8feb0232039c00d401180a6176426a800f0002029c008894b001200840ac80e71f5a001c0618a368023014c26a80610ffa02147d680090056184a007c02d000a0044009802319c2003c37b80150fe63d2c4048055022a013a00ac7091011004e0088159000200b40ce8053000a006477986d50cb6004c14880c71e9600543d380e1040e07a40f88ef900110056000802d033a004400c800500260a440638053003e0474004804d05160a240ac8025002a00f2012c053014601fc517401f800200b4002819d0022004c14880c702b200d2009c05300323bcc370868f02b200b409b89071d8e00ac41280da802305640028053020e043c02d400f805a0014029809514b2294c0668027009e00c44044005815a05ec00786348003248c01f8011000a000447c8fad122a046449485ef02f6003c05e4001803e0134008800500a6248c01f81591f5a35e407e8915125215bc000810900323bcc02d80130daa14c435f80290526003402f89211ef6246a00fc9850021006e77f80088023006c05680c102b2004200dc01b018200b4491800100321c7c14480330e2e23e416782c9006e24a200dc0c1005a248c7a5801900010046084805a800b0024008802b1246006c078863500a600140368921010e03f447c401b802200ac0298923007e0024277811f125100460ac820705f205ec14f80670192096a004c01f001200bc0214009803e004400480571549002600d8008803f00240088aa10037018c0254011802200bc00f89388023011c017801f0022006c07e89b6803700bc00f806500362a9c01c809b0d1a186c31982e3008e004414880af02b201e405b814b02e216a41fd8024808f00bc00f8aa7005e007c00d803905c60a44057819d09aa102201cc01f158100460088ac2803f007c008402f895a0022013c4170111006e00d809100ae039200dc0f501ca009c00d80dd00b2010a00dc0f50036035c145805101c9006e07281410b0e00bc004801b045200e200dc0110096011c004801b00e62a9402e89bd054620e4013893e80bb0b2419e8aac8037011c02e801b005e034c06a807a8037012c874804700de01dc3df87c3136a0b3400d892e80ef15bc1659107011d01be02590e9008e15bc05d80a900dd017600881590226002202cc009054620e2025c04700960162008c01100b9016603b893f0102016449c40818012265c77089390322046447d4077927203c402c404b80ee02040258ac2810301645f6800880b3016400f805c80ef01dc004808b010226dc5f680428103011c040811900ca00845534081801200bc06980d501ca010c1528d7900f7115c06e4047808e2a6403d8011152901ee023801f1529011e02380ad1535011e54880eb152a025c03f8117008d01760218ac880af02b400fc01f00ad009e1ec80d0803f009c02c801e80af009c004904d1545009e1718057015603f44dd805d051207bc0138a9905920cf4555405d85c6015c055815901621c7a02bc0fd07ba23ec17183dd016617a40ac8639013a015c02e80010ab61dd431782891256009c496405d957a0f7449b40118086004202cc0430022012e826800880870164025804280b3002401c82f900b22a8c055809d15560bdc7dc81ee80b3016402e83dd00fe000203bc2f90011017601c800905f203da01cc03913760f7447d403980ba031403b805d220e00e203bc05d034601dc08c8a9080ef0024031c15903f240340ba875d01d901760ac800900f20234031805d046a135403b80ab1532081c0fb893d053e05ec06483d90e6a037a03bc3dd125e002414f892d02f60a0c05a814680c701fc02ec0f300b30f7407a404b87ba001201fc1a3033e0012008c3dd127d002650c800902b2014c015805b015a287c26a8a14800705ec0cd801102b2000a008c0110e6100f601687870dee01ec30487408023056412d819b163200f423586c5040e083c82c8011000500f60ac820f04b605640cd803d007e081c0338003051a11b201ec0cb02b200f201fc4a102b2152c2a880bf007b07e43b94037804e2452019c1591c8a1ee4080802d01b208d407e805b00ee1354019403182b200dc02d80fd0062042401b80f9105500de06383dd018100c607e8159006200141ee80c7006b03fc02d4031851200b411a871f00623bf41b685c3078500c607e80ce805b)) (q (ReplayFast.packedGroup 1 0x412a8159189e096c0bd810b02f10006003815900fa00040028159040e1304252849b03ca0a5412c87c10762002c00880090039002e0028837001a) (ReplayFast.packedGroup 0 0x104b600140f38002800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23705 : (runProg 6 (evenMask 217) (s23705,get4 s23705 0) p23705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h112 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u104 (R u100 Z1850 100) 104) 116)
  have u98 := (R u116 (R u104 (R u100 Z1856 100) 104) 116)
  have u68 := (R u116 (R u104 (R u100 Z1863 100) 104) 116)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4492,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1075,(R Z5183 u112 112),Z1075,Z1075⟩,⟨Z2351,Z6122,Z2351,Z2351⟩,⟨Z3324,(R (R Z7500 u88 88) u122 122),Z3324,Z3324⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4747 u76 76) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1389,(R (R Z5309 u20 20) u112 112),Z1389,Z1389⟩,⟨(R u49 Z2550 49),(R (R Z6398 u88 88) u122 122),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3604,Z7806,Z3604,Z3604⟩⟩,⟨⟨(R u15 Z513 15),(R Z4910 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5674 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2852 127),(R (R Z6734 u68 68) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩,⟨⟨(R u79 Z748 79),(R Z5039 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2133,(R Z5832 u112 112),Z2133,Z2133⟩,⟨(R u127 Z3165 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4542,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1168,(R Z5235 u20 20),Z1168,Z1168⟩,⟨Z2367,(R Z6174 u82 82),Z2367,Z2367⟩,⟨Z3412,(R Z7542 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z334 79),(R Z4781 u20 20),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1433 90),(R Z5460 u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R (R Z6497 u94 94) u99 99),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3649⟩,⟨⟨Z586,(R (R Z4932 u20 20) u76 76),Z586,Z586⟩,⟨Z1892,Z5707,Z1892,Z1892⟩,⟨(R u49 Z2921 49),(R (R Z6817 u68 68) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3886⟩,⟨⟨(R u15 Z766 15),(R Z5062 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2152 44),Z5860,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z3224 u122 122),(R Z7126 u94 94),(R Z3224 u122 122),(R Z3224 u122 122)⟩,(R Z4208 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4660 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1262 90),(R Z5260 u20 20),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,(R Z7648 u98 98),Z3488,Z3488⟩⟩,⟨⟨(R u104 Z394 104),Z4846,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1495 u94 94),(R Z5504 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2731 113),(R Z6556 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3735⟩,⟨⟨Z671,(R (R Z4982 u76 76) u102 102),Z671,Z671⟩,⟨Z1942,Z5740,Z1942,Z1942⟩,⟨(R u63 Z3024 63),(R Z6911 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4044⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5118 u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u44 Z2198 44),(R Z5980 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3252 127),(R (R Z7213 u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4716 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1355,(R Z5292 u20 20),Z1355,Z1355⟩,⟨(R u113 Z2529 113),(R Z6310 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3553,(R Z7708 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u65 Z452 65),(R Z4885 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5624 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u86 Z2788 86),Z6616,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3764⟩,⟨⟨Z715,(R Z5007 u76 76),Z715,Z715⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5803 u102 102) u112 112),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u44 Z3081 44),(R (R Z6992 u98 98) u99 99),(R u44 Z3081 44),(R u44 Z3081 44)⟩,(R Z4096 u76 76)⟩,⟨⟨Z967,(R Z5158 u102 102),Z967,Z967⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z6026 u68 68) u122 122),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3270 63),(R (R (R Z7264 u82 82) u99 99) u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4502,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5188 u112 112),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2355,(R Z6131 u98 98),Z2355,Z2355⟩,⟨Z3341,(R Z7504 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u86 Z290 86),(R Z4751 u20 20),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1394,Z5432,Z1394,Z1394⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6412 u98 98),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3616⟩,⟨⟨(R u15 Z524 15),(R (R Z4917 u76 76) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1734 u36 36),(R Z5679 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2881 u52 52),(R Z6746 u68 68),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3861⟩,⟨⟨(R u79 Z752 79),(R Z5044 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z2137 44),Z5841,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3184,(R Z7081 u122 122),Z3184,Z3184⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4552,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1179 u88 88),(R (R Z5243 u20 20) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2380,(R Z6184 u82 82),Z2380,Z2380⟩,⟨Z3434,(R (R Z7566 u88 88) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z343 79),(R Z4804 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1452,(R Z5478 u102 102),Z1452,Z1452⟩,⟨(R u116 Z2691 116),(R (R Z6534 u98 98) u99 99),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3680⟩,⟨⟨(R u15 Z630 15),(R (R Z4936 u20 20) u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1917,(R (R Z5721 u102 102) u112 112),Z1917,Z1917⟩,⟨(R u113 Z2955 113),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3982 u20 20)⟩,⟨⟨(R u79 Z787 79),(R Z5068 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2169,(R Z5869 u112 112),Z2169,Z2169⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R Z7136 u98 98) u122 122),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩,(R Z4232 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4678 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1268 90),(R Z5266 u20 20),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2478 u40 40),(R Z6220 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3495,Z7663,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z415 1),Z4853,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1503,Z5508,Z1503,Z1503⟩,⟨(R u113 Z2739 113),(R (R Z6566 u98 98) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3741⟩,⟨⟨Z691,(R Z4988 u76 76),Z691,Z691⟩,⟨Z1977,(R Z5748 u112 112),Z1977,Z1977⟩,⟨(R u63 Z3037 63),(R (R Z6949 u88 88) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4062 u76 76)⟩,⟨⟨Z935,Z5131,Z935,Z935⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z5990 u68 68) u98 98),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u127 Z3256 127),(R (R Z7228 u82 82) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4728,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1363,(R Z5296 u20 20),Z1363,Z1363⟩,⟨(R u113 Z2533 113),(R Z6350 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,(R (R Z7739 u98 98) u99 99),Z3572,Z3572⟩⟩,⟨⟨Z470,Z4891,Z470,Z470⟩,⟨Z1629,Z5636,Z1629,Z1629⟩,⟨(R Z2800 u102 102),Z6658,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3810⟩,⟨⟨(R Z722 u94 94),(R Z5011 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z2107,(R Z5809 u102 102),Z2107,Z2107⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6999 u98 98),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨Z1023,(R Z5162 u102 102),Z1023,Z1023⟩,⟨Z2319,(R Z6035 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3274 63),(R Z7307 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4434 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4519 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z5192,Z1129,Z1129⟩,⟨Z2359,Z6140,Z2359,Z2359⟩,⟨Z3359,(R (R (R Z7512 u88 88) u94 94) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z305 15),(R Z4764 u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1413,(R Z5445 u102 102),Z1413,Z1413⟩,⟨(R u113 Z2635 113),(R Z6455 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R u79 Z555 79),(R (R Z4922 u20 20) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1783,Z5692,Z1783,Z1783⟩,⟨(R (R Z2885 u40 40) u52 52),(R (R (R Z6753 u68 68) u82 82) u94 94),(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩,Z3875⟩,⟨⟨Z758,(R Z5050 u76 76),Z758,Z758⟩,⟨Z2144,(R Z5848 u112 112),Z2144,Z2144⟩,⟨Z3195,(R Z7107 u94 94),Z3195,Z3195⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4615 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1191,(R Z5247 u20 20),Z1191,Z1191⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6192 u82 82) u94 94),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3454,(R Z7629 u122 122),Z3454,Z3454⟩⟩,⟨⟨Z356,Z4810,Z356,Z356⟩,⟨Z1468,Z5491,Z1468,Z1468⟩,⟨Z2700,(R Z6539 u98 98),Z2700,Z2700⟩,Z3688⟩,⟨⟨(R u79 Z647 79),(R (R Z4957 u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1922 u102 102),(R Z5728 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2977,(R (R (R Z6847 u68 68) u98 98) u122 122),Z2977,Z2977⟩,Z4004⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5072 u20 20),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R Z5958 u68 68),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R u63 Z3237 63),(R Z7169 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4242 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4688,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1317 90),(R (R Z5280 u20 20) u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2515 49),(R (R Z6231 u82 82) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3517,(R (R (R Z7688 u94 94) u98 98) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z434 65),(R Z4868 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5600,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2750,(R Z6572 u99 99),Z2750,Z2750⟩,Z3749⟩,⟨⟨Z695,(R Z4995 u76 76),Z695,Z695⟩,⟨(R Z2001 u40 40),Z5752,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3051 127),(R Z6970 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4076 u76 76)⟩,⟨⟨Z950,Z5137,Z950,Z950⟩,⟨(R u44 Z2248 44),(R Z5999 u68 68),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3260 127),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4356 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4736 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R Z5301 u20 20),Z1369,Z1369⟩,⟨(R u113 Z2537 113),(R (R Z6362 u88 88) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3578,(R Z7746 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R Z484 u26 26),(R Z4899 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5649 u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u63 Z2824 63),(R Z6672 u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3826⟩,⟨⟨(R u15 Z732 15),(R (R Z5024 u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2113,(R (R Z5813 u102 102) u112 112),Z2113,Z2113⟩,⟨(R u63 Z3140 63),Z7012,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4114 u76 76)⟩,⟨⟨(R u86 Z1051 86),Z5173,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2342,(R Z6064 u98 98),Z2342,Z2342⟩,⟨(R u127 Z3295 127),(R Z7321 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4532,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,(R (R Z5218 u20 20) u112 112),Z1142,Z1142⟩,⟨Z2363,Z6163,Z2363,Z2363⟩,⟨Z3395,(R (R Z7523 u88 88) u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z318 15),(R Z4773 u20 20),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1425,Z5452,Z1425,Z1425⟩,⟨(R u116 Z2682 116),Z6478,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3637⟩,⟨⟨Z579,(R (R (R Z4928 u20 20) u76 76) u102 102),Z579,Z579⟩,⟨(R Z1789 u36 36),(R Z5703 u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u104 Z2897 104) 116),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩,Z3881⟩,⟨⟨(R u15 Z762 15),(R Z5054 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z2148 44),(R Z5853 u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3200,(R (R Z7118 u94 94) u98 98),Z3200,Z3200⟩,(R Z4196 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4636 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5255 u20 20),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6198 u82 82) u99 99),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3462,(R (R Z7642 u94 94) u122 122),Z3462,Z3462⟩⟩,⟨⟨(R Z377 u40 40),(R Z4829 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1473,Z5496,Z1473,Z1473⟩,⟨(R u49 Z2717 49),(R Z6547 u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3706⟩,⟨⟨(R u79 Z658 79),(R (R Z4962 u76 76) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1932,Z5735,Z1932,Z1932⟩,⟨(R Z2989 u26 26),(R (R Z6903 u82 82) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4032⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5099,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2191 44),(R (R Z5963 u68 68) u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3248 127),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4250 u20 20)⟩⟩,⟨⟨⟨Z194,Z4704,Z194,Z194⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5284 u20 20) u102 102),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u113 Z2525 113),(R Z6254 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z446 65),(R Z4873 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5619 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2777 u22 22),(R Z6595 u99 99),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3760⟩,⟨⟨Z706,(R (R Z5003 u76 76) u102 102),Z706,Z706⟩,⟨(R Z2029 u99 99),(R Z5799 u102 102),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u127 Z3062 127),Z6980,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨Z961,Z5145,Z961,Z961⟩,⟨(R u44 Z2255 44),(R Z6008 u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3266 63),(R (R Z7255 u82 82) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4360⟩⟩,⟨⟨⟨Z262,(R (R Z4742 u76 76) u102 102),Z262,Z262⟩,⟨Z1381,(R Z5305 u20 20),Z1381,Z1381⟩,⟨(R u49 Z2546 49),(R Z6378 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3595,(R Z7764 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4904 u20 20) u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1659,Z5656,Z1659,Z1659⟩,⟨(R u127 Z2846 127),(R Z6698 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3831⟩,⟨⟨(R u79 Z744 79),(R (R Z5028 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2122,(R Z5819 u112 112),Z2122,Z2122⟩,⟨(R u127 Z3154 127),Z7032,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4122 u20 20)⟩,⟨⟨(R u86 Z1058 86),Z5177,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2347,Z6096,Z2347,Z2347⟩,⟨Z3317,(R (R Z7434 u94 94) u98 98),Z3317,Z3317⟩,Z4472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1112 86),Z5185,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2352,Z6123,Z2352,Z2352⟩,⟨Z3325,(R (R Z7501 u88 88) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u86 Z281 86),(R Z4748 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1390,(R Z5310 u20 20),Z1390,Z1390⟩,⟨(R u49 Z2551 49),Z6404,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3613,Z7813,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4912 u76 76) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5676 u102 102) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,(R (R Z6737 u68 68) u94 94),Z2855,Z2855⟩,Z3848⟩,⟨⟨(R u79 Z749 79),(R Z5040 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2134,(R Z5833 u112 112),Z2134,Z2134⟩,⟨(R u127 Z3166 127),(R (R Z7043 u82 82) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4544,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1174,(R Z5236 u20 20),Z1174,Z1174⟩,⟨Z2368,(R (R Z6178 u82 82) u88 88),Z2368,Z2368⟩,⟨Z3417,(R (R Z7545 u88 88) u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z335 79),(R Z4782 u20 20),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1435 90),Z5462,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u116 Z2688 116),(R Z6518 u94 94),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3651⟩,⟨⟨Z618,(R (R (R Z4933 u20 20) u76 76) u112 112),Z618,Z618⟩,⟨Z1893,(R Z5717 u102 102),Z1893,Z1893⟩,⟨(R u49 Z2932 49),(R (R Z6818 u68 68) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u15 Z767 15),(R (R Z5064 u20 20) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2153,Z5862,Z2153,Z2153⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z7127 u94 94) u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩,(R Z4210 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4662,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1264 90),(R Z5261 u20 20),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3489,(R Z7650 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4847,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1496 u94 94),(R Z5505 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2732 113),(R Z6562 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3737⟩,⟨⟨Z677,(R Z4983 u76 76),Z677,Z677⟩,⟨Z1943,Z5741,Z1943,Z1943⟩,⟨(R u63 Z3025 63),(R Z6913 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4048⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5125,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5982 u68 68),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u127 Z3253 127),(R (R (R Z7214 u82 82) u88 88) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4327⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4720 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,(R Z5293 u20 20),Z1356,Z1356⟩,⟨(R u113 Z2530 113),Z6318,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3557,(R (R Z7722 u94 94) u122 122),Z3557,Z3557⟩⟩,⟨⟨Z455,Z4886,Z455,Z455⟩,⟨Z1606,Z5630,Z1606,Z1606⟩,⟨(R u86 Z2792 86),Z6622,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3765⟩,⟨⟨(R Z718 u94 94),(R (R Z5008 u76 76) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5804 u102 102),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u44 Z3087 44),(R Z6993 u98 98),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4098 u76 76)⟩,⟨⟨Z969,(R Z5159 u102 102),Z969,Z969⟩,⟨Z2295,(R (R Z6027 u68 68) u122 122),Z2295,Z2295⟩,⟨(R u63 Z3271 63),(R Z7266 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z5189 u112 112),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2356,(R Z6132 u98 98),Z2356,Z2356⟩,⟨Z3351,(R Z7508 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z295 u102 102),Z4756,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1400,Z5440,Z1400,Z1400⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6428,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3617⟩,⟨⟨(R u15 Z531 15),(R Z4918 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1735 u36 36),(R Z5683 u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2882 u40 40) u52 52),(R (R Z6747 u68 68) u122 122),(R (R Z2882 u40 40) u52 52),(R (R Z2882 u40 40) u52 52)⟩,Z3866⟩,⟨⟨(R u79 Z754 79),(R Z5045 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u44 Z2138 44),(R Z5843 u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3185,(R Z7083 u88 88),Z3185,Z3185⟩,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4600 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1180 u88 88),(R Z5244 u20 20),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2381,(R Z6186 u82 82),Z2381,Z2381⟩,⟨Z3437,(R (R Z7596 u98 98) u122 122),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z344 79),Z4806,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1456,(R Z5479 u102 102),Z1456,Z1456⟩,⟨(R u116 (R u100 Z2692 100) 116),(R (R Z6535 u98 98) u99 99),(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,Z3682⟩,⟨⟨(R u15 Z634 15),(R Z4953 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1918 u102 102),(R Z5722 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2956 113),(R (R (R Z6838 u68 68) u94 94) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3984 u20 20)⟩,⟨⟨(R u79 Z792 79),(R (R Z5069 u20 20) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),(R Z5870 u112 112),(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z7144 u99 99) u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩,(R Z4234 u20 20)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4680 u112 112),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R u90 Z1271 90),(R Z5267 u20 20),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u49 Z2510 49),(R Z6226 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3496,Z7665,Z3496,Z3496⟩⟩,⟨⟨(R u1 Z424 1),(R Z4855 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1504,(R Z5589 u102 102),Z1504,Z1504⟩,⟨(R u113 Z2743 113),(R (R Z6567 u98 98) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3742⟩,⟨⟨Z692,(R Z4989 u76 76),Z692,Z692⟩,⟨Z1989,(R Z5749 u112 112),Z1989,Z1989⟩,⟨(R u127 Z3045 127),(R Z6951 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4064 u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z5134 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z2243 44),(R (R Z5991 u68 68) u98 98),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3257 127),(R (R Z7229 u82 82) u99 99),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4732,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1364,(R Z5297 u20 20),Z1364,Z1364⟩,⟨(R u113 Z2534 113),(R Z6354 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3574,(R (R (R Z7740 u98 98) u99 99) u122 122),Z3574,Z3574⟩⟩,⟨⟨Z472,Z4892,Z472,Z472⟩,⟨Z1630,(R Z5639 u112 112),Z1630,Z1630⟩,⟨Z2806,Z6667,Z2806,Z2806⟩,Z3813⟩,⟨⟨(R Z723 u94 94),(R (R Z5021 u76 76) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2108,(R Z5810 u102 102),Z2108,Z2108⟩,⟨Z3124,(R Z7001 u99 99),Z3124,Z3124⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R Z1044 u22 22),(R Z5163 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2326,Z6054,Z2326,Z2326⟩,⟨(R u127 Z3291 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4520 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1130,(R Z5211 u20 20),Z1130,Z1130⟩,⟨Z2360,Z6146,Z2360,Z2360⟩,⟨Z3378,(R (R Z7514 u88 88) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z308 15),Z4766,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1421 90),Z5447,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u116 Z2678 116),(R Z6456 u98 98),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3632⟩,⟨⟨(R u79 Z556 79),(R (R Z4924 u20 20) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1786 u36 36),(R Z5694 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 Z2886 116),(R (R (R Z6754 u68 68) u82 82) u98 98),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3878⟩,⟨⟨(R u15 Z759 15),(R (R Z5051 u76 76) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2145,(R Z5849 u112 112),Z2145,Z2145⟩,⟨Z3196,(R Z7108 u98 98),Z3196,Z3196⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4616 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1192,(R (R Z5249 u20 20) u102 102),Z1192,Z1192⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6194 u82 82) u98 98),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3456,(R Z7632 u122 122),Z3456,Z3456⟩⟩,⟨⟨Z359,Z4811,Z359,Z359⟩,⟨Z1469,Z5492,Z1469,Z1469⟩,⟨(R u49 Z2706 49),(R Z6540 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3697⟩,⟨⟨(R u79 Z648 79),(R Z4959 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1929,Z5730,Z1929,Z1929⟩,⟨Z2986,(R (R Z6873 u68 68) u122 122),Z2986,Z2986⟩,Z4008⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5090,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z5959 u68 68),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨(R u63 Z3238 63),(R Z7172 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4244 u20 20)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4692,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R (R Z5281 u20 20) u102 102) u112 112),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u49 Z2518 49),(R (R Z6232 u82 82) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3521,(R (R Z7689 u94 94) u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z437 65),(R Z4869 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5601,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2753,(R Z6579 u99 99),Z2753,Z2753⟩,Z3756⟩,⟨⟨Z697,(R (R Z4998 u76 76) u112 112),Z697,Z697⟩,⟨(R Z2002 u40 40),(R Z5793 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3056 127),(R Z6972 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4078 u76 76)⟩,⟨⟨Z951,(R Z5139 u102 102),Z951,Z951⟩,⟨(R u44 Z2249 44),(R Z6000 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3261 127),(R (R (R Z7248 u82 82) u98 98) u99 99),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4357⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4738 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,(R Z5302 u20 20),Z1371,Z1371⟩,⟨(R u113 Z2538 113),(R (R Z6364 u88 88) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,(R Z7755 u98 98),Z3589,Z3589⟩⟩,⟨⟨(R u90 Z491 90),Z4901,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1655 u94 94),Z5650,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2826 63),Z6693,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3828⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2115,(R Z5814 u102 102),Z2115,Z2115⟩,⟨(R u127 Z3151 127),Z7014,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4115 u76 76)⟩,⟨⟨(R u86 Z1052 86),(R Z5174 u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2343,Z6078,Z2343,Z2343⟩,⟨(R u127 Z3297 127),(R Z7349 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1153,(R Z5219 u20 20),Z1153,Z1153⟩,⟨Z2364,(R Z6166 u122 122),Z2364,Z2364⟩,⟨Z3397,(R (R Z7527 u88 88) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4775 u20 20) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1427,Z5453,Z1427,Z1427⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6492 u122 122),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,Z3639⟩,⟨⟨(R u44 Z580 44),(R (R Z4929 u20 20) u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1791,(R Z5704 u112 112),Z1791,Z1791⟩,⟨(R u116 (R u104 Z2902 104) 116),(R (R Z6783 u68 68) u98 98),(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩,Z3882⟩,⟨⟨(R u15 Z763 15),(R Z5056 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u44 Z2149 44),(R Z5857 u112 112),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3201,(R Z7120 u94 94),Z3201,Z3201⟩,(R Z4202 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z5256 u20 20),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3463,(R (R Z7643 u98 98) u99 99),Z3463,Z3463⟩⟩,⟨⟨(R Z378 u40 40),Z4836,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1490,Z5497,Z1490,Z1490⟩,⟨(R u49 Z2718 49),(R Z6548 u98 98),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3729⟩,⟨⟨(R u79 Z659 79),(R Z4963 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1933,Z5736,Z1933,Z1933⟩,⟨(R Z2990 u26 26),(R Z6905 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4036 u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5100,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2192 44),(R (R Z5964 u68 68) u82 82),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3249 127),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4710 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5288 u20 20) u112 112),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u113 Z2526 113),Z6272,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R (R Z7697 u94 94) u99 99),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z447 65),(R Z4874 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5621 u102 102) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2778 u22 22),(R (R Z6599 u99 99) u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3761⟩,⟨⟨Z708,(R Z5004 u76 76),Z708,Z708⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5800 u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3063 127),(R Z6981 u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4087 u76 76) u102 102)⟩,⟨⟨Z964,Z5146,Z964,Z964⟩,⟨(R u44 Z2258 44),(R Z6015 u68 68),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3267 63),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4362⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4744 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1382,(R Z5306 u20 20),Z1382,Z1382⟩,⟨(R u49 Z2547 49),(R Z6386 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3596,(R (R Z7765 u98 98) u122 122),Z3596,Z3596⟩⟩,⟨⟨(R u90 Z505 90),(R Z4906 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5659 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2847 127),(R Z6700 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩,⟨⟨(R u79 Z745 79),(R Z5034 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2128,Z5820,Z2128,Z2128⟩,⟨(R u127 Z3162 127),(R Z7033 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4124 u20 20)⟩,⟨⟨(R u86 Z1059 86),Z5178,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2348,(R Z6102 u82 82),Z2348,Z2348⟩,⟨Z3318,(R Z7440 u94 94),Z3318,Z3318⟩,(R Z4478 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4498 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),Z5186,(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2353,Z6124,Z2353,Z2353⟩,⟨Z3327,(R (R Z7502 u88 88) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u86 Z285 86),(R Z4749 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1392,(R Z5311 u20 20),Z1392,Z1392⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6410 u98 98),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3614,(R Z7839 u122 122),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z518 15),(R Z4914 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5677 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,(R (R Z6738 u68 68) u98 98),Z2859,Z2859⟩,Z3849⟩,⟨⟨(R u79 Z750 79),(R Z5041 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2135,(R Z5839 u112 112),Z2135,Z2135⟩,⟨Z3175,(R (R Z7052 u82 82) u122 122),Z3175,Z3175⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4546,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1176 u88 88),(R (R Z5238 u20 20) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2369,(R (R Z6179 u82 82) u88 88),Z2369,Z2369⟩,⟨Z3418,(R (R Z7556 u88 88) u122 122),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z340 79),(R Z4783 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1438,Z5463,Z1438,Z1438⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z6526 u94 94),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,Z3661⟩,⟨⟨(R u15 Z621 15),(R (R Z4934 u20 20) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1896,(R Z5718 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2952 113),(R (R Z6819 u68 68) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3978⟩,⟨⟨(R u15 Z768 15),(R Z5066 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2155,(R Z5864 u112 112),Z2155,Z2155⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7131 u98 98),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩,(R Z4212 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4668,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1265 90),(R (R Z5264 u20 20) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3491,(R (R Z7651 u98 98) u122 122),Z3491,Z3491⟩⟩,⟨⟨Z406,(R Z4850 u102 102),Z406,Z406⟩,⟨(R Z1497 u94 94),Z5506,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2733 113),(R Z6563 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3738⟩,⟨⟨Z679,(R Z4984 u76 76),Z679,Z679⟩,⟨Z1944,Z5745,Z1944,Z1944⟩,⟨(R u63 Z3031 63),(R Z6947 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4052 u76 76)⟩,⟨⟨Z917,Z5126,Z917,Z917⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5983 u68 68),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z7226 u82 82) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4722,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1357,(R (R Z5294 u20 20) u112 112),Z1357,Z1357⟩,⟨(R u113 Z2531 113),Z6342,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3559,(R (R Z7733 u98 98) u99 99),Z3559,Z3559⟩⟩,⟨⟨Z459,Z4887,Z459,Z459⟩,⟨Z1617,(R Z5634 u112 112),Z1617,Z1617⟩,⟨(R u86 Z2794 86),Z6624,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3773⟩,⟨⟨(R Z720 u94 94),(R Z5009 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z2083,(R Z5805 u102 102),Z2083,Z2083⟩,⟨(R u116 Z3106 116),(R Z6995 u98 98),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4100 u76 76)⟩,⟨⟨(R u116 Z1005 116),(R Z5160 u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2317,(R (R Z6028 u68 68) u122 122),Z2317,Z2317⟩,⟨(R u63 Z3272 63),(R (R Z7282 u82 82) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4512,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5190,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2357,(R Z6135 u99 99),Z2357,Z2357⟩,⟨Z3352,(R Z7510 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z300,Z4757,Z300,Z300⟩,⟨Z1401,Z5441,Z1401,Z1401⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6442,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3618⟩,⟨⟨(R u79 Z550 79),(R Z4919 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1736 u36 36),(R Z5689 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2883 u40 40),(R (R (R Z6750 u68 68) u82 82) u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3868⟩,⟨⟨(R u79 Z755 79),(R (R Z5047 u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 Z2139 44),Z5844,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3186,(R (R Z7085 u88 88) u98 98),Z3186,Z3186⟩,Z4168⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4608 u102 102) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,(R Z5245 u20 20),Z1181,Z1181⟩,⟨Z2384,(R Z6188 u82 82),Z2384,Z2384⟩,⟨Z3451,(R (R Z7604 u99 99) u122 122),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z346 79),Z4807,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1464,(R Z5480 u102 102),Z1464,Z1464⟩,⟨(R u116 (R u100 Z2693 100) 116),(R (R Z6536 u98 98) u99 99),(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,Z3684⟩,⟨⟨(R u79 Z645 79),(R Z4954 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1919 u102 102),(R Z5723 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2958 113),(R (R Z6840 u68 68) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3992⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5070 u20 20),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5871 u112 112),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u63 Z3232 63),(R Z7151 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4238 u20 20) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4684,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1277,(R (R Z5278 u20 20) u102 102),Z1277,Z1277⟩,⟨(R u49 Z2511 49),(R Z6227 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3498,(R Z7677 u122 122),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z426 1),Z4857,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1510,Z5596,Z1510,Z1510⟩,⟨(R u113 Z2744 113),(R (R Z6568 u98 98) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3745⟩,⟨⟨Z693,(R Z4991 u76 76),Z693,Z693⟩,⟨Z1990,Z5750,Z1990,Z1990⟩,⟨(R u127 Z3049 127),(R Z6955 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4070 u76 76)⟩,⟨⟨Z948,Z5135,Z948,Z948⟩,⟨(R u44 Z2245 44),(R (R Z5992 u68 68) u98 98),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3258 127),(R Z7236 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4733 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1366,(R (R Z5299 u20 20) u112 112),Z1366,Z1366⟩,⟨(R u113 Z2535 113),(R (R Z6358 u88 88) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3575,(R Z7742 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R Z480 u26 26),Z4896,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1631,(R Z5647 u112 112),Z1631,Z1631⟩,⟨(R u63 Z2814 63),(R Z6669 u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3814⟩,⟨⟨(R u15 Z726 15),(R (R Z5022 u76 76) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2110,(R (R Z5811 u102 102) u112 112),Z2110,Z2110⟩,⟨(R u63 Z3127 63),(R Z7007 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4110 u76 76)⟩,⟨⟨(R Z1046 u22 22),(R Z5164 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2328,(R Z6062 u98 98),Z2328,Z2328⟩,⟨(R u127 Z3292 127),(R (R Z7310 u88 88) u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R Z4456 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,(R (R Z5213 u20 20) u102 102),Z1133,Z1133⟩,⟨Z2361,Z6147,Z2361,Z2361⟩,⟨Z3380,(R (R Z7518 u88 88) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z309 15),(R Z4769 u20 20),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1422 90),(R Z5450 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z6458 u99 99),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3633⟩,⟨⟨(R u79 Z557 79),(R (R Z4925 u20 20) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1787 u36 36),Z5696,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u104 Z2888 104),(R (R Z6756 u68 68) u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3879⟩,⟨⟨(R u15 Z760 15),(R (R Z5052 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2146,Z5850,Z2146,Z2146⟩,⟨Z3197,Z7112,Z3197,Z3197⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4620 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1202,(R Z5251 u20 20),Z1202,Z1202⟩,⟨(R Z2397 u112 112),(R (R Z6195 u82 82) u98 98),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3458,(R (R Z7633 u94 94) u98 98),Z3458,Z3458⟩⟩,⟨⟨Z365,Z4812,Z365,Z365⟩,⟨Z1470,Z5493,Z1470,Z1470⟩,⟨(R u49 Z2707 49),(R Z6545 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3703⟩,⟨⟨(R u79 Z656 79),(R Z4960 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1930,Z5732,Z1930,Z1930⟩,⟨(R Z2987 u26 26),(R Z6890 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4020⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5091,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R Z5960 u68 68),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,⟨(R u63 Z3241 63),(R (R Z7192 u82 82) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4246 u20 20)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4696 u112 112),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R Z5282 u20 20) u102 102),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u49 Z2520 49),Z6244,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3522,(R (R Z7691 u94 94) u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z440 65),(R Z4870 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5604 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2767,(R Z6587 u99 99),Z2767,Z2767⟩,Z3758⟩,⟨⟨Z702,(R Z5000 u76 76),Z702,Z702⟩,⟨(R u104 Z2006 104),(R Z5797 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3057 127),Z6974,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4080 u76 76)⟩,⟨⟨Z952,Z5141,Z952,Z952⟩,⟨(R u44 Z2252 44),(R Z6006 u68 68),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3263 127),(R (R Z7249 u82 82) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4358⟩⟩,⟨⟨⟨Z247,(R Z4739 u76 76),Z247,Z247⟩,⟨Z1375,(R (R Z5303 u20 20) u112 112),Z1375,Z1375⟩,⟨(R u113 Z2539 113),(R Z6370 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3591,(R Z7757 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u90 Z495 90),Z4902,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5652,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u127 Z2840 127),Z6694,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩,⟨⟨(R u79 Z742 79),(R (R Z5026 u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2119,(R Z5815 u102 102),Z2119,Z2119⟩,⟨(R u127 Z3152 127),Z7023,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4116 u76 76)⟩,⟨⟨(R u86 Z1053 86),Z5175,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2344,Z6088,Z2344,Z2344⟩,⟨(R u127 Z3299 127),(R (R Z7400 u88 88) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4538 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,(R Z5220 u20 20),Z1154,Z1154⟩,⟨Z2365,(R Z6168 u122 122),Z2365,Z2365⟩,⟨Z3399,(R (R Z7529 u88 88) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z328 79),(R Z4777 u20 20),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1429,Z5457,Z1429,Z1429⟩,⟨(R u116 Z2684 116),(R (R Z6494 u94 94) u98 98),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3641⟩,⟨⟨(R u44 Z581 44),(R (R Z4930 u20 20) u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1871,Z5705,Z1871,Z1871⟩,⟨Z2912,(R (R Z6794 u68 68) u88 88),Z2912,Z2912⟩,Z3883⟩,⟨⟨(R u15 Z764 15),(R Z5058 u20 20),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2150 44),(R Z5858 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3211,(R Z7122 u94 94),Z3211,Z3211⟩,(R Z4204 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z4648,(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨(R Z1259 u26 26),(R Z5257 u20 20),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,(R Z7644 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R Z379 u40 40),Z4838,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1493,Z5501,Z1493,Z1493⟩,⟨(R u49 Z2719 49),(R Z6554 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3730⟩,⟨⟨(R u79 Z660 79),(R Z4964 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1934,Z5737,Z1934,Z1934⟩,⟨(R Z2991 u26 26),(R (R Z6908 u82 82) u99 99),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4040⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z5101,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u44 Z2193 44),(R Z5967 u68 68),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3250 127),(R (R Z7209 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4712 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,(R Z5289 u20 20),Z1341,Z1341⟩,⟨(R u113 Z2527 113),(R Z6290 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3547,(R (R (R Z7704 u94 94) u99 99) u122 122),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z449 65),(R Z4875 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5622 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2779 u22 22),Z6608,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3762⟩,⟨⟨Z710,(R Z5005 u76 76),Z710,Z710⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5801 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z3068,(R (R Z6983 u94 94) u99 99),Z3068,Z3068⟩,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨Z965,Z5147,Z965,Z965⟩,⟨(R u44 Z2261 44),(R Z6016 u68 68),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3268 63),(R (R Z7257 u82 82) u99 99),(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4364⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4745 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1383,(R (R Z5307 u20 20) u112 112),Z1383,Z1383⟩,⟨(R u49 Z2548 49),(R Z6388 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3601,(R (R Z7768 u98 98) u122 122),Z3601,Z3601⟩⟩,⟨⟨(R Z507 u76 76),(R Z4908 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5660,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2849 127),(R Z6710 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨(R u79 Z746 79),(R Z5036 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2130,(R Z5824 u112 112),Z2130,Z2130⟩,⟨(R u127 Z3163 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4130⟩,⟨⟨Z1063,(R Z5179 u112 112),Z1063,Z1063⟩,⟨Z2349,(R Z6104 u82 82),Z2349,Z2349⟩,⟨Z3319,(R (R Z7443 u94 94) u122 122),Z3319,Z3319⟩,(R Z4480 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4500 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z5187 u112 112),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2354,(R Z6130 u98 98),Z2354,Z2354⟩,⟨Z3335,(R (R Z7503 u88 88) u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u86 Z287 86),(R Z4750 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1393,(R Z5312 u20 20),Z1393,Z1393⟩,⟨(R u49 Z2610 49),(R Z6411 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩,⟨⟨(R u15 Z519 15),(R Z4915 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1733 u36 36),(R Z5678 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2880 u40 40) u52 52),(R Z6742 u68 68),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩,Z3854⟩,⟨⟨(R u79 Z751 79),(R (R Z5043 u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2136,Z5840,Z2136,Z2136⟩,⟨Z3177,(R Z7067 u122 122),Z3177,Z3177⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4548,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1177 u88 88),(R Z5240 u20 20),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2371,(R Z6182 u82 82),Z2371,Z2371⟩,⟨Z3420,(R (R Z7563 u88 88) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z341 79),Z4801,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1445 u76 76),(R (R Z5477 u102 102) u112 112),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R (R Z6530 u94 94) u122 122),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3672⟩,⟨⟨(R u15 Z622 15),(R (R Z4935 u20 20) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1897,(R Z5719 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2953 113),(R Z6827 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3980⟩,⟨⟨(R u79 Z786 79),(R Z5067 u20 20),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2156,(R Z5865 u112 112),Z2156,Z2156⟩,⟨(R Z3227 u94 94),(R Z7133 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩,(R (R Z4218 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4676,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1267 90),(R Z5265 u20 20),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3493,(R Z7658 u99 99),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z414 1),Z4852,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,Z5507,Z1499,Z1499⟩,⟨(R u113 Z2738 113),(R Z6564 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩,⟨⟨Z688,(R (R Z4987 u76 76) u112 112),Z688,Z688⟩,⟨(R Z1948 u40 40),(R Z5747 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z3036 63),(R (R Z6948 u88 88) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4056 u20 20) u76 76)⟩,⟨⟨Z934,(R Z5129 u102 102),Z934,Z934⟩,⟨(R Z2238 u108 108),(R Z5984 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3255 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4724,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1362,(R Z5295 u20 20),Z1362,Z1362⟩,⟨(R u113 Z2532 113),(R Z6346 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3560,(R (R Z7735 u98 98) u99 99),Z3560,Z3560⟩⟩,⟨⟨Z460,(R Z4890 u112 112),Z460,Z460⟩,⟨Z1628,Z5635,Z1628,Z1628⟩,⟨(R u86 Z2797 86),(R Z6626 u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3774⟩,⟨⟨(R Z721 u94 94),(R Z5010 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2104,(R (R Z5807 u102 102) u112 112),Z2104,Z2104⟩,⟨(R u116 Z3115 116),(R Z6997 u98 98),(R u116 Z3115 116),(R u116 Z3115 116)⟩,(R Z4104 u76 76)⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z5161 u102 102) u112 112),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2318,(R Z6034 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3273 63),(R (R Z7292 u82 82) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩,Z4428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4518 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),Z5191,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2358,Z6139,Z2358,Z2358⟩,⟨Z3357,(R (R Z7511 u88 88) u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z302 15),(R Z4759 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1404,Z5443,Z1404,Z1404⟩,⟨(R u113 Z2633 113),(R Z6454 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u79 Z551 79),(R Z4920 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1737,Z5690,Z1737,Z1737⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z6752 u68 68) u82 82),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩,Z3874⟩,⟨⟨(R u79 Z757 79),(R Z5049 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z2140 44),(R Z5847 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3194,(R (R Z7094 u88 88) u122 122),Z3194,Z3194⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4610 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1190,(R Z5246 u20 20),Z1190,Z1190⟩,⟨Z2393,(R (R Z6190 u82 82) u94 94),Z2393,Z2393⟩,⟨Z3452,(R Z7622 u122 122),Z3452,Z3452⟩⟩,⟨⟨Z353,(R Z4809 u112 112),Z353,Z353⟩,⟨Z1465,(R Z5490 u112 112),Z1465,Z1465⟩,⟨(R u116 Z2695 116),(R Z6538 u98 98),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3686⟩,⟨⟨(R u79 Z646 79),(R Z4955 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1920 u102 102),(R Z5724 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2961 u122 122),(R (R Z6842 u68 68) u98 98),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z4000⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5071 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5955 u68 68),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u63 Z3234 63),(R Z7162 u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4240 u20 20) u112 112)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4686,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1287,(R (R Z5279 u20 20) u102 102),Z1287,Z1287⟩,⟨(R u49 Z2514 49),(R (R Z6230 u82 82) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3505,Z7683,Z3505,Z3505⟩⟩,⟨⟨Z429,Z4858,Z429,Z429⟩,⟨Z1516,(R Z5599 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2745 113),(R Z6571 u99 99),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3746⟩,⟨⟨Z694,(R (R Z4993 u76 76) u102 102),Z694,Z694⟩,⟨(R Z1998 u40 40),Z5751,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3050 127),(R (R Z6958 u88 88) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4072 u76 76)⟩,⟨⟨Z949,Z5136,Z949,Z949⟩,⟨(R u44 Z2246 44),(R (R Z5995 u68 68) u99 99),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3259 127),(R (R Z7237 u82 82) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4734 u20 20) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1367,(R Z5300 u20 20),Z1367,Z1367⟩,⟨(R u113 Z2536 113),(R (R Z6359 u88 88) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3577,(R Z7744 u98 98),Z3577,Z3577⟩⟩,⟨⟨(R Z483 u26 26),(R Z4898 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5648 u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u63 Z2815 63),(R Z6670 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3823⟩,⟨⟨(R u15 Z728 15),(R (R Z5023 u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2112,(R (R Z5812 u102 102) u112 112),Z2112,Z2112⟩,⟨(R u63 Z3128 63),Z7010,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4112 u76 76)⟩,⟨⟨(R Z1048 u22 22),(R Z5168 u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2329,(R Z6063 u98 98),Z2329,Z2329⟩,⟨(R u127 Z3294 127),(R (R Z7311 u88 88) u99 99),(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1141,(R Z5215 u20 20),Z1141,Z1141⟩,⟨Z2362,Z6148,Z2362,Z2362⟩,⟨Z3392,(R (R (R Z7521 u88 88) u94 94) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z315 15),(R Z4772 u20 20),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1424 90),Z5451,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6472,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3635⟩,⟨⟨(R Z562 u76 76),(R (R Z4926 u20 20) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1788 u36 36),(R Z5702 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u104 Z2891 104) 116),(R (R Z6760 u68 68) u82 82),(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩,Z3880⟩,⟨⟨(R u15 Z761 15),(R (R Z5053 u76 76) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u44 Z2147 44),Z5851,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3198,(R Z7117 u122 122),Z3198,Z3198⟩,(R Z4194 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4628,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5254 u20 20) u112 112),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6196 u82 82) u98 98),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3460,(R Z7637 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R Z376 u40 40),Z4827,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1471,(R Z5495 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2712 49),(R Z6546 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3704⟩,⟨⟨(R u79 Z657 79),(R Z4961 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1931,(R Z5734 u112 112),Z1931,Z1931⟩,⟨(R Z2988 u26 26),(R Z6900 u122 122),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z4028⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5098 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2189,(R (R Z5962 u68 68) u82 82),Z2189,Z2189⟩,⟨(R u63 Z3247 63),(R (R Z7203 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4248 u20 20)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4698,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5283 u20 20) u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u49 Z2524 49),(R Z6252 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R (R Z7693 u94 94) u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4872 u102 102) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5605,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2776 u22 22),(R Z6588 u99 99),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3759⟩,⟨⟨Z704,(R Z5001 u76 76),Z704,Z704⟩,⟨(R u104 Z2007 104),(R (R Z5798 u102 102) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3061 127),Z6978,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4085 u76 76) u102 102)⟩,⟨⟨Z960,(R Z5144 u112 112),Z960,Z960⟩,⟨(R u44 Z2254 44),(R Z6007 u68 68),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3264,(R (R Z7251 u82 82) u98 98),Z3264,Z3264⟩,Z4359⟩⟩,⟨⟨⟨Z249,(R Z4740 u76 76),Z249,Z249⟩,⟨Z1376,(R Z5304 u20 20),Z1376,Z1376⟩,⟨(R u113 Z2540 113),(R Z6371 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3593,(R (R Z7758 u98 98) u122 122),Z3593,Z3593⟩⟩,⟨⟨(R u90 Z502 90),Z4903,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1657 u88 88),(R Z5654 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2841 127),Z6696,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩,⟨⟨(R u79 Z743 79),(R (R Z5027 u76 76) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2121,(R Z5816 u102 102),Z2121,Z2121⟩,⟨(R u127 Z3153 127),Z7025,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u86 Z1057 86),Z5176,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2345,Z6095,Z2345,Z2345⟩,⟨(R Z3316 u112 112),(R Z7412 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4540 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R Z5221 u20 20),Z1167,Z1167⟩,⟨Z2366,(R Z6170 u82 82),Z2366,Z2366⟩,⟨Z3403,(R (R (R Z7530 u88 88) u98 98) u122 122),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4780 u20 20) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1431 90),Z5458,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R (R Z6495 u94 94) u98 98),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3642⟩,⟨⟨(R u44 Z585 44),(R (R Z4931 u20 20) u76 76),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1873,Z5706,Z1873,Z1873⟩,⟨(R u49 Z2920 49),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3885⟩,⟨⟨(R u15 Z765 15),(R Z5061 u20 20),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z2151 44),(R Z5859 u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3217,(R Z7124 u94 94),Z3217,Z3217⟩,(R Z4206 u20 20)⟩⟩,⟨⟨⟨Z88,Z4652,Z88,Z88⟩,⟨(R Z1260 u26 26),(R (R Z5259 u20 20) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,(R Z7646 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u104 Z383 104),(R Z4840 u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1494 u94 94),(R Z5503 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2727 113),(R Z6555 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3733⟩,⟨⟨Z669,(R Z4965 u76 76),Z669,Z669⟩,⟨Z1941,(R Z5739 u112 112),Z1941,Z1941⟩,⟨Z3018,(R Z6909 u82 82),Z3018,Z3018⟩,Z4042⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z5116,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u44 Z2197 44),(R (R Z5975 u68 68) u88 88),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3251 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4325⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4714 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1350,(R Z5290 u20 20),Z1350,Z1350⟩,⟨(R u113 Z2528 113),(R Z6295 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3551,(R Z7706 u94 94),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z450 65),Z4881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5623 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2783 86),Z6614,(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3763⟩,⟨⟨Z712,(R Z5006 u76 76),Z712,Z712⟩,⟨(R u104 Z2066 104),(R Z5802 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3071,(R Z6986 u94 94),Z3071,Z3071⟩,(R Z4092 u76 76)⟩,⟨⟨Z966,(R Z5157 u102 102),Z966,Z966⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6023 u68 68),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3269 63),(R (R Z7259 u82 82) u99 99),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4366⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z4746 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1388,(R (R Z5308 u20 20) u112 112),Z1388,Z1388⟩,⟨(R u49 Z2549 49),(R Z6394 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3602,(R Z7774 u99 99),Z3602,Z3602⟩⟩,⟨⟨Z512,(R Z4909 u76 76),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2850 127),(R (R Z6731 u68 68) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3845⟩,⟨⟨(R u79 Z747 79),(R (R Z5038 u76 76) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2131,(R Z5828 u112 112),Z2131,Z2131⟩,⟨(R u127 Z3164 127),(R Z7041 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4138⟩,⟨⟨Z1064,Z5181,Z1064,Z1064⟩,⟨Z2350,Z6120,Z2350,Z2350⟩,⟨Z3323,(R (R Z7490 u88 88) u94 94),Z3323,Z3323⟩,Z4484⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23705 ok23705)
