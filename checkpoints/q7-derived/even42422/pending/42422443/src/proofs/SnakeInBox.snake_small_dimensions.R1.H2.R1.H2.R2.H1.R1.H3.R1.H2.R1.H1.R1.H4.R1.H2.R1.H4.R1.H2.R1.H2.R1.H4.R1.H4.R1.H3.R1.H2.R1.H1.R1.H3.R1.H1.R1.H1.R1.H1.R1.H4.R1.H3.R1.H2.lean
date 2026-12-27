import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s15819 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 105013293514772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1417261) (lf 139103053766813) (lf 3539325)) (node (node (lf 13624254603) (lf 9127100424) (lf 13624254603) (lf 13624254603)) (lf 11437512781245968597014) (lf 16846266603) (lf 963877534184423468)) (node (node (lf 1946361877) (lf 882786898610257940) (lf 1946361877) (lf 1946361877)) (lf 1614019) (lf 16846315707) (lf 774698305577123856)) (node (node (lf 221207) (lf 13556596792) (lf 221207) (lf 221207)) (lf 8043744303020015894674) (lf 3309861) (lf 7896161319033439420456))) (node (node (node (lf 872488965) (lf 12818743332) (lf 872488965) (lf 872488965)) (lf 103365704237196) (lf 1827023) (lf 1080953530431176720)) (node (node (lf 95118293082253) (lf 9127755784) (lf 95118293082253) (lf 95118293082253)) (lf 33539064487979) (lf 132507057823917) (lf 1008913531129298998)) (node (node (lf 12282159251) (lf 655396) (lf 12282159251) (lf 12282159251)) (lf 127007486173319) (lf 139105000063164) (lf 94562832187416)) (node (node (lf 8191210140627507527822) (lf 120959433146436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 14295916741) (lf 3440961) (lf 9298113878533520130106))) (node (node (node (lf 4765048839) (lf 14966931530) (lf 4765048839) (lf 4765048839)) (lf 8781505959233624260750) (lf 1990891) (lf 756694358065217564)) (node (node (lf 13892722831) (lf 945830696323792904) (lf 13892722831) (lf 13892722831)) (lf 4094124061) (lf 16175194287) (lf 13825761358)) (node (node (lf 14698127515) (lf 108859436351524) (lf 14698127515) (lf 14698127515)) (lf 8634058124478159274122) (lf 8657969249) (lf 94568469331996)) (node (node (lf 1368227) (lf 891810590539431986) (lf 1368227) (lf 1368227)) (lf 1843413) (lf 3457359) (lf 131955623329876))) (node (node (node (lf 79791760605864921497911300) (lf 122608163913788) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7852236851) (lf 1892551) (lf 13087604776)) (node (node (lf 87970662170764) (lf 107762072190996) (lf 87970662170764) (lf 87970662170764)) (lf 103916332482716) (lf 16846315731) (lf 1080977173353726030)) (node (node (lf 88521223348365) (lf 107763548586026) (lf 88521223348365) (lf 88521223348365)) (lf 62127843434513) (lf 3522833) (lf 774711499716657192)) (node (node (lf 31338833158153) (lf 891816085681651772) (lf 31338833158153) (lf 31338833158153)) (lf 53332555817045) (lf 3244397) (lf 1004400582834143244)))) (node (node (node (node (lf 1335429) (lf 1564708) (lf 1335429) (lf 1335429)) (lf 33538124898317) (lf 139103053717661) (lf 89619861536784)) (node (node (lf 13624369291) (lf 91268592222216) (lf 13624369291) (lf 13624369291)) (lf 104465887019158) (lf 16040943787) (lf 1135001675037114412)) (node (node (lf 117108525670547) (lf 945837293393559572) (lf 117108525670547) (lf 117108525670547)) (lf 11953940565910847266882) (lf 2072701) (lf 113259361976336)) (node (node (lf 1319067) (lf 15838576696) (lf 1319067) (lf 1319067)) (lf 1744981) (lf 3391789) (lf 119858310889516))) (node (node (node (lf 4630618117) (lf 105014501474342) (lf 4630618117) (lf 4630618117)) (lf 129754989961356) (lf 106390194929471084095471648) (lf 94568939094040)) (node (node (lf 774704907479523466) (lf 909801896486043656) (lf 774704907479523466) (lf 774704907479523466)) (lf 11585104750433446215706) (lf 9298240007368016167084) (lf 12483584058)) (node (node (lf 14429905047) (lf 97860293378084) (lf 14429905047) (lf 14429905047)) (lf 44535120453701) (lf 1056887) (lf 1080963973643681816)) (node (node (lf 6509830173) (lf 129755660517446) (lf 6509830173) (lf 6509830173)) (lf 14295802005) (lf 3547567) (lf 14362001480))) (node (node (node (lf 13355786375) (lf 15839256684) (lf 13355786375) (lf 13355786375)) (lf 133603213631667) (lf 8929278100447367282850) (lf 107212853280796)) (node (node (lf 13892706439) (lf 97865930522636) (lf 13892706439) (lf 13892706439)) (lf 499757) (lf 16040911023) (lf 14631067738)) (node (node (lf 14698373275) (lf 11140530214) (lf 14698373275) (lf 14698373275)) (lf 131405532717255) (lf 3187075) (lf 102265050841116)) (node (node (lf 88255274378863047984037892) (lf 107757508788280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 121510733439179) (lf 3277139) (lf 138552827412566))) (node (node (node (lf 79174032212100) (lf 122609103437898) (lf 79174032212100) (lf 79174032212100)) (lf 4094107685) (lf 15503777959) (lf 981877088682983464)) (node (node (lf 10134659219) (lf 6936777493816350752788) (lf 10134659219) (lf 10134659219)) (lf 1564859) (lf 8389566549) (lf 1135023667417153620)) (node (node (lf 103914386137229) (lf 129753781469226) (lf 103914386137229) (lf 103914386137229)) (lf 62128917192721) (lf 3490073) (lf 100066832859176)) (node (node (lf 1400875) (lf 891820486144081988) (lf 1400875) (lf 1400875)) (lf 51133398294557) (lf 3457393) (lf 1062972117002059788)))) (node (node (node (node (lf 1335431) (lf 107764957872164) (lf 1335431) (lf 1335431)) (lf 59927477723173) (lf 1826911) (lf 819744752043212816)) (node (node (lf 9887652990688889487364) (lf 9127264264) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 3825655833) (lf 1941613) (lf 1080971124630487086)) (node (node (lf 116558702747794) (lf 11408850980) (lf 116558702747794) (lf 116558702747794)) (lf 125358554259650) (lf 114852675792889672658288700) (lf 123154966773776)) (node (node (lf 1826977) (lf 111063291478076) (lf 1826977) (lf 1826977)) (lf 64327135158341) (lf 3359031) (lf 11677532206))) (node (node (node (lf 10000343173) (lf 1564728) (lf 10000343173) (lf 10000343173)) (lf 1360147563759845390) (lf 1925349) (lf 107214597963800)) (node (node (lf 3154255887) (lf 74774575775752) (lf 3154255887) (lf 3154255887)) (lf 7010609527555859234970) (lf 1135039063399366828) (lf 1135009371618508858)) (node (node (lf 10330428900450345598984) (lf 97864319909924) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1663051) (lf 2056415) (lf 14227767320)) (node (node (lf 270353) (lf 120960372670546) (lf 270353) (lf 270353)) (lf 12617996332616565440534) (lf 3342661) (lf 16912449608))) (node (node (node (lf 13355901063) (lf 105015306485810) (lf 13355901063) (lf 13355901063)) (lf 1089973376620322978) (lf 7852564549) (lf 963877533110681628)) (node (node (lf 10035172900632860393480) (lf 129751768203276) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 8389107757) (lf 1657395039200723052) (lf 15033172035)) (node (node (lf 51129237020685) (lf 129753513033766) (lf 51129237020685) (lf 51129237020685)) (lf 1071978770998050958) (lf 3326217) (lf 113260167282716)) (node (node (lf 8486322024707362447522) (lf 108857020432440) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 138003407855819) (lf 3178845) (lf 131956428636256))) (node (node (node (lf 92368641532036) (lf 1062972121699680338) (lf 92368641532036) (lf 92368641532036)) (lf 7852204053) (lf 1876137) (lf 1134999476013858856)) (node (node (lf 12013723795) (lf 882786895388934164) (lf 12013723795) (lf 12013723795)) (lf 175930450870328) (lf 8389615707) (lf 1080987066810892384)) (node (node (lf 6936696433977169445004) (lf 11945836594) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 50033618231379) (lf 3522845) (lf 1008898681950765096)) (node (node (lf 102816082665643) (lf 990907374527807570) (lf 102816082665643) (lf 102816082665643)) (lf 68725987057693) (lf 3277173) (lf 860278798225293332)))) (node (node (node (node (lf 1597579) (lf 122609640030244) (lf 1597579) (lf 1597579)) (lf 103915460059277) (lf 778319) (lf 927831143100301328)) (node (node (lf 95117487743115) (lf 111059801817096) (lf 95117487743115) (lf 95117487743115)) (lf 466969) (lf 13429788191944845590572) (lf 954870335600754742)) (node (node (lf 1237015) (lf 12616957988) (lf 1237015) (lf 1237015)) (lf 1026937276495052932) (lf 139105067180221) (lf 774711497837576216)) (node (node (lf 1826971) (lf 108864805060676) (lf 1826971) (lf 1826971)) (lf 51132995510293) (lf 3506491) (lf 123157516910646))) (node (node (node (lf 13221666949) (lf 12617244732) (lf 13221666949) (lf 13221666949)) (lf 855780147877691534) (lf 1925351) (lf 116561319460888)) (node (node (lf 5301985295) (lf 7748515291257270468616) (lf 5301985295) (lf 5301985295)) (lf 9224227823600260169882) (lf 7449731119) (lf 117660831105096)) (node (node (lf 6107389979) (lf 5369167908) (lf 6107389979) (lf 6107389979)) (lf 1053962173398212802) (lf 137454927200446) (lf 16912449560)) (node (node (lf 15100813469) (lf 846774590507515954) (lf 15100813469) (lf 15100813469)) (lf 14430036119) (lf 3162443) (lf 131955220676686))) (node (node (node (lf 22541666230281) (lf 122607492825138) (lf 22541666230281) (lf 22541666230281)) (lf 4094107699) (lf 1876165) (lf 837761900606865448)) (node (node (lf 88520417976457) (lf 81369229459476) (lf 88520417976457) (lf 88520417976457)) (lf 103916399599773) (lf 16175186156) (lf 16913031292)) (node (node (lf 86322065875085) (lf 891803990382542886) (lf 86322065875085) (lf 86322065875085)) (lf 62127843434569) (lf 3326221) (lf 123155772080156)) (node (node (lf 1384489) (lf 7785283640) (lf 1384489) (lf 1384489)) (lf 9224371956933029675162) (lf 3473761) (lf 105012755988492))) (node (node (node (lf 5033517067) (lf 6567707497755597504520) (lf 5033517067) (lf 5033517067)) (lf 7852040213) (lf 7315742795) (lf 107213927022636)) (node (node (lf 14161436819) (lf 846758101591228436) (lf 14161436819) (lf 14161436819)) (lf 565315) (lf 16980599019) (lf 1008885487810838544)) (node (node (lf 8117414155484147122316) (lf 11946328114) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 120410819158163) (lf 3490079) (lf 117659019165736)) (node (lf 8633913991695816810658) (lf 139103322218715) (lf 3187075) (lf 1004400583371014164))))) (node (node (node (node (node (lf 1106053) (lf 122605479559188) (lf 1106053) (lf 1106053)) (lf 33538124898341) (lf 139103322218709) (lf 3359103)) (node (node (lf 11476787339) (lf 801715503818375176) (lf 11476787339) (lf 11476787339)) (lf 100617327796375) (lf 15906726091) (lf 981879287706239020)) (node (node (lf 1677893637) (lf 891794097865015316) (lf 1677893637) (lf 1677893637)) (lf 1630403) (lf 16846250203) (lf 94567664025616)) (node (node (lf 221199) (lf 655416) (lf 221199) (lf 221199)) (lf 8929188018558074372242) (lf 3326245) (lf 95669054717996))) (node (node (node (lf 2483101701) (lf 14966226980) (lf 2483101701) (lf 2483101701)) (lf 129754989961386) (lf 1843297) (lf 1080971122617221136)) (node (node (lf 95118293049477) (lf 801715508247674888) (lf 95118293049477) (lf 95118293049477)) (lf 32439015923739) (lf 139104396091565) (lf 1080963977066709046)) (node (node (lf 14429642899) (lf 14764703780) (lf 14429642899) (lf 14429642899)) (lf 1035945575865442498) (lf 139104999932092) (lf 11543085080)) (node (node (lf 2214830105) (lf 129755526299716) (lf 2214830105) (lf 2214830105)) (lf 14295916693) (lf 3473729) (lf 9298239979323086733370))) (node (node (node (lf 9597689991) (lf 1564752) (lf 9597689991) (lf 9597689991)) (lf 1466419) (lf 1925283) (lf 774708756574732316)) (node (node (lf 11745222795) (lf 990866692597579784) (lf 11745222795) (lf 11745222795)) (lf 8389107771) (lf 16040943823) (lf 13826023502)) (node (node (lf 12550627475) (lf 7785283620) (lf 12550627475) (lf 12550627475)) (lf 44535523139655) (lf 1056881) (lf 9297933718055750565916)) (node (node (lf 1400995) (lf 97864320155698) (lf 1400995) (lf 1400995)) (lf 15034138836) (lf 3211601) (lf 138552693194836))) (node (node (node (lf 92918464454791) (lf 122608700784708) (lf 92918464454791) (lf 92918464454791)) (lf 3422855189) (lf 1892519) (lf 927833893154439208)) (node (node (lf 87970662170760) (lf 9932767252) (lf 87970662170760) (lf 87970662170760)) (lf 138551150198956) (lf 16846315699) (lf 963886881576763476)) (node (node (lf 103914654638229) (lf 108863060230186) (lf 103914654638229) (lf 103914654638229)) (lf 62128917192777) (lf 3375385) (lf 94569274638376)) (node (node (lf 1333096278779019272) (lf 7748542341442337062972) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 68725987057755) (lf 3260781) (lf 1004413776973873164)))) (node (node (node (node (lf 1597573) (lf 122607492284452) (lf 1597573) (lf 1597573)) (lf 59927477723179) (lf 1008927827197329564) (lf 107212047581200)) (node (node (lf 13624500363) (lf 93467615510536) (lf 13624500363) (lf 13624500363)) (lf 104465886920854) (lf 16846250187) (lf 107214061240366)) (node (node (lf 117108525670533) (lf 990873289667346452) (lf 117108525670533) (lf 117108525670533)) (lf 11953940559313576148996) (lf 68727732019261) (lf 116557896908816)) (node (node (lf 1319063) (lf 950328) (lf 1319063) (lf 1319063)) (lf 51132995625029) (lf 3359023) (lf 123156845821996))) (node (node (node (lf 4630683653) (lf 12819185706) (lf 4630683653) (lf 4630683653)) (lf 25841409253391) (lf 12987084341976450596896) (lf 107213926793240)) (node (node (lf 774704907278172292) (lf 74772159856648) (lf 774704907278172292) (lf 774704907278172292)) (lf 103916399648939) (lf 1080994218402152620) (lf 927843788759089210)) (node (node (lf 963870385950048390) (lf 846774590507466788) (lf 963870385950048390) (lf 963870385950048390)) (lf 40136939708425) (lf 974959) (lf 589848)) (node (node (lf 2214797329) (lf 129755928952906) (lf 2214797329) (lf 2214797329)) (lf 990909030104334484) (lf 3227973) (lf 14630469704))) (node (node (node (lf 11208351879) (lf 1564788) (lf 11208351879) (lf 11208351879)) (lf 133602945163411) (lf 7852630117) (lf 10940022812)) (node (node (lf 13892968591) (lf 9395699724) (lf 13892968591) (lf 13892968591)) (lf 499741) (lf 16040714415) (lf 14631329882)) (node (node (lf 8043618171440365453450) (lf 103365233573926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 113813078204559) (lf 3219847) (lf 8855274910680699322396)) (node (node (lf 1368103) (lf 945863679390810168) (lf 1368103) (lf 1368103)) (lf 121510733439131) (lf 3359063) (lf 123159932829786))) (node (node (node (lf 756683911430455428) (lf 122609640030288) (lf 756683911430455428) (lf 756683911430455428)) (lf 7852236857) (lf 1974503) (lf 1008898686447255592)) (node (node (lf 10403094675) (lf 7305712375291212873748) (lf 10403094675) (lf 10403094675)) (lf 1564855) (lf 13724936101522781798484) (lf 1008923977362178134)) (node (node (lf 121506572181645) (lf 11409457194) (lf 121506572181645) (lf 121506572181645)) (lf 12396716465226540187664) (lf 3391773) (lf 7822239234749645635624)) (node (node (lf 32438747504683) (lf 8117513256112264724548) (lf 32438747504683) (lf 32438747504683)) (lf 68725718605853) (lf 3482023) (lf 122604942688268)))) (node (node (node (node (lf 1597575) (lf 122608700391460) (lf 1597575) (lf 1597575)) (lf 59926403915789) (lf 794719) (lf 837759150552727568)) (node (node (lf 9887652997285959254020) (lf 103363220307976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 3825655849) (lf 68727060930605) (lf 837769597188259894)) (node (node (lf 116558232961156) (lf 93463857414180) (lf 116558232961156) (lf 116558232961156)) (lf 116561454579844) (lf 114852675792889672121417788) (lf 131951059927056)) (node (node (lf 1269911) (lf 12617121852) (lf 1269911) (lf 1269911)) (lf 46734814781461) (lf 3424567) (lf 119858445107246))) (node (node (node (lf 13221568645) (lf 778296) (lf 13221568645) (lf 13221568645)) (lf 96218744414351) (lf 1990885) (lf 13086818328)) (node (node (lf 5301739535) (lf 7231970428395444469768) (lf 5301739535) (lf 5301739535)) (lf 9224227824150620029098) (lf 1957999) (lf 1335368)) (node (node (lf 10330428900450345582600) (lf 103358120001572) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12175328513094792527882) (lf 2056383) (lf 14630469656)) (node (node (lf 6509830161) (lf 14093811794) (lf 6509830161) (lf 6509830161)) (lf 12618104422856248573974) (lf 3162439) (lf 116562057658446))) (node (node (node (lf 13356032135) (lf 1004418177570586674) (lf 13356032135) (lf 13356032135)) (lf 1089971177395601554) (lf 7852564517) (lf 1134996726765027356)) (node (node (lf 10035389081661512728588) (lf 9396191244) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 8389107741) (lf 13577380161132323242064) (lf 16107462768)) (node (node (lf 85835946946058649289785356) (lf 6936777503711955402790) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1071978770998018190) (lf 3178765) (lf 116558702215196)) (node (node (lf 8486285992611741450374) (lf 945864778902454328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 138003407855771) (lf 3244381) (lf 138553498501216))) (node (node (node (lf 1138699) (lf 122609640308818) (lf 1138699) (lf 1138699)) (lf 4093943829) (lf 1974441) (lf 819749701120606252)) (node (node (lf 14161207443) (lf 81369229623316) (lf 14161207443) (lf 14161207443)) (lf 1441222253529727008) (lf 8389615675) (lf 1080987068958376032)) (node (node (lf 8117288054694580748428) (lf 103366038880306) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 102158438020455122562727954) (lf 3359007) (lf 1134999473396187176)) (node (lf 102815948431499) (lf 68725718556701) (lf 3309941) (lf 12819005460)))) (node (node (node (node (lf 1335443) (lf 120959097602084) (lf 1335443) (lf 1335443)) (lf 130304812884139) (lf 1843423) (lf 954870333050617872)) (node (node (lf 95118293049483) (lf 9127460872) (lf 95118293049483) (lf 95118293049483)) (lf 3825541145) (lf 132507057873069) (lf 963877534855512118)) (node (node (lf 3691192343) (lf 13153894436) (lf 3691192343) (lf 3691192343)) (lf 47834058006599) (lf 139105067049149) (lf 92363808899096)) (node (node (lf 1237135) (lf 111063828348996) (lf 1237135) (lf 1237135)) (lf 64327672045589) (lf 3350935) (lf 12482838586))) (node (node (node (lf 1105927) (lf 13154902084) (lf 1105927) (lf 1105927)) (lf 1071961176664260774) (lf 1990887) (lf 123156241842200)) (node (node (lf 9731956875) (lf 8117450172732132589576) (lf 9731956875) (lf 9731956875)) (lf 1548349) (lf 16175194347) (lf 123158389325896)) (node (node (lf 10537361555) (lf 7785087012) (lf 10537361555) (lf 10537361555)) (lf 981897982089117834) (lf 8658067569) (lf 756690504137375772)) (node (node (lf 15100813457) (lf 97864319959090) (lf 15100813457) (lf 15100813457)) (lf 999917328870719638) (lf 3195211) (lf 138552290541646))) (node (node (node (lf 40133852274697) (lf 120959097602104) (lf 40133852274697) (lf 40133852274697)) (lf 3825623077) (lf 15906676933) (lf 92369916067880)) (node (node (lf 720655664502898824) (lf 97866467393556) (lf 720655664502898824) (lf 720655664502898824)) (lf 139100906021037) (lf 1990771) (lf 1008919577168183374)) (node (node (lf 103914386186389) (lf 97867943788586) (lf 103914386186389) (lf 103914386186389)) (lf 44535523123217) (lf 3375377) (lf 131951865233436)) (node (node (lf 31338833174565) (lf 115456506216504) (lf 31338833174565) (lf 31338833174565)) (lf 9224371956933029609626) (lf 3490145) (lf 122604942032908))) (node (node (node (lf 9597722763) (lf 7231790284410349322248) (lf 9597722763) (lf 9597722763)) (lf 30239992635415) (lf 7315742763) (lf 11544059948)) (node (node (lf 7748434236364146507923) (lf 7305793440084505690132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 581699) (lf 16980599003) (lf 85771570872336)) (node (node (lf 8117414157133615890572) (lf 12616958008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 133604958691475) (lf 3522847) (lf 123156577386536)) (node (lf 8633859947400709554314) (lf 123709890977949) (lf 3219847) (lf 1004410478975811604))))) (node (node (node (node (node (lf 1138821) (lf 105014500835364) (lf 1138821) (lf 1138821)) (lf 24741897609229) (lf 123709890928797) (lf 3383707)) (node (node (lf 13624270987) (lf 74770549080072) (lf 13624270987) (lf 13624270987)) (lf 855784546461073558) (lf 15906726059) (lf 1008900885470511148)) (node (node (lf 5704458261) (lf 81371645739028) (lf 5704458261) (lf 5704458261)) (lf 1663171) (lf 16846250171) (lf 9664266256)) (node (node (lf 188431) (lf 14093533240) (lf 188431) (lf 188431)) (lf 8929206032956583854226) (lf 3424553) (lf 100067101294636))) (node (node (node (lf 4630585349) (lf 860285396503117862) (lf 4630585349) (lf 4630585349)) (lf 129753983303820) (lf 70925010313297) (lf 92369915805720)) (node (node (lf 702640716170477700) (lf 882780298319167496) (lf 702640716170477700) (lf 702640716170477700)) (lf 67623924949035) (lf 139104127590573) (lf 1135007172595253302)) (node (node (lf 12282159239) (lf 15838576676) (lf 12282159239) (lf 12282159239)) (lf 1035941177349128326) (lf 139104060407996) (lf 11677319192)) (node (node (lf 2214830097) (lf 13154287684) (lf 2214830097) (lf 2214830097)) (lf 14832804037) (lf 3506497) (lf 13825065032))) (node (node (node (lf 10134560903) (lf 14966997074) (lf 10134560903) (lf 10134560903)) (lf 3959873587) (lf 1990851) (lf 819744752848519196)) (node (node (lf 13892706443) (lf 9395535884) (lf 13892706443) (lf 13892706443)) (lf 4094124061) (lf 16040943791) (lf 14228414548)) (node (node (lf 14698111123) (lf 93469628776486) (lf 14698111123) (lf 14698111123)) (lf 100949364644900102929432590) (lf 1056865) (lf 95667980976156)) (node (node (lf 1466531) (lf 103361878130744) (lf 1466531) (lf 1466531)) (lf 51133398278219) (lf 3244369) (lf 119861129461846))) (node (node (node (lf 92918464454789) (lf 122609103142986) (lf 92918464454789) (lf 92918464454789)) (lf 7852154917) (lf 16040911047) (lf 927848736896958504)) (node (node (lf 87970662154376) (lf 115458653700116) (lf 87970662154376) (lf 87970662154376)) (lf 138551150198940) (lf 16309182643) (lf 1008922877850550356)) (node (node (lf 121506840682645) (lf 111062083518506) (lf 121506840682645) (lf 121506840682645)) (lf 53331750363153) (lf 3408153) (lf 95668786282536)) (node (node (lf 11342766217) (lf 103361878294588) (lf 11342766217) (lf 11342766217)) (lf 53332555816989) (lf 3285391) (lf 122604942393356)))) (node (node (node (node (lf 1138823) (lf 105015977410596) (lf 1138823) (lf 1138823)) (lf 59926403964941) (lf 1135030266232520860) (lf 878294295977984016)) (node (node (lf 1155085) (lf 765686707202113544) (lf 1155085) (lf 1155085)) (lf 466999) (lf 16846250155) (lf 11678277678)) (node (node (lf 85771907383428) (lf 11140382756) (lf 85771907383428) (lf 85771907383428)) (lf 97926681115941660810297348) (lf 68727329366109) (lf 117657408552976)) (node (node (lf 1319055) (lf 107764756545596) (lf 1319055) (lf 1319055)) (lf 64327672045651) (lf 3408175) (lf 131952938975276))) (node (node (node (lf 4630814725) (lf 1062972119015325738) (lf 4630814725) (lf 4630814725)) (lf 61026049810471) (lf 123709958095008) (lf 107214061027352)) (node (node (lf 774704907479523460) (lf 945830694041878536) (lf 774704907479523460) (lf 774704907479523460)) (lf 138001394393267) (lf 1135039063399415980) (lf 1008908582051905594)) (node (node (lf 10330428900450345598996) (lf 891810587452260388) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 44535120453641) (lf 14093889000144529899614) (lf 138546787188760)) (node (node (lf 270361) (lf 15838576720) (lf 270361) (lf 270361)) (lf 1761367) (lf 3260741) (lf 15033172040))) (node (node (node (lf 13355835527) (lf 1004410480989077554) (lf 13355835527) (lf 13355835527)) (lf 133603213598867) (lf 7315693637) (lf 13087506460)) (node (node (lf 1187857) (lf 103363488743436) (lf 1187857) (lf 1187857)) (lf 1024061) (lf 8855513644349823500462) (lf 15033172003)) (node (node (lf 1286173) (lf 111061815083046) (lf 1286173) (lf 1286173)) (lf 1071978770998051014) (lf 3285391) (lf 9297996768450533867548)) (node (node (lf 30239724216359) (lf 1062957271447273528) (lf 30239724216359) (lf 30239724216359)) (lf 138003542139083) (lf 3424599) (lf 131956025983066))) (node (node (node (lf 92368171745412) (lf 129757338239056) (lf 92368171745412) (lf 92368171745412)) (lf 3825508373) (lf 1892521) (lf 1008913530189774888)) (node (node (lf 12013707411) (lf 801722102901522452) (lf 12013707411) (lf 12013707411)) (lf 1564847) (lf 7986667575) (lf 1080981571400237142)) (node (node (lf 121508719730837) (lf 882798990016839722) (lf 121508719730837) (lf 121508719730837)) (lf 12396716473473078722576) (lf 3473693) (lf 11274879016)) (node (node (lf 90068884478223274941366282) (lf 945863681672626244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 68725987057749) (lf 3506545) (lf 105013292859412)))) (node (node (node (node (lf 1204363) (lf 122609103093796) (lf 1204363) (lf 1204363)) (lf 59927477723149) (lf 778331) (lf 107212047974416)) (node (node (lf 9887652997286160605188) (lf 107761266884616) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 3825655833) (lf 110016824881924623630630956) (lf 107214598111286)) (node (node (lf 954848892909928580) (lf 11945787428) (lf 954848892909928580) (lf 954848892909928580)) (lf 125357547602052) (lf 114852675792886373586534460) (lf 138548129792016)) (node (node (lf 1269903) (lf 129754989428796) (lf 1269903) (lf 1269903)) (lf 64327135158293) (lf 3359035) (lf 123156980039726))) (node (node (node (lf 10000375941) (lf 1826872) (lf 10000375941) (lf 10000375941)) (lf 131403384971431) (lf 1876163) (lf 1335320)) (node (node (lf 5301723147) (lf 7305757404690416893960) (lf 5301723147) (lf 5301723147)) (lf 9224227824150620029082) (lf 7584211023) (lf 1597512)) (node (node (lf 3959660571) (lf 107756703383588) (lf 3959660571) (lf 3959660571)) (lf 129207314800843) (lf 1958111) (lf 15033171992)) (node (node (lf 794657) (lf 14764900444) (lf 794657) (lf 794657)) (lf 14430134471) (lf 3211591) (lf 119860592590926))) (node (node (node (lf 1122313) (lf 990896933328093234) (lf 1122313) (lf 1122313)) (lf 1089973376418857106) (lf 6778560549) (lf 774711505823563816)) (node (node (lf 10035389081661512728584) (lf 9932406804) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 4094009373) (lf 1657395039200723024) (lf 16107724912)) (node (node (lf 85837127663781805736280084) (lf 846767993437749286) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8781650092016033906830) (lf 3244301) (lf 117658213859356)) (node (node (lf 8486322021408760414342) (lf 108859436351544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9224371956933029675210) (lf 3318163) (lf 138554572243056))) (node (node (node (lf 2885787659) (lf 120959097798748) (lf 2885787659) (lf 2885787659)) (lf 7852236837) (lf 131956832239784) (lf 837764099630121004)) (node (node (lf 12013756563) (lf 945837291111645204) (lf 12013756563) (lf 12013756563)) (lf 175930450870304) (lf 8255135803) (lf 774698303697911824)) (node (node (lf 8117414157133615939732) (lf 107764085456946) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 120410953392339) (lf 3408159) (lf 113260972589096)) (node (lf 129205167038635) (lf 12839492372788973043740) (lf 3252619) (lf 14966489108)))) (node (node (node (node (lf 1597587) (lf 129755190755364) (lf 1597587) (lf 1597587)) (lf 130303739125901) (lf 1827035) (lf 1008895936393117712)) (node (node (lf 86321394720901) (lf 120955406614536) (lf 86321394720901) (lf 86321394720901)) (lf 3825541145) (lf 139104127639725) (lf 981884785264377910)) (node (node (lf 5838675991) (lf 13288128548) (lf 5838675991) (lf 5838675991)) (lf 98531217785703672605851654) (lf 139104127525053) (lf 11274616856)) (node (node (lf 1564815) (lf 13153992772) (lf 1564815) (lf 1564815)) (lf 64327135043605) (lf 3375425) (lf 1135009369000837178))) (node (node (node (lf 2617319431) (lf 13289119814) (lf 2617319431) (lf 2617319431)) (lf 1071961176664260750) (lf 1892547) (lf 123158389325848)) (node (node (lf 9731956871) (lf 882780301540491272) (lf 9731956871) (lf 9731956871)) (lf 499771) (lf 16175194343) (lf 131954482479176)) (node (node (lf 10537361547) (lf 103359462211620) (lf 10537361547) (lf 10537361547)) (lf 1053955576127045770) (lf 8658067553) (lf 92369446043676)) (node (node (lf 303139) (lf 846774591849726002) (lf 303139) (lf 303139)) (lf 1761493) (lf 3359055) (lf 119860995244116))) (node (node (node (lf 40134926016521) (lf 1004413780195098684) (lf 40134926016521) (lf 40134926016521)) (lf 7852204083) (lf 6912794663) (lf 107213658587176)) (node (node (lf 720655664502898824) (lf 9932570644) (lf 720655664502898824) (lf 720655664502898824)) (lf 139100906021021) (lf 7852679219) (lf 1008919579315667022)) (node (node (lf 121506572230805) (lf 11408965674) (lf 121506572230805) (lf 121506572230805)) (lf 62128917192783) (lf 3457297) (lf 138548935098396)) (node (node (lf 22542605918217) (lf 7305793462074738245692) (lf 22542605918217) (lf 22542605918217)) (lf 9224371956382669815962) (lf 3514795) (lf 1004396184787566604))) (node (node (node (lf 10403029131) (lf 7748299118475156291592) (lf 10403029131) (lf 10403029131)) (lf 65424633258023) (lf 7181262891) (lf 954857689941966892)) (node (node (lf 1220629) (lf 7748515297854340235284) (lf 1220629) (lf 1220629)) (lf 614467) (lf 16980598971) (lf 6346436645261274316816)) (node (node (lf 270363) (lf 13153894456) (lf 270363) (lf 270363)) (lf 133605361377491) (lf 3178789) (lf 138549740404776)) (node (lf 8633913990596238000266) (lf 139103053766869) (lf 3391869) (lf 1004413777510744084))))) (node (node (node (node (node (lf 1204357) (lf 122606955348004) (lf 1204357) (lf 1204357)) (lf 59926403964965) (lf 139103322218653) (lf 3506559)) (node (node (lf 11476885643) (lf 74774575611912) (lf 11476885643) (lf 11476885643)) (lf 104465887019174) (lf 16040943819) (lf 1080958479508570156)) (node (node (lf 5704491029) (lf 8117513229723985657876) (lf 5704491029) (lf 5704491029)) (lf 1728707) (lf 16846119099) (lf 1134986279256653840)) (node (node (lf 10551960966120767406094) (lf 14764703800) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 8929206034056095482002) (lf 3162411) (lf 11543314476))) (node (node (node (lf 2483134469) (lf 105014500982822) (lf 2483134469) (lf 2483134469)) (lf 1062952877763674252) (lf 12987084341976450695200) (lf 107213658325016)) (node (node (lf 774698310208405636) (lf 891787497708126216) (lf 774698310208405636) (lf 774698310208405636)) (lf 11585104750433446281242) (lf 1135039063399416036) (lf 107214866546746)) (node (node (lf 14429642887) (lf 950308) (lf 14429642887) (lf 14429642887)) (lf 1035945575395639430) (lf 1056891) (lf 100060390408216)) (node (node (lf 270365) (lf 13288210502) (lf 270365) (lf 270365)) (lf 14832803989) (lf 3522881) (lf 14227767368))) (node (node (node (lf 11208302727) (lf 14967079004) (lf 11208302727) (lf 11208302727)) (lf 102816619585683) (lf 1990819) (lf 837759151358033948)) (node (node (lf 11745222791) (lf 93467883945996) (lf 11745222791) (lf 11745222791)) (lf 68723570860061) (lf 16040911055) (lf 14362632278)) (node (node (lf 14698111115) (lf 97867675353126) (lf 14698111115) (lf 14698111115)) (lf 100949364644899552838074382) (lf 3162371) (lf 100066027552796)) (node (node (lf 3020234789) (lf 891820483057057848) (lf 3020234789) (lf 3020234789)) (lf 104576584825608357357961242) (lf 3227987) (lf 123159664394326))) (node (node (node (lf 756683911430455428) (lf 1062972121162809418) (lf 756683911430455428) (lf 756683911430455428)) (lf 7852154901) (lf 16040911015) (lf 963877533915988008)) (node (node (lf 5570453523) (lf 9933062164) (lf 5570453523) (lf 5570453523)) (lf 138551150084252) (lf 137455262646450) (lf 1080980471888609364)) (node (node (lf 103914654638221) (lf 11409162282) (lf 103914654638221) (lf 103914654638221)) (lf 62127843385361) (lf 3424537) (lf 819747495990444072)) (node (node (lf 11342758024) (lf 7748524331441874059332) (lf 11342758024) (lf 11342758024)) (lf 68725718605909) (lf 3375473) (lf 1004418175020449804)))) (node (node (node (node (lf 1204359) (lf 122608163455012) (lf 1204359) (lf 1204359)) (lf 33538124849165) (lf 1135028616763703452) (lf 774708755769425936)) (node (node (lf 24740957921293) (lf 97865662087176) (lf 24740957921293) (lf 24740957921293)) (lf 3825655849) (lf 15772246187) (lf 1008913530592428078)) (node (node (lf 954848892909928580) (lf 846767993437601828) (lf 954848892909928580) (lf 954848892909928580)) (lf 11953940565910645915652) (lf 68727329366077) (lf 119856431841296)) (node (node (lf 1564833) (lf 108864268189756) (lf 1564833) (lf 1564833)) (lf 51132995624981) (lf 3440943) (lf 138550008840236))) (node (node (node (lf 9463472261) (lf 12819251250) (lf 9463472261) (lf 9463472261)) (lf 1360147563759878158) (lf 1892581) (lf 100066497314840)) (node (node (lf 1171471) (lf 1062924286098341896) (lf 1171471) (lf 1171471)) (lf 138001394393259) (lf 1135037413930598572) (lf 1080966176089964602)) (node (node (lf 10330428896601853558792) (lf 97861903990820) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 44535120437257) (lf 2056431) (lf 13825064984)) (node (node (lf 6509830169) (lf 950352) (lf 6509830169) (lf 6509830169)) (lf 65426780905495) (lf 3293509) (lf 16107044936))) (node (node (node (lf 11208417415) (lf 1004413779524010034) (lf 11208417415) (lf 11208417415)) (lf 837769598262853778) (lf 7315693605) (lf 954870333855924252)) (node (node (lf 44531361882121) (lf 9395896332) (lf 44531361882121) (lf 44531361882121)) (lf 4094009373) (lf 1974385) (lf 15033720928)) (node (node (lf 33537050976269) (lf 11140726822) (lf 33537050976269) (lf 33537050976269)) (lf 999912930287337614) (lf 3178761) (lf 10469572636)) (node (node (lf 100617059377319) (lf 107759924707384) (lf 100617059377319) (lf 100617059377319)) (lf 121510733373595) (lf 3539291) (lf 138553095848026))) (node (node (node (lf 92368641532038) (lf 12818743376) (lf 92368641532038) (lf 92368641532038)) (lf 7852204069) (lf 1974501) (lf 1080971124227833896)) (node (node (lf 14161191059) (lf 801722105317441556) (lf 14161191059) (lf 14161191059)) (lf 175925887434784) (lf 2056315) (lf 1080983770423492698)) (node (node (lf 121508719730829) (lf 93463857528874) (lf 121508719730829) (lf 121508719730829)) (lf 1728595) (lf 3490077) (lf 954855485617012776)) (node (node (lf 90068884532266470469812234) (lf 990899677946413124) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 53332555767837) (lf 3539313) (lf 122605478903828)))) (node (node (node (node (lf 1335435) (lf 115461539381284) (lf 1335435) (lf 1335435)) (lf 11068532865973856059404) (lf 778327) (lf 10939924496)) (node (node (lf 86321394720907) (lf 108860778528776) (lf 86321394720907) (lf 86321394720907)) (lf 466985) (lf 13429734148749317144620) (lf 12215148598)) (node (node (lf 116558702747780) (lf 458788) (lf 116558702747780) (lf 116558702747780)) (lf 1026937276495052932) (lf 139105067180253) (lf 10469212184)) (node (node (lf 1564827) (lf 12617416764) (lf 1564827) (lf 1564827)) (lf 64327672045637) (lf 3391803) (lf 12214403126))) (node (node (node (lf 13221601413) (lf 12819333180) (lf 13221601413) (lf 13221601413)) (lf 131403384971407) (lf 1876131) (lf 1597464)) (node (node (lf 5301723143) (lf 846751502105542664) (lf 5301723143) (lf 5301723143)) (lf 9224227824150619963546) (lf 7584210991) (lf 113262784528456)) (node (node (lf 6107144219) (lf 108856349229092) (lf 6107144219) (lf 6107144219)) (lf 120410416439435) (lf 1958079) (lf 16107044888)) (node (node (lf 10805813393) (lf 15838642284) (lf 10805813393) (lf 10805813393)) (lf 14430134423) (lf 3227975) (lf 123159127523406))) (node (node (node (lf 13745036271621) (lf 105015306780722) (lf 13745036271621) (lf 13745036271621)) (lf 8929061901273685835922) (lf 1941733) (lf 878301994170105896)) (node (node (lf 79724190736521) (lf 891794094777729044) (lf 79724190736521) (lf 79724190736521)) (lf 8389107757) (lf 16175194349) (lf 16912769148)) (node (node (lf 85837127663781805736280076) (lf 882796790993584166) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 53331750412361) (lf 3293453) (lf 119857237147676)) (node (node (lf 8486322024707295297670) (lf 129749620490296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8191345281055680184474) (lf 3440993) (lf 12818907144))) (node (node (node (lf 5033271307) (lf 666607514057605128) (lf 5033271307) (lf 5033271307)) (lf 7852236821) (lf 1925227) (lf 94568939323436)) (node (node (lf 14161240211) (lf 81371645542420) (lf 14161240211) (lf 14161240211)) (lf 175930450837536) (lf 16980599027) (lf 9663873040)) (node (node (lf 8117414157133615939724) (lf 11946033202) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 133605361361107) (lf 3440927) (lf 116559507521576)) (node (lf 6862972516324592599178) (lf 12839492374438441811996) (lf 3449251) (lf 860285395295158292)))) (node (node (node (node (lf 7158066364012550996100) (lf 129757338239012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 130304812884109) (lf 1827031) (lf 1008913528579162128)) (node (node (lf 95117487743109) (lf 129751499767816) (lf 95117487743109) (lf 95117487743109)) (lf 1531963) (lf 139104396091621) (lf 1008906383028650038)) (node (node (lf 5838921751) (lf 13556596772) (lf 5838921751) (lf 5838921751)) (lf 118211393151111) (lf 139105000063196) (lf 954855485616750616)) (node (node (lf 1826959) (lf 115461874925636) (lf 1826959) (lf 1826959)) (lf 14832804051) (lf 3408193) (lf 123157785346106))) (node (node (node (lf 4764803079) (lf 13557555274) (lf 4764803079) (lf 4764803079)) (lf 1071961176664227982) (lf 1892515) (lf 131954482479128)) (node (node (lf 11745239183) (lf 8117513223126915891208) (lf 11745239183) (lf 11745239183)) (lf 4094124077) (lf 16175194319) (lf 138551552344136)) (node (node (lf 12550643867) (lf 103361878130724) (lf 12550643867) (lf 12550643867)) (lf 1053962173196812426) (lf 1056893) (lf 7822176177757792567324)) (node (node (lf 352291) (lf 846774594265645106) (lf 352291) (lf 352291)) (lf 1843415) (lf 3440975) (lf 123159530176596))) (node (node (node (lf 40134926082057) (lf 1004418178241675324) (lf 40134926082057) (lf 40134926082057)) (lf 4094058533) (lf 1958119) (lf 11275624488)) (node (node (lf 79724123619464) (lf 103364025614356) (lf 79724123619464) (lf 79724123619464)) (lf 139100905906333) (lf 7718199347) (lf 1080977171206242382)) (node (node (lf 103914386186381) (lf 103365502009386) (lf 103914386186381) (lf 103914386186381)) (lf 53331750412305) (lf 3490065) (lf 9298239962830412316700)) (node (node (lf 31338833174537) (lf 882808886426894396) (lf 31338833174537) (lf 31338833174537)) (lf 1810525) (lf 3539297) (lf 12818939916))) (node (node (node (lf 11476770955) (lf 666607519426314248) (lf 11476770955) (lf 11476770955)) (lf 11437512781245968695318) (lf 16040960235) (lf 963864889196724268)) (node (node (lf 1677893651) (lf 8117450179329202356244) (lf 1677893651) (lf 1677893651)) (lf 680003) (lf 16846315739) (lf 92368640737296)) (node (node (lf 270359) (lf 13288128568) (lf 270359) (lf 270359)) (lf 133605092909203) (lf 3227941) (lf 7822347321140702724136)) (node (lf 8633913991695749628042) (lf 121510733455517) (lf 3416479) (lf 1004418175557320724))))))
set_option maxRecDepth 524288 in
private def p15819 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b250cc0bf03e22826260823c91c3132c11e48bf88b20c422a6c54d0b59181e2d285db084d18160218045034114b60c3852c8c07034c26985618ac217ba2ffc4bf06a517f605980d48bf7246c22889268bf30e4447045f7898208ea2fac4ed050116e601a85b88be30bac52b4415889628621e3c415078d17ae1088a5e8bd30bb453045dd8382291a2eac2f9117d16a617c8a3a8b4f15145124429860a28c20f6c1bf03d90cce0d88a08863b104c21442fd85fa0cca185c2f906150c2617c8308861f0be418742fb85f60c722b9c5a90ae5166e2d485a68ac316a42b041878bba061a2b7c5dd0add157e2ee855e8ad317742b445838b36160a2acc59b0ab115462cd85508aaf17542ab45e58bd617a22e0c5eb0b8117362fb85cc8ba717fc2fe45978bfe165a2c4c5ff0b1115de3028576876718141d945cb8c0a172a2dec6050b79165630285948b2318142c845c58bca17c22e1c5f50ba515ee2fa85c48aab17d42aa45798bf6170a000c5f9000114b6303852c8aef180c29641878af2061a2b9c57b030d151e2bb8186876715cc0c340018a8e00021d8c41707610dce20b83b2868f10641a3434588320d1217fc2ff06e50c661808318884f06d421349f185d227c2088c41d0221298e0e08a6294bb0ba452e4a238a8a288a51cc305147128f62728a3c945b0c14516402b85f200aa519c30514650dde20e8376822f0bb408b4a7d806e1572505c4011415283e01c8a0e84770bb411d424185da09021aac42106a907de0e181f683f7070c0fd41f9838607e21eac41d07a90c4e180831286230c041884341860a0d0219dc30506750ce6182833894070714501434f88420d3a1a6c42106990d4e2108352850f0bac143428b85d60a2a15cc2e905710ace17482b285630ba415841d5838207520e8c1c103a1075e0e081d683fb070c0fe424f838a093a129c1c504a50e1e183838687030c1c1c0432786060c9a1ddc41f07750a16175828485130bac1444257838a095a128c1c504a109560e2825483ff070c0ff432586060c92191c30306450cf6182833c867f0c1419f4385860e0e121eec41d07b90f6620e83d887af10741eb43db883a0f6a494c305125110b620d842c949f070c5274a1585d6285253dc037062929e6071804b03a529de0968a758bae159e2fb85668aeb15d40c345858bee16122c9c5f70b2529ce09f817094e30e9c038431988b60c62063c0c70186007a186c2f906191d9e21e801303a5109e2098545084d1c9e393871b052a1d9a393c29d0e4d0e0e183838294df0b3c1f78a6494db0bb405f811694d704d40aa49eb872a27aa2b8c5a90ae129960da8a64878f04e427a8371078d27c627e82b28857104c21544bd897a12ec22449ef921627bc1c989f0870713941c14a6989461482533c9a511ce0e4c4d9438381f20e0a532c4130a8a109c51382f4856b0ba415a40678016004c0334a63808e0752530c1f10565297e10a88c494bb13f415a4a5b860e0e0a393c2930e4d2966018806c94af0a2c092806c94ab0c0c230832494a7070423181d0856f0ba415b4a5185d213f415b4a4f891e022c0fe44c9836e0284070423f85da08fa262c4c9098a11220f7c1bf00ea07ba526c891019e232a525c7cd0faa0f8c3e848c3805222fe226830e8b5f17542d748bb917e230c1c888ba940b11a45024a49820e0552523c45708c628d21a8c41b01820d42522c0bf01c1290e29f82f28b73028404d85b90096007a520ca350a7102b60dd80ac81cb1e2c24987d281bf03940c680de947f030406e4a3d81f20e1a51dc025061528e6040833a946f107c093801f027606822c5c6050b1515ae2ff856a946b13e427b8448815b02fc07140a98152001405641d38382074a519c081067928160e08a049463122c19e8339002e13fc2244a2f8306034a516c081067d0dde27f837707b128ae22b8483095528a605f80de944f16942edc5dd0bb528961498a23836a0bda510c03501d2007a0bdc4f502720a9a0bcc179031205ea50fc4c109b128762f0857e9437172c30285629433143424c4a1788f6083424b45e18bea178250ac129051100ae228802b073a0c3a509c4d70a71284625f84d8822f130411f411189f60f62038c117000e0442037c071000601ba075c30501d527e6074810c81d7123c045833c81d303ac07481a0847b0bb411e45c98842132c1aa45b982b2058404d81a101d20704052801f02b205844fc45b588420d422d9c5f90b7115262a485b28b0f17e42c3454b8a9616ea2a6c54d0b91152e2a585b4941f0c041d48312862b0c0422c831484730bb411c431786020c5a2aec301062912c62ec85eb0ab9049e0918127003d12b62588431095928360928121003d282e27d814107b1282605880d4940f115c26c4a0580a60752501c0ed04a527160318065003d26ee463821312d124ce4628925041a2442498c21311a524a609e8141067d07260c6819502ed06f60de81c884b3096449989bb127e096c4df4259925209ac12c8269126126e64dc826b04d2249a4ddc25d04de24aa49dc91904ca25ca499c933125324ec1308275125124ee49d825f137526e648b8275131524ce49989b904ca27124fec9fd13fe28063d683690e0927fe1b183590f6d27f63e8871306ca1eba4fdc04b13f3013c0d049f7806a04524fac20b042224424f9c1b505e5) (ReplayFast.packedGroup 6 0x7ea3fbc38b0fed2d8e20d841d16c30e9c2054b5f82da01c23eec7dd016e1f8a5aec29916b704b45a6c56905e52b6651e88449577219c1e288708a1b14342754115802a0452416c213040a20b2020c3430081207624281fc8c0f06d42a2860705ed1fe63fc82650fdd12c61af80b30961175620f841d1039156620d841d07d20fbc3e54277878a09da22ec0ed04a90bee1068b350ab21752020c04108ba0bea542c41b083e0f0a20ac3a506210e1e10684148683107c20e842106760ce400a8441070d02de20e84210116123c1a040b5816a02dc0004a3d883e107440d4a2587ca1cca441c02d0b060c3a43cc0390752044a43bc3e30e7108be05c822e8f93107c20e87c507c61f2218ec5ed0639215e42b82f68bdb17b426a4857944a168a410cabb0a212076077838690370c1c51e481789060ce228ac53d0a29204610f80a8901b014c54240dd8312037224bc49704ca099c43b449790f209e4441447980ee11e424b48018556293a1eac4fb07a91fde1e287bc8fdb121425547d9891e0cfa2f9c0cf01be1c1204ac0cf012907be23d820d03dd178e00a80aa8a9b153418744df802a029a17fc80900560bfa24cc1a715b10bfe17f87f704f2215a17fc26504c6200213bc0e709be0bfa12bc47b093109462e285e280572d345ad87d904ae205c40882e905d62be412887ed09b6208413b85f305ca0b8c0b7821f0056206c286881c8be7208440b88110fda1424015c393005617cc275402b8b5e00aa13bc8210fda09dc4064b5b969a2d6c228881096b72d344104b5985d20b8c05082e496af0ba41758af8969b0ba41758af90fe609e4425454b842606f220ac47b08290bf62a582fc8fe31fc4418880904b62d325aac169015516c61148221090a07fa2a8c0250aa216c41854b538872129a5a8c48314652d3e132882e969b20bc17482eb05da0944127843b001e075a5a5c07f03fd2d260b78222812301d40484b47837a16042d7830a968b123c04581fe968711f417e4b41883202e40c34b3f890628b22d9c00d0149125e2be85810afe16cc2ab85e105fa02441b08496967b01dc2c0855701250ed61da8b3780920c9a01bc037166d095e17482eb01f2139412b4b3b8906129a59cc45900652cde22b855c8bcf179c26a4b3185d20bb4598480585d20bb456047f18fe2201259ac0750125209e00a8112904b15542bf47f18fe2209412d8826966714741724b3180fe07da597c461064d20a607781128fe30ba41758af90fe209e4414403380661572521c4b709a51646279857684ff0b0c08f84ed048a0a3413f8a430b2216722c1c58303792cb621d832516512cae0e181c104752ca61bf83ba93b3138c29c451389e6144a49cc8f313b209e449c4b27837610b2592c4b706ce1352591c485094d2c8605d80bd003d295e52b82f6854f04d427982a694a30b6c528428189da047c140415787e2055a2b6c5e50ad9288603f81c314412c7e4658213122d039607287d0963b04a41dd40f7835e04c2079c0f701e6068258dc005001a01b255ac1af15692c66001800d01552c5e0d682cd0a7e0a641794b15827e0ada589c5010a0a281c2244b118996032c1a94b0f840a2022586c919119a08144af4a83823e2a0a51dc1eb057e13d409c8a3b0552165c2cf4b0b80fe2c2624281fa95a30b745684b07836a28ea52ec13f14b92c1609b83e9149128be0d2855f0ade28ba301c5410366180a258c1b30962035257ac4cb15e92c0e11c819b05092c0602d813095ff12340fe44f189e2144a57ec2651141176601880688b8317042ec413b827604240b94afb823a061a57cc0ed049d2bde183830507ad2bd6065823e950713b413f4565801e04320a9c56502a516fe54185be8ae315c40ab4af38ade16622a3c5670a8d2bc60e6828f1291238606588e095df02442acc5590b612bb6260823d15d7087450f4ae9837210b2573c03706312b96074811295970ba45654ae38062181400f4ae1832a038a56fc5670b420bda56ec4a309b12b6e076811295b30bd40ab856f0b49180e25a80b30c052a5e2978a96827b04ec09e89c495af027451b4ac3826a2b0a56ac13b027a007a569c14303412b0e1638ac295a304fc5284a75885629d40994acf81de0e8c0894acd83d6257a565c5010a7108be25c822e959300a40494ac7816212dc3014ac585a614fc17a40d38162034a561c4f305512b0624281f8957f06d42a2842a957b14fc17a85131577174c2cf4ab983d60aa2541c5cd06e5060e057818315052ade0d9805b156b10ac53a8130862700dc18946018a861802559c05501c5160e2c185b0896312c42154ab185e615a40984aaf941a0a2a556c0b906892aae28383dc9553087c06f4aa789421122552c09f0132007a551c11f06e52a8601a80a4953b140454e4a9f817a038a54ec143049a0ae254dc4b70c012a6605f8a9783e208f2300ca810ad6134a2b8c5710c012a560dd8a938182038a548c1ff04492a3e02381d2951b081c4a24a2f945e055a0bec17d05512a2e23181d2951306e4203842c950f05041ed4a8588d20c9a06ec19501b9287650e849895070aa40f4823c9503069c52f4a7f947629862d285db0855297e2a182f494af157c2d24a47817e08f251dc54505e928c605f8a08944b179426a45ef810202aa2b5c59b0bdd15962b585648ad315a42d245ed8bb6)) (q (ReplayFast.packedGroup 6 0x440364a6780922e124ccc9ff0fa121fe098856905dd0d26232834914e917e6023887e8b87170c2d54467933217e453341d188ce07422b5c56b1831276e38e82950ed1273e4998207137515ae2b584d091ef23dc52f49a780be04c2472c8e50f5d23de2b584d291eb01e45a148c1872e0e2c46048f191e223dc1c888f491130784444487f88ce074a2fdc5fb08a611544d2487d90fa0e741c989da90fb273c1ca89ca90f7269c43d887d072221fa4d3c9a7073a0e4c46049a7917a0e5445c499994ce0e541ce899e8bc7001c2f1489b913e2204103888a912f225c4ce89991129225e44d89990652225a44dc9a711352666196832f133130b64d6820712cd30ae22f8c2988ae11d25f3cbd315c2038c5bd8be6984f1acc36783630da5309614e872a9847130c5168bf49843100c2164c0d838a303250ec2131439269e19589a6983b25f44bf832b1121233e4908213119d27d64fa8c1c983f2584103891a92c72474103896293eb27d44b48203124930764af8995040e24622f6c5410bd9306e1f287bc920f1f041f7875a8c7706b431d48ff920e0e4447f4c198a860bda24bc455092d23961ae87a489a7150c26945f98bf22392530ca6114452c160da8a7f8a8a29fa268c54309a12bce2a184d10ad6297a0c0c20503010b16162817b15e62c124f2c5370a6a12240ff89e50106068260bc2db0451305625182289827070c1104c1188fe129a607c4a5089130364a0801e981703b45e64c0985ca088a603c3f90a3d22c6458832b139d30165c08704980700bc0344405880a2ba2600c40f08592ffe0048017014916ce00185b297fb2f441424bbb97761cd24a0c5370a6a03c44a04bfb818213225fcc1bb17ef030407049e5810e2fc24e1c43f088613324dec9c304be250a49ec93d137a09944f24bf581820d3a5f9c52f04320ad45f8c48903fd2fbe0db80a101b52fb623283228e9b0af416582cd0e992f4e0c58bd297d7070c1124be9889a15421bdc52f088a139c1bd801e80fb121c19e407b80fa01ec0d048ed91da1bfa5f3c04d06492f9624481fa95c306245704b8b890e28ca1cfc39f17152f8e0ca82b897c310145934bdf880e2c9a5e8c18b17a12f760068324978b0df45e24b0382320a12556c3570f71235e0e181c1038a2c0a2e0c357063610ac2e08aac8b7f02e41ab85be8267221c099832d11ad2f6e0d9835f08552f6621d84410999055608082cb03460bcc2d085a50ace15bc0aa4bd787fa0dda5eac289050e04940e94bd38336038a5e8c19b01c12f3e2978249050a064c15c4bcd806a04325e5c1c1038a0a1a5e4c48916c905560aa812c96ef11fc25544e5898e2dda094c12909ca2c725adc299035a2d6a272c4e505092d6e08082cb16b52f1e0e2830709ca11225e2c24f09cd18ae314862b08912f0e017806c9783070c0e08ba2977f020c0fd4bbd8f620d5c3dd45bf823e16fa2bac5970ae92eee39583570e5d2a3e001800d036e02aa2dfc31b09da16fa53cca8f14f12e5e14c89f2950f1004543490382520a12476c423172d221e4768902826704cc44345bf8b7e0d125dcc52906e52ede0db8b7a9437286c0984bb587e20b4c2134bb383260a124f9c2c913e5054e080815291d7150421548d791d6235a0a9c1a302a604b25a6c35713e5151e2a3812c968f151455a4ab1835a04041658b4d025d250607a81a09147030403e808116f62e9c1a7482582520a2a2b8c3a716bd13c60078068892f00b45a34181804e024441281bc82ff04dc2b884f08267125c43f8263114504be099817f025d05560c08154925b06b455848d79282235c133892c976302040534b13805e2c4a5d7c14905712eb602981d2975700f42a84887892e221a5d3c05107720c9a49bc1ad06ae2e9a49ac047008a0a12442c935126e22125d4c11b15690c4e1d28312962701f40af80aa94ef00145894937865624da513ca7708550dce18d837293e706d45d34427884e289c4f94ba78a8a29844f94551804a15425d2c04914a915462a88060974702fc11c4ba1836e038a5cfc07f014d2c4e006806894eb012419245b9838216e22e3c1af14e914362978b1288970e2c2e3409588961432010c0210129180e1b0860282af06a40ab4a9b8a862a6a55bc365156d2e1e22f8b868a97009c2a5430f80520c3a069c1b101a507b610681ec973b0b3c54042a7858e0a9a562c1a71589230e17c88c293e715144f94b0b843a2c2a2ffc0c10bfd282e20e8a0a973706240ca80e08d632e6c35882c10ca52e6e16182d30c8d2e660e281c305c60b9c09f82b8972f1dd41af877a83db01d423d81ec972b117c29c4b8f87fe2e3a5c9c3fb15d12e4603f807b04792e3e1ba8b8d82820f625c5c52f09ce12f25c4c193031605ca596c00f02462cb25c3c47f08ae11225c2c46506492e0e02681a097032e04388835b0f6d2e061b283570e112dfe5bf836506c61c4a5bfc71106ce1f424e0c1b7017a0682481c92f1286099c46c48ed91da098c13c89c291db241413288ec91d723ac1328263120523ae475827913811f5e3f881dd0fad2df64ec825496f7108406081a096f306b409645c7878a09dc1fa85c30b8d2dde261844896eb02241e7833e96e701fc0fe4b718a5e147a5b7c1bb01c12db60d4815496d709e4133880a8f8b107c20e83e50f892da620f875496cf08740534b6580fe) (ReplayFast.packedGroup 6 0x43c03382c1886a10f423a4067821e0b0403343d580ba182a033c0670c6e0c041818c1d1122185432e80590c650b0608783fb06060c1c58e8013001601b4294828b0ece130405683c30c4602fc31b801d0026006400586770d762fbc54c86490d4e2ed416086bf084e0f941ea462386060c0431b8c1c8b831bf426c45298016004c0368bd287f7043c181863700260c04005806d183a18dc32e81c7122d0e4e31b83010606271c19789d086af18dc1818305114e22a41a188aa821f11cc3118a270dc211cc31f86bd06060c1c58e86ed0c460d5c08786f30a8a06b42e08691039e079a087c303060e2c743768637003a0c0400583c1144e1af437386e1115a0c6c37788a7138e0fec1978393021d0d5e376811d035a18dc1818305060e015409886bd0ac6172c1ab86f30782289c370831b06e6274c29486ef125a2aac1fd86e30e510d5e31b8303060a0d5c5a3462388e6004c005862300d211cc31f8303060e2c74376811d0c6e2d4c3798545156e1af25a9c63f06060c1c58e8637003a0c0400583c10d7a1b9c456805b0dde229445383fb07260ca4087c10f11e5272e19488aa915b18dc1808303060e274c4e5832b11590d5e5fa83568c6f0a6431b48f186060c141ac836317ea1b72444c8f1111129ae2978522944f0c0c1828bf48d9713f416d8a6887fb06bc513435786ae0d8c37043d58d960ff41ea46d9817e314a2e0c4b90b810b1e1638a6a81ab14fc06a44d58a861352347c4b5096e1b745a9868e8c9b193420486d898b300740098019001618d22a6c1990a7109de01684550a9a09da62bc13f0561220e22a888298ab199c18d866496e711540de4a4986060c1457b40ad898202b2371c3f907a90b5616a8a488d430c0c183811b023a1a8458e86ea87ab0c1418383d487f70fec3714b5389960c0c18280cb06a92bde25f834c8dc7050457b469986060c1c08d811d0d31172606585c88d331a6458e86e29437286c3bd4ad380922f0a1e8c53907a229ca551c5170a7129ce2708384948f0b645394a1b8e7a2ed43be45138586144a157c48d055e07fa4dfc3d1075523e625f8a6688ff11fc24085388f4710bc5a9430d88aa0c323afc23315a62072262c4c50892121411e474b88fe121452347298e521d2c16987a28e530b043af423b95ea01f411d44ed89da047450d8aa2847703ac11d4583851a1ca2186c02d0b060c32477caf501d51ca614c8728861700a4185423f890a08fa08ac21b1611026e04d811491a308a403f82228ec3128c111423f903a07e4041823e8e43121410e84a88e3302fc11f47018182302a37ec485043a2dca2f5c5eb124a083c46846f58e021c6437e805f0de91c6602e805b0e311c063b0870100b21c82474c97904c6239a22cc1f50a0a0ae220ac459082909ce132827504f223a212fc25f04c609cc4df425f91f2097c4774c53839e08fa0bfc3eb02fd0c7e25f831f06a52a46002802f15210c3e1cb830e966705b45994c4f8716313a1a8c1bb01020d4429b84c7114531460db8174989f11541874a578062295a626c53f026e0fac24c4c4b84ce249a478c1db03ba2242444c889129121f643e88f08c6b18dc31a801e95bf06b456f448389060cfa624c46d08e21122623c443086e12ba622c1c3126619ea621c443086e129a120c1c304812bbe00a800502191be629b819d0b6906fe0d681b10df100060df8075000116a657785a896ab00d45aa4c41836e02840bb414788c20c8a0a2c147028930160178c04987730ec1a94c3f8292141c15a4c3d88c22cda0a2c145003d28fe0db8a3e9417282c22440338066037a61dc19b077530e60ca83dc955705245554c3789fe140c2244c0b897e16d25c0c0c106a50226044833e940f002400d810e822b001408a45b79702281a2bdc57b0b6d16ee21c84aa8af315e42dd43cf82d2302a1a5c02f145a0d2c04083cf034203640524c058102007a553c45908c215740018327077a22fa52bc0ef003d281e60287ad06be1e924eac2eb0a711f6624d8aa6815b28c44ea8a57143e281c0568b91139e1214257472d81161f62029c0530e5930d6237846b0891137e00384de9863002400b80a693f727ec0eb472d88d20c92383c70700b21cb257fc2af15fd045e2608117186208ea061c00d0186075408b44e189c214e2619c53909c20eea618c0c303f9303e23181d4858b09141624ba18e561c1402c876c86db0db42bd85aa95d713f415c4a5794622bac4ea4561906a20c4509433386ce150c19985611649127624e8c0e81ab06c452b80d4960306ac58045698ad230621dac1b701820ed40704a0b802e0cfa1dacba1018217fc25f85b509b22cfc23083b514152e860608ba08b87023417f43f58b860fd24eac0bf16dd19e61668678916322c44ea40c79656007c0638047047d09060e08240985f0024008806a8f3b06c417a4679857a1e72026c04d069919de33b8679003d0136193804d0b690ce6245833894c306d45304c2b8a5e13625d6c46f08d628d218ec54103520c725c2c45b094d1d7e161875e947706d451d454b889e152a543c4fb150d2d0e2348bac9653048c5944a5d85ba29724e7c02f139d17b62f688ea955b00bc5e849ff89ae30aa4e7ca89015526ee003800f00d924ce49989cf1376081446845858b0a1682377c6ed0dde0dc43734999933227fc5564a758012))) (q (q (ReplayFast.packedGroup 6 0x70c609822313222cfc5c98bfe80cf016403380f7015e07140e086890caa190c33a853f0586097c0e68673120619fc20b82730c1e06c411c879c84e707140e080af0caa097c0e68673120619fc0058447003610dc221843f17c22e4c33e838514161a0c1b889e280b303dc02c86890caa19d434282c3082606d458382398b4a089e05781c50382070c4a5895f12e6073411582a30ce6055e581818680b303dc02c81498dae0b0c35440d18ce20b0c32c40598dae019c05781c10a7e04d42d2855f0cbe304c046864b0142016430e80b1036203444a581dd12310166057801b0022005c00481b50c2e02c406880590c6904d617a8b070c75019e07b814d0d621b5c0338149026a1ab41f88a6482931b5c0a485a51589052607b814d0d621b5c033856f04fe07140e18ac50b3e174c11c86ad07e2055c5b6808d01fa089c248851504e60524495423984720fc4367427f8cea1a1429f8ac509e604d41f885a50b3a167c2b785950ba62db414782a680cf1b5c07b814d0d62019c33a81a7158a04d42d2859d0b2a09fc561428f84ce144213fc6550382252c05781c5038207341158673120619fc314841715f5019e36b80f700cd090620c85bd0b220ecc1d7834680cf053435886a9029a08e41ef8b2700cd08e6562859f0ba614fc09a81c30a26032c24c41b3974e0d2a07bc0f70ce206cc35281c503860ac409f8653015e07340e082cb129503de16680f684232cfc4a6420b80522cd20bfc00b088e10dc221843f141503de05780f7041607340bf865481ef07140e182b1027e0acc27781b301ee19cc34e8645034e0fac108420b8382243c0e2895303860ac409f82b309de03dc105817f051e25520bfc1c503860ac409f80f70cd2190429f81a702fd084662680cb1579082e32a86830c860a4c1f5826504fd06ce0e281c103862ecc15840cb8922023411340af8d1a02bc0d98bc107aa032c1af842b0c4106ce34681b31782185a0d9c0af036629fc10581c5038625dc150896684171a34057820b038a07040e18b2b0bee08e42978be30d5d032e06581c1038617dc36f420b836629fc06581c305760904355820b0cea304c111808d0922180a105c1c3054a180c105821112250a960e18209041e244a057c3730d1a032c36d842b0de212d420c81c50382070c5e08b2b047218741ea852f015e065446b82b90d3e1ab40e281c10386150c0d8897712ce253c151827b854a09ec13e852c885707040e185f687ab0dcc34680cb08560f5430e442b86e61a34065836906c21b6a1eac35d0c310f1e161867486370c6c276439380ba017c3044241838a070c15882b3032a14bc12040cb8196132c12043738d1a07040e18bc10bee08e41c983c7080e310c1b98beb18890f1e0c6842c87271a340e0801704761a340e081c304720634216868d17822cac0e08af5038608e405788d70782065429783df038a070c15c86c10c961aa430b8697083204d40d28393077e1b1a1c9c1c503860ae435486c5088e006c1d6811f14b615cc1ee85cf078e1b221b9c1c3169230c20bfc1c304460884248808d02fd052607e826702910d5e0e281c305b2315a1a2c0a118250c1e0e1876084bf07044a54149838a097c49f40f7829203da182c31b0b7a172c1a2852b06e50c0e23181e514c50c0615a82b1058312345b2427f8a7e2084178412f801614042828c3481ef07140e18507057101b636386a90dae09fc34b406797fe304a00ec54310ad006622b84a6802706b42b48b788017002c00e863d002618dc00c89f2803b002c00c801300ce18dc18083070a8627cc16481ad0d1e1a845ae88f716b603f408284930dca19341d5400b8016007400983c10226006435a8393059201b4160810518b101b603385430c6e18e434c892c80331ad4033801d00160c0c182835906ce03dc1e0811307a9004e00e80130032002c036863481ef019c1b1812e80db1ad403386370026002c03680f708560e4c21a80690a862ac41ab86e50d32193c593892d080e0b3437443578856002c00e86b500da03dc08983568857002c00e86b500da03dc089806706060c141ac836707ab0f545fa86c287ab18dc180830710fa186a07bc067078203dc097c36711e2187a07bc3bd07821bac31b801300160c0c1828393086a01a45fa86dd06362742036c6b500ce18dc009800b0a820d8c0d7842b0bae159c1c9843500da04bc07b8ba900d20ef407e810102320474222801d0d361a0432881b701420a245238254872718dc1808393065627221abc105058318dc479423186d22b1a036c0670a8218dc55a85c7020a1a62033c06708e61b52033c2c10a520d5c1ea801300ce10f40ea82310026002c0368434846318dc18186950c2a17fc53686b70d1602e425c81cd0462163c2c585930b3a0a042d386b9077e1aea294c00b0026033403583d50c6e224221ac63706020c0c45289cb114d0d5e1ea80670cde195c1ab860d0cba10d41ad8a490cc910d632e86370c4e046c0d584350cda0efc524866718aa13b221ac637168d0d5e18185ff0cca004c005806d06ad0fee25c85be87ab004c033843d03aa0f541608a6d086a0fec31b8301060625641958956886b004c21e81d514da197434a8af10d150fee330805f0c5a073431843d587f6189c1ea863287f70fec30a80590cb90fee02f805b0c19043e2a28a6080cf) (ReplayFast.packedGroup 6 0x6640c883af02e61fd420d841d08421f2c3ac8151079a205c3f187eb078a1f9c51e82670fc10f361ef819903220ebc0b983cd07ab106c20e83c70fa61f2c1f58758878f0f1c3ae83e30ead0ebe3fa83af147a098a1e3c3e507e21f3a1d7c3af083a108451c83df0a620f1c433851f083a108451c841b01ca292c1da84930f760d7443243c7875e0f1c20d841d08420f143e687cb0f6a1e241ae83d50f9e124c43643d587be0f36298851e878f0f7c29888710a3e106c20e842101ca292c1da84930f760d7443543b58f120f8c3c743af883a108451c841f0766206c1d78ae7076a0f341e3886904f220521e6c87304f220621e3c3c5071e1ef21dac41d0ffa1ffc3fb87fa8767098c3fc880284c72dac42c826310450ebe1ef803707550e7e1ae875b07ca1f321b8c41d06e20e4e1c983ef18350e4e3ab83e10ea50e1e220843309550e1620d841d08421ed43db83e50ea10dc620d8759083615643df43698f8a2da2184c3cd137d0a461fc8b26840b29e454781d28023004461783690022197c1c986b2802311cc00841b3851a18ba08dc11d16b9004600881c503821824143861105220dea02bc977135e09944904011802200240348056812b046c0d9405783820da41b8805703ce189202bc017038a006c21b84430386002402d8057040a249c488891504ce137446a810d022605a40b6814d071223144918095124a0e142fd891b061216b42d585550b8a2cd427582010a1212a21c2c017086e110c5c282df0955081602d838512d623a4086811302d20e244698205061a0ea44d2438580b6099413c895b11b60434089816907122324102830d0aba25d21b4c1c506d10dee0e283739316245c132897086e30704036436991022bf44474357838a04041a5c8e711b6099446a405180a22e0a1a3c25f02e50a9e1538172868b022c24781fa867b16540c143318192007a18fc299084d0c6603f8b66861f119429c400b80161312183c00b09390bc60058a5685df002c62442c38016301215fc00b186d05160058144818f002c06342b380162b5a153c00b15a90a960058bac8547002c55742a1801630d214fc00b0fb10a3e0058c0c827b002c09e42858016139213fc00b073d09f60058b8684f7002c590427780162882139c00b0a19097e0058ae2848b002c5524239801612f2118c00b0b7108be00585dc845b002c520422b801628da113c00b146908460058a0c824f002c09341eb8016271200fc00b003d077e0058448837f312c48a4095870e094404a41b3835a21fa0bec1970a99019e0e281c105090166033820100b2311c615817c83630e2c13b417f896e1352065c07f019505f65cc8016805b00b45b941558fae20220a4c0c9063d04d6228830e823f06d40df40f7888e0dea069cc231701032e5f98bc881630a640aa406d9112243448b81df110101ae616892080cf005c223801b0012019c33d80a117d61b3c5748405172605b418c838508ce1b12033c67b038a0704033890301ee1a5c05781c503820734122894680cf0164033806b053e06d4036406b80ce005c15d80af160e16842c980f70cfe19cc0e6811f052617d2033c1c5038219ec0508bfc80b3016400b82df0cf5016605781c514ba01640f586a880b3076400881c10386002402c8911128a0774035888a80b3071452e8bdf076a016400b82bb015e1ab436d8297045e16342c585970b3a04d4177852702f901661da8017057602bc583859d0b1608bc3604017815e070c06580d3159a016400b81c30ec219ea02cc0b10386019c02c8345086e110c25589f48163016403383450cf5019e0e180b104461244110861703620704065894b0386257c0338839011a05242a186d2829302bc11580d3045a0a8c0658059002e09ec0bf86a302922a24378417f80b2005c057823115121b3a058c0cb00ce05fc06980af038a07040e1860f0d0e02c425b81b10a86297c4af894b1072167415183b304f60464142867282ff034c06580af03862b32065c0cb038a070c00b89f1057e1aa2065c67b01960d1402c4157818216d2065c2bd038a070c00b89f10196055c164867481a3231c10188c48197016400b8a89057a07140e1801713e202bc30986af0d5a06c425b82c906d219d40658c19051a034202cc05902fe06cc033417f80b205fc46f41b380b2098c48c4059838a070c00b89f100b20af4323417f803600240864059859601620abc307002d052620981c503822c1c0ab85a481a707140e1801713e21aa200bc0170402070c62389f481a32f2c34940cb8b4617942d2855f015e070c26980cb01a501660688996802f0164344853f002e02bc0e281c10c5206b414384730ce61a1c14a84b7183225ec2b58949106625c42ce850b04fa15da02cc0170386016411140f786ae1aa2068c1c51275019e0e2897280b310dc2218473094d005e00b833101ee07040e1865f00b2019c60982230142310c3588701129624640ee889313262e944c783430d81019e32f80f7088e10dc22181c1087e1a2433a83c70a7e252c41c891903b60bc42d28227035a18aa02cc65f01ee052400881c10012252c48c81dd00d6224a00bc0f700b2019c0e081c3002e1ac406883451826088c6178b9302fe084448f81dd1131005e20d8017088610fc0e182390376304c11188371322028419e8c430bfe2a4c0d98b268473)) (q (ReplayFast.packedGroup 6 0x258c4d443cd963e2622149c4790a9506ce14c81b281232c240fd8be50872136423a4001812200042a941e38462094a0bec3d302f9073614981cd03c50f1e15f83da825f0ba40978198878b287c0bd43b584822c621d9ca7b1672037a019c03708b600ca1d7cbe7112d0e8e1b18abe873f0d94087438586b20c142f341e383c616145114371866a140c61c835486d3013c025819081ff009407f419f8062067a1afc35f06d224241cb88fc86d30e2c1c6890086bf23fc485427388c609cc0cc435d845e00621a3c23517e102d606c80d7030e0642028c0b500a10c3e05a830e868302d41a3433d816a1d7a179c0b508fd0b5e05a83d085a302d453942a9816a2a8a146c0b515c909de05a8c3284d702d45be407b816a01ea134c0b509c1098e05a89fa84bf02d44ea4241816a270211ec0b5172908c605a89d8845b02d413b40f3816a03ca106c0b504bd071e05a8aca836b02d430241af816a08c20d4c0b50459068605a8a12833f02d44fc40e9816a03a20ccc0b50a71064605a81a0830f02d40ac89f8830702d4028832482f7011c0f28a8a82a710ec21984748273084c24b40b5816a20d2096c0030ac902d605a8847083610740968139104609ac407816d16c104e6096826f04d2218405a884702da2d8a096c12d104609c43f7412d84da09bc401411b984a0a6438d41038062043207fc0cf0b5102de0d6811a816b02d429880ff07be148a05ac0ff016e02d41ef81910332107421083c70f9231040ba80fd075e06bc08e8139025a159c2d085d7162e2afc3dd835f0e2903fe05b80b5033e064420e8421057603fc16f87c9036a151408187b502a60bcc2d285db075e04744968bdb00aa0d720a9c0b501fe0b7c09cc41d05a202da081c0b501fe0b7c05b841d05a202dc1f180b501fe0b7c15d841d08421eec1d789370f6103fe15d80b7016a0f7c29a8531033e10741c283d50a3e06d424884a304360e7c11e80ff07ca1d6c25a88f681ff1f343ab8a9b0f2502de05b81390836040a05bc153083602dc3cf82bd01fe10743e583df03220664210817710be28e40c1413982a6106c20e87cb016e1e7c09c80ff08421edc20f87c7016a14d40cf82df0fa614fc0c3823d0f2a02e425c8845078a09040bd418788360b7c3e982bd083a1f2c09c84f503d20aa42ca817b8e6a167458b4153883603fc20e87cb07be14c421083d50a3e205c0a940b7883603fc20e87cb016a06640bd83d50eb20b6c52882cb016e217c0c1c3c510b905ee20d80ff083a1f2c05a83df0322066421082d902ee28e40a9c1531089040e0d6873481ff28f420d81030f3e0f7c298817b0fa6148c20d80b5147a040c3cf817b0fa60d0420e87cb05be03fc1b8417b857a106c20e87cb027213d421087b7083e1f1c29a84110e6a04740d68b170b4a16740c38b410b2a060c3ca4103816a14c40cc82b505b60b641ea40e5851a1e6205ac41d083e039440d80b5083606a43e5878b0842040c51c8ad902a70f1442040e5816a106c20e81a90f961e2c1ef85310842147c1f0815301ca28e40814153816a14c41ef851f07c20d04072410382a6040c05b882d103e083440341039576084c08141538fd21f6c3f38207078a1f72081c815078a2062072c41b083a06a407f87ca816b03940d4841b083a108440b80b507c2040c239877a81ff03fc1d983a302a60f144348265109d054e439826510a5040e20d841d03521f2c3c581c701ff20541e28819147a0e8c1d940b5883606a439a853107be148c15d8509083610740d487cb0da21b3421087b70f16107c3e38411023a054c3ac82dd0f3e06b414c84f502720f343ca82d7020603fc131810504860fdc0bd85d10b3202d40c342d7883610743e5813909ea06b420f87c7023a14d42088b790a8e0cf42b14153883e106c0d487c7023a10743e5878b026e0b5c14c815285af067c20d8191011a023c0708710835306a41c2841d05ae0ed41b443cd817215d455c43b5823a067c0c8854505322d6c3a089f305920d7c4968ab30df50d76071870e85af289438b42d185320eba0d4c1a901ca099e14c829708e61c720d4c41d084206a41da826707c62ef44f94267835210741da83af04ce0aec21087b5126e1eaa133c7c9023a0f7c0c88199083a05d407e82670f9e14f4168426781fa1f2421083e30f7606bc08e812d0ac6172c5de87b117720f320d4c0e507be14c428f85310ac1054638a83e30e1d03960a880fd08360fac072814d070a10741cf83e503521f343c488eb0bbe166c5ce40e582a203f420d841d04ce292c07283b50a8a0ebc3e4811d08420b443dd835d172d0b460d782d716b9039620d84210f161edc07287d30e6a12d416881ad15e50f8620d841d07c21f2c3e983e70f7d099e1ef815104ce2a141d4810907121424298841d0842147c2918817070e05a416e85d504aa0fd440c880b1026112c40a43f587ea09944398863036221a21fac7e110a6213c4268c4f078a0fd21f5c78b0fa2106c39a81ad083e1f1c08e854305922d721f0c3eb07da0f843e743eb8f860f8c3de43cd823a0ff21d7c8770e65099e20d841d070a1d643a0839f08361d641648b0482a30f7c2988191033210741d78173070a0f54133839f02a21d6c25a851f0a46124415d8717035e23da0a8c3df033206441d7817304ce10741c2839f0fea05443f2426787be) (ReplayFast.packedGroup 6 0x5c15d865b0cc624dc3124205963629d415f833e83a729545d28a9e80b3016400584730ec506fe07e81be83a32504127417b9112245a094c4a9038a0ae2061c4c103a1019e1b481d280b3030c0ec846f040a04a402c852f0982135c06f852115c22f4c5e480670472147c0b782e104922baa02cc0c305d60814235846f00b206a2094c2eb08d611bc58d8a7502f606a415282390a4213042fc88f917ca147c0948bcf05c210245ef83c2840b0764061823f08d6287c12380df040a09ca151c9b912f609b446f42738186091c5e9828a848f0764061823f09b2287c58d8a750bf20a2c55682a2847f11bc175841682f70bac17984d708d62c6c53a82a1025e08c440e89351462074c5e18bfc80b3006c00580090c520164321810d06ad030e0ec80c3001629b40bd41d792fa0ca44bf40c38382294c51884c1143e1d2c09780c282f71e0c578878481572fdc2ff8ad3152500ee16682cb0e85002e164823f007600dc0bd81d7093e02ac00b8893106e263426b800b132606a4585832f08c6118411e82730bfe13ec19c417b859205ea0ebc23f015600ec0058b0b0592075a005c45714da118c00541d78156075c449823f007600dc4c68993065e246423984cf019a28c44af82470bfe263c5a883431321091e4498993065e106c2308b4317ce252c0dd81b703ba0ed43b8831f0e35075e0bd81d7040600ec26b84570402129c257417b83ae28c40bd823f007600dc0558837131a264c12385ff131e2d441948272848f00ec11f8201048d09ce4af89931296263c03c899083af08fc06c80ab0076080458581d714d908fe06f803b0156034424b80170402135c139812f047d0ed63b9877107e21cea1c9c40d06db0f042074089828a02221b5c1b507710c8e57382fe861f0e4c3e587bf07d21d620d8c97d1302261c4b889850362245a055c03b0156106c18743178f221db4578879683b724844a781db130502ae18b80d9007600dc2398201093a00bc0468b1b178602ac0da816905fd0c5e01d83e7061f135c22b8201076a066217ec91b134a09944ba41f7951a2432048c36d061500ee10084d3143e00ec26c84bf1792299c187403b8bfe134c01d808100fa136201dc03b143e080426984cf019a13645e4891d123e24440358343065a0ca44408b39067900ee269803b0102136425f807c8077134c53d81f701221c045d28a1f08e62d0c01d80cd06d507de1008a1f01221c040fb8a55000611ac1918ba505fa00ec237889f077a0cbc18b833c83ef29540068be503ed024601d82fd01220f1418784d2878b17fc26983c5167225a44d489a312a213641948079171626aa048ca1f08de080423984d300fe024217ec9ad0077287c2698473019a0bf41e98a1100750f4e50f847d09a602041e9447d85fa287c2698473019a1c0423e803b94aa003401d800308d60c8c5d28b43040e11bc1008499111625141de81dd062e08244b0447d94aa003450f84d307a711cc100849900d50bf610382fd0402134c26c8a1f17920c3a17ec5ff0402134c26780cd078a2ce426c8a1f17920f444a2806b067a0ca417e8b8b12c90dae4d1889f12a211540ee8baa86870d0c1b5857911e90bf6020834307a501e623e807906860bf402041f7838604bc0fb41df85d6077c1188bd489a711cc10080df126611bc50f8b1b01210fee3b4877b0eea1d941fd8778898b1f7c424821310110cf660f89a283ef07e40fb843917b9083e440832f123508261978be883af0cf40eb42039056080c40440d1961a034410782091221125e1008805092d12f64bd88cb041e245a25cc5eb123223341098994876b146424084ae87671eac3c887ad14761e6a187c20117a62b8420d83b5076630ac0358a1109b20c3c25d83d1112e28cc3d2834312ca26ac103891e892f20ac58787de87ef036424b43db87ee0f6c1378904872b08c415041fd88ae12ba08bc87b065e21ec19689e911f60e544f340c383fa045c23180c284c7098c0f344a983be2a7413d44a78902066224ecb1315c112665b284310121125e06b80e903d5098e231826289272d9403542f185e20bfc079441f883e22ba247c02f14ee029a23fc12d0bb10ace04b82b288cb141c5d7444b877a01c2224ca15101911160288326887f146c0cc404b80960752063c00d018d10f62f18bcc87330e641af439d86be0e744f74435890214040ef40c78006031a192c0f314b50c3e18783248867122c0cc442b80ca02aa043c0871039108628c819886030c0421088b5065222ca210c32d065e277220fc9cd065e275a20ec48d0331106e0c7819d01c51066446896f065e25b220bc2f3095d104e25784f703bd104617982a9095d0ff60e587f104620bcc0ef40c7801e031a0e3c3bd101905d60ca818d02e9002e00b80bf0016130451881c70df90cf62608b91005e031c1768017067a084418143f787b623621e9c57b06d50ee6095819084e712140f28273163607f2195c24d03bd0c064f088b70656277a13ecbd904f9075e017804716ca01fc21c81d703ed091e06c802f174a30f41dc870116f60bcc49485ee80f701ec05341d7802e007c0eb8143048e0c02138c0ed003d06fe1e981be84db09b4138892687eb249c49889b687d7233c4d643bb824e0eea1f3c18f033a03821f0c28b008a01a21edc26d04e2250a1eac2e50b610f4e13c88e887a3)))) (q (q (q (ReplayFast.packedGroup 6 0x27e239800b0569026e04d831d00e20584216400180020bac143828b02420b8c26b846b0316064c412844508e6225c08d809e85c7002c008812f04d50006239800103b620c2000c47303b60be4237846b0016004418f84d7047e0bcc09782e30542080410d821f00010c7e23981db013f002c508898302f6027a17cc47303b60be426b846f08d6002c008897b039a08fc097867885f311cc0ed8989131625ec2878891001607344c18c2b14221484383809e83fb06a417981fc839b25f417c88908117022c0e6431d82d62a8215ac97d11220ad44c142f9865e260a042c085067d08c619b801e804b0de45c6400192fa20c444889491306232c4ae82f904d208c4012803d149a2614000897086370a1c0ed4247848e25f215ac32f17410a964dc82a5056a265a18bc35301922a2a189ca4d13050c0e5ea8a5285f706b460c42e186d22a2a16cc36306390ae612e8914856f02fc5df42b584de2462152c9b912f5041e1d38b26820b0bcc00c4103820e041438b40b5816a0bac0818bc30092210c41e88310e4e0ca459c883a816b040c5e1804500de00bc05a80aa85370c4c216427f869e2e042618b7484fb005c0b48a0683ef07dc4a8416782ce057c0c84247861a245a078c02b01cf03c40734205848e0d7c1cd820484ef09cc19f40b181622572081c06f07ce2e6c5e88103015709540554273890e10ca136c3630f4d07d603e81f484c30f241c0425584da235413788e6828726640a141039376040c037424b84c209d4497424188ce0e0c0df410394b20904081424996460882122cbf103a108fe0d48421002d08ee0ef825484231d8c14d8722841b238c13c89ae837f06fc1a541d783ae00620e6c23b039907d6214819883af10e4218847483a3066438c82ae839b1cb461f8b4483430d4c0a5c52f09ce0a120a1c8e50f5904ce0c78170825310bc2dd4079930625f44a4897f12ba01e44c040ff865e03fa01dc2c9007501e61948078824b135c13e40cb89020d72058c02905f502be2618370815b2f0400840ab91ba245c13c898a813f23b43bd4059828607d2019c91d123e243449080791221002e239800b0376027c071805900662b74056845f094629e450880bd14aa2f4c25d8b27082a100c2038a71051611bc18b80ab178e04ca055c1db039a21f43bb409f88e60164005803315ba14dc04f81bb164e101c04c83f90d962f0c4dd814b0369027e00580590066128c05681bb182e075a019c00b164e01641e0846b08de027c019827f0836037c00b81a101420afc207403380b2027c005803308de11ac1e08473164e29d44dd80ab011a02844fb840f05fe0afc0d040ab80b2027c239800b03762c6c24d8a75054226ec056846b14f2135c01980af050e11bc1e08b2707ce2e6c0d08269041a0afc1c981db10fa0c7c3bb409f801611cc0dd80ab08de11ac1e080ad164e016426c8c2b097602c406f80e315c2028404f8a33081e0f745e380cb02523022058c00b09b214dc0dd84730156074c056846b14f20f041df8b2700b2015459c89bb0162028404f80d713ee103c2f8836b0796076c0e6887d0f021dfc38f876b0e7e1dbc0d3831a816301640058b2708e606ec05584d9167226ec53a84bb03a602b42358a7907be2dbc5e8827b05162a4411482d903b6073438e877d0e7a14fc05840af80b2071414f8231005602341f3400b815e11cc005812517a62f0c5e8400b815e002c144414797960842023c22503be07fa005c059038a02bc0e884d908de08e4125824909b611ac25d8bc7143e30ac50884730016133c11f80a114f628cc5a58bcd04460aec17285090a3e0f7c0238ae107ba102c1c483bd028e0914128c3db1271091612284270f5a1064458841f110a11ec22984eb04a21252122c2991775011e0e884d9038a11bc11c805908e6287c25d80af0492011c11fc0df05720892102c38f073227b2023c0590132071404f821105d6011c14541df844a0aac11441d780b2075c11241d1815e0bac02c849b0307071426b839481eb135c23181de808f071406c80d7008e064407a8244815f11cc0ed80af08d611bc0c182ed178213040d4418394a6016405784a3030605ec5088205054a29a428f82bb07be109c3bd418380b202bc365818308de02842518a1101b2035c56e8c2b16e2074453a82730471081611f866a8307037c02c80af09462ce40c18c1483eb005c0fa82b681cf03d40c840af80b202bc0738a31098228642e040e781ce276c14b80e781ce294c057817b05c201620e6c1cd062d039e057805914a629ec0508bc300920c5c0e68a1a815f037c02c80af045202bc00b80590936135c1f382a104620962000c0e7000102be05781db852e276a0ebcbd113ca1362057cb39015e060e1818a6d062e0aec1818a11174a060c0e6c1d703b502be05783e717a2016426b830314da11ac1028701174a0a5c0e6420588d60f9c02c84a1093608140d04183856a1dea057c4d7060611ac057818305ca197c097418397360f9c5e8805914da06dc5fd8183039b0c5c32f83fb04ee0a7a057c4d700aa0cac09780af0d9e073434b432b86062ce423582e5063f25f40ed8b9b07ce29b402c81b717f6060c4bf8329062d0b860508a1a85732c6c0ff42b5969a1dd213fcaa900b109ce13f83c308162cb45e241f583ea0cac15a424793de0e744f5835e847f) (ReplayFast.packedGroup 6 0x2ce0138b3d0725027e57f8237033102660e5871881170a7417b4089823a269a032c0b30bfa0c142ad405980c602d200fc0b501c5006e14b82990e39005605a806508e2157405a81e500b2005400d801f01162e94032832504a220a41758088811702d40f2801b17a20a2c04580b503ca016400a801b07ce11c4236800b0132050c04f8ba3024a06a42538018813f002c3f6821b06250266005814307d60e240ec831e803f2f44145808a8037006c00a8059003d02261dd83c2803f002c0a1801f01b2035c12883cf033e2024437826510a1007e00581430625006e06b801500b2002c04b84c902860c4c5aa8250802b026404680b500c6005400d85370df20bfc5c082c304fa0ef461e401b816a019404c801503ca11b400d828701b2228c031808b003d006e06c808d038a00ac45181ea802b026406c808d018203c405a80c100c6026406c8015011a0bc403284710036027c5c08c3d024e0ef40ab8089027a132407d8b5504b1022605a80630182036400a801b011a0bc402c80890a660bfc27382ef066a2d8412e4089816a018c06c801b00ca06441398088813f0a3c0a54099818202d40f28af508e211b402c806300ca2e6c5e883e701c20a2c0db8099002a006c0758285020e03dc1de824d04e20d2c13b8bd707aa027a083c01b050a12cc00a80c101c206dc5cd80b500c6019400583c316520dfc1a4814b02f60934138840b061e068c10282d881d702d41f38099003600540ab80eb0882066427f833e81d70f9c0ab843305dd026605a81e517a20a2c0458098813f0b9c1514099816a07ac06080e1036e2bbc055408b83660dea03fc49307d501e64be8917130e262c1cb888280b302d40f2805900fe2fe45b78b39174a02ec236847117a20a2c1f38ba3001607d403c82f3047e041203cc933044a01e203fc07f0132025c21e807f016a0d4459c8ba5010201640f2808a80f31c8c3c2829500f1022e12a807880ff035c04680b503ca01645d181bb00c6002c03f81eb038a111c00b8bcb07820a6c1df827d14b62c9c61e812b05fe05bc0c8827f01d6270c21f407f964e01fc045816f02d60a8a045c42b016901fe0dd842d011601fc02c822316b2035c0dd80e7011601fc02c822301420b94232836c8117035c0dd808d167201fc02c822307222c9c5af82ff01ce06fa03fc01b01ae02340dd80b500c6019401b845705e201fc050808b07222c9c28b80710646039c11e82268117115c0dd800b0f462cec0a2407f8016273c2564059816a002c0e1807f002a01640458457043a273c390408b816a11b40dd80b503ca070c03f805901ae022c176871901ce03cc297848909ce0bba045c059016a070c03f8015022a028459c808b011a0bfc0838070811702d402c80d700c606ec0e1807f002a023408a8b3905e2086405081e500ca039c04581c3037611c404f8145828a0e3208acbe516620b040cc4059816a070c03f8015037607945fc8b9b148a0f9c02c846d022a2f9420e81fa822b08a40e8824480b30f9c0dd8a4517f200540e1800b08ae2c2408a81250b62016413d87a280b3121400a81151612070c21a805884f70aa4593407f80ca09ec0f5807f16dd0e5622b81a881d70b942078aab01d611921c9c02703790d863d7870506c21e921c8c1bb184107ce24681fa813f005c04f41d1844a002c0ef81f303e2116426681d0871f1d6c1b18758871b0f0460043258016050a162c3b70649068e3d3872b0e9e1e6c3cb87ab03460b12191c08d06450e2e297852086bf113c50e854a810f12e404380d084bb14cc0cb83d9061e216c42a825d10e902e605c835e85b31d4c3df82d90f8108fe266823e85c7005c171438587661e1a101c203106d0c7626f811283c70c740f1407b815200d403d4383872e0e2c4d941ff87e21c52089c0350225016600a805903fd05460a88710835f04240d7438193620e444da4187832e061a012c3ff00490dc624b84c4846f122411b4271838a09c21b5c9ff03510bc600d82f086bf12d41c2435d88360eba0c4c1c507f9061e0c48186812b0a5404a43578216042400f429f92fa232c4ae889113160a7c4c14237846e2efa1aac43b17a906be0e587f1035d092e12588ba869716d41a784c7064d08d611a8a8a8687031414285b48673058c0ad81b4866327941aa432b800e13c2194c0c506a50c7e4ce888312410c76174824e828b05140bd431b818a0b0c1a740cf819e0602189c993135e09d4490430d91de2d12183c99f134a0e344d04227860e089c273429f88a20a7a062c0c506610be65bf8a010f5d07f6165874e82cb07f449e415d82ca05740c840b7859a02da175c005104d0b8e1138522856b2be450184e316290a7e03a80fe8497230445c838d1179091e16682bd0f4107f612589bc839b122c519407b82c201ea0bdc2bf07b9027e1138520813723344c980cf11250246076826a8003079c00082b50016004404f84d7000211ac048849b03060c6a048c2b508ae07f2000c0010846133c04d8313039a024204dc46b0002027c26b800b002205ec12382e3053e0804005883112fa073448b809b06190b8e046845709ae002c0548ae902d60bfc208424782f600040058389080a02a410081cd048d026e134809b10f902464be89831316232c2288090813f027c0008473077e13645088bed112e046a15ac2eb03b5)) (q (ReplayFast.packedGroup 6 0x2a0c04040838eb21d6c37d874f0e2e0efc3aa811d053200fa040c3bf0ea9007e2d98045003d01fe005801101f22f1c25d807b8322050c0be83c680f30d940e840578df607fc388402d806217640d4810c803f010c0b3401b841e248200bc115002e02ac0b682a4802f02ac00f8017002203ac00d401f803e00b422b8b7702e1007e535801f002e015c22b846105c5015e1a9834d039200d45d8401f803e2a24016801713fa0e1c02b40638966047c4fe80e5130500b6239801b803604541088017022a006c05a80fa803f0b74152401b8036007c0b8801f00360454055801700c600b40cd807b033603442428083177e20741198a5d01da0a2c0f1406382b204fc043402d8156045400b802d006a05840408102805b007c00d84bd005a062c0ed828b045e097a016c12502ed007e00d852f002e0044074815480370a9400d811504220454055801f05ba05b400d8b710122147c016815b02c60534031819b0512283c05a891700f205144444063812621e4058898b130e0e5c4be402d82da058c527809f15fe024c0028acf042221e40d8401b8156007c00d83cc80470a640874017802e04ca00fc16902d5005e00b80d7014206dc00f81f5056e008c21c843114fa00b200fc017013a028403180d7017a02fc5448ad1062a295400f8a8700fd025e0948457034600ca03fc8970709007e04b80a100160cec0e68a2b0802147a00bc1b7003e038c04b800b002e028403f81eb01ce0674443407f888610dc05684ab00fe19ea031c1b7018200540714017836e002c54480e10386030400f80e3184e005c0af816f00c6030404b809d036e07ac05980cd06960444069401780c6030404b809d036e005c0ce813d016631441a5840101a728b40698439166d070e544832481c30384060832480af015c490845d0419070626b8170837b020418e403789ae00cc005801108d6115c0d18037093611cc2358181020e012c57681c0836b120401940e58b0617b4072406b8b9201aa063c4b506b21802034c0c700d100a60148bb6835300a419c4145805205120d2c02905890666014826280cf00a40334197805206a20aec02902b9064601482d6812300a40484105805204120c7c02904ed039e01480e6830700a410e41678052059a0c0c029030505c6014842082ab00a41224051805201420a7c0290681050e01482d0824b00a4154410380520a32080c02904d503ce014826881d300a411e40cd805203ca05dc029036902ce014822a812700a4074408d8052064203ec1fd028501de601822080eb0d9c1ac8708807b053408081030e6100ee3a6803d007501ae5a2833080c32c441a281c4808312fc5888316807f06ac2b48b00807b07c415881950385008e05f8201004608dc05d81f3006700a40cc4023805200fc06b889b00d6030405f80bb031a065406682e103ee00f40e983d1065a01d4019802303ba01842a785490082259410389aa80eb00a40e6807d033100fe06b889b00d602f406080cd14f60cf40ec8075007e29541e84075865e08242a88455124900b61ae878680572b7c5bc4029837a283c016818110760ba4176883710562d1441f802915822cc40fc88490fbe11dc226821502aa202405982d306bd00a617682e9168a20fc41d820100ea00ac3ef802900ee09640a680930aae160441d8155034901d641b82e90366170c092402d805a07a40c0818f032e0bfc101808d02e208840a78740805b07a40c0883b0056055410188090fbe00b403a85810aae2b240a68258829f053c3f94181830206f63f9884b04f220220d2c02d101106060c08849005620240aa837116ae20bc0f6825b00f1060641d880908aa055401587df00520dc40de80fd05d20bb40c0882b168a20fc23c88428303115401481bd0b0216bc46181390afe17842ab857d0b0e06040d2820a83db0ba459941078016041a0d2c1a5142e07b40f7820b04ae0fcc29d82c70ada2c920e0c4630605030e0e0823909820d540614265802a01a212ec1d91742017402f86f684b30ba40d98836829f053c41b4255811a01542f94251814a2344054419d80560fda04fc19d013d052e015814a811706b4045407b805601ea116c02b0459093618c81f5801607d207ac1c101e9091622b836a847f00541f04227805e0c6a10ec1b70565086627d8c06840b0df41e141fd801616da0fac45703ea1fb410e8015145107ee53882a283eb2c2c099416583ea04543a781a709461ebc2a1849105ea168c2f284d1096a1e9425187af0d6612cc25b879105da05941ca41f5822a07f20e8c7b107c61eaa0e5caef04e106262a1853f0fa9059657a84691621049e12d8978814f28540c488248097066c144804a810302a401a80a714ee02041d3802b00f6066c5cf81690752049c5748c0b0b6e059415a82830001049e1e08169024d05ae0b5852480570234507802b10122d3c425415583b202d40aa409f8106027a0e2c34d046e0d3a0e1ca970bd106ce16582bd0e91068e2408412833f118c0364187865e0c2a0bdc1e50169052e09680430006061c0b081b4828b0da46074115822a0284099c01501bd045616f81151512049e17c8312824b065c099411589462b7416f838a820f01bc00040fb8dea224207bc05b0dfd03c60088007001e137c15340eb8a3e13e427b82ee81b30c1c1c183808163262446580b112f9) (ReplayFast.packedGroup 6 0x30f40f28af5002a003c0038055001a079457a801514ee003c003822504520abc01680330912011c0df400d80c20032007c00700ae0054017817b091e29dc05281b9180602ec02280490086007c09f8223061a01ac026400d92661e343c1870306661e1a003c0150022001c22b8b77012d001e22b8007001a3044012400d816a099400681e50032018c007852314d613f402885b0801f02d4132800f03ca08fc00a802305b60162003c015016a008c02b81e508ae001c012845f1822018c17182db085a062c1458059849e06fa012c0b5002a004423680250209006602c845700ae2a24040801880b300bc12680150b6602a4408807680af0054020402d865600b2028c71900d1013603a808480830be4042403188e6010200fc059003d00a607a8a52804b12940cb4023811602d423f80170bb2008c0d4814b08ae0922011c4730959004e011800b00b6108c03e8013028200945c08157066e309c0db805107be0f0c01480c10246060c018402588460f7c02d8023002605042978b8d040a0092018c1b7029e28fa012c1b700fa03040d280288027008c0058013120e0fbc136402380b6108c1ef82f9004613ec28f81c10a45008e211805b07be008c1b287b107e20fb400987a700fa004417c8065028212fc0188057010e013403c8b1106a60634064802502e60b0c000847300cd021e03e801105f201940188057028212fc0438353011206340648173004a0b0c047c4630001021e217801100ca00c402b880d06420004195805502820ddc043802f171205e414582bb00ba02543cb408784620d0a02bc4bf0212042c0628329181601e4190833706ad008e02d842300ae0be4008807d084a0f7c38a83ed0e160194011808701fa02dc02e4025831a05d409d802501e2087c615408780620044032870502820eac1bc808708c201e2043c4bf06a606340648173044e225a03ccb37101a0002032c141097e05241ba8b8f07ae0cdc61d8357154e0c2202dc42300ca016c03c800b02a10196047800b010e0d8c03287cc811f021c1b280650e1d021e3d5806587ca021a02dc42303a20d8c525403f86ce016c06a8185007d000e096800303950176032808f0e6a0174582406f814606bc0b0810280cb023c39a806500de1cda047c72b00ca023c39b80930ded023e0478091802a2a52047c0650e6e1cbc1ac808480bb0174166873880bb02641e080910e461cc404e87311512004c04783df07d21ccc10c8491164e019439b872b01221c8c00982cf018e1cbc5ce85a30bca167c2c485430dee0d9c02e8a4303d22384392408f81221c8c03287371512004c5ce85a5059e1cac04f86f706ce023c517409f9512004c04f813705221cca04fc0910e46019439b8a8900262e742d2856f034e0b54398409d8e6a29bc043409981221c8c16480650e6e1cd458385a50bb60e8c395403d802601c401e409386ce0212048c0650e6e045400982cb150216942ed872b00620e8c39a83c1077e1cc4038824080df0d8c395406580161cac37b80650e6a099c1cf406588e6002c037872b078222fc1df8001101a225a02ec2cf011e085a01ec03d11b900c650780aa8013021422d80650621001603e808480070074018800303ce00d40048007000a077c127823b039e024201cc449050d000e01a8009044a00c401c80070006017411a800102a608ec00e405d800e0172004c0310072024c004800101310176152805d003902664ff81d702e20a92004c0990062024c4ff803308ae00d400480050006118c60780df057e029c2418b2f0112021204cc0390062024c00183c1077e01c459780170132067c614800b04ce020c4484099912e046c3b9876f09d2262a049c03103ce118c01c80030126005c2258327112e0592049c03108e6079c0658457182200ca00ec373003a0ae449340918882011a045c01508e601ba03ac36100ea1ee41ad871281130be457b85b6810f005c0094085935e2484137898280c7005c28e81fa809f013c0c5819b06e6039c141812b010a07940c5819b01ce064c0cc8063077a044c055406381ce094c271847301b600cc1df84cb00c50216231804f03aa0a0c1b940839742097407b871c810330440da406580ca0f0403e406580ca0e941d08aa7097e0d4c0ca8081015e0ddc0058011054102065538065097e0d4c57b8085091600ca032c06507820be2032c3c114f60e841d28aa700fa2fd45c0852f16720c5406e800507b2063a02ec033055a0402011c70d0f520d943e3401d84de049a009c7170026008c00e801308460e3c3a7401d803a1d4425f800b0df6004c325874f06ca2c1409781b2803b11cc00586fb00261cf43a7854500ba12c2009c75900261c5c00586fb0e9e016c0d583c1077e1d5408e801d0ea211cc45f8107101a010200ec35b00c9004e3ac875b0026150c38b808b0b42159c14e81ad0e9e022404040138eb21cf40418081010e090c38b875b035a02443a3829505f6004c2d0801d0b2612cc25b828101321d12048c74f0e2e04741d681bb0a86192c1448287033604840e7880d0e8a02e43a88bf5078210b413084710341021e38b82990eb61c5c0d682fb0b4617940438747077e1d54009801d02fe12cc36c874480271c5c3ad81ad05f616842b3811d0e9e04c400980fd0b9a0cb41e083b10ea622fc1b7887c810f1c5c17d85a10b26))) (q (q (ReplayFast.packedGroup 4 0x4c1378011089e002c036801d054a0a7c07f82ab00e611741a384e30065006600888d31142283c4d28085065e04e40f0898a80270fd4008821304de232a008c989124a09bc4db4001800202aa007c44f002500260048104800b00240074001800200145af82a480030014507846f08e602d40008463001a006412580ef00fe030c008400588e602d450780010782071c0188004801f003c0204029801e0942008c01100f5009e00781bc804b003c03a40238022031200cc00f01050046008800f801e04ca005c00b12f9003e00c82a48017246c0f08894800f001c05a4009810a008c0058011004a128c250849b001211cc26b80b5000200c40148463006e0604150812f00fa012c07983c11412086c013803b048e19e40078ae902ba045a013c09b06021c12012c00b0022002422b847309ae00cc05a808f0345008e0118053154e2e940004023811611cc25f80330902060401c8a050012000200fc01700e100660558015879e0072009c0270525003e133804e801b1e9c02e800d053200f2006c00f15121f0c009870b001a1f0414c803e8027003c042800d0f820d6404887b2801f017414c800e801b11cc006400f8f7e043c0098606801b1ddc3d3800d00be0172006c777016a017414e8890800f11cc05a8015009a001c1df8056800f) (ReplayFast.packedGroup 2 0x4012400b800200d400b818902b2058402e80fd045a023403780bb0232051c0f381db0055000e00c826f1196283c00c801304ea004422780850016152c00785810aae16bc01680cf0042061c4b0814d05fa26344cd8003100100b62a585810b5e225444981350ae22272005c01904de22440428a0f0032)) (q (ReplayFast.packedGroup 1 0xe9c56d4003800a02145078003118a220400d8254800b00141e0801f001100060138015006a2344014822300160214000802301de042406c800c8003) (ReplayFast.packedGroup 0 0x2ac0038a0f000a000c01a8001003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15819 : (runProg 6 (evenMask 217) (s15819,get4 s15819 0) p15819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h76 h82 h88 h90 h96 h100 h102 h104 h108 h116 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u123 := (R u124 (R u116 (R u108 Z3105 108) 116) 124)
  have u122 := (R u124 (R u116 (R u108 Z3111 108) 116) 124)
  have u128 := (R u124 (R u116 (R u108 Z3114 108) 116) 124)
  have u92 := (R u124 (R u116 (R u108 Z3117 108) 116) 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s15819 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6166 u122 122),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1076,Z2384,Z3879⟩,⟨⟨(R u65 Z227 65),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1366 u31 31),(R u113 Z2731 113),Z4292⟩,⟨⟨(R u26 Z471 26),(R Z7136 u122 122),(R u26 Z471 26),(R u26 Z471 26)⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3163 127),(R Z4789 u100 100)⟩,⟨⟨(R u15 Z731 15),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2131,Z3495,Z5292⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6230 u82 82) u122 122),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1123 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),Z4038⟩,⟨⟨Z287,(R (R (R Z6805 u24 24) u88 88) u122 122),Z287,Z287⟩,Z1452,Z2792,Z4456⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1810,(R (R Z3225 u122 122) u128 128),(R (R Z4942 u76 76) u100 100)⟩,⟨⟨(R u79 Z757 79),(R (R Z7527 u24 24) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u108 Z2164 108),Z3616,Z5692⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6372 u24 24) u88 88),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1181,(R u113 Z2534 113),Z4122⟩,⟨⟨(R u79 Z335 79),(R Z6873 u122 122),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u32 Z1503 32),(R u127 Z2841 127),(R (R Z4590 u38 38) u102 102)⟩,⟨⟨(R u79 Z648 79),(R (R Z7264 u82 82) u122 122),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1923,(R u63 Z3272 63),(R (R Z5079 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7604 u122 122),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u124 (R u108 Z2280 108) 124),Z3684,(R (R Z5799 u38 38) u102 102)⟩⟩,⟨⟨⟨Z164,(R Z6532 u122 122),Z164,Z164⟩,(R u26 Z1295 26),(R u116 (R u113 Z2623 113) 116),(R (R Z4220 u38 38) u102 102)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z7085 u24 24) u88 88),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R (R Z1547 u90 90) u96 96),(R u113 Z2955 113),Z4640⟩,⟨⟨Z708,(R (R Z7401 u24 24) u88 88),Z708,Z708⟩,Z2040,Z3399,(R Z5198 u100 100)⟩,⟨⟨Z984,(R Z7698 u104 104),Z984,Z984⟩,Z2349,Z3813,Z6052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1084,Z2393,(R Z3974 u76 76)⟩,⟨⟨(R u65 Z238 65),(R (R Z6765 u24 24) u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1390 u92 92) u123 123),(R u113 Z2739 113),Z4310⟩,⟨⟨Z492,(R Z7162 u122 122),Z492,Z492⟩,(R Z1733 u38 38),Z3177,(R (R Z4868 u38 38) u102 102)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2136,Z3528,(R (R Z5385 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6290 u122 122),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1128 u82 82) u88 88),Z2478,(R Z4058 u76 76)⟩,⟨⟨(R Z297 u102 102),(R Z6821 u92 92),(R Z297 u102 102),(R Z297 u102 102)⟩,(R Z1471 u31 31),Z2801,(R (R Z4478 u38 38) u102 102)⟩,⟨⟨(R u79 Z557 79),(R (R Z7215 u82 82) u92 92),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1819,(R u63 Z3233 63),(R Z4988 u76 76)⟩,⟨⟨(R u15 Z762 15),(R (R Z7537 u24 24) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u108 Z2177 108),Z3620,(R (R (R Z5755 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6394 u24 24) u88 88),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1274,(R u113 Z2540 113),(R Z4152 u100 100)⟩,⟨⟨(R u79 Z344 79),(R (R Z6946 u24 24) u88 88),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u32 (R u26 Z1511 26) 32),(R u127 Z2850 127),(R (R Z4602 u38 38) u102 102)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2015,Z3318,(R (R Z5129 u38 38) u102 102)⟩,⟨⟨Z887,(R (R Z7645 u92 92) u104 104),Z887,Z887⟩,Z2326,Z3703,(R (R Z5806 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z6628 u122 122),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u26 Z1299 26),(R u113 Z2636 113),Z4234⟩,⟨⟨(R u65 Z434 65),Z7096,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u127 (R u79 Z1595 79) 127),(R u26 Z2984 26),Z4672⟩,⟨⟨Z714,(R (R Z7409 u24 24) u88 88),Z714,Z714⟩,Z2050,Z3437,(R (R Z5238 u38 38) u102 102)⟩,⟨⟨Z1023,(R Z7740 u122 122),Z1023,Z1023⟩,Z2355,Z3829,Z6096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6194 u82 82),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1094,Z2401,Z3998⟩,⟨⟨(R Z270 u38 38),(R (R (R Z6794 u24 24) u88 88) u92 92),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u26 Z1397 26),Z2753,Z4360⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z7188 u24 24) u82 82) u88 88),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R (R Z1759 u100 100) u102 102),Z3200,(R (R Z4872 u38 38) u102 102)⟩,⟨⟨(R u79 Z746 79),(R (R Z7514 u24 24) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2144,Z3572,(R (R (R Z5464 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1154 u24 24) u31 31),(R u113 Z2526 113),(R Z4072 u76 76)⟩,⟨⟨(R u15 Z308 15),(R (R Z6828 u92 92) u122 122),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1494,(R Z2805 u102 102),Z4510⟩,⟨⟨(R Z590 u44 44),(R (R Z7226 u82 82) u122 122),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1871,(R u127 Z3255 127),(R (R (R Z5022 u38 38) u76 76) u102 102)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z7553 u24 24) u88 88),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,(R Z2211 u44 44),Z3641,(R (R (R Z5760 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6422 u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1283 u90 90),(R u49 Z2549 49),Z4168⟩,⟨⟨(R Z374 u24 24),(R (R Z6957 u24 24) u88 88),(R Z374 u24 24),(R Z374 u24 24)⟩,(R u32 Z1515 32),(R (R Z2881 u24 24) u52 52),(R (R Z4607 u38 38) u102 102)⟩,⟨⟨Z689,(R (R Z7318 u24 24) u88 88),Z689,Z689⟩,(R Z2027 u104 104),Z3359,(R (R Z5157 u38 38) u102 102)⟩,⟨⟨Z965,(R (R Z7653 u92 92) u104 104),Z965,Z965⟩,Z2338,Z3742,(R (R Z5811 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6668,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u26 Z1304 26),(R u124 (R u116 Z2688 116) 124),Z4250⟩,⟨⟨(R u65 Z446 65),(R Z7108 u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u63 Z3127 63),Z4710⟩,⟨⟨Z718,(R (R (R Z7489 u24 24) u88 88) u92 92),Z718,Z718⟩,Z2084,Z3458,(R Z5273 u100 100)⟩,⟨⟨Z1051,(R Z7839 u122 122),Z1051,Z1051⟩,Z2364,Z3847,Z6106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6212 u82 82),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1110,(R u63 (R u15 Z2421 15) 63),Z4018⟩,⟨⟨Z276,(R (R Z6798 u24 24) u88 88),Z276,Z276⟩,(R u32 (R u26 Z1406 26) 32),(R Z2778 u38 38),Z4444⟩,⟨⟨Z512,(R (R (R Z7204 u24 24) u82 82) u88 88),Z512,Z512⟩,(R Z1763 u102 102),Z3212,(R Z4921 u76 76)⟩,⟨⟨(R u79 Z750 79),(R (R Z7522 u24 24) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2154,Z3595,(R (R Z5621 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6359 u24 24) u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1176 u88 88),(R u113 Z2530 113),(R Z4096 u76 76)⟩,⟨⟨(R u15 Z320 15),Z6842,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1499,(R u63 Z2826 63),(R Z4568 u100 100)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z7231 u82 82) u92 92) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1918 u102 102),(R (R u127 (R Z3263 u123 123) 127) u128 128),(R (R (R Z5028 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z788 79),(R Z7567 u92 92),(R u79 Z788 79),(R u79 Z788 79)⟩,(R u108 Z2224 108),Z3661,(R (R Z5793 u38 38) u102 102)⟩⟩,⟨⟨⟨Z158,(R Z6448 u122 122),Z158,Z158⟩,(R u26 Z1289 26),(R u116 (R u113 Z2570 113) 116),Z4206⟩,⟨⟨Z390,(R (R Z7046 u82 82) u104 104),Z390,Z390⟩,Z1534,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R Z4620 u38 38) u102 102)⟩,⟨⟨Z702,(R Z7334 u92 92),Z702,Z702⟩,Z2036,Z3380,(R (R Z5161 u38 38) u102 102)⟩,⟨⟨Z970,(R (R (R Z7672 u92 92) u104 104) u122 122),Z970,Z970⟩,Z2344,Z3761,(R Z6034 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6735,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u26 Z1308 26),(R u49 Z2706 49),(R Z4276 u100 100)⟩,⟨⟨(R u65 Z452 65),(R Z7127 u122 122),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3152 127),(R Z4747 u76 76)⟩,⟨⟨Z722,(R (R (R Z7500 u24 24) u88 88) u122 122),Z722,Z722⟩,Z2116,Z3465,(R (R Z5279 u38 38) u102 102)⟩,⟨Z1071,Z2377,Z3866,Z6120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6168 u122 122),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1081,Z2386,Z3880⟩,⟨⟨(R u65 Z232 65),(R Z6751 u82 82),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1381,(R u113 Z2732 113),Z4294⟩,⟨⟨(R u26 Z473 26),(R Z7144 u122 122),(R u26 Z473 26),(R u26 Z473 26)⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z3164 127),(R (R Z4790 u38 38) u102 102)⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2133,Z3496,(R (R Z5318 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6232 u82 82) u122 122),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1124 u82 82) u88 88),Z2454,Z4040⟩,⟨⟨Z290,(R Z6817 u122 122),Z290,Z290⟩,Z1464,Z2794,Z4458⟩,⟨⟨(R u79 Z551 79),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1812 u100 100),(R (R Z3226 u122 122) u128 128),(R (R (R Z4943 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z759 15),(R (R Z7529 u24 24) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u108 Z2166 108),Z3617,Z5706⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1235,(R u113 Z2536 113),Z4126⟩,⟨⟨(R u79 Z340 79),(R Z6880 u122 122),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u32 Z1504 32),(R u127 Z2846 127),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z7277 u82 82) u104 104) u122 122),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1978,(R u63 (R u32 Z3273 32) 63),Z5087⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z7617 u104 104) u122 122),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),Z3690,(R (R Z5801 u38 38) u102 102)⟩⟩,⟨⟨⟨Z173,(R Z6568 u122 122),Z173,Z173⟩,(R u26 Z1296 26),(R u116 (R u113 Z2624 113) 116),Z4222⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R Z7088 u24 24) u88 88) u104 104),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R (R Z1548 u90 90) u96 96),(R u113 Z2956 113),Z4652⟩,⟨⟨Z709,(R (R Z7402 u24 24) u88 88),Z709,Z709⟩,Z2047,Z3432,(R (R Z5199 u38 38) u102 102)⟩,⟨⟨(R (R Z995 u24 24) u52 52),Z7706,(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,Z2351,Z3814,Z6072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6184 u82 82),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1085,(R Z2396 u102 102),(R Z3976 u76 76)⟩,⟨⟨(R u65 Z239 65),(R (R Z6779 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1392 u92 92) u123 123),(R u113 Z2743 113),(R Z4332 u100 100)⟩,⟨⟨Z503,(R Z7169 u122 122),Z503,Z503⟩,(R Z1735 u38 38),Z3186,(R (R Z4869 u38 38) u102 102)⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2141,Z3536,(R (R Z5386 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6294 u24 24) u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1141,(R Z2479 u44 44),(R Z4060 u76 76)⟩,⟨⟨(R Z298 u102 102),(R (R Z6822 u92 92) u104 104),(R Z298 u102 102),(R Z298 u102 102)⟩,Z1478,(R Z2802 u102 102),Z4482⟩,⟨⟨(R Z562 u76 76),(R Z7216 u82 82),(R Z562 u76 76),(R Z562 u76 76)⟩,Z1822,(R u63 Z3241 63),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102)⟩,⟨⟨(R u15 Z763 15),(R (R Z7544 u24 24) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2187 u122 122),Z3635,(R (R (R Z5756 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1277,(R u49 Z2546 49),(R (R Z4154 u38 38) u102 102)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u32 (R u26 Z1512 26) 32),(R u127 Z2852 127),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨Z669,(R (R Z7309 u24 24) u88 88),Z669,Z669⟩,Z2016,Z3320,Z5135⟩,⟨⟨Z917,(R Z7646 u92 92),Z917,Z917⟩,Z2328,Z3716,(R (R Z5807 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6632 u104 104),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u26 Z1301 26),(R u124 (R u116 Z2678 116) 124),Z4238⟩,⟨⟨(R u65 Z437 65),Z7098,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u127 (R u79 Z1598 79) 127),(R Z2986 u60 60),Z4680⟩,⟨⟨Z715,(R (R (R Z7410 u24 24) u88 88) u122 122),Z715,Z715⟩,(R Z2053 u38 38),Z3452,Z5240⟩,⟨⟨Z1025,Z7755,Z1025,Z1025⟩,Z2358,Z3830,(R Z6100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6196 u82 82),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1095,(R u63 (R u15 Z2411 15) 63),Z4002⟩,⟨⟨(R Z272 u38 38),(R (R Z6795 u24 24) u88 88),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u32 Z1399 32),Z2768,Z4422⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z7195 u82 82) u104 104),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R (R Z1760 u100 100) u102 102),Z3201,(R (R Z4873 u38 38) u102 102)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2145,Z3575,(R (R Z5476 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z6355 u24 24) u88 88) u92 92),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1167,(R u113 Z2527 113),(R (R Z4084 u76 76) u100 100)⟩,⟨⟨(R u15 Z309 15),Z6829,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1495,Z2806,(R (R (R Z4554 u38 38) u100 100) u102 102)⟩,⟨⟨(R Z591 u44 44),(R (R Z7227 u82 82) u92 92),(R Z591 u44 44),(R Z591 u44 44)⟩,(R Z1894 u38 38),(R u127 Z3256 127),(R (R (R Z5024 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z7556 u24 24) u88 88) u122 122),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2214 u44 44),Z3642,(R (R Z5789 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6428,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1285 u90 90),(R u49 Z2550 49),Z4186⟩,⟨⟨(R Z377 u24 24),(R (R (R Z6958 u24 24) u88 88) u122 122),(R Z377 u24 24),(R Z377 u24 24)⟩,(R u32 Z1516 32),(R Z2883 u24 24),(R (R Z4610 u38 38) u102 102)⟩,⟨⟨Z692,Z7321,Z692,Z692⟩,(R Z2028 u104 104),Z3372,(R (R Z5158 u38 38) u102 102)⟩,⟨⟨Z966,(R Z7654 u92 92),Z966,Z966⟩,Z2340,Z3745,(R (R Z5813 u38 38) u102 102)⟩⟩,⟨⟨⟨Z194,(R Z6672 u122 122),Z194,Z194⟩,(R u26 Z1305 26),(R u124 (R u116 Z2691 116) 124),Z4262⟩,⟨⟨(R u65 Z447 65),(R (R Z7111 u92 92) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 (R Z1629 u31 31) 32),(R u63 Z3128 63),Z4712⟩,⟨⟨Z719,(R (R Z7490 u24 24) u88 88),Z719,Z719⟩,Z2108,Z3460,(R Z5276 u100 100)⟩,⟨Z1057,Z2367,Z3848,(R (R Z6114 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6218 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1111,(R u127 (R u79 Z2437 79) 127),Z4024⟩,⟨⟨Z281,(R (R (R Z6799 u24 24) u88 88) u104 104),Z281,Z281⟩,(R u26 Z1408 26),Z2783,Z4448⟩,⟨⟨(R u15 Z518 15),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1770,Z3213,(R (R Z4927 u76 76) u100 100)⟩,⟨⟨(R u79 Z751 79),(R (R Z7523 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2155,Z3613,(R (R (R Z5663 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z6362 u24 24) u88 88),Z88,Z88⟩,(R Z1177 u88 88),(R u113 Z2531 113),(R Z4106 u76 76)⟩,⟨⟨(R u79 Z328 79),Z6844,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1500,(R u127 Z2834 127),(R Z4576 u100 100)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z7237 u82 82) u92 92) u122 122),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1919 u102 102),(R u63 Z3266 63),(R Z5063 u100 100)⟩,⟨⟨(R u79 Z793 79),(R (R Z7577 u92 92) u122 122),(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2241 u123 123),Z3663,(R (R Z5795 u38 38) u102 102)⟩⟩,⟨⟨⟨Z159,(R Z6478 u92 92),Z159,Z159⟩,(R u26 Z1290 26),(R u113 Z2573 113),(R Z4214 u100 100)⟩,⟨⟨(R Z400 u88 88),(R (R Z7082 u24 24) u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1535,Z2912,Z4634⟩,⟨⟨Z703,(R (R Z7398 u24 24) u88 88),Z703,Z703⟩,Z2037,Z3392,(R (R Z5162 u38 38) u102 102)⟩,⟨⟨Z972,(R (R Z7677 u92 92) u122 122),Z972,Z972⟩,Z2345,Z3762,(R Z6036 u82 82)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6738,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1355,(R u49 Z2707 49),(R (R Z4278 u38 38) u102 102)⟩,⟨⟨Z455,Z7128,Z455,Z455⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3153 127),(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z723,(R (R (R Z7501 u24 24) u88 88) u92 92),Z723,Z723⟩,Z2119,Z3467,(R (R Z5281 u38 38) u102 102)⟩,⟨Z1072,Z2378,Z3868,Z6132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6170 u82 82),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1082,Z2387,Z3881⟩,⟨⟨(R u65 Z233 65),(R (R Z6752 u82 82) u92 92),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1388 u92 92),(R u113 Z2733 113),Z4298⟩,⟨⟨(R u26 Z475 26),(R (R Z7157 u104 104) u122 122),(R u26 Z475 26),(R u26 Z475 26)⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z3165 127),(R (R (R Z4859 u38 38) u100 100) u102 102)⟩,⟨⟨(R u15 Z735 15),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u15 Z735 15),(R u15 Z735 15)⟩,Z2134,Z3510,(R (R Z5343 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6242,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1125 u82 82) u88 88),Z2468,(R Z4054 u76 76)⟩,⟨⟨(R Z295 u102 102),(R Z6819 u92 92),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1465,Z2797,Z4466⟩,⟨⟨(R u79 Z555 79),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1814 u100 100),(R (R Z3229 u122 122) u128 128),(R (R (R Z4957 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u108 Z2173 108),Z3618,(R (R (R Z5753 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6380 u24 24) u88 88),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u26 Z1236 26),(R u113 Z2537 113),Z4138⟩,⟨⟨(R u79 Z341 79),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u26 Z1506 26),(R u127 Z2847 127),(R (R Z4594 u38 38) u102 102)⟩,⟨⟨(R u79 Z657 79),(R (R Z7293 u24 24) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2002,(R u63 (R u32 Z3274 32) 63),(R (R Z5093 u38 38) u102 102)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7642 u92 92) u122 122),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2300,Z3691,(R (R Z5802 u38 38) u102 102)⟩⟩,⟨⟨⟨Z179,(R Z6604 u104 104),Z179,Z179⟩,(R u26 Z1297 26),(R u113 Z2632 113),Z4224⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z7089 u24 24) u88 88),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R (R Z1549 u90 90) u96 96),(R u113 Z2958 113),Z4660⟩,⟨⟨Z710,(R (R Z7403 u24 24) u88 88),Z710,Z710⟩,Z2048,Z3433,(R (R Z5213 u38 38) u102 102)⟩,⟨⟨(R u116 Z1006 116),(R (R Z7717 u104 104) u122 122),(R u116 Z1006 116),(R u116 Z1006 116)⟩,Z2352,Z3823,(R Z6076 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6190 u82 82),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1086,(R Z2398 u102 102),Z3984⟩,⟨⟨Z247,(R Z6781 u92 92),Z247,Z247⟩,(R u32 (R u26 Z1395 26) 32),(R u113 Z2744 113),(R (R Z4334 u38 38) u102 102)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z1736,Z3194,(R (R Z4870 u38 38) u102 102)⟩,⟨⟨(R u79 Z744 79),(R (R Z7512 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2142,Z3538,(R (R Z5387 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6344,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1142,(R (R Z2504 u104 104) u128 128),(R Z4064 u76 76)⟩,⟨⟨(R Z299 u102 102),(R Z6823 u92 92),(R Z299 u102 102),(R Z299 u102 102)⟩,Z1480,(R Z2803 u102 102),Z4498⟩,⟨⟨(R Z588 u44 44),(R Z7218 u82 82),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1825,(R u63 (R Z3247 u31 31) 63),(R (R Z5020 u76 76) u100 100)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,Z2189,Z3637,(R (R (R Z5757 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6412,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1280,(R u49 Z2547 49),(R (R Z4156 u38 38) u102 102)⟩,⟨⟨Z353,(R (R Z6948 u24 24) u88 88),Z353,Z353⟩,(R u32 (R u26 Z1513 26) 32),Z2855,(R (R Z4605 u38 38) u102 102)⟩,⟨⟨Z671,(R (R Z7312 u24 24) u88 88),Z671,Z671⟩,(R Z2024 u104 104),Z3324,Z5137⟩,⟨⟨Z922,(R Z7650 u92 92),Z922,Z922⟩,Z2329,Z3719,(R (R Z5808 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6648 u104 104),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u26 Z1302 26),(R u124 (R u116 Z2682 116) 124),Z4240⟩,⟨⟨(R u65 Z440 65),(R Z7100 u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u127 (R u79 Z1599 79) 127),(R u63 Z3037 63),Z4684⟩,⟨⟨Z716,(R Z7424 u92 92),Z716,Z716⟩,(R Z2056 u38 38),Z3455,(R (R (R Z5268 u38 38) u100 100) u102 102)⟩,⟨⟨Z1046,(R Z7758 u122 122),Z1046,Z1046⟩,Z2360,Z3831,(R Z6102 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6204 u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1096,(R u63 (R u15 Z2417 15) 63),(R Z4012 u100 100)⟩,⟨⟨(R Z273 u38 38),(R (R Z6796 u24 24) u88 88),(R Z273 u38 38),(R Z273 u38 38)⟩,(R u32 Z1400 32),Z2775,(R Z4432 u100 100)⟩,⟨⟨(R Z510 u90 90),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,(R (R Z1761 u100 100) u102 102),Z3203,(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R u79 Z748 79),(R (R Z7520 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2146,Z3589,(R (R Z5477 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1168,(R u113 Z2528 113),(R (R (R Z4086 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z315 15),Z6830,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1496,(R u63 Z2814 63),(R (R (R Z4556 u38 38) u100 100) u102 102)⟩,⟨⟨(R u15 Z621 15),(R (R Z7228 u82 82) u92 92),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1911,(R u127 Z3260 127),(R (R (R Z5025 u38 38) u76 76) u102 102)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R (R Z7563 u24 24) u88 88) u122 122),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,(R u108 Z2217 108),Z3644,(R (R Z5791 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,Z6434,Z141,Z141⟩,(R Z1286 u90 90),(R u49 Z2551 49),Z4190⟩,⟨⟨(R Z378 u24 24),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z378 u24 24),(R Z378 u24 24)⟩,(R u26 Z1517 26),(R (R Z2884 u24 24) u52 52),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨Z694,(R Z7332 u92 92),Z694,Z694⟩,Z2029,Z3375,(R (R Z5159 u38 38) u102 102)⟩,⟨⟨Z967,(R (R Z7659 u92 92) u122 122),Z967,Z967⟩,Z2342,Z3756,(R (R Z5815 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6698 u122 122),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u26 Z1306 26),(R u116 (R Z2696 u100 100) 116),Z4266⟩,⟨⟨(R u65 Z449 65),(R Z7112 u92 92),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u63 Z3140 63),(R Z4735 u76 76)⟩,⟨⟨Z720,(R (R Z7491 u24 24) u88 88),Z720,Z720⟩,Z2110,Z3462,(R (R Z5277 u38 38) u102 102)⟩,⟨Z1058,(R Z2373 u38 38),Z3854,(R (R Z6116 u24 24) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6226 u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1112,(R u127 (R u79 Z2443 79) 127),Z4034⟩,⟨⟨Z284,(R (R Z6802 u24 24) u88 88),Z284,Z284⟩,(R u32 Z1411 32),Z2788,Z4450⟩,⟨⟨(R u15 Z519 15),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1788,Z3223,(R (R (R Z4928 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z754 79),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2156,Z3614,(R Z5671 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6366 u24 24) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1179 u88 88),(R u113 Z2532 113),(R Z4108 u76 76)⟩,⟨⟨(R u79 Z331 79),(R Z6847 u122 122),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 (R u26 Z1501 26) 32),(R u127 Z2837 127),(R Z4580 u100 100)⟩,⟨⟨(R u79 Z646 79),(R (R Z7241 u82 82) u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1920 u102 102),(R u63 Z3267 63),(R (R Z5064 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7581 u104 104),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u124 (R u108 Z2271 108) 124),Z3680,(R (R Z5797 u38 38) u102 102)⟩⟩,⟨⟨⟨Z160,Z6504,Z160,Z160⟩,(R u26 Z1292 26),(R u49 Z2610 49),(R Z4216 u100 100)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z7083 u24 24) u88 88) u92 92),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1536,(R u49 Z2921 49),Z4636⟩,⟨⟨Z704,(R (R (R Z7399 u24 24) u88 88) u92 92),Z704,Z704⟩,Z2038,Z3395,(R (R Z5164 u38 38) u102 102)⟩,⟨⟨Z973,Z7688,Z973,Z973⟩,Z2347,Z3763,Z6044⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6742,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1356,(R u49 Z2719 49),Z4286⟩,⟨⟨Z459,Z7131,Z459,Z459⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3154 127),Z4768⟩,⟨⟨(R u15 Z726 15),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2121,Z3488,(R (R Z5284 u38 38) u102 102)⟩,⟨Z1074,Z2380,Z3874,Z6140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6176 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1083,Z2390,Z3885⟩,⟨⟨(R u65 Z237 65),(R (R Z6763 u82 82) u122 122),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1389 u92 92) u123 123),(R u113 Z2738 113),Z4302⟩,⟨⟨(R u26 Z478 26),Z7159,(R u26 Z478 26),(R u26 Z478 26)⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3166 127),(R Z4867 u100 100)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R (R Z7508 u24 24) u88 88) u92 92),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,Z2135,Z3517,(R (R (R Z5373 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6246 u92 92),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1127 u82 82),(R Z2477 u44 44),(R Z4056 u76 76)⟩,⟨⟨(R Z296 u102 102),(R Z6820 u92 92),(R Z296 u102 102),(R Z296 u102 102)⟩,(R Z1470 u31 31),(R Z2800 u102 102),(R Z4476 u100 100)⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1815 u100 100),(R u63 Z3232 63),(R (R Z4981 u76 76) u100 100)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,(R u108 Z2175 108),Z3619,(R (R (R Z5754 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6388 u24 24) u88 88),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1273,(R u113 Z2538 113),Z4142⟩,⟨⟨(R u79 Z343 79),(R (R Z6932 u24 24) u88 88),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1510,(R u127 Z2849 127),(R (R Z4598 u38 38) u102 102)⟩,⟨⟨(R u79 Z659 79),(R (R Z7307 u24 24) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2003,Z3317,(R (R Z5118 u38 38) u102 102)⟩,⟨⟨(R u26 Z875 26),(R Z7643 u92 92),(R u26 Z875 26),(R u26 Z875 26)⟩,Z2318,Z3701,(R (R Z5803 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z6624,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u26 Z1298 26),(R u113 Z2633 113),Z4232⟩,⟨⟨(R u1 Z426 1),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1552 u90 90) u96 96),(R (R Z2961 u122 122) u123 123),Z4664⟩,⟨⟨Z711,(R (R (R Z7404 u24 24) u88 88) u104 104),Z711,Z711⟩,Z2049,Z3434,(R Z5237 u100 100)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z7735,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,Z2354,Z3826,Z6080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6192 u82 82),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1093,(R Z2399 u102 102),Z3986⟩,⟨⟨Z261,(R (R Z6793 u24 24) u88 88),Z261,Z261⟩,(R u26 Z1396 26),(R u113 Z2745 113),Z4356⟩,⟨⟨(R Z507 u76 76),(R Z7177 u82 82),(R Z507 u76 76),(R Z507 u76 76)⟩,(R Z1737 u38 38),Z3195,(R (R Z4871 u38 38) u102 102)⟩,⟨⟨(R u79 Z745 79),(R (R Z7513 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,Z2143,Z3539,(R (R Z5389 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6350 u24 24) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1153 u24 24) u31 31),(R u113 Z2525 113),(R Z4070 u76 76)⟩,⟨⟨Z300,(R Z6827 u92 92),Z300,Z300⟩,Z1482,(R Z2804 u102 102),Z4502⟩,⟨⟨(R Z589 u44 44),(R (R Z7220 u82 82) u104 104),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1831,(R u127 Z3254 127),(R (R (R Z5021 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2209,Z3639,(R (R (R Z5758 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6420,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1282 u90 90),(R u49 Z2548 49),Z4164⟩,⟨⟨Z366,(R (R (R Z6952 u24 24) u88 88) u104 104),Z366,Z366⟩,(R u32 Z1514 32),Z2859,(R (R Z4606 u38 38) u102 102)⟩,⟨⟨Z688,(R (R (R Z7313 u24 24) u88 88) u104 104),Z688,Z688⟩,(R Z2025 u104 104),Z3351,(R (R (R Z5148 u38 38) u100 100) u102 102)⟩,⟨⟨Z948,(R (R Z7651 u92 92) u122 122),Z948,Z948⟩,Z2330,Z3741,(R (R Z5810 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z6650 u104 104) u122 122),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u26 Z1303 26),(R u124 (R u116 Z2684 116) 124),Z4244⟩,⟨⟨(R u65 Z441 65),(R Z7106 u122 122),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 (R (R Z1627 u24 24) u31 31) 32),Z3124,Z4700⟩,⟨⟨Z717,(R (R Z7427 u92 92) u104 104),Z717,Z717⟩,Z2083,Z3456,(R Z5270 u100 100)⟩,⟨⟨Z1048,(R Z7765 u122 122),Z1048,Z1048⟩,Z2361,Z3832,(R Z6104 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6210 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1100 u24 24),(R u63 (R u15 Z2420 15) 63),(R (R Z4014 u38 38) u102 102)⟩,⟨⟨Z275,(R (R Z6797 u24 24) u88 88),Z275,Z275⟩,(R u32 (R u26 Z1405 26) 32),(R Z2776 u38 38),(R (R Z4434 u38 38) u102 102)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R Z1762 u100 100),Z3211,(R (R (R Z4912 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z7521 u24 24) u88 88) u122 122),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2153,Z3591,(R (R (R Z5608 u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6358 u24 24) u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1171,(R u113 Z2529 113),(R (R (R Z4088 u38 38) u76 76) u102 102)⟩,⟨⟨(R u15 Z318 15),(R Z6832 u104 104),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1497,(R u63 Z2815 63),(R Z4560 u100 100)⟩,⟨⟨(R u15 Z622 15),(R (R Z7229 u82 82) u92 92),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1912,(R u127 Z3261 127),(R (R (R Z5026 u38 38) u76 76) u102 102)⟩,⟨⟨(R u79 Z786 79),(R (R (R Z7566 u24 24) u88 88) u122 122),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u108 Z2219 108),Z3645,(R (R Z5792 u38 38) u102 102)⟩⟩,⟨⟨⟨Z152,(R Z6446 u122 122),Z152,Z152⟩,Z1287,(R u116 (R u113 Z2568 113) 116),Z4204⟩,⟨⟨Z380,(R Z7044 u82 82),Z380,Z380⟩,(R u26 Z1518 26),(R u116 Z2886 116),(R (R Z4618 u38 38) u102 102)⟩,⟨⟨Z695,(R Z7333 u92 92),Z695,Z695⟩,Z2035,Z3378,(R (R Z5160 u38 38) u102 102)⟩,⟨⟨Z969,(R (R Z7671 u92 92) u104 104),Z969,Z969⟩,Z2343,Z3760,(R (R Z5974 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6731 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u26 Z1307 26),Z2700,(R Z4274 u100 100)⟩,⟨⟨(R u65 Z450 65),(R (R Z7117 u92 92) u122 122),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u127 Z3151 127),(R (R (R Z4742 u38 38) u76 76) u102 102)⟩,⟨⟨Z721,(R (R (R Z7494 u24 24) u88 88) u104 104),Z721,Z721⟩,Z2115,Z3463,(R (R Z5278 u38 38) u102 102)⟩,⟨Z1070,(R Z2374 u38 38),Z3861,Z6118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6228 u82 82),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1122,(R u127 (R u79 Z2446 79) 127),Z4036⟩,⟨⟨Z285,(R (R Z6804 u24 24) u88 88),Z285,Z285⟩,Z1447,Z2790,Z4454⟩,⟨⟨(R u15 Z531 15),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1809,(R (R Z3224 u122 122) u128 128),(R Z4930 u76 76)⟩,⟨⟨(R u79 Z755 79),(R (R Z7525 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u108 Z2163 108),Z3615,(R (R Z5676 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6370 u24 24) u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1180 u88 88),(R u113 Z2533 113),(R Z4112 u76 76)⟩,⟨⟨(R u79 Z334 79),Z6870,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u32 Z1502 32),(R u127 Z2840 127),(R Z4588 u100 100)⟩,⟨⟨(R u79 Z647 79),(R (R Z7247 u82 82) u122 122),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1922 u102 102),(R u63 (R u32 Z3268 32) 63),Z5066⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7587 u122 122),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u124 (R u108 Z2274 108) 124),Z3683,(R (R Z5798 u38 38) u102 102)⟩⟩,⟨⟨⟨Z161,Z6512,Z161,Z161⟩,(R u26 Z1293 26),(R u116 (R u113 Z2621 113) 116),(R (R Z4218 u38 38) u102 102)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z7084 u24 24) u88 88),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1546,(R u49 Z2932 49),Z4638⟩,⟨⟨Z705,(R (R Z7400 u24 24) u88 88),Z705,Z705⟩,Z2039,Z3397,Z5191⟩,⟨⟨Z978,(R Z7690 u104 104),Z978,Z978⟩,Z2348,Z3764,(R (R Z6046 u24 24) u88 88)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6747 u122 122),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1364 u31 31),(R u113 Z2727 113),Z4290⟩,⟨⟨(R u26 Z462 26),Z7133,(R u26 Z462 26),(R u26 Z462 26)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3162 127),(R (R Z4775 u38 38) u102 102)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2125,Z3491,Z5285⟩,⟨Z1075,Z2381,Z3875,Z6148⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15819 ok15819)
