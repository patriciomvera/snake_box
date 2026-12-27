import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s25581 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1117009263874179096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16107962574) (lf 122607894986788) (lf 16107962574) (lf 16107962574)) (node (lf 8855513644349823500462) (lf 9002812830075578630164) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 92368171745412) (lf 1008913528579162128) (lf 92368171745412) (lf 92368171745412)) (node (lf 104465350082702) (lf 963865983540641836) (lf 104465350082702) (lf 104465350082702)) (node (lf 14430134423) (lf 1004411580903374904) (lf 14430134423) (lf 14430134423)) (node (lf 70926621122665) (lf 990899676335603748) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570207763) (lf 963877534318641198) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 8855274924974350483510) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 6567707497755597504520) (lf 778319) (lf 778319)) (node (lf 14093889000144529899614) (lf 8117414170323392626744) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 51129505521677) (lf 954842291477250064) (lf 51129505521677) (lf 51129505521677)) (node (lf 499769) (lf 1004410478170505224) (lf 499769) (lf 499769)) (node (lf 1908841) (lf 9002677717688710758412) (lf 1908841) (lf 1908841)) (lf 3490079))) (node (node (node (lf 1335443) (lf 3309923) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 8855256896282189807644) (lf 7046766629) (lf 7046766629)) (node (lf 120410953392339) (lf 134153237332004) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 8117513229723985657876) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 123158389325848) (lf 13624500363) (lf 13624500363)) (node (lf 368657) (lf 954865381221548076) (lf 368657) (lf 368657)) (node (lf 51133398278219) (lf 1004411581708681284) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712016057) (lf 1099008059235991588) (lf 16712016057) (lf 16712016057))) (node (node (lf 46731190542357) (lf 14227767331) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416630952) (lf 16107044936) (lf 12416630952) (lf 12416630952)) (node (lf 843843) (lf 828737101985267720) (lf 843843) (lf 843843)) (node (lf 9445859000902036996286) (lf 9003056046445689634876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730829) (lf 8855391997673941401616) (lf 121508719730829) (lf 121508719730829)) (node (lf 125908377182341) (lf 1004403881369075724) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080992019110461608) (lf 6789167508031340363788) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 954855485616783400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 134155384815654) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131093) (lf 828755793682972708) (lf 8121131093) (lf 8121131093))) (node (node (lf 85771571798148) (lf 878297596123529256) (lf 85771571798148) (lf 85771571798148)) (node (lf 8929061901273685835922) (lf 16643981356) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 1099000917913403462) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 1099005860212703270) (lf 2072701) (lf 2072701))) (node (node (lf 3691175955) (lf 1080981571400237142) (lf 3691175955) (lf 3691175955)) (node (lf 138001260044443) (lf 138552693194836) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 7305739390291907379208) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 9002920943954426413126) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 95660598984728) (lf 1564833) (lf 1564833)) (node (lf 57729259987013) (lf 122605478920212) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 8707709956493916209164) (lf 16846250187) (lf 16846250187)) (lf 3178821))) (node (node (node (lf 891795199122014343) (lf 3359103) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 33538124898317) (lf 11274879016) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832804037) (lf 1004406082942500914) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 846777889042399268) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 1597484) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852204053) (lf 1117015860944044076) (lf 7852204053) (lf 7852204053)) (node (lf 121510733455517) (lf 1099005865245966440) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224719037) (lf 8707908131370195288106) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330428900450345582600) (lf 702640709660016656) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094009373) (lf 8855401042256591503444) (lf 4094009373) (lf 4094009373)) (node (lf 16443613413) (lf 8117513223126915891208) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 9003074085033454960744) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 1080963973643681816) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 1004418175557320724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554573168868) (lf 891794094777729044) (lf 138554573168868) (lf 138554573168868)) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1117024657037197336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131956429406352) (lf 122608700391460) (lf 131956429406352) (lf 131956429406352)) (node (lf 8657969261) (lf 8707709960891962720276) (lf 8657969261) (lf 8657969261))) (node (node (lf 2885787659) (lf 10939105304) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 1135002771930857516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 1062972119954849848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199416) (lf 909835981346619428) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 3825655849) (lf 131953610063926) (lf 3825655849) (lf 3825655849)) (node (lf 1827023) (lf 9002677715489687502856) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 7748515317645549535288) (lf 2105567) (lf 2105567))) (node (node (lf 85835946946058649289785356) (lf 1116971880478507024) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 1044957718224109576) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 828739301008506892) (lf 66528037642313) (lf 66528037642313)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 119857237147676) (lf 7046766601) (lf 7046766601)) (node (lf 133605092909203) (lf 122607492284454) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846332147) (lf 9003001981259928535060) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887580933094851559428) (lf 89620667007004) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 925737) (lf 589868) (lf 925737) (lf 925737)) (node (lf 121510733439179) (lf 1004418178778546244) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 1044936275599491110) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980732527781374738436) (lf 15033172003) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16644513960) (lf 1008926169741606984) (lf 16644513960) (lf 16644513960)) (node (lf 106994141370981130044981282) (lf 1044909887320277000) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 8117459212916736180292) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615939724) (lf 9150666003643397701648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276495052932) (lf 1004410478438940684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 8117333081340843999244) (lf 1925227) (lf 1925227)) (lf 3522871))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 837765199679471754) (lf 1080956277062205480) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135043605) (lf 882810541734133802) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 990885382684229668) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301723147) (lf 927848736896958504) (lf 5301723147) (lf 5301723147)) (node (lf 7852204083) (lf 1135020364117164076) (lf 7852204083) (lf 7852204083)) (node (lf 68725718605853) (lf 1062972121162809418) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 7231970447087142141994) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 1080983770423492698) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 123159932829786) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 8707709954294892953608) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 9003002008747719229510) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 360472) (lf 1564827) (lf 1564827)) (node (lf 1477237857281687560) (lf 1004400583371014164) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1941613) (lf 8707745985290935238668) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020201997) (lf 117659019165736) (lf 3020201997) (lf 3020201997)) (node (lf 14295802005) (lf 1004413779524010034) (lf 14295802005) (lf 14295802005)) (node (lf 16712130803) (lf 1062950674377408548) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143082815497) (lf 116561319460908) (lf 18143082815497) (lf 18143082815497)) (node (lf 7852040213) (lf 1135043453861691436) (lf 7852040213) (lf 7852040213)) (node (lf 139103322218653) (lf 5460866824533992112136) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664527037) (lf 9002839868166017318962) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361555) (lf 6715371526736136437776) (lf 10537361555) (lf 10537361555)) (node (lf 8389107757) (lf 9298239994716249522262) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455)) (lf 3375385)) (node (node (lf 6509830161) (lf 117653516124184) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 1044957719029415956) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 1044916484390027284) (lf 7449960527) (lf 7449960527)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 10469343260) (lf 22542605918217) (lf 22542605918217)) (node (lf 63228026200147) (lf 115461539381284) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194349) (lf 9002893894868871446548) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 107214866432024) (lf 9597722763) (lf 9597722763)) (node (lf 7583686701) (lf 927841584031383596) (lf 7583686701) (lf 7583686701)) (node (lf 16711950549) (lf 1004410481660166204) (lf 16711950549) (lf 16711950549)) (node (lf 16712130745) (lf 1044946171204288548) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 12013723795) (lf 12013723795)) (node (lf 466985) (lf 8855446061760190873654) (lf 466985) (lf 466985)) (node (lf 1585337444088922144) (lf 828737101985251336) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056415) (lf 8560181064089500958776) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186389) (lf 7822203192758487072784) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663171) (lf 105012755988492) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 990868890009763852) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3309933) (lf 1409392645) (lf 1409392645)) (node (lf 15570763945) (lf 8855392004271011168284) (lf 15570763945) (lf 15570763945)) (node (lf 8929206032956583854226) (lf 122608700391462) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 93461307244580) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887652997286160605188) (lf 13087506460) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3959873587) (lf 136347495497772) (lf 3959873587) (lf 3959873587)) (node (lf 138003407855771) (lf 1062957277017636932) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 990899676335603750) (lf 16980599019) (lf 16980599019))) (node (node (lf 954848892909928580) (lf 16644595832) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104750433446281242) (lf 1135039055815114824) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1876163) (lf 7231889363602151653384) (lf 1876163) (lf 1876163)) (node (lf 1056881) (lf 8117513256112264724548) (lf 1056881) (lf 1056881))) (node (node (lf 270351) (lf 954848888546885656) (lf 270351) (lf 270351)) (node (lf 47833655336967) (lf 1004423672578670604) (lf 47833655336967) (lf 47833655336967)) (node (lf 8255266891) (lf 8707664920497642422284) (lf 8255266891) (lf 8255266891)) (lf 3506491))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 95668786282536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295916741) (lf 1004423674591936554) (lf 14295916741) (lf 14295916741)) (node (lf 136905641205973) (lf 828760191729549348) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731956871) (lf 95668450738220) (lf 9731956871) (lf 9731956871)) (node (lf 3422855189) (lf 1080980466318344236) (lf 3422855189) (lf 3422855189)) (node (lf 68725718556701) (lf 1044957723190165586) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 8707709972986590625834) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 963870385950048390) (lf 1117015865977405536) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 138553498501216) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 7748515291257270468616) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 9003002010946742485066) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 119852807585816) (lf 1826967) (lf 1826967)) (node (lf 12175256455500754599946) (lf 1004406080929234964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429734148749317144620) (lf 9003001976861882023948) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293511))) (node (node (node (lf 79790579942186610048679940) (lf 89619861700624) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234829) (lf 136350717116456) (lf 7315234829) (lf 7315234829)) (node (lf 134704470204565) (lf 1044940128856637490) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880279) (lf 909830483788398628) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 123158389325868) (lf 9731956873) (lf 9731956873)) (node (lf 11437512781245968695318) (lf 123156980039726) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9298167940976811344028) (lf 7231754255613330292744) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345131196) (lf 9002902918560800620594) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627475) (lf 8855193839290336739344) (lf 12550627475) (lf 12550627475)) (node (lf 16912982202) (lf 1004379691844468744) (lf 16912982202) (lf 16912982202)) (node (lf 7047274535) (lf 6272559594774731063308) (lf 7047274535) (lf 7047274535)) (lf 3490073)) (node (node (lf 15100813457) (lf 14630469656) (lf 15100813457) (lf 15100813457)) (node (lf 16040714439) (lf 1099000914557960212) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 8560054943508725055508) (lf 16175194343) (lf 16175194343)) (lf 3162451)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 7046766631) (lf 1008892084880769052) (lf 7046766631) (lf 7046766631)) (node (lf 102157552558725185994768402) (lf 127556167467044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248952557) (lf 9002902902068126203924) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476787339) (lf 113262784528408) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 1080963973643681836) (lf 7583686673) (lf 7583686673)) (node (lf 16644751572) (lf 1004423675799896124) (lf 16644751572) (lf 16644751572)) (node (lf 16712114361) (lf 1062970465587003428) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161436819) (lf 1597512) (lf 14161436819) (lf 14161436819)) (node (lf 3825541145) (lf 9298239979323086733370) (lf 3825541145) (lf 3825541145)) (node (lf 1843361) (lf 909801896485879816) (lf 1843361) (lf 1843361)) (node (lf 2023615) (lf 9002893916859104002108) (lf 2023615) (lf 2023615))) (node (node (lf 121508719763613) (lf 9664266256) (lf 121508719763613) (lf 121508719763613)) (node (lf 11953868501719538221060) (lf 1004396184787566604) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789388457) (lf 846753699786440716) (lf 132506789388457) (lf 132506789388457)) (lf 3162411))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 127555698237576) (lf 819747494782402600) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045651) (lf 122610311200806) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 127550328455204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 702640716170477700) (lf 1116999920441557020) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 14362001452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029609626) (lf 1004418178912763974) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 1044943972181000230) (lf 16846315707) (lf 16846315707))) (node (node (lf 116558702747780) (lf 1080980471888609364) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393267) (lf 119860995244116) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 9002776794681489833992) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 9003002007648207601732) (lf 17249050849) (lf 17249050849))) (node (node (lf 10551960966120767406094) (lf 819747494782369816) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 963883583311200390) (lf 1099000914021089292) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726091) (lf 7231970430594467725324) (lf 15906726091) (lf 15906726091)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 7315234859) (lf 9297942731852075089960) (lf 7315234859) (lf 7315234859)) (node (lf 134705007206611) (lf 1099000916034355242) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982863572) (lf 909824986230177828) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13892706443) (lf 107214866432044) (lf 13892706443) (lf 13892706443)) (node (lf 4094107669) (lf 1135024762163740716) (lf 4094107669) (lf 4094107669)) (node (lf 12839492374438441811996) (lf 1044957723861254236) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245757) (lf 8560181056392919564330) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10330320810210796666888) (lf 756683904919994384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860061) (lf 8265105228598277226574) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 7453376393276635529224) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 9003002015344788996178) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 138546786959384) (lf 2214830105) (lf 2214830105)) (node (lf 1053962173398212802) (lf 1004411578487455764) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 765693303332306964) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457353))) (node (node (node (lf 92918464454791) (lf 10939924496) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723149) (lf 95662343831596) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248672278) (lf 1099000916571226162) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 1062952873400696868) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 878301994572759086) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974287311026) (lf 8043735274921919152174) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1826911) (lf 9002641686692668473352) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 9003074055346641010738) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698373275) (lf 837748699420786704) (lf 14698373275) (lf 14698373275)) (node (lf 16912982172) (lf 122604673613832) (lf 16912982172) (lf 16912982172)) (node (lf 15638257863) (lf 7453151215494289850380) (lf 15638257863) (lf 15638257863)) (lf 3522845)) (node (node (lf 417827) (lf 16912449560) (lf 417827) (lf 417827)) (node (lf 16175079631) (lf 122606955348004) (lf 16175079631) (lf 16175079631)) (node (lf 16040943791) (lf 7305712375291212873748) (lf 16040943791) (lf 16040943791)) (lf 3342675))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 1080981565829988376) (lf 30239724216359) (lf 30239724216359)) (node (lf 15034073232) (lf 105015977410596) (lf 15034073232) (lf 15034073232)) (node (lf 1974385) (lf 8117396136133673811988) (lf 1974385) (lf 1974385))) (node (node (lf 92368641532038) (lf 1080971122617221136) (lf 92368641532038) (lf 92368641532038)) (node (lf 130854635823274) (lf 1008901980485435436) (lf 130854635823274) (lf 130854635823274)) (node (lf 16577650887) (lf 1004418177973239864) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 1044942872669356068) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570224147) (lf 1008913530592428078) (lf 5570224147) (lf 5570224147)) (node (lf 466999) (lf 12214403126) (lf 466999) (lf 466999)) (node (lf 1843423) (lf 6936642379230459625480) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 8707709980683172020280) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 963849490866208784) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253529727008) (lf 1004413776705437704) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 62129454243913) (lf 76968364376076) (lf 62129454243913) (lf 62129454243913)) (lf 3522847))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 8855274910680699322396) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092925651) (lf 134155384815652) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 9002956945263654748180) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 131954482479128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 925741) (lf 1008908577555300396) (lf 925741) (lf 925741)) (node (lf 51133398278171) (lf 909834889686761540) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812360888) (lf 846770192460890150) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1677893637) (lf 14228676692) (lf 1677893637) (lf 1677893637)) (node (lf 136351858475176) (lf 16643981384) (lf 136351858475176) (lf 136351858475176)) (node (lf 843811) (lf 882780298319020040) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 9003074060844199149628) (lf 8658067577) (lf 8658067577))) (node (node (lf 6936696433977169445004) (lf 8855401004873196158992) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125358554259650) (lf 860290892316508172) (lf 125358554259650) (lf 125358554259650)) (node (lf 1117020816129425576) (lf 6936741460621285212172) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 963862685005742120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 860285396771553322) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566549) (lf 846770192460890148) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 878301994170105896) (lf 1171471) (lf 1171471)) (node (lf 4094107699) (lf 16912449580) (lf 4094107699) (lf 4094107699)) (node (lf 53332555816989) (lf 1004418179181199434) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084829) (lf 1099008059235991590) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 5838659603) (lf 1117010368419266646) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150620029098) (lf 119861129461846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 7748461248061741924360) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 8117513257211776352326) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 100059182366744) (lf 1826977) (lf 1826977)) (node (lf 40136939708425) (lf 860280997248581652) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 9002857861673805905932) (lf 16846250155) (lf 16846250155)) (lf 3195205))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 59927477723179) (lf 1080956277062434856) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443482325) (lf 882810542271004722) (lf 16443482325) (lf 16443482325)) (node (lf 8121147479) (lf 882806686598234148) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 113260637044780) (lf 1187857) (lf 1187857)) (node (lf 4093943829) (lf 1135030259721961516) (lf 4093943829) (lf 4093943829)) (node (lf 139103053766813) (lf 1099005867393450088) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 9003056036550084984874) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 8855139796094808195088) (lf 3959660571) (lf 3959660571)) (node (lf 8389107757) (lf 8265123246295321624660) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 9002956938666584981512) (lf 15906676933) (lf 15906676933)) (lf 3326221)) (node (node (lf 270361) (lf 1116992771199516696) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 990896931314827284) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 909808493555646484) (lf 1957999) (lf 1957999)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 783712100156801052) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16107962512) (lf 122608834625572) (lf 16107962512) (lf 16107962512)) (node (lf 8657969257) (lf 9002857866071852417044) (lf 8657969257) (lf 8657969257))) (node (node (lf 5033271307) (lf 13086588952) (lf 5033271307) (lf 5033271307)) (node (lf 3154485289) (lf 837769590141796396) (lf 3154485289) (lf 3154485289)) (node (lf 15101255893) (lf 1098983324787834936) (lf 15101255893) (lf 15101255893)) (node (lf 16712130805) (lf 1044943972181000228) (lf 16712130805) (lf 16712130805))) (node (node (lf 10403094675) (lf 1008913531129298998) (lf 10403094675) (lf 10403094675)) (node (lf 3825655833) (lf 8043708257722201391158) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 74769341120520) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 8560172056890246201400) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 1134986279256424464) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1099000913752653832) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820872) (lf 846753699786424332) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3309861))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999369) (lf 123155772080156) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056162730178) (lf 105015708942374) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 8707908119275567382548) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652990688889487364) (lf 107212853051420) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 925713) (lf 117653516124204) (lf 925713) (lf 925713)) (node (lf 138003542139083) (lf 1004423676336767044) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266907) (lf 1062952873400696870) (lf 8255266907) (lf 8255266907))) (node (node (lf 117108525670547) (lf 15033172035) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 1080983764853276744) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1062924286098194440) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 8707755023276515573828) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414155484147122316) (lf 9298239956233342550032) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 1004411577950584844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 8560054939110678544396) (lf 7315742795) (lf 7315742795)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 1053944579064422562) (lf 1116985074618040360) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12544200348022960848916) (lf 1004410480452206634) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664576213) (lf 1044928579017981988) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5301723143) (lf 963877533915988008) (lf 5301723143) (lf 5301723143)) (node (lf 4094058533) (lf 963886874261880876) (lf 4094058533) (lf 4094058533)) (node (lf 68725987057749) (lf 1098989372571549770) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366077) (lf 7305757423382114566186) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 1117012567442522202) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 138553095848026) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 9002857859474782650376) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 8707908146763358076998) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 113254932512792) (lf 1826971) (lf 1826971)) (node (lf 1477237857281671176) (lf 860288693830090772) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 68727060930605) (lf 8560181039900245147660) (lf 68727060930605) (lf 68727060930605)) (lf 3342661))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234853) (lf 119858042454056) (lf 7315234853) (lf 7315234853)) (node (lf 16443416725) (lf 1004418177570586674) (lf 16443416725) (lf 16443416725)) (node (lf 16712130791) (lf 1098979471933243428) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 117658683621420) (lf 1140957193) (lf 1140957193)) (node (lf 11363716799950966112276) (lf 11677532206) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 139103053717661) (lf 630578717038575624) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104664395965) (lf 7231970451485188653106) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 756683907067609104) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 9150666047623862812768) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 9003056017858387312648) (lf 7449944167) (lf 7449944167)) (lf 3408153)) (node (node (lf 794657) (lf 131948912115736) (lf 794657) (lf 794657)) (node (lf 13893198023) (lf 1062954525352886292) (lf 13893198023) (lf 13893198023)) (node (lf 7449960495) (lf 1062930883167944724) (lf 7449960495) (lf 7449960495)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 954848888547016732) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033483997203) (lf 122609640030244) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194345) (lf 7453376399873705295892) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403029131) (lf 13086818328) (lf 10403029131) (lf 10403029131)) (node (lf 385065) (lf 954863182198259756) (lf 385065) (lf 385065)) (node (lf 136354475983060) (lf 1004411581171810364) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018101) (lf 1098989367538040868) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161207443) (lf 1080971125435793466) (lf 14161207443) (lf 14161207443)) (node (lf 466969) (lf 9150666024534118629430) (lf 466969) (lf 466969)) (node (lf 1843421) (lf 846751500763168776) (lf 1843421) (lf 1843421)) (node (lf 2056383) (lf 8707854095871248138296) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186381) (lf 8855220860888101011472) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 122604942032908) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 1044912086343516172) (lf 136905372803303) (lf 136905372803303)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3342701) (lf 2483134469) (lf 2483134469)) (node (lf 15570641032) (lf 8855446047466539712540) (lf 15570641032) (lf 15570641032)) (node (lf 8929206034056095482002) (lf 122608834625574) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 101158828163108) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720907) (lf 981891931620196380) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878470707) (lf 138546787188780) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 1098986074036666436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 1044942872669356070) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558702747794) (lf 16913031292) (lf 116558702747794) (lf 116558702747794)) (node (lf 11585104750433446215706) (lf 119860592590926) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1876131) (lf 7305676339897124077576) (lf 1876131) (lf 1876131)) (node (lf 1056865) (lf 8560235113882099269700) (lf 1056865) (lf 1056865))) (node (node (lf 221207) (lf 1008892084880637976) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 1044957718492545036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 9002812825677532119052) (lf 7181262891) (lf 7181262891)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 3020251173) (lf 8264925063722461151272) (lf 3020251173) (lf 3020251173)) (node (lf 16443416787) (lf 1044957720505810986) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461525) (lf 846774590507466788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745239183) (lf 107214061027372) (lf 11745239183) (lf 11745239183)) (node (lf 7852154917) (lf 1135023662652096556) (lf 7852154917) (lf 7852154917)) (node (lf 12839492374438441861204) (lf 1062972121699680338) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 7305793452179133595690) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13745439023113) (lf 1135030264486920288) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107771) (lf 136355548954736) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 8117450172732132589576) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 9003074068540780544074) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 123151745122328) (lf 1564815) (lf 1564815)) (node (lf 12175328513094792527882) (lf 882810540257738772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 8707908114877520871436) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342663))) (node (node (node (lf 79791760605864921497911300) (lf 107212047745040) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538124849165) (lf 8855446054063609479208) (lf 33538124849165) (lf 33538124849165)) (node (lf 9003002017000365523092) (lf 1044957721042681906) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880247) (lf 945859281344233508) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520417976457) (lf 136350381572140) (lf 88520417976457) (lf 88520417976457)) (node (lf 11437512781245968597014) (lf 131953073193006) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1135030266232520860) (lf 7305541231908302716936) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445872513900345000124) (lf 9002920932959310135346) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 9150341744470226436112) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 860268901815189512) (lf 138551150198940) (lf 138551150198940)) (node (lf 6912794663) (lf 6567707499954620760076) (lf 6912794663) (lf 6912794663)) (lf 3522841)) (node (node (lf 303139) (lf 15033171992) (lf 303139) (lf 303139)) (node (lf 13893165199) (lf 12818104356) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 8707628896098669903892) (lf 16175194319) (lf 16175194319)) (lf 3227987)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 1080949679992438812) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 127558314950692) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248952553) (lf 8117477200926966628372) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624270987) (lf 117658683621400) (lf 13624270987) (lf 13624270987)) (node (lf 368681) (lf 1116992771199516716) (lf 368681) (lf 368681)) (node (lf 16644833494) (lf 1044957721713770556) (lf 16644833494) (lf 16644833494)) (node (lf 17249018089) (lf 1098999263142838308) (lf 17249018089) (lf 17249018089))) (node (node (lf 1220629) (lf 123158389325896) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 14227767368) (lf 8120639529) (lf 8120639529)) (node (lf 843877) (lf 1044909887320260616) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 8707755018878469062716) (lf 1958111) (lf 1958111))) (node (node (lf 103914386137229) (lf 1080943082922901520) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940559313576148996) (lf 860285394758287372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899561) (lf 1044912086343532556) (lf 136904835899561) (lf 136904835899561)) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 92363808931880) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 127558314950694) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 129749620146212) (lf 2007157) (lf 2007157))) (node (node (lf 79174300680324) (lf 1135014318951071772) (lf 79174300680324) (lf 79174300680324)) (node (lf 1089973376620322978) (lf 14630469676) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 1004423676470984774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 1062958370958917670) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 1117009268907638868) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 123159530176596) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 7231925392399170682888) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 8707908145663846449220) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319067) (lf 11274616856) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 105013292859412) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906726059) (lf 7305757406889440149516) (lf 15906726059) (lf 15906726059)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898341) (lf 100066832859176) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510330785941) (lf 860288695843356722) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117027414004498644) (lf 1044932977064558628) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 11745222791) (lf 10939334700) (lf 11745222791) (lf 11745222791)) (node (lf 7852236857) (lf 1008926169741606956) (lf 7852236857) (lf 7852236857)) (node (lf 139103322218715) (lf 1062972122370768988) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180253) (lf 8707755008982864412714) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345598996) (lf 79167790186512) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 499757) (lf 8855446074954330406990) (lf 499757) (lf 499757)) (node (lf 15906709733) (lf 8117459179931387346952) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 9003056058540317540434) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 11677319192) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 909832138022010900) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302051044) (lf 801722100888141844) (lf 131957302051044) (lf 131957302051044)) (lf 3539273))) (node (node (node (lf 92918464454789) (lf 13087408144) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 11677319212) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 1004406083345154104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 1098981670956531748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 107214061240366) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 8855392014166615818286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 666607514057605128) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 7231970454783723536440) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 79169669398544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 1004396184519131144) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 8117234002149041668108) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 1400995) (lf 1080977167783411736) (lf 1400995) (lf 1400995)) (node (lf 15101190289) (lf 105015306240036) (lf 15101190289) (lf 15101190289)) (node (lf 16040911055) (lf 7748434233061047418900) (lf 16040911055) (lf 16040911055)) (lf 3424597))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1135026961187029016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16107815056) (lf 122608163455012) (lf 16107815056) (lf 16107815056)) (node (lf 7584211049) (lf 7453331363877431509012) (lf 7584211049) (lf 7584211049))) (node (node (lf 92368641532036) (lf 107212852920344) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664260750) (lf 1080959575597105196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430036119) (lf 1004423675531460664) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 1062957271447273508) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570256915) (lf 1080971124630487086) (lf 5570256915) (lf 5570256915)) (node (lf 3825655833) (lf 963870381587365942) (lf 3825655833) (lf 3825655833)) (node (lf 1827035) (lf 8559955857719852957704) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 9002857885863061717048) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 1008885487811002384) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 1004418174752014344) (lf 565315) (lf 565315)) (node (lf 66527500755017) (lf 765688905285795852) (lf 66527500755017) (lf 66527500755017)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541129) (lf 116558702215196) (lf 3825541129) (lf 3825541129)) (node (lf 133604958691475) (lf 122606955348006) (lf 133604958691475) (lf 133604958691475)) (node (lf 7718199347) (lf 8560280123490093989908) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 136352529055768) (lf 1155085) (lf 1155085)) (node (lf 7583670289) (lf 1080966172666970156) (lf 7583670289) (lf 7583670289)) (node (lf 67626206978123) (lf 1004413780731969604) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 882806686598234150) (lf 2056315) (lf 2056315))) (node (node (lf 5704458261) (lf 14362894422) (lf 5704458261) (lf 5704458261)) (node (lf 16644513974) (lf 1080980466318344264) (lf 16644513974) (lf 16644513974)) (node (lf 942187) (lf 909801896485896200) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 7453376426261984362564) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 9150548910053085855760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 116561454579844) (lf 1004406080392364044) (lf 116561454579844) (lf 116561454579844)) (node (lf 1117024664621465768) (lf 7231889365801174908940) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649227) (lf 981877083783659560) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 860288695306485802) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 882798990016725028) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3154255887) (lf 107213658587176) (lf 3154255887) (lf 3154255887)) (node (lf 3825623077) (lf 1008919572671741996) (lf 3825623077) (lf 3825623077)) (node (lf 68725718605909) (lf 1004423676739420234) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558109) (lf 6936804527508742930474) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 5838921751) (lf 1135024766928781398) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 123159664394326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 8560117987306438590472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 8560280150977884684358) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 102258474057752) (lf 1269911) (lf 1269911)) (node (lf 57729259986953) (lf 1004396185324437524) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 7305793435686459179020) (lf 15772246187) (lf 15772246187)) (lf 3227973))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403964941) (lf 113260972589096) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832803989) (lf 1004410480989077554) (lf 14832803989) (lf 14832803989)) (node (lf 8121147447) (lf 891813885987192868) (lf 8121147447) (lf 8121147447))) (node (node (lf 9346855575561) (lf 113262784528428) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236837) (lf 1117024657037197356) (lf 7852236837) (lf 7852236837)) (node (lf 139103322218709) (lf 1099008064269221996) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653501) (lf 9003074050948594499626) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107144219) (lf 756683905188560912) (lf 6107144219) (lf 6107144219)) (node (lf 8389107741) (lf 8855446079352376918102) (lf 8389107741) (lf 8389107741)) (node (lf 16443547845) (lf 8560280116893024223240) (lf 16443547845) (lf 16443547845)) (lf 3375377)) (node (node (lf 6509830169) (lf 12482723864) (lf 6509830169) (lf 6509830169)) (node (lf 61028197556295) (lf 1004423673115541524) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 945837291111481364) (lf 7584211023) (lf 7584211023)) (lf 3342667)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 819740897712635932) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 111063492804644) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 7748515297854340235284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885804043) (lf 107214061027352) (lf 2885804043) (lf 2885804043)) (node (lf 385069) (lf 100060390408236) (lf 385069) (lf 385069)) (node (lf 16711868629) (lf 1099000916973879352) (lf 16711868629) (lf 16711868629)) (node (lf 16712130793) (lf 1062958370958917668) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013707411) (lf 1135014320695902262) (lf 12013707411) (lf 12013707411)) (node (lf 8120639543) (lf 8855392018564662329398) (lf 8120639543) (lf 8120639543)) (node (lf 1585337444088922204) (lf 765686706262540296) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 9002893914660080746552) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 783705504831881232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 860268902083624972) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820840) (lf 882782497342259212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326245))) (node (node (node (lf 2483101701) (lf 3178861) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160329) (lf 138548935098396) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 122607894986790) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 9003056024455457079316) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887652997286160605194) (lf 878301993364799516) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11216124825265393434640) (lf 123151745351724) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 138003542139035) (lf 1044942878508122180) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255135803) (lf 891820483057057830) (lf 8255135803) (lf 8255135803))) (node (node (lf 117108525670533) (lf 15033983072) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064487979) (lf 1080987063388209224) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1098953083654029320) (lf 1925349) (lf 1925349)) (node (lf 1056889) (lf 9002902928456405270596) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615890572) (lf 85764859985944) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 1004413776973873164) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 8707628891700623392780) (lf 7315742763) (lf 7315742763)) (lf 3391803))) (node (node (node (lf 1543577607) (lf 3473785) (lf 1543577607) (lf 1543577607)) (node (lf 1053937981793255562) (lf 1134999473395957800) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308438262509879316) (lf 1004413778987139114) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028069) (lf 1062942977795899428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301985295) (lf 1008913530189774888) (lf 5301985295) (lf 5301985295)) (node (lf 4094058517) (lf 981901273039798316) (lf 4094058517) (lf 4094058517)) (node (lf 53332555767837) (lf 1099000918181838922) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329235005) (lf 8117414162626811232298) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 1135026965952036954) (lf 14429642887) (lf 14429642887)) (node (lf 499771) (lf 131956428636256) (lf 499771) (lf 499771)) (node (lf 7047258181) (lf 7305793433487435923464) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 9003056051943247773766) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 116553870049304) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1004403881905946644) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314408036) (lf 8707754992490189996044) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162439))) (node (node (node (lf 40134926016521) (lf 107212047581200) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094009357) (lf 123156577386536) (lf 4094009357) (lf 4094009357)) (node (lf 121510330671253) (lf 990896933328093234) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130775) (lf 882808885621522468) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 117660831105068) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363716799950965997588) (lf 1080959575597318190) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1135030266232520916) (lf 6272523563778688778248) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139104127525053) (lf 9002857882564526833714) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550643867) (lf 92368640737296) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 9298240000213807661152) (lf 139100906021021) (lf 139100906021021)) (node (lf 7986815079) (lf 9003074032256896827400) (lf 7986815079) (lf 7986815079)) (lf 3424537)) (node (node (lf 10805813393) (lf 14227767320) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 1062972117538930708) (lf 16040714443) (lf 16040714443)) (node (lf 7449731119) (lf 1098959680723779604) (lf 7449731119) (lf 7449731119)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 963856087935975452) (lf 3825541159) (lf 3825541159)) (node (lf 63228026183699) (lf 120959097602084) (lf 63228026183699) (lf 63228026183699)) (node (lf 141303419347177) (lf 8117459186528457113620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476770955) (lf 1335320) (lf 11476770955) (lf 11476770955)) (node (lf 385041) (lf 963870381587218476) (lf 385041) (lf 385041)) (node (lf 15034138836) (lf 1004413780195098684) (lf 15034138836) (lf 15034138836)) (node (lf 16712114409) (lf 990907372917112868) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013756563) (lf 1135014320964337722) (lf 12013756563) (lf 12013756563)) (node (lf 991289) (lf 123157785346106) (lf 991289) (lf 991289)) (node (lf 17248821469) (lf 882780298319003656) (lf 17248821469) (lf 17248821469)) (node (lf 2023663) (lf 9003002001051137835064) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 8855256889685120040976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 122604942049292) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 1062926485121433612) (lf 132506789404841) (lf 132506789404841)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 127555698237576) (lf 9298239962830412316700) (lf 127555698237576) (lf 127555698237576)) (node (lf 1744981) (lf 122609103093798) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 103358119854116) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720901) (lf 1008913529384468508) (lf 86321394720901) (lf 86321394720901)) (node (lf 102816619585683) (lf 13825065004) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 1099000917779185732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 1062957271447273510) (lf 16980598971) (lf 16980598971))) (node (node (lf 116558232961156) (lf 1008919579315667022) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 123159127523406) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 8560054936911655288840) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 9002956971651933814852) (lf 17249050873) (lf 17249050873))) (node (node (lf 221199) (lf 92361929850904) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 1062972117002059788) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 6936804511016068513804) (lf 16040960235) (lf 16040960235)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 4094009387) (lf 8855220874082240544808) (lf 4094009387) (lf 4094009387)) (node (lf 14295916693) (lf 1062972119015325738) (lf 14295916693) (lf 14295916693)) (node (lf 9298276040563618513108) (lf 882803388063301668) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892722831) (lf 100066497314860) (lf 13892722831) (lf 13892722831)) (node (lf 7852154901) (lf 1008923970718318636) (lf 7852154901) (lf 7852154901)) (node (lf 12839366271999406669852) (lf 1098993770618060882) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672121417788) (lf 8560172049193664806954) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143619751945) (lf 1117024662070427760) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124077) (lf 138554572243056) (lf 4094124077) (lf 4094124077)) (node (lf 7852564549) (lf 8707745983091911983112) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 8560280157574954451026) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 131948911886360) (lf 1826959) (lf 1826959)) (node (lf 12175328519691862294538) (lf 1004410478975811604) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091627) (lf 9003056020057410568204) (lf 139104396091627) (lf 139104396091627)) (lf 3375433))) (node (node (node (lf 79791760605869319544422404) (lf 878297594512916496) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723173) (lf 819750793317302316) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 1062954527366152242) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 990895278289027108) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 138549404860460) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 136351119769646) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135028616763703452) (lf 8559919828922833928200) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513899808129212) (lf 9002956961756329164850) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627467) (lf 783705503087034384) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198940) (lf 1004384089891045384) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040927463) (lf 6936642381429482881036) (lf 16040927463) (lf 16040927463)) (lf 3391773)) (node (node (lf 319523) (lf 16107044888) (lf 319523) (lf 319523)) (node (lf 16040714383) (lf 14965588004) (lf 16040714383) (lf 16040714383)) (node (lf 16175194287) (lf 6936777493816350752788) (lf 16175194287) (lf 16175194287)) (lf 3277139)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 1116978477548273692) (lf 3825541157) (lf 3825541157)) (node (lf 102158438020455122562727954) (lf 129755190755364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 8707773011286746021908) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476885643) (lf 117660831105048) (lf 11476885643) (lf 11476885643)) (node (lf 3020234769) (lf 1135007169977434156) (lf 3020234769) (lf 3020234769)) (node (lf 16644833492) (lf 1062954528037240892) (lf 16644833492) (lf 16644833492)) (node (lf 141303956185273) (lf 1062977062656868388) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1677893651) (lf 131954482479176) (lf 1677893651) (lf 1677893651)) (node (lf 8120639513) (lf 14630469704) (lf 8120639513) (lf 8120639513)) (node (lf 876647) (lf 1062924286098178056) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 9002902924058358759484) (lf 1958079) (lf 1958079))) (node (node (lf 121506572181645) (lf 131951059927056) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 1004400582834143244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136905372803241) (lf 1062926485121449996) (lf 136905372803241) (lf 136905372803241)) (lf 3326251))) (node (node (node (lf 9463472261) (lf 3539313) (lf 9463472261) (lf 9463472261)) (node (lf 32438747504683) (lf 11274649640) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 129757338239014) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 134148203528228) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 85771571798154) (lf 92369915838504) (lf 85771571798154) (lf 85771571798154)) (node (lf 1089971177395601554) (lf 15033172012) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 1044957722384859206) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 1098987168514752550) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 981902379597906006) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 131955623329876) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 9002812823478508863496) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 9003056050843736145988) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319063) (lf 954855485616750616) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 122605478903828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 8117414146134136815628) (lf 16040943819) (lf 16040943819)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 8855256902879259574312) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470319301) (lf 1004403883919212594) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980628) (lf 1062947375842476068) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 13892706439) (lf 13086818348) (lf 13892706439) (lf 13892706439)) (node (lf 3825508373) (lf 1135026961187029036) (lf 3825508373) (lf 3825508373)) (node (lf 123709890977949) (lf 1099000919389798492) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067180221) (lf 9002902914162754109482) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330428896601853558792) (lf 837748699420622864) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499741) (lf 9150666037728258162766) (lf 499741) (lf 499741)) (node (lf 16443580645) (lf 8707754990291166740488) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 9003056064037875679324) (lf 3178765) (lf 3178765))) (node (node (lf 270365) (lf 100060390408216) (lf 270365) (lf 270365)) (node (lf 1053955576127045770) (lf 1004413777510744084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168874) (lf 846758097832935444) (lf 138554573168874) (lf 138554573168874)) (lf 3162443))) (node (node (node (lf 756683911430455428) (lf 927848735286345744) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154468903) (lf 927837185984806956) (lf 3154468903) (lf 3154468903)) (node (lf 14430134471) (lf 882810542673657912) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 891820483057057828) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 1107989974287310998) (lf 8855446057362144362542) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 778331) (lf 666607514191822856) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 7453331383668640809016) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 9664036880) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 1004400582565707784) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 8559955859918876213260) (lf 16577781959) (lf 16577781959)) (lf 3408159)) (node (node (lf 1466531) (lf 981901273039798296) (lf 1466531) (lf 1466531)) (node (lf 16174932113) (lf 122607492284452) (lf 16174932113) (lf 16174932113)) (node (lf 16040911023) (lf 8560090972305744085012) (lf 16040911023) (lf 16040911023)) (lf 3359063))))) (node (node (node (node (node (lf 155659) (lf 3178845) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553314) (lf 1117015860944044056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131956429406352) (lf 107764957872164) (lf 131956429406352) (lf 131956429406352)) (node (lf 7584194665) (lf 8560136008302017871892) (lf 7584194665) (lf 7584194665))) (node (node (lf 1138699) (lf 107213658325016) (lf 1138699) (lf 1138699)) (node (lf 130854635823246) (lf 1116988373152940076) (lf 130854635823246) (lf 130854635823246)) (node (lf 16577650839) (lf 1044957721445335096) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259417144) (lf 1098986069003108388) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 878304194132918326) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 123157516910646) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 8707529810309797806088) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 7305793459875714990136) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 1080943082922672144) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 1004423672310235144) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 801717702841630732) (lf 66527500754985) (lf 66527500754985)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 117658213859356) (lf 7046897705) (lf 7046897705)) (node (lf 133605361377491) (lf 105015306240038) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 8707854076080038838292) (lf 16577896691) (lf 16577896691))) (node (node (lf 80999653353768227677749252) (lf 138551552344088) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 335889) (lf 1116994970222805036) (lf 335889) (lf 335889)) (node (lf 51133398212635) (lf 945863686705791044) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 891813885987192870) (lf 8389615707) (lf 8389615707))) (node (node (lf 5704491029) (lf 14631329882) (lf 5704491029) (lf 5704491029)) (node (lf 136351858475176) (lf 1080981565829988424) (lf 136351858475176) (lf 136351858475176)) (node (lf 876579) (lf 990866690986524680) (lf 876579) (lf 876579)) (node (lf 1056893) (lf 7748524331441874059332) (lf 1056893) (lf 1056893))) (node (node (lf 8117414157133615939732) (lf 9150566924451595370512) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357547602052) (lf 882810539720867852) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621449384) (lf 7305676342096147333132) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 1008898681950535720) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 1004403883382341674) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 891806189405683748) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 13087604776) (lf 5301739535) (lf 5301739535)) (node (lf 3825623061) (lf 1117005965339246636) (lf 3825623061) (lf 3825623061)) (node (lf 51133398294557) (lf 1044957722653294666) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889492541) (lf 8707691958588081111082) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12282159251) (lf 1008926176385433690) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 131955757547606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 8707691939896383438856) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 8707854103567829532742) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 4832198680) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 860285395295158292) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 8560172032700990390284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260741))) (node (node (node (lf 40133315338247) (lf 3441023) (lf 40133315338247) (lf 40133315338247)) (node (lf 4094009381) (lf 116559507521576) (lf 4094009381) (lf 4094009381)) (node (lf 16443416773) (lf 1004411580500721714) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 1044936275599491108) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 116559171977260) (lf 1140973577) (lf 1140973577)) (node (lf 7852236821) (lf 1135039055815114796) (lf 7852236821) (lf 7852236821)) (node (lf 123709890928797) (lf 1099008066416705644) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527069) (lf 6936804531906789441586) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 6420223621556246741008) (lf 6107389979) (lf 6107389979)) (node (lf 4094009373) (lf 9150666042126304673878) (lf 4094009373) (lf 4094009373)) (node (lf 1099008067021611204) (lf 9003001974662858768392) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3326229)) (node (node (lf 270353) (lf 589848) (lf 270353) (lf 270353)) (node (lf 12322920488879339945998) (lf 1044940126843371540) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 990873288056274964) (lf 7584210991) (lf 7584210991)) (lf 3359055)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 837755296490553372) (lf 2751782949) (lf 2751782949)) (node (lf 50033618231379) (lf 122609103093796) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192107241) (lf 8117450179329202356244) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033517067) (lf 107214597963800) (lf 5033517067) (lf 5033517067)) (node (lf 3154485265) (lf 12214255660) (lf 3154485265) (lf 3154485265)) (node (lf 16711950551) (lf 882810542942093372) (lf 16711950551) (lf 16711950551)) (node (lf 136905775456441) (lf 1098987168514752548) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 13087752250) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 8855401025763917086774) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 801715503818375176) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 7748524324844804292664) (lf 2056431) (lf 2056431))) (node (node (lf 86322065875085) (lf 95667175669776) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 1004384090159480844) (lf 1630403) (lf 1630403)) (node (lf 108807456308923179341512744) (lf 891789696731217932) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3244397) (lf 4630585349) (lf 4630585349)) (node (lf 12349415560) (lf 7896134290838605381660) (lf 12349415560) (lf 12349415560)) (node (lf 8929188018558074372242) (lf 122608163455014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 9003074038853966594068) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887652997285959254020) (lf 107212853280796) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 131948912115756) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 1044957722250641476) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 909834881834975270) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 16107724912) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104750433446281258) (lf 1117024657037197384) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1990885) (lf 6936741458422261956616) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 8560199085085080240196) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 10469212184) (lf 270359) (lf 270359)) (node (lf 47834058006599) (lf 1004418175020449804) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960523) (lf 9002776796880513089548) (lf 7449960523) (lf 7449960523)) (lf 3440955))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 783718698971414568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832804051) (lf 1004418177033715754) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028053) (lf 1098971775351734308) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956875) (lf 1080971124227833896) (lf 9731956875) (lf 9731956875)) (node (lf 7852236851) (lf 1008922871206674476) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057693) (lf 1004423677276291154) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 8560136020396645777450) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 1080987068958376032) (lf 14429905047) (lf 14429905047)) (node (lf 4094124077) (lf 136354475212896) (lf 4094124077) (lf 4094124077)) (node (lf 7047258149) (lf 7453367386077380771848) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 9003074066341757288518) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 117653515894808) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 860290892853379092) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630956) (lf 9002902897670079692812) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 878294295977984016) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365933) (lf 131952670539816) (lf 7315365933) (lf 7315365933)) (node (lf 134705007206549) (lf 1004423675128807474) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 891816085010481188) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956877) (lf 123156241842220) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329564) (lf 6936606350433440595976) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445872513900345131228) (lf 9002893911361545863218) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 8264898028930557345808) (lf 14698127515) (lf 14698127515)) (node (lf 12685099164) (lf 105013293342740) (lf 12685099164) (lf 12685099164)) (node (lf 7047274567) (lf 666609713080860684) (lf 7047274567) (lf 7047274567)) (lf 3473689)) (node (node (lf 15100813469) (lf 14362001432) (lf 15100813469) (lf 15100813469)) (node (lf 13893197967) (lf 1098983322371915796) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 1044916484390043668) (lf 16175194347) (lf 16175194347)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 981870486713892892) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020456222141603906) (lf 122610311200804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175177961) (lf 8707754996888236507156) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624254603) (lf 1597464) (lf 13624254603) (lf 13624254603)) (node (lf 925743) (lf 1008906378532012076) (lf 925743) (lf 925743)) (node (lf 136354475983060) (lf 1004418178241675324) (lf 136354475983060) (lf 136354475983060)) (node (lf 136905641238713) (lf 1044956066809085988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 589859) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 8043735281518988918842) (lf 8120639513) (lf 8120639513)) (node (lf 15101304993) (lf 891787497707962376) (lf 15101304993) (lf 15101304993)) (node (lf 2023647) (lf 8707746011679214305340) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638221) (lf 9150422809263519252496) (lf 103914654638221) (lf 103914654638221)) (node (lf 11953940565910847266882) (lf 860280996711710732) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136905372803301) (lf 1098955282677268492) (lf 136905372803301) (lf 136905372803301)) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 127555698237576) (lf 783718697226567720) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995625029) (lf 122609640030246) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 108856349081636) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 1080971123422527516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213631667) (lf 14227767340) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 1004413780866187334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 1098986069003108390) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848892909928580) (lf 1080977173353726030) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 131955220676686) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 8707628889501600137224) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 8560280149878373056580) (lf 17249050865) (lf 17249050865))) (node (node (lf 188431) (lf 783718697226534936) (lf 188431) (lf 188431)) (node (lf 1035945575865442498) (lf 1098983321835044876) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 8707691942095406694412) (lf 16846266603) (lf 16846266603)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 3020251149) (lf 9150368779262130241576) (lf 3020251149) (lf 3020251149)) (node (lf 121510330785989) (lf 1098983323848310826) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982863588) (lf 891810587452260388) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222795) (lf 107214597963820) (lf 11745222795) (lf 11745222795)) (node (lf 4094107685) (lf 1117010363385823276) (lf 4094107685) (lf 4094107685)) (node (lf 12839492372788973043740) (lf 1099000918718709842) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245805) (lf 8707746001783609655338) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759285257) (lf 1135043458626453624) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 8855392031758801862734) (lf 8389107771) (lf 8389107771)) (node (lf 7852564517) (lf 9002893888271801679880) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 8707854110164899299410) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627507527822) (lf 136347495268376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 891817739512496148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 9003074034455920082956) (lf 139104396091621) (lf 139104396091621)) (lf 3424585))) (node (node (node (lf 79791760605869320014209028) (lf 107212047974416) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926403915789) (lf 837765192095219756) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672326) (lf 1098983324385181746) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781943) (lf 1044938474622779428) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 138551552344108) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 138550143057966) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232471708) (lf 8707493781512778776584) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9335178535360133824700) (lf 9003056040948131495986) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111115) (lf 819734300642869264) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198940) (lf 122604673597448) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577798375) (lf 7305577262904345001996) (lf 16577798375) (lf 16577798375)) (lf 3490077)) (node (node (lf 352291) (lf 16643981336) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 105014769303588) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 7231925398996240449556) (lf 16040943823) (lf 16040943823)) (lf 3293523)))) (node (node (node (node (lf 1597579) (lf 3228003) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 1134992876326191132) (lf 2751766537) (lf 2751766537)) (node (lf 102158438020456222074355730) (lf 129757338239012) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 9002920916466635718676) (lf 1990771) (lf 1990771))) (node (node (lf 13624369291) (lf 119859854393368) (lf 13624369291) (lf 13624369291)) (node (lf 7583670313) (lf 12482723884) (lf 7583670313) (lf 7583670313)) (node (lf 1794139) (lf 1099000917242314812) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 1099005860212703268) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946361877) (lf 13826023502) (lf 1946361877) (lf 1946361877)) (node (lf 136901614297257) (lf 15033172040) (lf 136901614297257) (lf 136901614297257)) (node (lf 942183) (lf 1098953083654012936) (lf 942183) (lf 942183)) (node (lf 1827007) (lf 8707908141265799938108) (lf 1827007) (lf 1827007))) (node (node (lf 121508719730837) (lf 8855364976076177129488) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940565910645915652) (lf 860288693293219852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664621465828) (lf 1098955282677284876) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 58827026554891) (lf 927833887449907240) (lf 58827026554891) (lf 58827026554891)) (node (lf 46734814781461) (lf 134153237332006) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599349) (lf 801734195516096548) (lf 8389599349) (lf 8389599349))) (node (node (lf 85771370446980) (lf 107213658357800) (lf 85771370446980) (lf 85771370446980)) (node (lf 1089973376418857106) (lf 16107044908) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332555817045) (lf 1098987173548294214) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 1098989367538040870) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 1008923977362178134) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 136353669906516) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 7231952413996934955016) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 7748542346939895201862) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 1116985074618007576) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 105013292875796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 8560136003903971360780) (lf 16040943787) (lf 16040943787)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 9150404808059149271080) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470319253) (lf 860290894866645042) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982748884) (lf 1098976173398310948) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 13892968591) (lf 1335340) (lf 13892968591) (lf 13892968591)) (node (lf 7852204069) (lf 1080987063388209196) (lf 7852204069) (lf 7852204069)) (node (lf 139103053766869) (lf 1062977070374420584) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719085) (lf 9002920928561263624234) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598984) (lf 981863889643962384) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1024061) (lf 9298239990318203011150) (lf 1024061) (lf 1024061)) (node (lf 15638241477) (lf 9002902895471056437256) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 9003074078436385194076) (lf 3244301) (lf 3244301))) (node (node (lf 6509830173) (lf 12214255640) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 945860935041040404) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554371817700) (lf 882786895388770324) (lf 138554371817700) (lf 138554371817700)) (lf 3244363))) (node (node (node (lf 79174032212100) (lf 963877532305375248) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971407) (lf 954858784151683116) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650899) (lf 1004410481391730744) (lf 16577650899) (lf 16577650899)) (node (lf 66528440393833) (lf 945863679390810148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422724115) (lf 13087653934) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 9150666020136072118318) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778327) (lf 6272559592575707807752) (lf 778327) (lf 778327)) (node (lf 974959) (lf 7748479288848530505784) (lf 974959) (lf 974959))) (node (node (lf 51129237069837) (lf 927820693310373904) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564847) (lf 1004406080123928584) (lf 1564847) (lf 1564847)) (node (lf 1108016365787996358) (lf 8707529812508821061644) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3440927)) (node (node (lf 3020234789) (lf 1008922871206674456) (lf 3020234789) (lf 3020234789)) (node (lf 16175079569) (lf 105015708942372) (lf 16175079569) (lf 16175079569)) (node (lf 16040714415) (lf 8707664924895688933396) (lf 16040714415) (lf 16040714415)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p25581 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x223a1c74300111cfe39f80088a1f011c2368f8888ef13fc23b447989fe11e223dc4ff08f50fa628083e887a30e241e843d587120f5220ec38b083913ee27d850e8a1b13ec28643ab871a0eaa81cc1eb1fcd0ea61c683a88273141409c4e9586f63a5280fc393203d023e2d9808e9fd70e447f54ff18c6e3fc27efc3911fbd3eb61c28fac9f83016c7e04fe387223f8a7e6c3871f993e861bf8fa0a06f01147c14f8b8abe3e2a7bfc4e31efd3e460238f9085070dfc14143f78a120fda124c1fb049109360fd824c849707ec12544b38a0a12ca1d2c38d07490e8e1c683a287c30e441f043db87220f6a1ecc39107b13dee0fe8f7a85f30df417c42fd86fa0bf217fc37d05fd10ae1c9842a86930dec1a4434386f60d0a127c1fb049d0ae60fe82b8857b07f415e4433872610ca216c39308590ef61c783bc8913141c24442fb86fa0bea160c1fd05810aee0fe82ba857f07f415f425183f609421dfc38f077d0eee1c783ba876f0e3c1db43b9871e0ee21eec39107b90f7e1c883de88630e4c21844bb8a0a12ea25bc505096d12d628284b48973141425c4f6f87223dba80bc393202d40260fd90089f9f07f47e74fb786fa3eda7c6c0451f191f8e02387e2a06b056c819c8130edb212c3b6407d8502036c069807c8efb1df40dc503180720e72401c81910051e9642587a4a05f17d430e502d82da068a815c46502650eae2b183aaa05317542eb8544a04b036c06b8024873b0e141ce4fe789f61ccc2874a5f8e6613340908a5f1fce409218cc3930631409e1bf80d31f4140960ee835102c6062a740c4411e6139fe0bb80cf03ad1de63df87789bcb379473f8ddf08763a02288c4fb0a210ea602083a8a04717c42f78544a043204c424c84b1091297e27d81df099a143a18dc31b13730c7418689b893c738a479c843f1eb110be382870d0ddd0c6631b842e86130c6418449bf97e2335c21f8cb4885f0464217434586f60d123cec7b30f390c6618c830b14bd0c264f18309137d407e0878430a03b004c00c807ca037141c2818496a0330b04012824502ea0d1a80bc5050a0e10aa74ac6b50689379674a8de5086e379a74ac445087e3a527eac7371fa940561c9842ea02720a43acc80d0eb140461c785790775403e294820b0ea2208a1a3c37b068d40361bd86b5068d402e0b681a8a0131714050824ea00f1c8c31f86d2850f0dfc1434dad84de09546d650058a9a1642801c5fd0bf215121ccc3850731090e0fb808904851e661328798a0030f1c2a6839c9fff00d47fe408f83ee023c1214ffd8aa20e7a3ccc5510b5a0e140fb8089006a090c3cc839e8f9320343e44ffb8d320ca27fcc5610dd2195a32cc6eb08c619626b0c7cb0ecf1ecc3b34d539ac2359c21e8d529fef1c9c1c14ff58fea1e127f9cfe50e6a1c8234ec38f0a12141c1df468f8d1e1a7439042898512026c06f83dc8483023c12045cb957a172c5a84ff1823210ca3aac7550f853fbe017839a9fdb0e3c02e80df077d3fae04b83da9fd3141c0a6802502d2075a7f3c8110eeb216c3ba4fe58d621abc2a240c19422130c55d40bd817a00340604fe3812e0f727f0c6b309c61bd27efc09707bd3f763dd88179032205a7edc0431f2a00927ecc6ad02ce0cc27ebc37b0d7a3f562f787209fa714141bd86bf0e413f4632786f29f9f18dc08c82bc835b189c2a2866b0cb506ae0d581bb03593efe2948fbf0ba53f362b980550769215603987870eab21543aa4fcb8d6a1c827e4c7370ddd3f1e3fe88630ed13f1611182009f87088412982009f8314c429583ba9f7f20b4429881c9f7b0cec0eb4fbb8ba63ee63e2882f908a20ba7dac19701e602da3cccfb50f313ede33c814f05f51f763ee8fb590a61f027d9c60308093ec60c180ae874f007c00683a69f5f03d403f4fad8aaa00e4224839e9f57060c0584fa9827e198c7d3c15f0d0e3e963b88819109d3e8e23581329f4317d414341398d6612da099c139001e04ca7cfcf9f04d609a467b4f9f99d609c468e4085812a02da041c0850016020a7cec59f0d371a3434d87209f2f0e447cb4f9b9f2a04ba7ccc5ab0ba53e5e2e280a107b93e56085810903ad3e4e2af85631d391e3e7c9878e850b0dfc14246f98a1217fc1fb46f78dee1c0c37c4f7383fa3dca3cbc14d03ad1d463a887968fa320343e847cd90a61f723a0c7410f993e4e42988248fc70e343f147f590a61e623a4c7490fe9209e2b783b28e8b1d1441347cf8e8a1f3a7c8c38d08d20e927c7c5d30fba214c416479190aa1e423f1c5650fc53e361c6855f074d1f8e23883a885030dfc140474d8e9a1f8a7c5c4691f130e341d44f879b1a157c6c94f8590a61e3a7c1c38d074d17860878455026d05360a4814d004917762f0852d0bb93e060a5814700493dfe359816f096d3df63d5886310ad3dee08682bc8cbf01e403d80248cb3197c29786589ef30c54181831313c53dde135826904a636b27bacea104e2365a7b9c10d0c5a0af27b8c1bd038a06a27b7c16b02de0f7a7b5c1bf038e06a2100c1f304013ba67288ee91ed639ec1628eec9ca3394416d82c305ae397a7b6c927081e24927b5c2c905be394a7b3cf67120a0a544414ee99ed6394677482cf05ca3942774ce6b05963ba27b5ce611dce0b4c7824f6986260c544524f67852e0aac43a4f65808604da7b1c1eb0705) (q (ReplayFast.packedGroup 6 0x32b42ac8c18a2a70a5451b5151827e435c8a7cfa502b54536301858ea2970df4190514986fa0c923a5c0890e95451e315810f08be40528a2c089014d450e0058017026945061698c62a27f0dec1be8cb3222e318a89ec09504a144ee04480aaa27308043c587c9073544de2b783c50f0e1d1489ac6070b1d44ce0058f82a263003c7c447cf8f9e1d0a7d9c3e301c63eca3a5c74b0f1544be2dc8fdea25b0fac7cb512b80b60ef2894c5650745449e2898494a24b0dec1be9123823218dc16051218abe44127c5c0471f15447e1bd837f221544761858a9a97e70dec1bf9064977f2efc5f9511b83360dba88cc5490c0e174288bc62d0575445604480ae987f144c27b4c2b803604d2613c75f0f112efe5df8c27058a30ac169910f187d444e31591118aba196a887c37d0d320c92886c19d1ec9442e04a824885670acc40e5109878215bc80251078af20ef21d4c56508ce0ea25dfc37b06fa0aec852862d177e0ba461f510580823e0a881c6e906e14406315901ea1ff0d7c7fb50fd8d52207a87dc7a30f6910a629b83bb085143e60fd8282885310a424446358e76167430e46318c6a18c287bc513080543d63258653200541ae066906aa1e7198c09f847a8733013c01780750eaa0e627e1c7251f8543c606780d1004943be33b82fea1db04fc3318478a1d7431c05f50e98ab20e72873d0e70452087c73350e79a8a088468850e58a220bcc3d4881a9fb702540fd8fda822f0c3c08b42f3861e04f433282f2a1c709c41358d92a1c309c41358d88a1bf36dc1348e68a1bb3a741348dd28b97172c5a650db8982133c50b50d9829e122286bc6630d05435609e813f1529045e09e90cc8227045c08981d6a1a7010404050d184e23a62867c00d002a0202866c72b20af079482b50cb8016005405f50c983c60d7c39383130705431e1bd816d03ad43160b68346a0eb01ac83a509b828a426a861c095218316ec126500d86da403274ac16d1d2942fe316865a8b4f13a40f7900a8b4b169429585a6a17b0ef41fb47a7828a199c0dc87a705e13eae7d58510a177013c10550b9880a42762ff909ca16f3f4420250b58b86093a859c03f00fd42c614082451f0142be02c807ea15b0ad481250ab8fd62052854c16902560692853c2b11fb1429608682b89f8713ec7e186d2a1470bc43d48700a14310cc2395073827e01ac1d780c702be1da43f387fd20e60fa236ac7250da9427e8128286896b0e4c1c884b4a13b037c143509b8cce0bc281fc017025d1dae3b581888fd340fc3f447ef8efe1fba84cc76d0ef51de63bc86d2a12f010c05b50958f561d3c198813b055e0bea849c28305021c548495067a0ce0f52849c1cd05f93f4606f8fd0a1231d8c3e5508f8e961e6a846c7450f85422e0318581046d422638986f4a10f01141d550859f2a04d2834c37b20d1420e01f80590049420602083a488e311c47c4507f821a04d283ec52d0a76196a83dc7770f7541e60b4816b0cbd0cce0b18332a0ef05a40b5802486670d641995075827a057a839c6ff08f540360b6900ca06714448198160a0e31c1438686f4a0df11ac09a506d8ce21c82835c5ed07cd41a635c83450c6318c439050678e9a1e02199c6a9066541962dd824aa0c721043db5061847a0cca82fc7b310454176410903f8ffe11ea0dac0c3036a40fa82dc8170a1941660f4806b20af1444819815ea0ab01141d2505385020a1c2fc824ea0a30e0c7fe815ea09f03341f446bf8d7e12ea42fc14508f51de63bc885ea09b059c3568332a09704ec0eb50498ac60e8a823c13f02bd41163b68160a08705bc25c50418242062a81fc33304760a1281ec7bb102e144281dc0d3050940662ae85a2a00317941d783e88ed71dd43b54ffd8ee21eea7f7c3af07913f562fa82849fa317fc14246d589f61b547e1c84110213ed63ce87829f571d3c407405980ae01640eb4e7f8e961e026d6c1b9104521ae67d84411a3d21a62fa828290cf0464432c637057d218e3b6815e90b707f480c428987220a2242cc26d1b59214e0188faa9097141473f4845805e400218dc6b11fa90c2618d830890770e147fe4827870a3fba120c5b3048120661c38826901b00f47da47ed8e6a3f423dfc54f1f850f5e1c483d6876b0e1c1da420b83ea082a103c1f5040d08260fa8208840b07d410243d387120f4a1cdc38507350e5e1c28396873f0e141cf441b8716106a1d9c3870765105e1c58416883f0e2c20f4419871610621f3c50107cd1dfe3df877e8f7b1efc3de47a98f7e1ea23b9c7bf0ee506e640c81b88eef20643bb47b390321fb23b8c8190ee100263d980088f1b1ecc3c647638f661d8a3adc7b30eb51d2e406874a901720344054761901a1d823fbc80d0fed20e641d88388fd720ec3f547d990761f623fdc84b0ff51e8642587a08fff212c3ff47d790961f5a420c85b10b11eb642d87ac903f218c40f474f90c61d3a3fec8630ff91f9e43187e68f57218c3d547a390c61e8a41ac8351081202641a88088fbf21143ef479f908a1e7a3afc8450ebd2076429881c8e7f214c39f47f190a61fc2380c86b0e0121864328700904721a4380482190ce1c0240fc8610e0114a640f8528903b20742944783904614a23c0c8210a5106e63c081b88eff1e0c0dc477b8efe06e23a7c77b037100263a780088e971d2c00447478e8e) (ReplayFast.packedGroup 6 0xf1472b83bb17960f8c72c8c0d811616ac1e94bfb883611d41de8beb1cad1fde16a8e5c8f370ba46068621020214bc29685470a560b9c15f821b17d60e2c5fd879b0fee106c20e8475093e0ef41ef8c10981b14ac2a382e90c420404297852d07160b9c15e82bf181a1fe420d841d08ea127c1de83df17d630461958e6f1d1a3a2419a8e371c8e24842b88265011d3036177879d0ea22fbc5fdc32b1c76090c71a83351c61090e2d6826504852fae1e28b1a8f2318841c58beb0f212fbe2b890ba97d70ba417382bd057e36546c582ef066a360c6c281f50ae2086c02785ad201d1e4616a82e91b0d000e2978547004e003c0018d9719f21e445efc2d11b652eee2b783c50b211e466cb8dd70e87088c17182bd057e370c17783351b3e36bc2b8804f04be082c5dd8200800704042978027001e0e2c0018ea11ada07cc11182d11df20b8c15e82bf1e460bbc19a8ec31dca15c4027808904161e443a140038a5e151c013800f0006347c20cc27705a20b8c69e8d4b057e34b4195833504262f7c69c400981161cfc05580671635000e297852d0a8e14ac013800b000604041c58b1b12420f1474783bb07d60f8c749808b0b560f4c3f28009009e38f2001c101004e003400581f304ee088c10087850f9a1fc416882e317d6000c02780511d7a0eec1de83e308ea106c20c8525093e0f7c1e98ebe97d71fc47c28741004e003c006800b07161cfc044808b17d60af415f82ef16360f145f783bd08ea106c20c851f093e082c1ef8ebe97df3b7419a8f1c97d700340058ef307be0f7424f83e3083211d41de8ef110330f1440c4be78a5e151c013800f07162f8c0808be70e973d8474f8dd51ad609dc0f98027001e0b441718ef71e420afc76083350422013c771874b04012f9e013800f17ce0ba474e4be78a5e2f9c1748f8697cf04041c582e91a360b541738e5b1cee0afc19583351c72392c0fa804f0b5a0994044908f04852f8e7158e2d1bd234146be827705a60b946fe8e07057e0cac19a8def1be208445efc5ad04023fd41214bcf8cf243625e5c52d0a560fac1dd801507b92f1e04585ab1f1e0f4a2d3c36d0b4d2f0e00d80be97771e443c34bb78e5a0e0c5cdc2510d052e36423868686e70dec88140e7847a039c1b98c6305a22f4a418c01b01750dce418823d01ce0dcc5cd82d117192e4634c865886e72e445db8bc7088a1124636837318ed2ede5c882d1176e2f8c169837317dd2ede2218bef221e0b145e54b91a23e2e445e1911f05a2310a5c8cbb717222f1c1748c76976f2e4416982d117dd2e462ac803b06f62e445e3839f0f961e345db825f06e21ba45f54b9197220b441bd910318e92b363748acc96e7041c5b94bb78ab200ec5df837d04020b14106821317960c8c34b8be69723097c168855900762efc1be839f0f961e3410082dd041a084c62d83230d2e31c21b9c37b03421bac1b94b738c4a1072418c23d01ce20c462f82d1179d2c5e2b0865c906308f4073883095f3447c6244acd8ac216e42ef429985320822418c2cb05c62f1a2f0c6a10b3d09463de8850847b039c11e825118062ffc5fd82cf0bc109460738bfb180e08f45ff8b9106f60dc41b7819b03422eec1288c1d0dd22b32128c03904a21c4c38585c90aa21bbc1cf87c910612b3616a8c20906320c41bd911f06e22fdc36086e9183a15442d682590ba51c7e3e3839e84a31c7c608843506f6094460a81a106e61bac61084491776043c7b2471f887a17868878c2084a311145dd80430336178211ecbfb172208f45dd837b0586446c601423d858e2fea073c0e7172244941bd837d06fe0ae485282bb003614ec316825117ee2dcc1b88c11180e2eec21f871306f61c7c385837f06de06847bf8c1508e61bbc8978c0d09422c5c57c823d15992dce6108bbb05ce300a3d3cf850411039e15780e70ab2155c89f40e798ae44f48b980e7176e45cc89e8c5701ce0ba45c640e781ce1e9c174917519c11e9e5b982e90d421e9a5b9d14905d21e9a5b7c01501751e9e1bd837d05ba322a120c39f1f721742073c37b06fa2f9c15d912517be445c5e5917517de188421e82af0d4214ec7d78bc30a5e14dc5e58b6f00762efc0fa820f04fa094c10087850f121fd47c287f10f3e09045ed8fdf0b3e168c24f8603045a107420b82ad16e6001408281e701ce1e9c102511786f60df488b830122ca2fba5dbd175176d322e88b8c8aa2b7156c8ad517586f60df488b513d86f60df48524faf86f60dfc89e4c5786f60df48529173224a0dec1be8c5717be2e347d7843d22e93ebe1c28bbf0ae2084c1be8faf16e6013c1e388450f821f0c7c2874504164014183867d064a2f2a8bad11717dd3ebe1bd837d0572005c66ac03d1f5d315e8b9803b177e15c4892837b06fa0dfc17482b9057603f400d861f0a7618b41288bb718ae335421f87bf070a2efc0fa87850fe2207420e85ad0b66127c672912f199545ce157837b06fa429489f917185d22f4a8b7c277040145b625083d4a2d702bc2648f98a2d315bc2c7516788ce3e228b2c2df05d22f2a8b1c6c91f3145860cd80bea2bf1a542cf515d8a26069a3aac02f073a1d54039515b8c2e167a8acc4532029023e2d98fb5011d08ae115802f0f961f0c3ad874500ea0c3c80251578a6a177a8aac02f0eb61f2c1cd4c199832153c2a68c069833))) (q (q (ReplayFast.packedGroup 6 0xf5e045916c87a7149420e400380060e8a1dac6b309650e862508b38855b16ec2ef40678b76176a032c5b907b900262e283de800701140208047004e003c006800b072a151c29785650ac60e842af8003001211041da80651ada21ac20c8cf880cb002c006800f004e002422083b500ca375c22085470876365c296852b0a5e019c31287431b65019e6e8822300ce08043c287410f161d642e98dcf077a11d43f88101083e127c1688db3055a0b8c6e142ad8a261f7a033c25f04ea36bc6e1824f066a2f7a032c00b001a003c0138009087611041da80651d423a6c7ba852d0a8e019c74983dd07c608a42a38bcb0a263a3c2b783c500a230543e987410eb62094039858f01c60ab2033c5ab00ce1d743b187cd106630342e883e30333180c053c5130801019e04583b1015e038c0be90f70a2613dc1f186c1178d0196005800d001e009c0048441076a14b42a3852b044606640328f5307ba0f8c03382010f0a1d0460a83eb1e9d019e006827304ba3c8c772824f066a0b4477c406584d2022c220843b1ebe088c0f98101004e002c1c582010f0a1e2c3e687f10e7e1d643b080511e9e0eec1de84750906019403380eb00ed019e1f180511e9e022c6728ce700ce029c28983f102fa13bc27b849f082614941eb4065824201940534199801600340078027001211041da82230a8e09dc10087850f161e243a087f10eb21d843cf882f03310ab6301840a8333110421d852d0a8e14ac15683dd07c6305429683dd07be03ac282854717960fbc1f68cbf1e92181c28984ab0332102c07d81ed092a134c23a83d2855b0ab47a880eb07610ab62e980eb0a260ec47a083bb077a0fc423a84830c0e0ec46658ccd055a09ec1e9817d014e02241268ede87a713dc27786c1082614942e743b5820214bc2a3838b0e950ec604580aa801314bc2a3800917c5066624e84d30e761c82004c38b076214bc29685470a5600241da83d3033237b470f822304ee0f7410083e30f0a1d0460a83eb1c31066629685470a5606646f183dd045210e46f383f307c620943a08c1507d637821f9c5471796144c6f0858517750666111827704021e143c587890f0e1d6441787450b0610e470d87410a26174c70983bb077a0fcc24286070331104e24f86b3083e1c8400384128333386c20681990cda173c36084ed09ee05bc25d41999c3606642e7866d8a3a16142c6419997b62f7436086cb09da13dc70284ad0332075a2e9c3c500a2305403983e301c643da2c1c3df07ba088c13b82010f0a1d041f18c15093e1fc421c86210b06107c23a83bd224e38522c1c22304ee08043c2874107c63054282878b0ec210e400383eb1c2a2f5c25583ed0a2603ac209872109a7127433684948827029c0be84f70e6a12721e9ce2f1bd6387426983dd0f0a0f8c3a08c1507d6385a1dac3b51c5e37ac1e985b31be6104c6f58e2f05ca0afc19a8e0887a7134c3c287cd03e61884045838b103a15bc70b83bb07c60f4a269c2230b06104e1698dfe876b134c6f684391bce0ed43f287cd0ec620b42d5808b04e2174c05786c102fa30fa1dac5ab01160e2c60683d507c6103c20983bb1bc215bc1e28051076a245c3e744d38b56022c111827704021e143c587890f9a1d844178c0d01563ecc2e840098a5e151c2958d7f1ade360411184d308721e143c48d7b105e002489b8d76801309ac1dd83bd08ea121400483eb1af1161633e849c80130f8c3f887cd0c4216ac004849f07ae001c20f4009971e0fcc28984ed09de1b042e78603081607b416990c7057e35ca001c52d0a8e14ac013800f001a002c1c58be700061e440048d7f1ade36040f9862109a61e143a087cd0fe216146bc85ab103a15bc6bb83bb077a0f8c23a841b000e0f4a2c2c3df07ba127c1f18417182a11d41de8d7689a7088c297854705ca0b4c1008d751ae6097c2698d70801314bc29685470a5600247178deb0b0a2fac70b4585844618841dd83bd07c611d41698dff0b0616143c28e1d0fe21e6c1ef45858116088c2c187850f9a0f4424f84a11c4e144c3ef82e51c11160e100827304ba38246f984d3866a0afa004c52d0a8e14ac1c580091bda18845f58de107760ef45e583e308ea378c2d58c0d163624843f0874d106a1d243c084170b0a127c2508645167e379c360848f09d90026111827704021e143a084d30012387c1ee83eb07c6305470c4009844609dc1008789105e1e2c3b087850f9a07cc1c5808b0b5600242c1841507a9134e111827704021e24417878503e60e2c31084d30b062fac3ce45838b5620742e8858316351e76310822304ee08043c587610f0a1fc470983bd08ea106c003879c8fbf13b4277836d057d1e7607580aa89a71884111827704021e2c40587850fe21d041ef83dd093e0f8c20e8417000a11d41de8819092a142c2898e150d92134a3cdc49f082d1e461c583b19a0e33ec6848ce90c4207cc297854705a60b946808d03057e0cac19a8cfd19fe15c42d68fb50485000e297852d0a8e14ac013800f001a002c08080030c421e441748d1d19d60b9c68983b10ff21e7416a8d0f057e0cac19a82431a190ec61c5841b083a11d424f83bd07be345c68c856f011616ac58d8921076239fa3c8c52f0a8e1e443cd82e90c4204043fb82d50a562fec3f987df182130562b783c500a20eca608c52b1636) (ReplayFast.packedGroup 6 0x2ecc18c82430306118c66c480b831a2ecc5d58caf006a060c88a825d18350c161329115212220ea0c6c31904861414284845308c6334466c818d10860c120c6c243063211ac5f4818d0a06141c24d8699190e055c66a8b88860b090c18c846b17d20634281850717c6126c34c8c8702ae2e2440581d10e2e1414284805b197a0bf41d7830516152f8e18c824308c633642298cd117c6331c5efc4a117bd2f8e28285091fd52f7e2828b1c97b714142848b32901714142848bdb10152086424882097b7090c18c846319b2114c66885070a0a12845a14bab8632119c12147578eae01ca5b1c7f5198d1fe607a84028487090c65787df8e361c24281850908061f7c20047478e921d1a3f9c4610929115e283850508ae10b480b80170a6e1a723e9c4350633140c28384948487338c12184350631090e121803b1835090e671824305d2306a209d0210d0d090e3e98be919c6090c209863f0fe6336425087f9198d1fce671902b033e326c1728c1a8fa7338c1218621082615541cf87c7106a19143e98be90d823364281850508ca13b23e9c4a10d921f4c663424399c6141c28282428827338c28385050826090e66883931fe231cc5b882428ef71ffc3bd441399c615541cf87c7106a1f043f88621082e10740808be9082633645b187f30c8a19f45944b638e121c5c18086a31653119480d47f399b22fa40c685030a0a1fcc2328b628fe704fc0f28725206a13ea209c18d19c615541cf87c70c421f043f88417083a04045f480fd027e20245948063007e1fcc097817d08252ca65c48555073e1f043f88621083a040407e818d082e04fc3e388090fe62eac3628be9031a140c28385050a122f5c26a8b2902fa0f0c0978cbd00160ee25ebc1e5178f056c3b68bbb902614425d5c8350aaa140c2838b9d8e8619125b8c4550f352cfe02d869c8633112421e831917d1114622885050a0e10b480b852f22612c6e34c901a940b141c2848584940314ac8ab49fd8ac640da3fbc4630fed27e637385030a0a11bc276450f8ac6143a4f7c0a513cb140c0e181cb0a0a13bc2e881a2924309a460d48198a0e141428483db07b2006c29d84328fef140c28284ec8feb141428480a10b8a0f823f2c6eb09e11f4e2f58cde86331e6c668424385aa2fa20c6c18d0d821fdc281850509da13cc0be843508ca1184227846317d232bc6688ce300723eb408087e4831b0c6440c87f70e221c244fc818d08c61bc20c6c50313e61fdc18c89f909d626bc0ef850513e2059421a881919be12f41a586eb19c611942308fe717d232bc4078811007220ec3d5877505aa1f040c68c731fb21fd44f28243066a314a18cc7d30a0e14144f889ed081e334480b83190f3618ac6398be905aa338a065c5050a120f6c1ec800d0a5a3e22064c0c901961cfa435c8490d0d206640c87f70a0a21ac50286e719c63e442328caf0f3627f421e8cd090d720643fb84650fa61e6c4f6840f19a120664fc8be90fee1b9c3768ce305ce326a3fbc81918361d2c3fb48438942202e7f58cc68fef33644218be916360b4463989ff19a210ec435880b06da18b415d87f713de248418f8a0093df27bc58dc84316362fa2405c84317d2202c58dc2e919c5202e4218be919b20b4463989ff19a210ec4f785030a0a202a4ffc5070a0a18924f7c64f122d274619a836e9087210c66c85030a0a26bc4f989bd898627c2432c2ff0649210e60d884318e621ac0cd8bb319b2140c28282d319c61ba44328cdf04ee274c25f89d090cb066c5d986e919be09dc23589cc908721ac0cd8bb306da1b0466c810d057e219430f862d19a2338c21c8c1b0aae00cc48b867d0c8a210c3e4839f195e26c60238469026924864de81ff1399245e2818507093521ae38887090386072c64d86f310d6245c0d4804318360b2c639810d20dd245e43587110e123e8c379486b993633640e181cb17d2069c0c289ae8fef1fdc67187f3190d206666c8503103227cc419c4c113f1206628289f0901727f44ff84c313611fde6438cd90a0614143fb880b18360b5c16e82c519362fa4639819b0c5a04345d982bf066a314c12e89d313a213044ec480b9836202c64347f7990e1fdc60d880b85ba3e8c5f447f7990e1fdc64d82d718351fde6438cd90a0614143748cdf10161fdc0cd8bb3183609dc4e989d1097e2732405c36d190e074438b864f0c963de43fb82fb02560afa3fbc7f717d11fe628285091fd60f647cb83db0bd62ecc2d4853518a6005466f869d04ca32f41c385511f763ffa3fbc2dd18351fce16f8c1a8fcb358409447df8c3a07540e18563220a40dc07d47578ebe1d5a3e9c50713dd1f3e1dc83b7001614ac7c1479f85a22e723cec67d092d1e6e28385050f0d160e2c18bb28f2318ac80b4787821e10b2312c3931fe1160e2c182211725173e376819f09e10a662c7829900e5160e2e786250a9a0e6c3e187450b061d2e28185070e8719f424d466d88ca1742312c03b172517ae28285090ba716e41ec45d18a06141437684ec8b9f141c28483c707822dc45d5858580b60ee22c1c54d0a0e14248848bab172a15c42c883c70772016c5b844f7957a130455d42418b56154412044d78e6e3f2a255c51901f2102224fd08d0b1d107e0899158883308a489a441389ae1354362905687e7015410443e38412082c2f586652145)) (q (ReplayFast.packedGroup 6 0xf8a072cbc103ea022c1c4818d0206140c282845717c2118427685d10dd62fb45f885490b5618848334049831a2f645e0808b0206140c27c8505140a2dd401480e517aa0f1c029854d07362fc43e084630f9a13c41ea86e700910396281850508c213ba029c54b009e086c014808b078e0e6c3e087c31f0a1f343a2820b04120f541e885910b1e199406685e70b621a0482f83e8800b063422e800517ca2f740728bf117ca2f5405281c303960694029810517e22f945ea84430a0a10342398b38820b141c2828be107263fc4074cbc905a62ef2029c1030886152c01a839f0f8e20d43e087410712141c27c8505094212945f083931fe22f240fc862301d219fc340881d0b5e0f3c4118803020a11dc23c83c100a60eca082c5030a0e14245ac84c3145d040e2b88bc081d3188c32286c10d9a0de45e840e58a0e1414284845117c212840578bd916862ccc1d78b1c815f141c28487ce809316ac5f64005800a001e2348318800b2b6c22e818d16e201241c2854d006a00140038cc3199a10dc310839f0f82023c40e81f3181d023e2b88c34800f00d40c6854d070a2dc427c808b01ca335c0578443078e211404787c10f961f0c7c287cd0ec61d141ea80e9000e30dc2b8804f17de08241cc85910b1e19942f3813d0d02129a072c035086e0f5c3ee839e815f06342a68b710a06141c66b8b85088628141cf8cb90f861d1424d867d186e0864884400595b611740248035031a15341c28b710a3a00146618cd7011616bc2d88443073e1f043e58763015e2e145028cb901ca015461b40e596e2330c04585270e7e03f43618c12815f2dc40758443011e00d42a6839f0f961d8c07483c70f861d1427c80a902fe304c11186c50eaa19fc340804d1b59023e1e3854d009603943aa80078446304a002c52515b611740248035031a153427c8437073e1f043e587f10ec6023c66680af17060f1c0a1841d000e0014081810517b617a4074818101ca1d541118c0e83031fbc1f340e9806a060407480a882870f1c01a854d086e0e7c3e187450f823e1428e84f90d56128c61a804f04362fbc10483990b221d542c786650bce04f434080e501d236b2057c45d011e333456d8049006a06342a68437073e1f1c41a85250a06141c0578a05196e0f040a184c11739050e2818b1e815f00d42a68437073e1f2c3b187c10fe2107400380fd007e02bc607408f95b611740248035031a153421b839f0f821fc47c285250a3a02940e181cb011616cc2508b73082e107400280fd0286316463c8c23011e2e2c01f812f188206a4109820b066a0bbc15c408f8f861d143e5875b006a15341e382230d8a163c04780750e520c5c8a841438a4a117456d8049086e00d40c6854d073e1f043f884a1083a03f40458b730b661f0c3a287c7106a1f2c3b185a90a3a050c361874b0c8a1b343628b7d16fe2dec0578335001a093a362c54d078e088c2c846c3811600fc05744d58ffa11ea057c12f02fa09a405741438a4a117456d8049086e00d40c6854d073e1f043f884a1083a041420b814301fa1f3404583d10f8e202441a87cb0ec613e4361803f0e961914362812f02fa02a426a80c703d23eaa361c45d15b601240c684a10a0a2ddc1e38b1c8093140c2838ca50e8601222b5c5711861023e0c080e90eae02a2024ccb516e232a421c8621031a152c27c8049011e319460481f30ad614742d485b318961b0c41f874504421642361c71b03aa19143668c91066a0a1c125456b88721284310854b07120f5c3f0874d106a1d243c08645082e10742b5856d0ade1b0c362814320b9023e1698c08809332d45b88ca9087218840c6854b01161c2438b89170d46012465083c50ade2e0461881f500aa023c6328bab0e8d023e61881f5007e022c05281c303960434097817d0352023c15c8a45175700cc604408f8712023a522c2ef063e020c0718c090152084c3ae8f850415023e19583351896302412e808e80932dc465484a10116029428381c30396141428483b7077230c429b800b0092005c02d81f5170200a410d874718ca0afc7bd812f063e06a419a8a4518120974625474787122dcc0838746894f129c2528dac97132dc46674adb88ba0c640c68cdd15b611a4655854b086a0e7c3e187450f961d8c48b867d198a022c50b85030a12100c20080e30c0602ac2c681ff182d2c2e28185090eaa163c56ec0e30c06101a56dc03508d232aa1d5c0470755285e2b88c3888bb117418c480b8a06141426384cd16911176052818d0386072c21a846b17ca2f740d2808b10162fb45c48a1708ba2f542a68035073e1f043e58763015e061c5858bd0942f2f9405281c3039606945f084a10a06141450b8adb030e436c5e886e915b92e26235826917792dce2508b7296171ba43f887cd086a0ddc2298be109420f5c5b985b317920cd45e2480b811610d40c685490b562c2c5f0845d17aa00d41cf87c10f961f143e68763105e0f545b1880a961716ac0c683d70f9a20b45858b6384ee2ef2585c5ab223124863168843821a0afa405c08b22d5090e37482ac831b06345d989210632090c5858843175632bc60d8559031a2ecc01a8319086a2d8c405839e96c70c642318242901706345c48cd917d22eac6578bb3006a1f2c3b1880b015e314c0458b6297130c642358242961711ac5f44843831a) (ReplayFast.packedGroup 6 0xec5fa404b97ea0c6403b8c4100962de42c0808d078e023a046c0771882012c5bc80070b02023461e82d305d2082c614408f986211a417480e4811b00b42a7841904d620ac3c6814080ef1604046800501ca2e54235845d00ee30b2046c2dd0a3a30b203bc04305ae0b146178c290336043409b40758772002c7c4404d8336425a025ca051865012621f839e800f15a42b8856f000e2de459f8c32800f15bc2b885690b02001c620804b000a03945ca804900860b4c1728c29021a04bc0cd84511925012e2b880070a4a3102003c4a70ade15c4003856b078e00bc2b6851b0a3e148429184f908ba040c03a843508c6114c1ce8a17186e1f0408087f10836107425084a3011e1fd4026815502a611ec402877f00961cfc0468c24809b15c42b7807508a630dc2318a170a3e10d4253845d02060404003856b078e00bc28d839d0f821fc420e84a308361f2c3ad87670d3215b428184f90252130c0268587140d01d658d84a6809b01dc03a81db009a012c293c77b08f5129e2b881d10e2e160461685271882129c07280490a530b1417e8f731851129e2b885291859001e2b8856908b6001c61685271882119c253852985ba0122253c56f0ae2160400280e5172a012416282d718ce129c649452785be0122003c581000e15a422d856f0ae2149462084670d32159432d862d18ce0b44024452585d20122003c00701c9147634c891689e70674277445b8a0e14241db445180861a74617801522c10e5e7c28752841713cc072810d08b60e5c105845088b70394002858313622ea2228c10d0e221c240e58043025e06740cd83470de60afc1f3c53b0a5e177a105c0e5021a00140e181cb0b76430c125824d07ce0cd4006820a87ab066c097439781ca00140c6850508b611446098b93225e1f8c4fc8c0f1812305c2a68437072e1f043f88b7317fa248427987110396430c1a386e907a9143e04a824c89e71c6c0ea828688a3039422884f313f2117464282c505ae31bc64c810d033611ac7b244f381ca00141f38bb088a306342a780e5000a14142288457225e13cc5ef808f194a00ec21b839d0f821f2c7c2878d0a3a30d464a821305960804634825b1ee6313417785bb012a143c126451d8a0a44bc2b086e90f7e0ab4626450f84f6081a279c45b08d6117464182c505ae31ac64b84a7821a066c7b2445d8d32117223bc477058a0b5c630447798f60b2c62e43a1886e0e8222ec5030a0e11ac249445b88be1e6a22bc583175111463f180e5800a06345c78bbd08ae2fb407284510a9e039422d8bd500760e6c3e187450f961e342b0845d0f7e2f1222dc467210d039607289fd17a911465f884510a0a00145c7845717da44bc5ee8389031a2ef42a781f302061f7c5ea803b08ee14b429784a7073a1f0422d881c894f10d421e901717c111de5de803b17e211442a7839b0a0a44bc5ee83890a9e07cc08187c10f8620743a285b3178a11762a781030b7608848a685da88b716cc5e28095049e0b4c172845b1791115e0028b8f0a0a142422e818d08ae03943ef8bd488af2ef40f984a708ae2fc4228818d0206153c1c487810f921f7c5ea845980760e6a22bc005171e063422b80e508ee15945ea4457831a2ef42a784590aca115c5ea44a78b5616b45ee87f5178911de072847688b32ef40028b8f031a116423bcbd5008a459a22ecfeb17b9116e19a8bd088b3153c22bc03b07361f2c3c6822104d60802228c5070a0a18843118be10c4a2f2220bc19d082b140c282846509dd10460cf8132880f2e643fa8bac87cf160c2878ba887c711ac18c43d583360de21e8c313079f056c1d9cffd07050e6666484a119a508ae2298790844711643c841f7806a0e142d6826503ee14a440e8fbf0ebe1f0488a84d11ffd039607283c117b1082e0d4812e83f309dc12e8c54800b00142f5871b0e12140c284861d080100a628185050b9d0016002802908ca0c620c0c19f09dd05fe1e38826828715c4027821b041105062a78fc4820f067c281850508de1f92054c5bb049d014e22d879a809315c45fa4029800a2f7401487df17aa00d40c6854d07820e6c3e2882f0f961d8c04580a50a061414284804909de13b44f2817d0d822fb405485ab15ba1732024c7df17aa00d40c6854d07820e6c3e187450f8e20d43e587630116040c28185050a1210d4231844f17e22f84310874b0b16191430186c1080e13cc071817d015100a65ee8005031a2f64024805317aa00a45f68563020b141c2849133077100a65e08a0516ea013c10d802908ae2f840fa808b0712040c2a485ab020a1e148b78bbc820b1cfc20a881c80a700145ee804917b22f040fa8389031a040c2a6803501ca04141cd87c913de2fb42d587810c3e405c5f0841100a504160c68bd901ca00d42a68bc1020610d41cf87c30e8a08645028b75009e2c2a029cbdd00a60632072c5070a120f1c1dc805b16e9014e01a860716c60902024cbd9011612f4052818d0a06070c0e58505009205f40d1834b01ca2f542a6803500a610d4275839f16922d2c3e087cb0f9a1d8c1ea80a90b5616c40f486d480a72f640e181cb014a01240d180e517aa06340298a0516e9014e01a854d178207d40458389020613e410d804f078e014c1cd8bf10f821f0c3c88f850f9a1cfc3a28be104160f540a081070b22163c11585b10e52)))) (q (q (ReplayFast.packedGroup 6 0xe04733855d0de21d1c735427f8e0e1c3c73b855d0de22b9c13f8a490b361f4c572427f86223982103c707015a1c3c103827f0aba1bc41d88ac28827104c288475f8cc6199456c8a9d0eaf053c17e43b18aba1b2c1c08e6a84ff081c05683811ccd081e38380ad0e1e39dc730855d0de209fc4f7859b040d09fe2ae8a071cf5081e18a8ae8815b02b42ae8e7704de081c55f4241824a284a103c241041a02b43af855d1cee09bc2b28e830eae364c01a827f0e9a38e47458573158619344f280e3064a0bbc14b82070f2a1d8489d83b11c963a441f68f9693cb09bc3634757848202b42ae8e7704de1d5c119489b869a2a7a120c2410159129e296852b0e3a06ec07d84a701a618023afc241041a157473b826f04fe1d3471c8e8b0eae1d7c6c9479388c612723afc57300aa09bc155829706ca0824000875f0f251d5e07a86c7855625f213fc55d046509062ae827f1ced02b6180870f0e0e1bc4120826f0eae02b457386c70d9e1b2c74d8e9f0b362b943448513109e416c56f40ad8e1e1c1c378824111361b2c05640b18cca1a1a056c26f0e1e1c1c3788ac2800302c400080ac913709bc56187571d3e08b4137870f0d9e3a6c14b82ab113627e44f2475784de1d5c13fc26f0fc9090638787070de214b438d8e771cf6157c736824104b21d5472183d7012a09342ff827f141208b468982a3142e2cc415083c3135639bc07b8a27a022002c02f90ea942f1b240538e74913b00bc44e4a098546190e14d8a6e8483157c7368301108a08b4689802f14122b9c5578643078609047378bcb1ce128263048d130a56281c55983c31cde0fc41db847d1ce610f4569848b15c61a040f5903c940f1b2473a829714f627e62ff80a693df0aa452648bd85560aa44b2489da2aa01ca422cabf0fcb0aa451e46cd8efe39e43f286cd1cd20b6c75047e58aba3a72366ce7906b61dfc73c88451d3a08b468e8f931d0a3a8438787070de21f945738aaf0d9a0f0c74c8e8d0a260fc420047e58efe39e438787070de221147508e9d0b3608b4297871d0e360a5c155889b13ca17fc13f88bd0fca0d7c1ae82e7059e287c6f5889d1cb92796296852b0c0209344ba8a8901aa02541b280fb03da282a45ec98b13121b341b2863d1d3225844c084e70811226e45e90c51136282c1b28a88917b22f44d88a8906a629da4d8c0d3050122f64c5835312f122760b681ed1ef60bd40eb489b868e071c14048458efe169474e483f902a20e430645a58d42169241ac0f51a25209e18a831314111f4e31f83151e091f1e18989d68eff16043e387d30efe09bc12c8755104e390a3e9c7c70b021f4c73c875504aa3934413c0950f7e08ca3e9c7c70b021f4c2b28e8504661d3474683c115511fe604a80ba8fa71f4c73c47ef81ea1efc3efc01500fd06ee0dd81c701f51f76297852d0e1e1c6c3ee8095049a02fc05d827f02da03dc3ef47e58e1e1c1c37887e195860d5c54f47d38e1e1c1c37887d28fbf0d1486382f502220af23eec347218a05d405f47d386be2b0a3e3c7c70c0e1e023e3c7c7043238ea3e3c7c714791f3e01783c7009e050c1cb80728f8f0d6c73c47c59a3a1efe07a803d01751e760f681a28f0329bc14d8abe8eff181c55f477b878236ea3b3c3ed1fc51d8e02d83ba893f1934378439b893e0e6a3abc35f15cd1d563aa826f04da36523aacd8b04e239e23a6c3f11f811d260f680fa8533013c3e087cb0f863e143ad874505311d1e3658ae6883f0274126422b8456107a024c1e5206500e601c80488e87438c86e46d583c241d2144c37f0511148608a852085b3153416c44d786f6135a362c035073d1b0e2a88f9888b3156422c414b82960bf20a0c02d02811aae1c28ffe8d3b0e1442246818e663d8a33fc45f220119162828f7e80ef01dc61d461f851a0a4c45e417f8a9a05fa2fbd0e7043a089c68d45e9a0a609222e8c03f0269173e2ba85770e411086270842085e3199417844b7812a02441424421884205bc25b45cd8e2a1c3c31c90228b6714e4298859e8b63017c1dc4429802e052421445af8af60eea2c3c05d03ad160e031822521cd15be0f680d103ad15b62b882088ad715ac16982d11c3115ae6fc82e91de114a62948ef705d237f2294c2d305a238b2292cf2b1e5a1b247944523878e0f0c75c45218396072428fc631057d129e28480d503ad128e0f1815a88a3226c44e8544883b0ac417544198bee15121ebc095049d0f56383870f0ddd0f4e39590d686330ba416a8bfc85b30f0481841f78a0e14142618b4282ab141c51341538a0e141431584328253140c28487f8811f0b64602408d8ffa211a03bc58100ee00140728b9517ea010c0468c4105a60b946148c2f021a0f52046c1d10e2e11742948c2c80ef04a403b8c4117ea0b7458d8c2c80ef04a43e9804b011e30c41e080770a9a0e743e38835011a30dc28185070c42054c360879d0c89054e003808d186e023c618854d0252188428185050a1213b461c83a1186a1fd42f58feb184a30f40fb8b94825304a461c846318820ba45fa41298fa6012c0478c31078201dc2a6839d0f961d8c0468c370a0a14245ef8c350fea0f6c2f58feb184a021c61e8b9504ca3ec2081c4a107a60f5a047c5810fbd0236283850507263fc4614808f08a60232047c5070a0a0e4c7f88c290f22023616a8c4080ef) (q (ReplayFast.packedGroup 6 0x2fa41eb428b80fa02b4190828b15ca0a443a184ab00f20834180834b0a5a151c295874d053e30445e5856700aa18041fd8aec80ab015407880f90ae2083403183010696151c38e871b04f617fc4b8856d03ae3e1409d8bab104a1634840872d09162fec50183af13f52fee0f1905097cf0a345794bcb8ae216942c7828d0bfe20942d78f85053e01542b64b7985aa3762572c32101ea12aa4f5ce8f1bc20b5472b4607869627ac0f1815f0eda1ee47fb8ae5166112ae19080ad00fa1d34296880d1352159c02087df00fe12ac126860717bd12ae38e871b0bfe25c4255805893530a8c5f34853854226a21e5c3cb1d0920363ef803d10a61f7c38e871b007a20348574567853e1d0c1e08b79079709c46c6428b85160ca214fcd8f04e23a32145c07d06420a2c07880f9015a295434c856700820f2a145c07d17960a2a148ce3b04e2360a145c28b054a0a4414f896697c70a8c5f14afd81ae02ea190c30100fa02b41a5852d0a562fec190860107f60a8c576cae715f916961518aec864302b45fd8c210642169252ac2a314a9298e151829b14c53086119864298370f146c74aed851a2bb2321cc110c8601f252ac29b051a295260acd0b0432346a608c2a300f92fee03e8c1117962f7a5e4cbfb1792096472583c51c8d304615282911796263a303c7430c0e303672682571b292dc606b8b708f1f15c40a1878f0b1d2fee68e8bef84b234325c2c27104b23612179c72d03c60bca587c1e310d527e6387870713f1264e09f813d161d25c60e38b8505010a766af8d6b0782355a145c29d12e20a2c4c9429d851e0a7452a4beb80be12141de4be997d207348584be98e3a1c6c38a81d7215a0bfa5f3c2a113352bf61468afc8e8f07943a34bdf85420a344c947478cca04f43958bde8d571aac3a34be385420a6c4b84bdf8a22204c5edc76d0f4a21245ed47478bfe1c7438d83bf1fda00543a34bdb85e2056c16a86828d5717fc38e871b090a16bc00a80db0d552eae2ff84009753049432082ec8bef07c4200407d80fa2afa2c1c5830bed2b2e391863f0d05279624883a480fb02b403e89e5069614bc38a87e50b362ea45658b9921260bf417c8147866a051c15f4ba9975627225ccc31506062a6a5c0ce63175234425bcce9d1d1a0f0474249e584622792565cbc1062e2e724f2cb9906262de24e2c33507ad214e0c980b68fa708b42d247d1827a415a3a3c05f0d57414c7de82808c171e543e88fcc8797020438e871b002a01645f189b0872b1a642b3407d80fa02b45ed85a5175a0c862cd822d0aba1c3c38387150bfe1f4c3a380b506f21004104c5130ddd01f60568bdb01c60c041a589e500c601f4106860b1d3a38e4304874d01ea3a2c6c980550ae60c84355839507962eb413d82090f2a1d843ed87bd0706077400046ab9d3a1d34745857300aa2f6c07a8d9301c6159c7418bad04f61a6432c82091d2e1e543b087c90002214c355817d1bd210d409943218e9a3a2c2b980550c12083403189c7052e078c19082088c1702b44f28bdb00fa0c041a586070c1638ec3a68e8d170216245d6874d1d1a0f0474285651d4203e40788301069617fc4d889c513ae2b1c0f183af142e2b5c570848b21012716180834b0a6214bc38e871b063e2b2c19b89c31cba0ac416a89c51bd6091419d8f9521052e0602a860b041a018c4e3829703c615b4190c3830f2a1ee43e8876d208e3f3203ecb0b17be17fc03e86070e9a03e47458b8117ce26c438e871b0e2a0c84869814f179e016417f833b10cd01f6296871d0e363a743a680f91d1a0f04742804100f9279611989e49597078c1c18a170f722d643b687a502b60b540928aca93cb27943038d1b16f22f7c0378a3c97cf3fec2b34be38676414a5efc2a9147527961198e9d1a3a08a42958b0b147617fc5e48589078e0edc1dd89e51d0a123400583a497b71b345e5c5ff08092f2674e8b7f1a392f16155897a8fbf00343ef47d580c60c344e589c305fa04ec0a789cf0cc61f525e0c29713811f561d78fef08f61ff43ea4bb3863a2ac25d5c55f0aba0834731822f0e9a38cc732857300aa2eac5d6c29714f52eae0318e690c1239ac13d82090f2a1f240f183830f723eb482242f385e643ec1c14ba9878639925cec297150d2e6673486071ccd2e061548a3f170228ea5cac6870fb221325c2c33b013a414a03ec08100fa005402c8b838676093a5c0c3af14852dfe1e28e8c96fb1cac209486b870621ac3dc4b7b83c6285a5bcc2a913692dce3de8382866f1c7438d82bd05760cdc08881d690c7078c1c18a170f722d644314b71812a0a025acc13f027a2a542478a9695972d64248848f1526426c5654b59952e2b3c84d848d15a92d0e3338b3f875e11ea599c2ab12b52c76288812520692c2e14b82a9146d2b9e0f58a1695cb0db405f4add85562602253c4a715b7073407d4a45878a0f1c7954a2fa0723f743404a178e6640f43404a07a02601ca4fcc4e50ddd27be14b8a7893cb0aa452549d1855626223e9c9b101a603ec19281bd03da274417f477f827a128a3a3c5310a5a1c6c4d880d307ae025405f8197218e3e0419246cd852e0aac4ba43b1834202f213fc2ab1315081e0898432815b1dfc36680ad040e09bc73b8e61054609fc2cd882684ff09bc71a821514dd081e383877f0d9a02b4387820704fe) (ReplayFast.packedGroup 6 0x15745c2822f1362157403c80d30a6614c4296871d0e1e1c6c0798b7107ae3f6c32f817103ae04441458344895714cc03e80010fa608c4134825304d615742cd8609095636da304c52d0a1e3b1c16f8ee4867f0a8c00043219f2a054217ac0d30bfe26c429985310a5a1c3c5b883d701ee0cfc0e2814f1f020bd405a834508020c841bc433f8e3a1c6c38a82ff067e075a292c0630465127e332830f0d0d104e397883f0a210ece84c815a873f1c9c5fd43958e66415a0c3c1e3023e0d741d9815c8003000455f4027822a075a000c0270a662f2c3e9807d0002061c14b873114f226c41ca839f15590e564d8807b072a17fc29587630e2a2ac419289c703c60c0403186c3155604fc5fd82e505c645421cfc52b0bfe1d8c4e3830100c61c541cf8ab1063e1f44546439f938e0c0403190cd022e04fc54686c31555061e01385330fa600045e5807b00fa061c1cf839593ca0e521cfc53317961f4c01380010e6214ac1cf8bc113ae190c2ff89b10ec6162418080630e2a0c9436189cf0cc62e547f7439f8a662f2c03e87d3004e00041cf83250a5617fc3b189b1030e0c0403187150d861cc4209858915ae04fc5fd835f06ba0d342898ae9143a297455344138bfe078c2098ac715ae04fc7f787db02bd104e39881e31f522ae21cfc533179601f43e98027000218240c3c30100c60e7c18f818713a62b9c387870706960d7c24f89d8830f1cc40c388630e1e1c1c1a5835f093e2b8a0c3c731030d0e7e2958715073e17fc3b1839f13621cc4180852513ae274c2c481eb0826199433189c30d86273a292c7310602018c0f1852515c216247d48ad50d862a5c364c665027a3e9a361c5330a622f3c0a782ff0232219c122865e8a4b1cc41808186873f1cc414b830100c62f04541818795ce0b8c02440018a661f4c000859b0461000629987d304622aa4013839f0a4a2b042998bcb0fa6009c2af855d00c6038c106807d01ea27242a3870f0e0e144c37786c300020b947864001807608043c587610d9236dc789818700011b2656186cf0d963c52361c715094e04ec09e82fd151d190e5e085ff13951826296852b07f61802292c55d0b02018c38787070bc61c54398852515c2274c0f1831d0c12129c0af834b0ede1dc43788839109e2b8c30686cb0d11182609d813d05fa2a5a292c7310b02018c38a839f0a4a275c82b813b027a0bf454d452583d61cc438787070bc61c542098511142e204c40a834b109220e437886890c1a1b2c3af439f8f8e160438a831d178217fc3ea4027957e0e7c2998bcb175a17fc06980270bed0e7e299822f0fa5081614b8a8280e30d2c3784027955214b403e87d317961d9c07b80ef0466157c2ae820d03e6151c38d827b0bfe26c45b883d7073e18240388bab144e08146918d4f1aae35341c485ab07e615cc7c287510f061e1431182011a76009c19a87dc840b00ec10087850f123e1441785130a4a0fcc6968d25040a349a292cd5f1ab2356c102c6c90d8501c629687d3179626c41eb8b710bfe09ec3b380f701de166c2af855d0b020c04071820d00fa151c38d802d04021e143c587891f0a1d643e4882f1756289c038820507e6144c32142058a261492038cac11076144c1e1870f0e0e1bbc5618afd0c7a213c75e8f490ee2013c10284450efe01c23edc7730fb5190e75b8eaf22c63ac2292c5251f323c921cfc52d046626c41eb8b710bfe09ec07b80ef0abe08342a3871b073e34ac6aa803b04021e147c283f3144e35721cfc52d13620f5c5b885ff04f603dc077855f0aba151c38d802d04021e143c58f850f9210045138643073e0fcc795439f8786144c1cf8f4708863d3a0a0c02d02820f1402888549843057c7d28682982320947c283f2979710142ff82910bfe261e5e58987181b0a545424be399da369c1e28daa882311942084bdf878637325e5c2a30d8d2e166eb82df1b6d2e0600b807e8e9b1d3457fcdd31b920f046e64afd8c7a1a22576c2ab12fd2b966b48f3b07863d2a52ec70f0e0e0db437a4a49807644e21f9c57307e5271615589768bef17dc07d48bd94aa2c2c524480d806644ec6138200872b1a841ca46439d6a190c69547d3908a01f40ff8845054629ba321c3c31d750586344884f0ee205760b081af02b9062e0d9818a85170a2c17482d11dca271477c428b9c5e37cc16983d7066a37fa056cbe3117a2924153898680fb01f4056828b0c861f4c118859b0546209a0a3c49d0936113c24440ad828e03d4056880d028d280e12c8e4093f705c432f46ab807a2bf401e87f90501089e11382151c71129e3968bfa828f0a2c03e8147045e2f8c25381f10d551f4e8708e688d572eac52a4147851608bc0a344ab85460a3418a8afe85230a8c5ef414780fa0a2c056814705221c5452a8be30a5a26c44e282f88523157c5318a5517c614ac07b86ab17020a8c112830314b9089611282151a1508ae1518b3c828f02b403e828b09562f8c52a822b0a6214b40a38045061203dc14844ab94c629545f1852b1a22399c1e28e6501ee1aaa0a3ca6314aa2f8c297871509560c2417e82f9028e26c2328ce9d1a3a0f1c74244ab9cc634441e38e668457034c297871d0e0e1c542c186a30ca21594326837903da2eac0d0819b091e08ac6f28a66864327e424c429f970a3032145c3210fa60a2a148c9711362))) (q (q (ReplayFast.packedGroup 6 0xa344b380010bea276a4b3c00112ea17d44b3828d15e1271618e8b7a89ab18fc26a49b785360a344db4055875e199c02a499585360a3452b499385360a3452749758fb600041ff89748ea31d44864498786be28ba4bac9c9157a259e39281e50a22206e40d87bd219125961498a82907f20fc51d49638a463aca45ec221041e34a2431c72520ad216e4e9885586be2b9a425c365143120fe1498a78907b00042fa8837147920ee08d850f034520de1498a7a905f26d414989c0904f08a410b821f1c7120561298d3690030d2c5b9429f9eee0a7a3f5c76d0fd30d2c3dc83828fb71f6c00085f512fa1f76146898e8fb70a8400085f50f8d1f5e3878707150e0c4c32686ef0de212f43eac34b145d1f4e27190428f8f0a5453d4781852a29f23bfc06b0abd1dce14a8a888ed70a544e04767852a2a0a3afd14f0d051d3619a824a8d871cac288460b8c161b0c14d829312e91b0e3058965051a259a305c2a70542454a304c11f024a28c2120c11f048118060f2851110221dd408f8bc7009206cc07581888a53393c12b8d96840b14a430482051d3d135636886fd0d050d3e1a78d8904a636821a7c26904ae3902148c2571b19081616a82e91cb506c631f8ae28233182c1f94001800206c43c040558fd20fa2000c001036227d2000c74d0362015403180010ab6158429787070e2a0a840f181190d460c7c18082050922123c4c9815f0ed21ff414885ff069e266c4cf89951686268a1a7c5ff03c6018c4c9815f0ed21ff4387870701a607c44d885dd1f2e144c3bf86f30ee61bec1a78b25164e2cac2078478869f2cdc59f8b4685231d34296852b0c020fec14842058ab6158438a87070d460c7c03183010ebe04f418081e302be1db43dc835b06021a045a6411983c61d3415081b100aa018c00085630ab615842958715040a0a444cd88530bfe209c3b1899f0abe268c204834f094e04f44ca848b023226821a7c3630ece26aa102c74d0362015403180010ac21c3c38387c701a608140f885dd069e209c26a876b0de513562ff81e306961b0c5978b5d16ce04fc1d7815f17f61da437d84d48d871cb43b9434f8a5617fc3b185610e2a1b0c24587d503e214ac2ff876301a601ec03c80630fa604ec0e28149069e129c5a947d5863a0c2c589434f8a6214bc387870706960d3c1b086f310b613a41a28a228fa714cc298852f0e3a1c6c38a84890226197c4258430840b1f1c3a681b100aa000429585ff0ec6034c03185610e2a127424d86c3040a2dac589830b0d9704f41ca42058d960c743878707162204f4253834b06c60d845b6820514651b2e38d831d16f60e5408b834f02761b2c58081ed218d1f1e3a681b117cd04660a78bcf05fe190409281190ba2386470883c11c591d360d88abe8abf04fc36784139f8e057a19bc4cf06ca28ba102c4eb0de506c615187e500aa018c000855b0ac21c1c38a8205066e157c2ff82a305562bb420989d10d460c7c2478301138a260c5e281b11665104e19b80550002018c20946cd861a02c2209c7310b92178c1518bc50b12183441e87bd106e21243b68b330826078c0ae868905ce0e0a209c55b0825157e14886cc866f081402a80630002156c2b0852f0a5a14ac38e870f0e361c1c38a807903e20fec300876301a6177415187310abe1a8c18f848f0602144c379833712e21dcc0eb89c71396273c0a881090e99157e151855b08262aa4398852b0ec617242f187150abe272c4eb85890c1a20dc3eb884900c63fbc05889cf0d86270a3c4c665151d157e38381f10e62034c03185610e1e157c3b9c71d0e360d2c4b8904b17f506c609e83af0cce11ec40088050fd61dcc80081b102bd1dae2728498840b0a8c14b820517562a0a102c0010ab6158438a8707040a1a8c180831f00aa0a5c3988bab00c62f043e88a74840b00042e485e317560812361c6c31361104e1808230840b27bc10284131739015602a876b0f011b3e09f86ce8f0704f4178477f897212cc0b990148ed7015415187e4882716240f584128ecf1c3c383834b06c21bcc27489628ebf2c443acc35b15cd181e08f86068ea33ff4251474d875e15aa367c3af0cc611ea365c9e1162228841b08b7a8c87079487246098a5237a22b5c56b13d5181e0ec876b02b5166e26d84b88abf144c3794547869a2a2a255c35d14190cfe1ae8ae685eb06dc1f4428b8522261a0b8c8bd14aa2c2c1498a8480fb0f1c1e28e7c80ab00042ad8232800314cc5e5855f01a617fc13d84ab06020cfc03e800104d209ac3e9820d0a8e14ac17a822d0ec626c402a81711b3a374c6e68c1122d105c603d80630a6614c4296871d0e1e1c6c079809507ae197c0b881d702760444303834480ab14ac2af85ff0a6601f43e98bcb0002099c135825304d20cfc25582f50ec608b41458d9d1ba637046e6805515fd0a2e4d8807b00f2034c29985310a5a1c74387871b01e602541eb8fdb0cbe05c40eb8be902220d14192869905150bd611980d30bfe17dc2cd855d05ea0c922afc5330fa612ac2af822d179614b403e800104d209ac13385a501ea37047bb824b066a36c43a6856505a6375a2afc5330fa608cc296852b0c0214cc03e800104d2094c135855f0b4a14b4304850f19ee37241f88bde8c1334dc76b83c307e23b6a255c533179601f4000826904a609ac3e984ab0462) (ReplayFast.packedGroup 6 0x1db43bb818a836304f4332875e816327245608abd01620c5412081b10e56079457386c31026212415b863b0f121a0a15bc34b0e1e1c1c0efc6110de106c60d8824102c200044e2834b03be226a120ca15157d06c639581e501622854000870f0e0e0c540d882b7048227141a584ab027a0bb432586f3097a13ec409876d0f4a0cfe0ad82cd05e10bb619f88d7204604f41e788a884831cac0f2870f0e0e09044e2834b095604f4332815b0ebe1db431d88130de612f427d42b794360f3454c41b1942a05840008abf138a06c41a585ef0e1e0adc176833f86ba22aa176c70f0e2a408c0fd81fd101d06c61ae834d141d02c630080e3142a05840588adf12ca17bc1768ae321921edc42087b910920d7c0d8831d0e5a1c3c24e864321ae1bf456a9007084213da176c70f0e5a0c740f18ae314320d941c187b710821ed43d587bb0eee1ee43d083790362047c17582ed055e0cfc1a18aa2867f0d94354816306661b440c48553101902c618a833f02c20c9420f89ef01622a721e6c13d079d0cfe5618a15093a0cfc55f816100021c3c47a87e1079923d638781df06960f3219fc41f067e287a20fc35f13890ade15b83438686107c1a248e586a62a2a19bc3371419235e46b88d52045203e52f82fe879b07943618813109218fc1e683d308422ae23bac8f511ee15121e6c4f707991806300897c8c870c74864863f173502c60f286c3204202c2300c1610eea1dac32981e50c16083450a80010bc630342f98781018e1b0c40787e707d2180447282950c85180618a81610c021dae3b5895a8c87079436188130eda1cac46988d114ea408c3218a4f0daa0462300c1610ca618045058a7d0696271253ec161142a303400081df052a2b9c53cc34d14ed077e2f7870f02da43141a281fb049a0adc0ef46018e560d743004a0b852a282a058c72b0161077e00f902282b31c8c0ef81588f2f1c7438d80fb016a064c059879694bf07141a44a5d808604ba52cc5b50bb1295e0fe82f8931b16fc287436b8e1e1c1c4c6415986d605620c5c18b02b50566267863f02b213ea529d0fd0d520d6442b86d29467144c7014a1582c22eb24fcc5750b3d263637885fb8b6a176a20cc5fb08311f962cf88f08eff07843bf444d8e4618f43414161931a276c0b084911392276c363816100021f942fa85f90bb61a244fc8647089927e62fc85fd13f127462478ab88fcb1f944ed850b02c22b0c4e88ab693f323842a249d183c6049486483130f721db40ae815b00c628545ac496186260f3a0b0c0010fca276c0b08961158227244e885890e5217fc55a831d04fe122c55c49d18bea17e42ed85fd0b3e1a245d988dd10722acc2458aab027e08cc031835f094d258656089c90e5217d42fe80010fca167c2fc85ff0e2a2aa42c48ab7156a078c18e827f157223c45478665027a28ca426cfa5094520f647884988fd71fac3784839a1ea27e20b0c161166518360a28b3e82c327443948bc50b1217fc57689db062a058456e827f09160aac4c1427f907a1b3a0b0c3150e52162438787070bc619040b0868500d6214442687bd1072078c864860d070609fc2e4834b06ba1bd42748960879f078c1e74a4f909211e431d90d694670494320875e94630c0c19f4a15863e08ba31bc2410c6e192423c49db8bea2eaa4d6c31309562b9a478c233029e1d8c17f8117179d0f3e08f835d079d239618e911c8c6f0cfc50a411783fa0e4c31b85448163045c84580b091172224445854491c7238c472854491d323bc478854491cf239c47485448fcb1f944c6c5f5157d261601e808088f3199c0a2870f0e2a1ffc3d2847892cf0c4c58e48719d160f0c741483d8cc61ff45c64161824a0582344c1fb136105863208160824f09044e68127135911e623c909b081a0abc31c46858d121bec342481190e621c42a247fb8cc61a1a3edc0010bb5112e146844a8faf0a4c53f47d592ca291a3bac989052a2a1a3b3ca79052a25ea329c76713091136383870f0411112e150898c879b1cac31f850d02b3204c408884910821a0c37e900680030f3414680010bea05644ed43cd939205660ac828d00021f6c4b385d7107a16641ff85f50e1e1c1c1e686530de21bbc1a584bd15e227142258af4879b00043ed83ff0bea2bc400089670bae1c3c38387db107a16641ff83cd0dde12f422643cd8c9a12720acc0010fb6259c2eb883d0b320ffc2f985f50e1e1c1c3eb81590ca61bc437784bd06962af44e2844b158105662f98ab50bae16645548abd03c6178c39985111026203c408876d0ff61f9c3ba904f20d60f340ac444d893a112e38787070e2a1f520acc1e30e1e1c1c55b8a310fa628442668a5f02422a7c0bc84bb081a1134225863b07861bc40ac834b031528c655b870f0e0e1c5455d84bf093a1f5632686a30de20c043ea47d78a5a1c6c5418a7914fa0794399851110261ffc3eb86cf063a27145408747069a0d7453a8a771416053c80681ed144f431c4ebc099049920f64eb828d1079275e00085f513ae17d453d4967800217d44b38a27051a2bda513c967158527be4f7828d053629624f7ca89052629324f5c0cd00ab051402a496780021f6c1ff89668f5b04fc5fd477d8f5a1df24f2c28d0536294a197c6a9065d27861b1831d1fed275e14d8a5093a7212442084d492eb0a344ed496792ea)) (q (ReplayFast.packedGroup 6 0x4f4582435d827e0f3a0c4c1dd06ba1dcc83d8188884b1c3c38a85410c72109401245479e723d741e08f488a2316246b28f4507863cda27dc35d115d13de049809103ad11ee38e871b0482275c7de405d80ba0eea17ac663075e0bd423d44d5902a3472263c5bf04990dae5e4825304d63b8476d83c51a6d0d8604e81d685db198c529418f831e02fa058c0b100aa25d402a828d09ee02c457980b115ea0bb4058836100aa0d8e1ad89c486c30ffc57842ed80aa0a8417680b1131d0bb61468054856f376412c8dea848316fc12540b1816213dc2fa89f4816317d42ff80010e1e1c1c27b836306c21a2412085fb016220e427289550ace1bd40f1872d063a200440240b18bea13dc5a985f509ee00044fc836106c609042fd81f10d12034c2fc85fd0bfe015438787070e2a0c74176836b0a8202c426382b709d21bd424c8797064a01ec3f78160898f17d44fc85f90bfa17fc38a883c856f0c742fa84c71442182415b44c7863a048415b8b0881632c941ad8b57063a1cb40f183830f721ffc3678b6111e202c4586436b8bea24bc80142ed853617d4537424186c21a241b184f7048217d402a800116d6253c801829b03c61cb418e8a7305da0dac27d87e886c317d45e5418b86c20484263818a879b005406d905286c713dc1b185f516a50d8e000805509ee17d452c84d50a22078c06985fd0bfe1cb418e854706c62d7c598848b076e2da436783af0abe09fc4028063078e1ef42fb8383206e09bc795436389160c741b181e31fee1ee442487ff0e5a17d41e68b470cc604fc23d8687078a2fea2b3c91d126e1b3c24589408a8f00042fa805509ee0a6c4fc8a6f16aa17d418e872d03c617e42fe85ff0e2a0d8c7fb87b91092151c31e844d21ae199458488f1168d151e2fa8b3c8a2313542fa84f70bfe0154429831705421cb40f1899f135627841b187b90f6e1ffc3d088491082266c36789a30916268431e844d0dfa1b441358ba889ab13dc12085f500aa2dac5b6872306c60c740f183830f721edc42085cb10921c8c26a44fb8ffe17d42ff8b5b16d617e42fe8715165a1b3c5b287e501622c4227bc2a300a911e600085fa883f159c1348afe879b17d459042ed8c961272120c50b13b5077e12c8e4282c3438486f414b84d6094c6f940b1827a19945ed4071897a11ca02ac0b1048201c42ce85f10be617bc0b080010e0e178c38a814b0922077c5628a8311d22ab40668649091a1a8c56a831f00aa2a5a0efc00101620904038814b0b3a17c42f985ef02c21c1c2f1871503be1a8c24686490c9e203c44588e30fd60f343ba81e50e4a1e920efc0b1048201c40a581610be6178c18f848d03be27044e589c3138e27ac4e741df8bc6058412085f300e202c40a5800106020c7c0ef848d0c921ccc0f5870f21aa0bb420f8479142e14445e3834b102618dc27587ec88f31ccc0f584f708f22eea27bc85515b1107e5488a750f4a2a52176c6490e1e2a3455584790f72204c34090c920720d2c55984bd0fd9077e2f885f30bde178c47187eb079a235c4f5848d101d052e05882410296077c1ff8495091e2af20efc14b02c202c412080710b3a17cc38387150ed60d0c20f8653024a1d9c247878903be04fc351864705da0c4c3a841df8f120c0418f90d503c618040ad86670ed21ff459f87810c19052e000816101620904038859d0be217cc2f787070e2a142c27d81df0d4612540a584f71116270c32389d90606216a27bc5ef0be617c40ef850b0b3a12540a584f70626151a0a5c71502963edc0a785af022e122227bc50b0e2a1c1c24a86a3139a239c3168fb706261d7a0efc301063e17bc3af86c30e1e1c1c3bb8ae709ee0d2c4ec864703bd1dde180831f0bde1d7c2a3c73303ca17bc50b851110261db42a381250945151e1a5870f0e3604ec09e8547135a07b451390c48d8717c42f7888b11ae079409e81250d851d7e4e68a9303ca1ccc50b8a31027a0d2c1a6835f14262f1c5508ad303da40340b6883a89f70584058824100e2167438387150ed60d0c0f2841f0ebe1a8c32382ed0e4a132c40d84fa8ebf01c40588161063e1d7c09e86008ebf049418081e50d871ccc5e3441f883e0902038c0710fae09040b083ff0fa901c60b08071105e09042f885ef0162058400087070e2a1d7c36186490c261a8a3afc0b1048217cc0f281610bc60c0441f848d0eee04fc3af806f07291d7e51b8a3f0e661e921e6c8dd11b61512038c161105e142c0b0871500e222fc1e6830b0ebd0f360b0883f079a22a414981e514721ccc09e8966917f1d5c24a407182c20f3418080b10d320794120861102c21c3c38384f7142e01c44f748a9946e01bc092873300912046374865c901f23b447590228fd7234c46890228faf058430547a5875e1e9428847c78aea16823d2d0ab209d1e264c1829515011dde52182931501082638787070c220822306c97f0c1a260a3b9c1dd06ba0e0a373c6e70bbd1d7e53a829314711b0e36185450c3e2342361c8d3052622fa300ca75052a25da27bc4cb130d02c6058824107fe0584255c7c712f9108608f835d031707640c58382883f17c42f781610002204420f829511a1107e2f885ef02c200044089023052a234a1e6c7d714810d0e53f829513010bb63b9898a856f078c396870f0e0e04f40d884a30c761faa0c5c7b90f76) (ReplayFast.packedGroup 6 0xca417e42c1912e225401242b38642075a13ec53f0a66177a121c9051dde0b4470842158a9a15520f9c52b0779068e18a835f0c7e0baa0bbc66f05f50506396813f109a1fea094d07703450416811861c81ff041465880ff04e2096457c8ba681ff03fc63e8bbf042a041438e8a3d028205dc31a8128828303fc63e837d06fe050453a417781fe31f41be829715320c2c4ea412986fa2e6207fc105196203fc88f8ba704e204a414981f302ee28f20f9c129052e0dec1bf80ff049614ec1be824900360b0463181051962447c5d382712012328c1c485a9177e07d438e870b195a18742b891190a922a6455282b3105905de1bd8105196203fc88f8ba702520a541bf824b0a760df4124801b0582318c13881d3038208b407d8979056225da094c105196203fc88f8ba704e20dfc53d40ff820a32c41bd837d06fe312407f825914ee29d40bb90a5025105de0bb8c8f06fa0dfc53a837b14ee2f4c094871306f61c2c1be837f224645d46538cb306e20dbc22086ef09d629fa0bbc37f06f629dc389870b06960d4c1968a8918c645d4378410586f60dfc0828bf3189203fc12a8a7882830c2c4e041298562318a082cc8f180e0dcc659917106f60df4852914081ff2efc13e8c4881fb1a5480c40ab9f2a1742045c5ed13d500ce60b85030a1200cc20040898a0e14240bb40338066022465580450f5e02246558f8d006502260448b8712f61564121821f1491022609480338066083c61c4033976202245c380331956022c1d482e919b9022e890800480672ec401982430ab208043c587c90d8a140c21a808b19ba1e44667843f0ebe0012045c449087a2e245f24089976200cc12181f30a0e14143db80ab19ba155c0458cc50fea3144044821f04021e143c587c901fe32ac1c2897b073a1cfc21a843d01fa10b466740ff8a0a14241ec83db0a5a0e9a045c0ab19ba155c5d8821f01160e243db8033048607cc10087730f0a32ac39f80ff17ca3e2c00240ab976200cc12181f3043e03ac0828cbb070e05040c6855d0aa633140458773195602ac3db875d0e7e03fc5f2804708e11dce12189668aa7141428487f518a21dcc2a985d319b5041610f8243020a32ac4b3c55912f62922082c56502091ede0278c388487259c4ba87b70ac2099c1218c9892ff02543df497b8a0e14241e383c3031a05dc65d47b78f6e25d61298c508f6f337417487b717ca09a45d88095008645824b3c26b19b51ede1338c9881ff040407f8c6f13fe333a3d7c71b0e1223d430e46d18e4e0c547fb87b913a61eda183c3071c0210f46fd4307889210fc77a41b3860e0ac433286a90da21e8c3d581b287db0fb43d747798f1205b480581a7008641fa0bbc579076d05ce0bb81728ebf1a5424e460d8da6418c30646bf886a126235dc4d10ef21d7a0b9c17300491ade0bc86be8ce31adc35d8544813f027c1ef45778aee19c42a249658a6a176a0cec19d20551066323864d0831002605080088a5314a413482531b5d20c60078830920b241417482d31bed256e4fe8f91034921c67698ed5078a34c203ec95b00fa21c24adcd1b1a2a0f0468b4949867a42d2482cddf05aa3952476c5f51f4223b414148f18a6a14b42d146339f2e23c41ee462f8c6618bc39048f58ac63e0a478c0d7050923b606b824e8c5315e402e8fa086671c8c35483331efa1b4a313c6290c4e1c82475c12b025a4092474c55b0b3d239e33586690a89238e39a86ee91bb35bc16a8d8691b72de471f479d83da1e7437681a48d9f069405280e6830f0c4c0c346c38d9e1b0a46bc3b70bee23462be8720917f173c2cf48bd8c8a1acc8a386ee915f10dc2218f5a915343e484f485b841e0874754440f898a103c7ac462b8c5610aa155c85b05560a84568488b935225ec1558aae90d70d6c1a68aa090b7268415189808bb314ac29a85d890a7131431e89e2907f1c3c381861c907b165c2c98fe4907716542cc8fe48aeb15d48af483986a628d23f5c6110fd5166e359859a8f070c3c3c144298ce210a23e9c6b30fa51d5e33c87568f130db474a43f187e216ba13cc2790f1120be4a08949081e24e213cc26f04f2362c12f8da284f309dc13c481b80b616ba40ac55b0bb5203e2b19104901b26e4538427984ca09e4721480599e60f0467a4801878e0f0c7a647ff84b633b23f7c443086e358a3f6c2611a191fae2b185fa8fd309f43e747e5904e22f460a45558aaa3a7a3e7c21b0f9d0aa60078bc283fb07f41548293120907f646782971181009e0fe80268faf15643b947d5853e01523cbc4c316711e4e09f877c83630c3c0d847899b823b4412e8e78817f044c216401d8022007405f47819c4210f470747778ab229223bac3c31b951dce12e880c883b12e421941dd83d6078c0ee89b287db1e8420e425184a243fa198c5bd07da0f620d9c2f103660cc23b5c4df0ddd1d9e31e84cb1f8509461288aca8ebf1344820475189ca1bca392c4dd20851b3e15586ce8da3211c56546cf852a2bea361c9a1052e2642013c0270049149e33383af028a149a340c665061a1822329c03d00fd07a60f48b7c8c9706a423281a28ad70f042b540278e3a1c6c088802682eb05d44fd46498f261bd231bc2b1160d183639683828c131cb443540d181a20182300c72d161d17de2bd83b68b9706f456d4567862a0c4c4fb43cf827e))))) (q (q (q (ReplayFast.packedGroup 6 0x134404642f585ea0e7406242f59262031449384fd0d5a0c5c0d7c3570046006400f8013071e0e4c1ff892f12321ca444881af0b12200c3d982f5124a2f3c48482c10cca208424f435790f60a844704317818a0bc6178891f0bfe0fe47b342f187f6247a0ecc071124506be394838f07262244411815b8cc61994426892482b3199448440c580e21272046c023071a004c1c7854702621fea038c931011a01c41c78393018a2f3c4a28909061e1d1a062c49b011b0234245892480e30234038838f07261d9449f8bcf1216228418780c5035e1cbc4a785e502b222d40ad8771109e1a1c2c4891a82b722840ec838f07262f3c485813d023e056a0acc90b02b2251c27e87650a82008c15e878912221ab415887010f521e0a0d7c1e307fa24d4187813d02b2251c27e81af204e240c066874f02ca059c45a84db122106be3b2876902b60bc4488811f069a06ba178c2f1023e22d2178c4eb06da0d5a062c8a1071e0e4c5e7890b061e04f40ac89471102078406287690daa246a062c881018a13f43d1874f062e0bc40b382af0f1224421aec4eb08e503561c7839101a90c5e45a888102ca03143a7415989be0ed2046c94500e21cb418b835d0cc604fc0f181af0842204c0ac834d06b60d2c04688ab11b20d5e39b801f00261ad40b686f308d606ac1ab80ba88430c5c3b6884902b60b9c34141af83c61cb418b838d07260e0c1e887b90f76046c42488170d0618ec2398159897a13ac2729039116905062a08023057a22b43c48906811b078c396813f062e198c27f847500e20e341c9849b0b661ce41ce84e50a32023431d847302360f44251814106960d343b486f30d4a1ad440f860512250236396831706ba078c09f8663071a0e3c1c8808d21ae4544610884f10a2046c03188030f7a43cc1c1834b06b60d340ac88b709f622cc1e28511078612847974159834e05b446c407182b223dc0ac8957114e0c5c43a85410a62195c1c683930e5a01c40f1835b11760e0c1e887bb0236205c23984bd09ce40e44a94159835e1504298853d0a723da430688a50f4a1c8c565884702b22284245845109fe138440f90fd084113862f385ed11460fe444c41598f4a2b2c42788170e46056444284e1113e1304286460d8dfa3da42a085310cae0d7c86487b90eda183432188b88c1b43243dc88490e4e18fc86b860c8dfb3da42a085310cae1c9c03844218d4e217a0d7cf690a8214c432b81af114a1c9c210464389c2216c4a58951098228ba0d7c5410a62195c391863f120217fc37e866321ae190c42788511132200c3de90ff035e2cfc4f346fd8a8214c429e85390c1a11442458855114118361af863f0e460e341c783930c86078c33086fd0c1a12f4239811b07a204ec244892492031c8c44686430cc619944804421a1921ee43dd876d102e01c445c885b09c225444a584c1207101c6011838d00260e4c0be8421025e01c242dc435071a0e4c49d84730916046c4a1813f09451e962a085310a7a14e41c783930cc619942288bcf111d1cd62f687a489c3138439a4765871e0e4c331866510b503b63b280ec927b13fc27e893c818b031c062895490bf0e441c9885e90eb0e3c1c9813f027a21d21e9c72b071e0e4c34183d30cca21d2480c38f072623e45e7890092cf1ad437940d581aa0fda2f2c5e50bce255649a85ff120524ee49d84e7117125160118019003e004c160490d83961c8217cc66f05f11eb63938ae7127e1eb4450490591960ebc46448958c2e176a100c559040122462f385e511fe17fc48f4875921a2f3c4a244db803e14f4126900c873b136c1da4397873a0e5a42fc89f0d6e224242dc90b179e24fa426cbcf121120e6395850c8e5f20e44a8872f12a920e6394872b129d1ffe67787ff19d50ed61c88393076903ae6e880eb1acd137626e87348bff17fc1c7839101be0fda0dec1c5037a069a416c82d054e0a4c43a482d90de0a5446047fb871a0e4c3fd8f310882383a3fdc38f07261fec1e08f43087e38523fdcf55087e38922f9c38f072217cc1fb473582de12d237cc0df0df1082639a82090c390236331831d21da02343414767854225ba1a9c3530ecd1e1684e85848b5f1e1402d85ae8dc71b8c17283968dc71b8c6f682cf1bb51b8e16682e71cbd12be39084af0f6d1b6e37186db0e4116be84e85af050e034c04142199cee086471a43eb87d601923dbc62f08611ebe2be86792255154e36e8a008a671cd4351864f0929089e29982270aa515563d7820f0aa91ebe6cd82211b051e163c2829b106d1e2e2f9881a8487241412145b58b6a16dc39047738ee605c23c2ca51051a28f23b9c0ad0ebf02c41d2475d854228f2362c97305362622333c5b50b7640ea1b2c66714460d9458c466786a220e2209c667027e104c42f45a98c8e19342a24573a13a3e5a238c5bb08e1155610c8d928aa714cc71982191ccd14fe51e82a712f914ce110885a88e302a41258099050d0f6e09f841321e50e9606982868007000c1d243d98b760f5a1d4c0550c39090e1218e86874f026c1f783da873b0b4c17282e91be90e5e1cb82d105c63bb21cbce0b059638021c4c2b11dcd0e1e283906c870b14dc29785a286e7053c33c82fe86c3003447a435783da069a196c051042e15cc039839721750c865de8319184506ce1ab81b285f7092404c836085d7) (q (ReplayFast.packedGroup 6 0x1c634586930e4101b60df81c709d20db40d340238ae2153c1098590803f19ac2bf401391c20a8c0094019878a3c1a009c92f0032008c009801e80d3090c2b582048047008c038859d0465007e03f83ff125a2514031801f02b21ccc57387d10092047c0ec834d0281008e00c80130102007c011806900da023429c85310b421f92046c08d053621ca046c159204e0a4c47c83ff12061ccc3e8812080db0a9c034c023003e233c461806910de23140ac8071110e04f40f08131119a123c1fc88cb120a104a034c3ff110e04f40ac83951199008e00f806900460234813806d02b605641c6838f1d4e0f0c752406da04e231414988fa804701a448c80710d42007c1c6838f0046409c036815b918e01bc4468203111d01b64b18523078a3ab2011c8a300de233a00fc071071e0e4c5e7801f063e008c350806d1146233c037891c80db01a40318159071a0e3c1ff8827110e232c46288cd027e01f43998b7b05c62f5a034c069110e01b4449402380e2007c18f8013003202040118071003e0c7c35087e51189008e038801f063e0064009808103b6221c038801f03c60e3c18f8013003202041c686a100fa1a6414e8393179e056401182e915ce05743b4876d0ffa1ee41c186fb02b606cc0c581db119604fc59f41db80e21a843f241b38bfe0ff4416418b926a23241ff82a710f9056e038801f063e0e3c1c98bcf128207f409f8b3f0bfe24da034c15b10ee01a4462415b80de01ac4374023871a0e3c03e82e50539007e00f8023011b233c4518159003214c41c6853900260e3c48e80810b4201bc0d88d3e8047007c038815b00460232036c06d10d9008e0e685f3071e0e4c5e7901d02b20e3c0c5888710de23144828022831705641c782a710fe21b443e818b10ed056e00f815b071e0ff41c98bcf07fe409c0d988871196232446288c1119a078c399873483670a4c469418b80de062a0adc01f071e0ff41c98bcf02b2056c14d8887120a0ffc73288cd04ce2dea0adc29b1189008e0358d40803f007c451838f07262f3c011822f128204fc0f1815900e20e3c1c8839300c6057c48e87690ffa04c44a7849107f624dc1d78b3f1e1e1bec4178bfb0d6e13741ce8364826305641ca4023803e0064009888300fe007c451838f07262f3c4a0813f02b2008c4a7873320b22472011c8a3071e0e4c5e7815900e2008c1c680130922247449c815b00d620bc69f84dd087e10dc0988a3283170ebc6a0401f8032004c0d9807f0366018c038866f01d616741c78393179e150401180190a62007c009818b0cba1244160838f07262f3c0ac81d912a60d7c3d641d982b20e54573835f10e906ce038859d047106c66a083c11a8906be1e183c71e21062e1ff853282b705641c6838f07263c3c78483c31a85056618988968243221c149888c81d71cec2ce86a2818b1c3c37940b9878e3b62046c66f05f901c603880b9116101c6046890f004601c44a2801302fa04c407581e512621cac062838d071e0e441c986b7124613bc09084cd1c42383c24b843d179e06c448440eb818a24b205cc0b9011a243c3c480c500e21504011838f072603aa062c0230032007c00982c1071e0e4c0628bcf0172023449880710a62243c49182ed1212056418788b10e5a062c47041598d6a1ce41b684e902b21e22062c2f1018a01c40ed8922818b246406283af1249031605c839d127a24c41c7839107263cfc2898f4305da12940d740b9926602e40ec84c505d902e61af81eb0a8214c4038865503b224c431e80b90366031417a83e50e4614041c783930da6215c0ad881e85eb0e3c2898f4881730764498863d0e4602e40468391072624443b286b7128e1a9c369885d10920c5422641eb8d4e0bb205cc38f072607ac5e7850b017107ae49881d903d6132c41c881310922424332830d089907ae0f581d9011a24c41c88393122a1adc4a684bf1072204c424831507a507ae49881eb03b10bb604683910726243c35b8926818b031448c81d90a8214c40388655011a24c41c6838f07220e4c4878933123e1adc31e83f9124e16cc26285130a8d076e0ed8f6c83d718f449941db811a0e441c986b7121d06ce1c885131ea103ae07582bc82c71994186868282b342fc37940eb979e124a06ac70d0de502e60388492811b24c405c85410a6201c417a8655071e0e4c06a808d09ba248c493863d01d62f3c4928513081d023604688b081ab01c449880b91246035449640eb926202e40d9890881ab1aa40f58352811b05f42a0853100e20bd432a893100460e340098393011a13d405c8927124604c442940b985ea24ca046c2f5011a1aa4499408d818a0e441c980b9011a1c3428984b281730e441c987030a2a12ca046c2f5126201c41c783910726023425a84bb097a1c3c05c80d506a224cc491891f0e4618f428083330da608ec420903b11fe17b41768861179e056205cc16300e20bd449880230032007c0098933124621ec39183590c7a076c35d82c0811b05f42a0853100e20bd432a89310032007c1c680130726023405c83171266248c43d84d10c7a03ac85989e2862f0e3c1c981c5091207242828316811b0e3c1c981c509120724282808d062f12f425687210bc60bb617a893100e224cc49189250e4618f427f82ec811b03142a0853100e20bd432a83ff0b6605f449989231232) (ReplayFast.packedGroup 6 0x2af406080c9819203ac3fa81f9183e09945fc40eb873209dc08e40c181820144281850501962d2455e85091fd60e6408e827501d6128464b8c6b03360b445f040eb992a31a40cd82d117b903265da8b93175e097c25084068183140c06581f70992193c5a78051157a141428480c901821fd47f5829e8193032c2818a2b03ee014455e845f02a60aa407580c9172503ae0c184ce81931e7c5c740c18a0614140658b49023a140c28280cb169201441cc8abd04ee28ac0b287110e1212f426486f5062a1cb40c482d1018212846344051819603242b0805101d60554281812502462c1a0aac71103961e241568348824b074438b82fe8247140c55e8b1506aa0ac48818c6081d70144064850301962af438881d103961c5c2648a2b0dd20d9c6308345162a0bfc31b40518192140c0658abd00a21c440ea81cb0c5a048c08d89211f4204942648a2b0dd20d9c075834721862e92092c05103aa3e8423584bd0386072c26284ad201a430c0d441238a0a141c31281230192141428485d30a06032c55e84c914561ba41b38bd1030a3252091c0c90c5a141428386250a12174c28180cb16922cd455e8b4500a212f40e181cb034e1ba47fc8a01023a07fc536859d0d32039458f83b705ba0ebc640411d981e128460940c98a0a14242e980c9098a0474066c5030a0a032c0668b48823b014406585030a0a14242e980c90992131408e8a6d157a2d441b48a010a0e12f40e181cb0c4a048c26681a48247140c2848b350a0e2d1424d84690236141c284859d0416115c1db83af0336324a066c0cd01d2115409184a1199a0b4c634412399ae0b4c635411d8a0614140658b49157a07fc066cc0f0942304c4ff845501d1032628180cb13e61c4438484bd0de60d2c36085030a0a032c5a4892b1252142459a8abd0a0e2d1427c813f02aa28ac1b68b1503c60c4c3568167019a2bc40da8123023a0c6409282af09b23f6440387b1019206e20dac5030a0a2d240b386ad03c6141c5a2813f0e3613e425183b3036a1da20aac5070a06032c5a2813f0a0a2d24028811f02ca03ac189860681d7185c00240cb81961414075831102a90336066877d20c10c4609f8733062625843ac8a1081d726f44d740cb8a0a0eac06583130a45032e1d580510ace032c18087170a0a0c4c18889f1137612fc075846b13d9032e25e81c30396069c1d5830100a21c4438487170196193c37786170d45032e028871b01960c8431a43ab8a0a0eac3ac8514875712f438887090386072c1d586f307c6069a1d5c34b15cd0c8602884bd0a0a14242e983ab0dd20c8480d819b0b3a115a190c5070a0a13fa065c5050982142429280cb18120c842658c130bd61fd47f58437183e2fe45c98265156d0c8628385050f3627fc3158320819707dc25e87110e12141406583ab181e1bbc3c887e3182614345de45258a4a12fc55d81ff14d5149655b81ff14cd13fe07485250c4a13fa292c5070a0a03a431284cb0a220ba429244578386072c0d2845702360012292c50d19990eae0e181cb210e0eac0d244c58a0614142608b4916a2131459d44cb8a0a304c60483a1181d130626084cb097e2d2a260cb4109822ce2291c83313e11326281850509862d445a484c91455130e2618a2d098228a2267cb6317d9130e26184cf16950306281850506de0b446358335189e097c0608abc8a2b2aec2608ac28a23335c1748c128a1b128421d8b3889ff14145ee8be107422f52074c31901d22fc218cc31918f20b4461144cd93fa11ca0fbc50503ee13fc266879689ff28a425f8a2489f714ec29785da830b140c2828b49145612840c28c9680a3140c28484008097013c028804a89eb002c5b744e78a96153c61141f78a0628ac281880b167505560fb815489cb0dec28187390d6a1292063c1e1018d13860f18681027a160429282ec89bb078c39686c889b708c4041441b820210fc20d44d1827e0f4225dc32b06dd12d60e481c10d9d12b62b0881080bf017c2c343d387a60692050c0a10b8a09320dac7ab03690fb61f690a6894f39ec16a8e5281bb0374012418f93260a84069896a8243117c88940938126063a076c7150e0e1a8a063c0c7027e01ac09080ec894b15ec4684251862a0942009c0130b51127e00986708927004c2bb4105802604120b9c01302e504a6009812888f7004c4544467802623aa228c01320ed1136009883a884b004c41e44218026239a20cc0130831009e009802682eb004c0ba4413802641e2207c0130b990fa600990f087cb004c80143d38026420a1dac01320510e7600990228727004c7f9439180263fa20d6c01303590e3e0098fe4871b004c7c0414d802605321c4c0130cbd0096009802486e7004c2a2435386a63dd21b2cd7105d236ba1acc8dd1b2d0d5e134826b1b910d4e134826b1bad0d460e4890c869b0d2c37143338d661daa18bc55d0ae9080601d8200842b156410a430f88ce44a2186c09512910bd62a1842485e716fc23d42f1863a1802176c31d094d0b0618582f2854f1cb43664293840a237a121c879052a0762102c28d03b107f61a68303071107ae30f81d883bf0dcc24c41db8d4208ba0ecc8fd03671a2484e81fb10d210120c5c1df1cf1056e6c582571c85056612982691b45050624183bc826317e41424121875e1f9c3fe83e90dfe2cfa046c5731361))) (q (q (ReplayFast.packedGroup 6 0x8c42d789931b760f0447a8db8847f08fc117860a847f0844132823f0422086c3aa423f842208fc132c03d0ff108fe0fc821104d609a46e0821b8fbe4302108c211045e086c11f81f91c86095c07a8d8a843708fc0fc8e4304b239e4111821a847f0844117823f03f203d40ac423f843609ac0fc82531da2088e30b828a843708c410842138ca60562108c1f914aa084472182591cf2185c0fc82571b16096473c860b1cee264c4fe8e6d078e20d2108ca5503f2094c1358ed10c2e09ac0fc82531da205643058ecf132627f476483c701ea34ba105c9650b3d03a607480ba83f30e040fc42078b3a08c20ffc2930b2a156c30a805906e507e60fc826704aa09bc1368e411cd2430c6c4406186fa07b405a80b301ea03bc1c6806108a2005a0fcce6104a609ac1348ec51e06430c6da41f7871e1bba045c9c31382271c4e5808b139d07d68688d9083af1b740474087810e0af20eac5c107c10746258835083972b645598ac91512022c54e41c383da01da0dcc397094e37720dac5010a4d067e310841a833b08a42b8829880bf017c0ce8e23088638320cec4370872384202fc7811c5100c600b84510061000e001805e8333000c252418d80060f4a038c00300e1062600185b4830b000c257418380061eda0c0c0030db504de00182b2824b000c842412380061a6a08ec00305f502ae00180aa817f000c05f41138006147a075c003117d03a600184f681cb000c31740cd8006189a065c00311ad02be001856e811f000c2e740898006135a043c0030c6101de00190c680eb000c0894059800641a2029c00300b10146001831a8097000c347404780060e4a01bc0031fad00ce0018f9c8063000c7cd402b80063e52014c0030e41005e00181d6800f000c3178206800b000c02f83ba800700140288033082200c400b80510066048c015802918462ef422089170cfa1a840c684e7000e30242308002800f001c02880330a120b641e087c30e8a06642c54029802e00a4174811d01c900a602880330a06141c3f98017023a06341108031008e06340158bf1005226fc16c87c30e8a0f04003874b200900ae01480310056023c0448a0500ee063407280530422001c27382e9006e02bc02389bf0d3a0f1c14c402b8062048c1c580510066141c2848c23019a302c5fa8bbd011228142208101031a2ddc273821b009600ac04387c10d3a302422d84610a5601d2043c1f50e7e021c00381f51f0a207439f856d01d608fc13d8c1f21822fe2047c03117b20ba4660405380622e2c1748b74808f00c465a82e917a900c60928005800a01440198463000a2c6c00b40058062308c64f82e3019631e45f8810d002e01440198465221a2ca45dc86a1000900c600b80510066140c2838047180a0ba45e88031180a0ba45e88051006600140ce8ba4808f014401982e505ce2ef40238005082e2e4a023c2e505ce2ef400b80510066140c28380318d42119424b402980a200cc206822300a6048a00bc029002e32340188c7b05ca3002018c029002e32340658c5d00a200cc60082e9179a04340cf803118fe11b40238136806300a40748c89011e311c0288033002e323460082e9179a067c2828507019631743128c83087a00c45d084bb0f3100c60148c010196317400b8c8d05d22f340868051006200ca074c02900a200cc00b8c8d18020ba43368bcc811f00a400b8c8d18020ba45e680cb18ba0cd438b81d105fa4292018c4652219005e01480cb18ba014401981d10a0e1c5c284862d0062063403b82fd1ee60aec15e8017011e300437583350426311c074852b0aca15841df8c7f1912320412f83c10eed03a631680510066118c32e40cb81960b341658029059e308c6008051006603a434b8463203503a602880330a061414072800508de13cc5c940cb8052032c16a80e918f6147464f40e9819603a401482d5191a049602880330dd61fda074c0cb02360abc02880e90065032e157802900a200cc09280cb179a03a65c880e882ab002c81f412582aa0494602415597a200a422e8c7a806301440188032820f11942e840cb80a200cc0cf84148063118c06540298602074438b82fd00520c0404780510066041c37582230a06141432c84630d2a13c4072817d03420b741638b9318262ff4018862d0cba2c5c15d8565183e0cd46048bf9087e0c12083c10718460b845de410785ba0b7c5f8402986021c5c0e882fd00a200cc38485030a0a041c23281830d463e2c01482df05ae060464f4029820e0554028803300a6304c6118bfd18120b6c08690a5087a3014886832b066a00a45c98bf90f32307a0c1c051165200ca083c30100a200cc7b9810708ee2ff41618c0482071f343f88102811f023c0c18bcd05ae2f420c1c2dd05c631ea047cc01011e2ef20aac2c9058a308a0a9c03f025d04960928c9f059631e2092c2d305ca3182091c5050a0e03a4312851117c1047628185070d42126a066c6210c46033460940eb8b5616b460787f517f103364ff8bfc81971a5480d40c983c61342060c6a106510146282850701821894028850301962d2455e850901923fac1cc826b0239030602885030a0a032c5a48abd097a1c44384850901821bbc26280eb019a3fac06440eb80a21c2438884bd01821bbc26288190199030628285070182114c31540c180a2140c28280cb1692) (ReplayFast.packedGroup 6 0xf1c6dd8db90772122c824429985260a642eb83b5220a13943bd8db8853309642ef8db91f821dea0fcc5710c06163c3c7882519de3e141f98dbb0ec615f40fc42598ac6177a12ac2a112d5088e03385bb005a088c069823f8fb60a1a111d0b90059086e2108046842702c4143409988e60aaa033c02d10d200b403390b70059020633385da80cf199c3ed903a809702242ef402d80ce0264016808104361d5411f825504de393460e898d0a1e025412485c30096088c1fe82590a6a14b42d1822d1a3a084c1e182c31d19084e29a852d0b4608b468e802f01c638ec027820d0a76307403987530e82186c07b803704263a341968fcd05de11d433d4213a022084c0024223847e09bc10d802d013202043aa82551c9a143c29a852d131a30742e1804b0b4608b468e80950492019c225822304b33e3474242238a6a0f0c1118e8c847f00b410d875500ce02640408c031cf20964721898d0a1e025412485350a5a170c02585a3041a08b471a8d13009e08fc07183fd053214d42a8889d078639bc161c3b70c36120c01b423f805a0264040821b0eaa39e412c8e430a1e14d4296898d1806170c02585a3045a344c04a824900ce112c11f82999f1a39b211fc535078639bc111c61b047e00da10dc0670c2e0262033c067013200b40408755044609541378e4d183a086a111c02d0eaa02640408c031cf20964721821b931a143c29a852d0b86012c2cf40678132020452a822d0b4a00b42ad829904aa019c86189fd1a1a088c1e1821b1c8d0a6604c855b0102295411685a5005a344c03390c313fa088c1e18e6f043715e42f04067805a02642ad806702b506761518be682ff01143fc409986b600b404c87551cf20964721850f0a5a39dc2a4821b1a2640dc736802f02fe0ab40ce8e34843700b404c875504360954137897f1c9908a6029807e843700b404c875501ea00b404c87551cf209641328e42842705b4865421184aa09bc7264099842600b404c90c313fa088c10882551c960a646864211842600b404c90c313fa088c10880e31cee344c72187e91c69084e04c80f504210266108802d0426056c860800d013223d410d826d19d60a646c6421b8132086c146409986b600b40ad90c1013a026400a800d17e603e447a80171cda433c1068e350ae208a46c580350c060ff414783c11cde0ace24283b8851f15341cd4229805a056c860800d11ea39b45f98099013a03e400b85bb0b4a0f041478e6e82b7056c12a826d1b090846225802d0422430c4fe822304520ab412a8e4b078e3432156ce77078e344a114c7df0f7d084601682130422086c12a826d1b0a33ac86083c7001a23d46c6421b805a362c6898257078e390c7368361218108460168211005a362c12b821b1c85088e73682551c89084e73b826d1b25084612a826d043636120ffc04f0ae208a4017854d042100b6040826704a609ac13482130446038c0168ed1193a37044c6850f012a14d429685c30492012c2d1859f1d56083411683fd1a92013c7c6861b1e2e00dc0ff83c31e36120c1db41ff8ab222720accf8d1e2d00b611180e30426094c133808102b2430c4fe8ec903fe08b46978ea3005a0f0c76586a10af2456a0ffc2ad042505662ad826702b216ec15681ff0bb50ab630b8a548447084c134826b04a6099c04082231da232746e0898d0a1e025429a852d0b86092402585a30b3e08b46a4844b0a6a3e3430d8f17006e0f0c78d823f89060ef400587f88447088c10941ff8c1e43042dd8471013a07fa109c26704d60ab478f823f042603d46a482531da2143c296903705323c5a156c25304ce08fc8618ecf13fa3b2410980f5053234ba109c23f04d6094c13382131da23c7c28780950a5a40dc78b844b04ef0f1c3df8d488427094c13390c313fa3b3c764844b07820f1c7658d2f00b6084a11fc23f04ce09a41358dc102b2430400688f51b7236fc13b8cef05330f1c119899284ef099c0ac826b04d23704860809d05320ff4301800d11ea36e404c8221174603e400b8d990ae209dc1e08dbb090a161213bc54f04ee163a14cc26704d209ac6e081592182003447a8db9013a02642dd8ba30b4a0f041e38dbb19de03e400b828f97d614ac2ed423f84ce09a41358dc102b2430400688f51b7236fc22583c7047d09de41487c908b108fe3ef8cee84231e3c2c7828f140d07e60448a00805b087c016804f00e61d6c3e5845881030204117823f04220a6428785c3131a09dc0fc8c03059108fe10882990a1e14b413b81f9047e40dc7364299810209dc10881f90eaa430400688f51cda0b0c11fc27703f202046898e7704720a62040c23f01ea084413b8755218216ec0068015013a092c159855b01020ab42ed42b384ee07e473b823105650a361468aea8567084413b8755218200340fc85af132639bc1e088f51cd909de108827705660b1c117850f0b86263488f82c9824623c2163c2110566143c29681f904d609dc8618d4904723c7c4c983c7058b40dc78b42b384ee09a413581f91b820acc161c617045e2952159c1f904d209dc1358dc10422430400688f51b7233bc11c8dbf05330f1c4c94277847e03d4134826b042207e46e090c10b76003400a809d049609dc0408299055b183c0ff429984d607e41348dc1042209dc2ad806684ef084413581f904d23704860800d1b7e)) (q (ReplayFast.packedGroup 6 0xa42108219204e136a06dc3870cea0dca03fc02306e20cec122837904aa08cc013827b03b20dfc84e8fa1037e036c329807f001e43dc0c642599b1e0f046c94255a04e009a0dac4d308e611fc24d416582ca06d211fc3c7078a3c9c79684391e51088e31c807508460542110c4990a32121c00b40ed898628ba009c01301d9084e03a901482f706641dd41558cee19cc1b9414b88fe121c00b833b06ee05ec80484df0965021624f8173097101ce0a582b6809717040144027a172009c118404186ae0f2a013c04104661d7c4d8807901a609ec0ec837f00460c7c4b883a50e2a1c3c00085fd0bf20f9403981ed002e009c00d824502a20dc415c8013090218e2013c27b03b20e9400083e50e1e1c54069807900f60dfc1c4802700ea012a039c27b03b20e9400083e50bf217f4387909d1362008c1bc836f002609141ea82130a2e0dfc069827b03b20e2403a807900f6008c1d283790e2a00042fe85f907ca009c009863880b73de40b0405780fa09ac039404b8d3218e2020c2310466203c119804b00460884042831f0bba1b7437686e90082015c02d83cd05020db419a815500d1010684e802300fe194c007803f0446206c0348fcf0572010419a81ee84470dfc0bf4221846602c4141802304420cd419e828701b60e94025837f00fe00fc2ee86e50dd200a419287af00d108862388282843309ec0ec8325050619dc33985bb06e5084e03c807b04f60764122833507120bd4214849481e70e94387871500f201ec069827b03b20dfc5b880f30712009c03a86388423006c0a841ff9c96095c6c941ef84a609a41b2419f890e126a0c7c33b013a02a20c5c6dd0dca00a20c0c32502ff1a4434f802882b70dec0914159a13a100a0a1c44d0de904663ab849a820707140ba811c81730e241f480a2816f1c2c38e861c813305342d8407395ca29146aa83c11ab9019e4388067017234ca033c3c1078634d201dc1890302177a01cc2a100e500b615087dc8047008c01c80670132025405b826f005a1efc689402d805a008c01c80670132025401d8103016e09bc0bf8e6d023242741e18e6f0c5215e41db840900ba123c10941198f7e0ab205bc03900ce026404a80230f8a00b4011803900ce026404a803b02fe040c08c8e85213a0f0c74686290af24044204805d17d6002c1e6851900ee02da08cc7bf0ca1040e01d82a1133101b614d8254807700e4011802d01a603d48138287000202c481b803b020609bc736806d0559040e01d8039005a034c1438001206e02c481380f500ce008c0368650807700e401680d3050e000481b902701ea038c011827b14c608341ad8d131c6a00ec736406d83b61f1a033c039004600b44fe909d16e204643558103080602ec05e861710d23e84005804304660f64033806d00fa28041dd4119a04e0212081c5dd0816101405d80bd03de13a47e880df008606f403b83d882031c3438186a28133008c108818a809f02247e984ec807700bc027803a810b034c333823e80e70a8c4ce40419bca026201cc02d0072409c016803901a6008c020875480970a8c590404188f20a1a01cc0230eaa056c2dd8059007100ee039889d0ea6146c3d34039807209b4011875502b616ec6c9803b19d601041e38d8d0ac623d412c830f0746176c00684610c32259c0544041805a008c3aa803904da00ec0208d8d0fd608cc03382868083008c01c826d1b2600ec6758d831116180c0ff403b804600e41368d930eaa056c2dd802d0076203c6c683c11b1e016c3c283f1090642742388fc10096101201dc023007209b46c9875502b616ec016827b101e36342a6909d1b06155444585710c0623b42c788251f0a0fcc6c78fc10ec6100c27285de8073008c3aa815b0b760164016909d00461d540ad85bb06fe39dc01d80391a260ab41e28e6d1cde158c3f58259050e11c435a85db00ba18640cc40398076008c73b8755101e39b41e08e6f00b600b484e83b908ea008c0ad8755225a39c473b8d8b0b761534859847d1bba39cc080843f00721f043f88103033e39d41618e7a8077008c71a8e770ae208640168d8b0eaa00ec4458e6d1f4223d4020823300cd01662ad8894807700d414786031115008e016826704a609ac13480591b823b4404a80230076034c81382870bd2000405887c703b61c3c149803d01e601e40ba8027068900ee011826b04ce094c02c8ed104d23704016803b02b242741328d4907863c6c2bc83bb0c522fac02e800b079a1024042851900ed00ee011826b04ce01641348dc1005a09ec84e8eab041e3e3478b803b111617d47d086291e360fcc08c80670f2a11d431a87c90d7e43a2011c26b04ce01641348dc1005a09ec78f8221213a3aac0c780d3050e0004058867d02863e14412802304460b120a1c14307e6352440d8f1a831f099c02c826b1e3e094c76882691b8202540c7817f04ee3c5a0c7c05904d6099c755802d1e3e094c76882691b8209ec0bf8f17031e35240ff82a50f9d088e1e380f51a91063e135826704a60164768826912fe3702033c29b031d01660338059044600b481380bd0ff2010c14c42c38ac21b9a14ccfa1038e4274813840303de45720fcc75d12d90166111861704ce09a46cc820f005a088c7d080db038e427403385bb11da409c2fa827b1b7e153c30c805903f2100c14c8cef078a) (ReplayFast.packedGroup 6 0x6c2ad801d14aa183c30a802303d602947c680e7015e164c04a821b0bbd0256011801b003a295430a80af0c1e16dc0914073803a008c053819303da26dc00d801d014a008c7c680e7012a143c03988f0812b015c0298094814f029c00d855b003a2954307861503d602940118f8d01ce02bc2c980bf0baa086a05fc55b0c1e0dd42ef86bd024502be2ad88f10b46075c2ef40a7a19600744db8a5503d6006c04a850f2216263429a852d0c3600dc34685a2812b261402b40938aba1b640754081806e0dc2033c1890bb501062ad88e90bb21b9436e80ea803b010400d855b003a0204033408d8086024a042c55b0415010600e8205003602bc033837f01a6025403c807b2242023484e83a50082000405885fd0d2a0d4c20081f1091e124411580a7087a110c04281f5017e09ac7ab40af803a081400d809500ce0e9400083e5062e03ca039d11f00e5025600d81db0129028e1868122812b1d7c0334073861a26340914067803a067202bc2770432055c039401d803616740118057003a06841ff849d09363e340cd84b5032602cc05a80b10b32186c138819f0902053401484730a861b6432b401d8036185c00d859d07fe126c00d859d01620ffc24e8057055200742cc859500460dbc1bd861b07fa03dc0778067006e1c340cf84930b8e09c40bc8fea806f0dec01480370319019e1868095029600a202dc70d015d015e813801b00ae186c2ce80b10382008c30b829f013200a41ff849b0cf20c9402d405787fe006c013859d045a058424d87571ef1009e30b801b804e006c305806701ea015a033c0570036433c0138067053e093429685af1326441412c40678036009c02b85af219e430403389928037009c016805701ea006c058805700f60a3c01180a30e6e187437486ed0dba23d4067810317e6094a081c3ff0c3a01ec47a80f1005204bc0da810b02a5033e058873707fe015c07880230c3a1b7437686e9004e0db48328253005204bc0c881b48147009c051829f03f6015c14780b701f2040c011809900360ffc24d80f1002e053c058818100ae0a3c07880f9016e0a7c0fd80270206005c0a7801b00b5028e00d80b100ae0a3c013802301460264860818f17e6033c1ff8619025f00a407c819f002d028e0118379051e186414781ed07fa006c058805700f601e401180f107fe23d424d827d04a6104c1c880170146067c2e98fd306e1006e02b80f503de08c43488699063e0a3c39d805700f601e4013802304ae07ec04c812f016e18d47e4820901f203c4028800105e60904263839d04221d3400d822309de103c2138150825f0a3c013805700f61cec118869103de095c1fe80230d32175c86085d517e6419400d8f830e9a05ec1b6812f00d20a3212bc057004e008c14f85d70dba3e0c12980290f16019c146425384ca094c12b823c84cb2fdc1348b9683df08c43488699063e0a3c39d805700f2009c011837106f207b410880f503dd084601b837b03f60264126833513ae00a400d8077000208420f7c20500ae008c147823106e20dec1bc81ed07fa0a7c0b686910d320c7c39d807b01e218440c08fd30672174c05c802b03dd05ee39d807902f5019e14f8057101e019a113c413034902662e18098815f171c0aa407f8222021a033c067015e0f0403f41ef8a5207bc1ac825711b501fe03f825304d2369a10cc2191d8e094c734421984d6280a108c1510902103a0ffc0150421051e17b8028815f099412982691b49026619e824a80af009c02b802c80cf07fc12982691b55015e11380570e92172c14780af07fe07b41fe802700460a7c4eb82f30a6a187402e87050e7606ec2e5814680af009c1478227015e02cc05a8023032602dc138823307fa07ac4c980570132019a057c023051e089c1fe8267038218640dd85cb015e05ec0138749019e430411982191325051e24d8147093a122422a829084cf0a3c11383fd0046029405980b50326066c11989fd01ce09c402bc02703d6264c04c8056844f0a3c01380230466089c15180010bde0a943ea824d001a00547c183f104ce264a152c023051e0a8c013898d21960fc41b58992844f08cc147861107fe009c011834b06f20dbc0f589e50bae1754044842102aa0c8c113880d15cd05ee0bd8553077507060e081d301f50a8e30e873706f10a6600183bc852307b40d2428f804e0672033c28f06d5015e013807d00ae094c8618066851f143c022852d1f0509de26a826b17dd09c607b80ef002d009e147802710d1086610c826904ae07fc03f83c51a1909be2ea87370bae1b74136c1550051099e13b8267100a0f1c3ba4259883e09c41358258804f09bc147826d205e1cec38285f5004e0a44193830902c10a4614381cd05d509be147826d205e025439e873b004e1efc81387e504dd09de13482710e862dfc7cf426d804e008c13b86dd051e175c2dd81d90652089c136428f804e2822140c2a914b909ee33c849a84ef0a6c2ee826da04e009c13641d98bea09ec0ec837f0e761084014426f80460d2c3b382a112b22714362426d854225b212cc2591b19099e6e28dc7078a33c2132c2911c8901fe6c782571c8d009e013807f10d10956222805e848b017c22489e284332f8c12981ff183633aa0c6c6b906e501fe011807f004e1cdc81786dd04661cdc81785d70b7609ec0ec85f506fe)))) (q (q (ReplayFast.packedGroup 6 0xdc00280d7000226d4525872d006a28e41fe8a3f147609fc3ab8a42806b000406b89b5006e292c0f180490b0204f41538681109e211c3b887a3067d00ae1ff802b006e001408c402b806e00d42c0800501ae00044e48a3d045e2e6403180f901e202fc0f1802b00762b8426e8a96807700ec573403f93920c745604035806e00141ff8119007e001401a823701e203e407a803707fe02dc0008b99009e2af201fc0050462172401b80d7000226d45268a4b03c600fa026c0f901e2005a01bc037009300141188034807701dc82b40378b3a00d200dc0db005100161ff801b0092167401b87370c2e0014149844d004f1924013400580360c0402480370b3a0c94309837d0e6e1604000834b014e016c22680290cc200140ee8608800b006c30983fd06fa00dc39b80490b2a08b481381ed06da00140268061037600ec3a4405b95ce23ba01dc6170c260df439b8599089a00a433c805b074e138c45e81a4806f0ffc024801b0b3a16642ca85810602000430d86130076272455e81e515ce0a4c5be8661006e1f82024c0c10037006c00080d7046628f200dc0f900c60c04000801b06fa0ff41ff80f501e201fc01a831f139201244778ae1155a2b140f1872d0abe061c56a8a19029e104c00b404980f601e41be806300020124866813b002e018c866813b0e6e000405883a90bae1754149815502ea02ba024c8f3014e1ccc0c3834b0092028c50e407f86fa018c18080d7000228f418f89c900761cb402788ef15c6061c1af8a1905da104c09d8016809f00ec39689c900f601e403190cd009204ec08d801701ce0a4c094817502e61f84076403f86be1b4201dcae906be029a01ac0d7000228f200dc01b064900ae015813d152e0cdc54e402b82be1db43dc80bf072a033c1c1401b80020154000830100c6409c07983ff01ee1cec33e80f101ea0ff431a880f007e175c2ea804f08420224832869900360dbc0ee802b091a1614045857f21aa0ed41c7815f0de61da43b684bd089e1e8c40986391fce0abc54b909b15a900ae31a85d50bae00041808063009e1084044836f0e761a64813906500f6125401580350afe0ed410d838f085207240e786f30172122425484ee806b04cc24a86990ec611f429b82bb006a03fc1838a8f05622a7a01ac1330d3200ec093805e80572b3c4358ae6803701ec03c80d70002038c228879d005613ac09584550272006a015c11b02fa018c1808603092a1744084802b0852043c60c80ff076a12242b483ad139205743b787d907921634414882b0ec21e34100823d17ee00d48a2404f91aa222436588ee807f03cc31a80010602018c07b8a0107ce1d8c01f86990d2201fc246808b21aa013a03fc495026601a47e782bd02921222027c1cb0116218c067839e807f0004079873b0c6a09f450087630602018c07b807b00f2114434c803f091a192c1b880e706f601fc09b8068807f1a4431a827d0e7601ec03c8495009e089c01f85d10212039a027c04f06e204a40838109021e122207bc9c7151a1b2c55640f380c60c0406b8001136a28e409e83ff072a291a05ac0b31a22085c71940b3841e087c10e8d20804b02cc05a802481d70ce408940e786f2070c1b840d78002409c41b4077827604f403b88e51539034e38786f4819f212c57140bf8e5a1c9c57440af8a420bfa053cae715c1028e08d8128813b05542bf409983320a6201fc293035206ac01f8450812b097469740839b220984724408184e6096c6d4405d9d9a36f412e8e74800b0174002819301f501be5758b031646279c0378a6080e73b14730825f1e0501be10182c080db3b1c12d8f0280af170c014400380060acc00b404d86fa092c08e85c3028d00e642c8278804f1cdc37840238baa175c1c7826c8037174c05c4001800200e4013801a803b02745c1401b80e60dfc00e80010486006c01180ad0bea01342cb85930e761a340238080809b013400e8328809b026400d806d0d4201cc1bf806d003600740008023015a029c2fa8083096e0134051805680db007419480230002006c00e80830162182c25b804d014e015c186837f015a23c41c2806d07ae0cec19a806f1f6e126c24c873d011e3e341fc851301fa11cc4188633083901be00e80a70002006c2c0802306960c2404a806b00de1b144b481e30d01029e150800105362562039c01d0002182a00ec01d000200e200ec01b0b3a0074039822d1f42035c3df80998ace0582039c01d06fe006c2ce80b100e61cf4011822f10d23e8406b8949005206fc4b885990002090c04c80a70cf20554123836f06e213a40d284670931029e00d822f0b3a0c9204cc37f01621cf401188691f42035c4a480290cc20fe47cb823b01860c04000824300363e3405e804d076220c439283250cf2055433984990866091c239863b0132000400d858100460d2c4fb8685108e1eac150895f209a257204cc00100361604011834b05420bc44d389a5132e078c27e904d02ce1e4a04acd1104d6351a039c01d00020562016c5c706e500760168001800200745044001a04e006c30b807300360004309829f003a006c0118099012a433c0ad8248812b008c04c800100360704091407387fe00744db899506c62792000c001003a0ca400086a10035000603980d3003a006c813828700021f1a039c02300e6066c140407380e6) (q (ReplayFast.packedGroup 6 0xe61be914b064a12443509143216608ca016c19b024602f4235871301d5004e1bd80bd0b4d003e0098739005a001430885d50bae090c007810d010e0df405086b501d9003e01680050486004c2eb85d50c22146439c84e90072003c23586e90dae06b41a881a8801f1ce4009800f005a001430882430bae1754774834b0dba02840008075151e03a456040398336048c2358ee8805b004c007873909d200e4023802d0336045437987130d6a03b477440478026003c01c873909d20d2c08a86f30e261ad40768e50807311ac083402d802613ec2d38843001e046c0168fb7003d00b62d38013001e1f4c08d8f79003e122c088805501520d3a00fc0010269004630b8084801f004c7c885190e7213a4248848f2286044402780a90022066c00786170ab6016403d868d220e13ec2fd820d0312210c0e983f7080a038c0a080fe801f004c00886dd0dd206441a584910a32450c2478f9102361ce435180af0cde19ac3348137028e016c0e6800f00fa0132008c4910a3213a402781110152004439c802d003e072438981a90de6048c07a8695046a028a00fc18900b21a8c2b0801e805b1a2c06a401f8d4606240338611027d004e28c873909d201b424880110222013c097810112421a2c326801f002604f40168f71007205dc54f81fd151d00b604680fd01ba048a00fc24f049214d42df837f008d004e274873900da04bc08086d90696191c32684912286123c06483f90026007c01640c9823603220a0c31306060be44ef410182021bba097c06d09220044247811b0e7213a434a86f70dde0d2c21280c980022ae44e480c9157d01b63e9811b00da0d2c0cd812f0916159c0b0813595822ae409a89c8825f0db41a5811b000201562b38ac113922aec54f8ab70e5a19040f184fd02ce1ab41f6838300aa2edc54787b5036e198484a406d9f221f4c39c84e90dee1bd4069813d08d619fc35a86b101da12647db81111ef2093c097806d1135045638a871d018a019c069404d9642051408a89e6801f1744026800e80831a84020413f88d61b5c00d8071093104d609f872d00a9014e02990b3034904be77e8eff1e020e8477d40b58dee2524471406980d2222a010c0b5080100460088021026903fe07f8b9f17fe1f5c62240fb93620552069c70701a503e6072801b086503a627089c880f313d42b084050bba01e403385fb02820fda060c0c101f203a2079c1cd080a177403c80c501e502563ff812f04e6025207cc0f9047e03ea07bc06b01f1032639880c880bf035407b4037806e017a0aac0050291054e0f98f82822b1cc402a407f822a11cc03f414d8902084a0a5c005007e0e940a4c001175a2afa0a2c3cf13d205144ee414783320ef2051c0050145015e1a8834100ad02e620c80b8828741f41f0413d8e164222079cbeb07ed01f600c807d05be03ca09cc2851fa217da005c5630bb617ec03c88f50b72002c85e409d8bae175404e8022820f158409c40b18162041a09dc03f05160dfc0144123906203f2043c123010d03a60008342817b02f402180e8827313ec32d413382220f7207ec043026903ee07e80fa80470df401140eb8e721d42040c7030101024e11084d280471cdc01140838dc2024a040c70f01d50176040808300b904be3f68d1282531b1c55f40818102017207cc0f91aa5049e0ef8324801f003c5c0410382060854743854b1d05048e1bd82b8823b00ac36141198916428208ac5130055044e84e83a508090426119832881bb042413840658136019206cc0d901b9031638380c481ab1c1406a4111801a30aa085c1df064d041e7368eeb05a63c62081c2150aae153c79e40fd915e3ccc21c8f3c81f73d7479b843d1ea903e63f78d510872355a07bcf7105fe06ac8058842813f16e404f40e9832a03a2079c29d10023cb41e28f3c81e30dfc305409181220fda059c737016503b6086811281cf123c1dc407380e6160c002823703f1006600c81af036101ce039859d01b7001403a40b3800a090c0a14073845e01cc2c08005016625b453889bb14c21264035875700c6296a06bc0010955033e23f818480e7159c03983f9016608bc002896d14e226ec5308a6509161dfc53440c193320a5457540b98db201c2009c005048617bc2f880128097012c7ef4073845e0014201909d0c15015e88f805707ad006678580191a7d01b603680b900e502fe2fa847a816b001420140b3816a02cc11240b984c609d4720406d80da39a201bc037057d02c605882e505963bba058ce87059e395202fc34d037100ee0cb8193002d00de0888036805700ac02f8447007502be38c870b0d45009e0e88026814f0f7c025c5bd0095028e01f903b02e102861be826c8117028414f407f95de0a5c59e407b8ab6168429a881480cf158436f806680f314ac4b240778002211203ac0010a7d018e18e84dc80c31cb40b1405b8bae1754002824306e501560f183d0809f0db43bc404989c622f201fc00100a900b60028243005900ee21d82551e6900de08a8016806b0ae421482ba803f0ee400f402d873a00b2015c9e3048a3a0402f402780ea060a002c001006e00fc024803700561cdc0028035004e0df41ff861304f6295c2268028804f00dc02480350b0200ac00083ff0c2e2724149844d03c6009c1a580a715ce1a0454b40278e6e009a01ac0490b02) (ReplayFast.packedGroup 6 0x3600081288013052c004400b8c2e02ca004c37f01ad001e4338bcf0069000e39c800700120014121800300161a5432686470209002e003800909d21ce43778003000a090c212883e8007002400280d7001200142fa873906fe002c06683f9000e000c052861d2222122c0008aa9156a25f455c80c71391000e00480030a3213a40d281c71f41002e00384e90dee0db4004837f085e014400788688013001c00185190e7213a400983fb001206ac0d2816b00160c3c37789490029002e00184e90a3200240d2816902de05ac0e481c70356004c1fd8243000e1ce40068491091e02e4216842f016a029c005811c801b000c27480090356169c00983fb0486001c39c800d0916004400780159fa20a2a006c00309d2146400481a502d6071c2d3801307f600342f481c702620a2a006c00309d2146400481a5038e06ac2d3801307f6003c7b7828b001704e437c40098026005400484e9000e002c069801300061ce428c81a720e2015c7e8801307f60a2a005c03f002600341fd82430172020c0c988310db213d428c87390052005c005801908a6191400e83a70076054417b82310ee5007637c828a8033003436c87390052002c00983fb048602e424c400b8e7214640098193001a1b6400b83fb048602e4041800b06960054245847f179e024c1928f7901be08e400c806e802f120c04c400d802600541fd800700061ce427483d50dde002435986af106204640c1800c802b0fec003873909d20c3c82a804507aa10bc377848b066602ec27a871302a6012c048401382961012007c0030a3213a400740118a6a14b483e81f6801f0f5c00a400b8a3200f407a82288013000c27484b4800f13a40018013096a004400786dd0e72001c2ad808f0bf600ca003c4e90006004c25a8011001e1ba436e836d001600243e985190e7200fc0c5801710ce039423f80cb0866001c215806901de42a200bc00f007e004c00886e906da000c28c84e906ba00ac03f82ab0cce40ec1ec8015803a0692009c011001e002c28c84e912b6203c0c981bb0809004600786dd0a321ce427480050c2217542eb861704860284008895b209244140e3818f09223f5419282390c15004600184e9096a175c00786dd0c221ce400282430baa1ba400487d300061464274818b0036108400981a5038e001c0084013801e1b7439c85d50c22175c00282430036062c21086e900121f4c001883101f200461ae8498801f000c28c84e90356069c0e381c902d605b43df800f0c22185c00886d700e2042403940118a321ce437986af006d003e2748003035614640d3816d07b205a40e481c700121f4c39c84fb022a003c81d89fd0022035408c802700fd004627480030356003c28c81a7022a05a4149802509f605ac3df81c9037a002c39c85610dae01c432d848b01960342007c4050017000c28c84e90016069c0b681c9038e06ac1fd83f9001213ec03c803680170fec1fc80090fa6000c27486e909f6003c0e38169031e3f44008848b00160462008c4fb209210c408e400f89f60fec28c81a512b620c408c8431001b00ac15540098006146427485b91ede06940d3895b225e025c7f1836d159a19141f583f907f6016443380688007000c00780090b7200341fd8132801b000c00485b9001e1464008806507ba003400a81252166016401c823901e1004600483f909f6000c1f783f9003e000c00485b91ede003c28c8017029a191408883de8013000c008800901f50046001801100131ce40048fe106da4022008c0110c8a003c001873909d200fc06b837f1fa20a14009802901361bbc345814280273f44142809b03a90046007873909d2004433f901f0d5e1bba008c03f021e003c001873909d21acc02486ef091e11fc0678121016e04ea007c4e9000611ac22a8645001e169c39c801307aa1bbc358801120120d2c245849102360a2404581348027000c274846b08aa191400785a72012174c19883f907f6004a00fc37f0515004e2dc82890515004628c84e90dee027c0d4400fa25e066c37b40038296003c7c887d30a3213a401c8013039a000c248848f0d221a64088812301561e1c7b88011016a0132008c03f0315000e00981cd038a13a400780390486146400f8011004606a402181230176122c23581ff01e603141fc80030139008e00881c509d200e428c819b0652014c119401f802607140078023003e0c92011c51909d206a437b846b0245007e08d8013029e0d2c00f401389d2003c01c873900821244095846b00261bdc377842f01022192009c0410922004c00780230a6e210c877832480470104248801108d604ac096848b0a3210d4007802d002613a47c8803904860c0428586c102fa008c27d8405108603640188017002a064405480c507ee0eb4895802f155227244be8ab91582078403583da805f040c04a805d09b202c4404802f0e3d008e308802306490106007801300821a6449081268083003c8a190b3022200b400984e91f221f4c02086b10d5e093c80f8047009b0a7c55489c912fa03dc55b40478d5e1ac4387851909d21b7402c8f6b050a011c1fc80c101ce017c192404780b208cc0564041a28642cc088801309d200e428c87390de61bbc0c880170082011c1fa80ed07ea05fc119810a808f090c20280e10c2217542eb826f03b20c92020c6170081))) (q (q (ReplayFast.packedGroup 3 0xfc0078011050e073400e82ff055e0a0c11d81bf002a052c00680011392078c18f8ac10602007c561835f21fe1ee43da87a10f56068c197811b023e2a7c5088233056a0cd4816803d017d007e1418737011211c48174019802a0044007814b000225f418f8ac11392427455a83010031007600a8011001e052c000897d063e2b044e4909d156a0c0433c801995721dfc5544017800200144be81e107f22ad4554830b20e5005600a8013040e004200ac03f001e044c0008ac1002208c400089c9000a25f40f08581155201ac00089c90e5a0c740318fa9151e1d5c55c401382960032008c0db00ed003e0a4800501ad) (ReplayFast.packedGroup 2 0x30c55a800b000e2a3c0d98737003e40bc010870d0b76175c001859b0036284455d81651571002e000800512fa001c5478015060200442c0859d158219940f48abd03ce0944304851315860d2c0054007807e0044007909d02960a1c141800d039a007417f8019004616542cc8629179e001c12381168047)) (q (ReplayFast.packedGroup 1 0x2a3c4e48021002e2742001c001000a25f40f380150602000c56190ff0f7221240038a8f0c7e0182001c00900022aa4007909d007e0a0c7cb8287038e) (ReplayFast.packedGroup 0 0x13000200140018ac0800b0004007909d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25581 : (runProg 6 (evenMask 217) (s25581,get4 s25581 0) p25581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h76 h82 h83 h86 h88 h90 h96 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s25581 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z5040 u76 76),Z887,Z887⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z6188 u82 82),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨Z2855,Z7106,Z2855,Z2855⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4036,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1176 u83 83) u88 88),(R Z5321 u86 86),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u108 Z2219 108),Z6460,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3082,(R Z7253 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z415 1),Z4348,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z5595,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6735,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7639,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z686,(R Z4792 u86 86),Z686,Z686⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5992,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2647,Z6900,Z2647,Z2647⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z983 24),Z5124,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2110,(R Z6230 u82 82),Z2110,Z2110⟩,⟨(R u49 Z2920 49),Z7159,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4108 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5356 u86 86),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2300,Z6536,Z2300,Z2300⟩,⟨(R u108 Z3117 108),(R Z7292 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z472,(R (R Z4593 u38 38) u102 102),Z472,Z472⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5758 u38 38) u100 100) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2516 49),(R Z6767 u83 83),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3263 127),Z7731,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z717,Z4886,Z717,Z717⟩,⟨Z1758,Z6056,Z1758,Z1758⟩,⟨(R Z2696 u100 100),Z6934,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5201 u86 86),Z1046,Z1046⟩,⟨Z2146,(R Z6292 u83 83),Z2146,Z2146⟩,⟨(R u26 Z2981 26),(R Z7190 u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4196,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1287,(R (R (R Z5388 u38 38) u86 86) u102 102),Z1287,Z1287⟩,⟨Z2351,Z6600,Z2351,Z2351⟩,⟨Z3177,(R Z7396 u83 83),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z524 15),Z4684,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1493,(R (R Z5801 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2537 113),Z6820,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z7775,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4937 u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1821,(R Z6108 u83 83),Z1821,Z1821⟩,⟨(R u113 Z2743 113),Z6990,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3880,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1084,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1084,Z1084⟩,⟨(R u108 Z2173 108),Z6408,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3018,(R Z7227 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z349,(R (R (R Z4280 u38 38) u86 86) u102 102),Z349,Z349⟩,⟨(R u26 Z1304 26),(R Z5413 u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2381,Z6706,Z2381,Z2381⟩,⟨Z3216,Z7486,Z3216,Z3216⟩⟩,⟨⟨(R Z591 u44 44),(R Z4752 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1514 32),Z5840,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2572 113),Z6870,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,Z7852,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),(R Z4988 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,Z6148,Z1923,Z1923⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7044 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R Z5054 u76 76),Z940,Z940⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6196 u82 82),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u24 Z2874 24),Z7126,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4058 u76 76) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1181 u83 83),(R Z5326 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2241,Z6488,Z2241,Z2241⟩,⟨(R Z3097 u44 44),(R Z7257 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4436 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1399 32),(R (R Z5622 u38 38) u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6747,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z7646,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z692,(R Z4797 u86 86),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6020,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,(R Z6905 u82 82),Z2664,Z2664⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z989 24),(R (R Z5160 u38 38) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2125,(R Z6244 u83 83),Z2125,Z2125⟩,⟨(R u113 Z2943 113),Z7169,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4126 u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R (R (R Z5373 u38 38) u86 86) u100 100) u102 102),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2326,Z6548,Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z7340 u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z481,(R (R Z4605 u38 38) u102 102),Z481,Z481⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5779 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6776 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7737,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z721,Z4901,Z721,Z721⟩,⟨(R Z1762 u100 100),Z6064,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,Z6942,Z2700,Z2700⟩,Z3579⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R Z1070 u86 86),(R Z5205 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2156,Z6310,Z2156,Z2156⟩,⟨Z2994,(R Z7198 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z315 15),Z4224,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1292 26),(R Z5396 u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2358,Z6624,Z2358,Z2358⟩,⟨Z3194,Z7434,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4700,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5807 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6837,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,Z7793,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6120,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2753,Z6999,Z2753,Z2753⟩,Z3639⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨(R u24 Z1088 24),(R (R Z5279 u38 38) u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 Z2177 108),Z6420,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3045 127),(R Z7236 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z364,(R Z4288 u86 86),Z364,Z364⟩,⟨(R u26 Z1308 26),(R Z5417 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2390,Z6713,Z2390,Z2390⟩,⟨Z3221,Z7577,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z645 79),Z4771,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1518 26),Z5861,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2594,Z6881,Z2594,Z2594⟩,Z3432⟩,⟨⟨(R u15 Z767 15),(R (R Z5015 u76 76) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),Z6160,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),(R Z7050 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R (R (R Z5079 u38 38) u86 86) u102 102),Z973,Z973⟩,⟨Z2089,(R Z6210 u82 82),Z2089,Z2089⟩,⟨(R u104 Z2888 104),Z7136,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4076 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1186 24),(R Z5344 u86 86),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2280 108),Z6496,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3107 108),(R Z7269 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4500,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5647,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6752 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3255 127),Z7657,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z703,Z4806,Z703,Z703⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6034 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2671,(R Z6913 u82 82),Z2671,Z2671⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),Z5175,(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨Z2134,(R Z6256 u83 83),Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R (R Z7173 u82 82) u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4156 u38 38) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1236 26),(R (R Z5380 u86 86) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2340,Z6562,Z2340,Z2340⟩,⟨(R u127 Z3152 127),(R Z7358 u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4616 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1470 u31 31),(R Z5787 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2528 113),Z6783,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7755,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4914 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1774,Z6088,Z1774,Z1774⟩,⟨(R u49 Z2717 49),Z6969,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,(R (R Z5213 u38 38) u102 102),Z1075,Z1075⟩,⟨(R u108 Z2164 108),Z6336,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3005,(R Z7215 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z331 79),(R Z4254 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1296 26),(R Z5400 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2367,Z6664,Z2367,Z2367⟩,⟨Z3199,Z7442,Z3199,Z3199⟩⟩,⟨⟨(R Z562 u76 76),Z4716,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1503 32),(R (R Z5813 u38 38) u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2547 49),Z6842,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7814,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4947 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1893 u38 38),Z6128,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2776 u38 38),Z7033,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3649⟩⟩,⟨⟨⟨Z162,(R Z3986 u86 86),Z162,Z162⟩,⟨(R u24 Z1092 24),(R (R Z5283 u38 38) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2182,Z6438,Z2182,Z2182⟩,⟨(R u127 Z3056 127),(R Z7240 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4300 u86 86),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1364 u31 31),(R (R Z5477 u38 38) u102 102),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2397,Z6721,Z2397,Z2397⟩,⟨Z3225,Z7604,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z656 79),Z4781,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5956,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2598 49),Z6886,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3437⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2009 104),Z6168,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),Z7079,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z977 24),(R Z5084 u86 86),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2105,(R Z6222 u82 82),Z2105,Z2105⟩,⟨(R u104 Z2899 104),Z7144,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4092 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),(R Z5349 u86 86),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6520,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3113 108),(R Z7288 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1411 32),Z5706,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6756 u82 82),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u127 Z3259 127),Z7696,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z713,(R (R (R Z4859 u38 38) u100 100) u102 102),Z713,Z713⟩,⟨(R Z1734 u38 38),Z6044,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2686,(R Z6921 u83 83),Z2686,Z2686⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5195 u86 86),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2142,(R Z6280 u83 83),Z2142,Z2142⟩,⟨Z2961,(R (R Z7185 u82 82) u83 83),Z2961,Z2961⟩⟩,⟨⟨(R Z295 u102 102),Z4184,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1282 u90 90),(R (R (R Z5384 u38 38) u86 86) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z7367 u83 83),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4664,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1480,(R (R Z5797 u38 38) u102 102),Z1480,Z1480⟩,⟨(R u113 Z2532 113),Z6792,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),Z7765,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4924 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1813 u100 100),Z6100,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2732 113),Z6982,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1080 24),Z5221,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2168,Z6348,Z2168,Z2168⟩,⟨(R Z3014 u90 90),(R Z7219 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4268 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1300 26),(R Z5407 u86 86),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2374 u38 38),Z6692,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3210,Z7458,Z3210,Z3210⟩⟩,⟨⟨(R Z587 u44 44),(R Z4734 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1510,Z5824,Z1510,Z1510⟩,⟨(R u49 Z2551 49),Z6848,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,Z7839,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4951 u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1918 u102 102),Z6136,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2801 u86 86),(R Z7038 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3656⟩⟩,⟨⟨⟨Z173,(R (R Z4014 u38 38) u102 102),Z173,Z173⟩,⟨Z1096,(R (R Z5317 u86 86) u100 100),Z1096,Z1096⟩,⟨(R Z2212 u44 44),Z6448,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),(R Z7246 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4320,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1389 u83 83),Z5489,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3229,Z7632,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z660 79),(R Z4787 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5968 u83 83),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2623 113),Z6893,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2064 104),(R Z6176 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2847 127),Z7098,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R Z5044 u76 76),Z922,Z922⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z6190 u82 82),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨Z2859,Z7114,Z2859,Z2859⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4040,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z5323 u86 86),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u108 Z2223 108),Z6472,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),(R Z7254 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z421 1),Z4356,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6737,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),Z7641,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,(R Z4793 u86 86),Z689,Z689⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6000,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2653,(R (R Z6901 u82 82) u83 83),Z2653,Z2653⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z5135,Z986,Z986⟩,⟨Z2112,(R Z6232 u82 82),Z2112,Z2112⟩,⟨(R u49 Z2921 49),Z7162,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,(R Z4112 u76 76),Z244,Z244⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5359 u86 86),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2302,Z6538,Z2302,Z2302⟩,⟨Z3119,(R Z7296 u83 83),Z3119,Z3119⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4596 u38 38) u102 102),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5759 u38 38) u100 100) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2517 49),(R Z6769 u83 83),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),Z7732,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z718,Z4891,Z718,Z718⟩,⟨(R (R Z1759 u100 100) u102 102),Z6058,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2697 u100 100),Z6935,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1048,(R Z5202 u86 86),Z1048,Z1048⟩,⟨Z2153,Z6298,Z2153,Z2153⟩,⟨(R u26 Z2984 26),(R Z7191 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z300,Z4204,Z300,Z300⟩,⟨(R u26 Z1289 26),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2352,Z6608,Z2352,Z2352⟩,⟨Z3183,(R Z7397 u83 83),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z525 15),Z4688,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1495,(R (R Z5802 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2538 113),Z6823,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,Z7783,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4939 u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1822,Z6110,Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z6991,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1085,(R Z5274 u100 100),Z1085,Z1085⟩,⟨(R u108 Z2174 108),Z6410,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3024 63),(R Z7228 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z353,(R Z4282 u86 86),Z353,Z353⟩,⟨(R u26 Z1305 26),(R Z5414 u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2384,Z6708,Z2384,Z2384⟩,⟨Z3217,Z7487,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),Z4765,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1515 32),Z5843,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2573 113),Z6873,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3380⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4989 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1977,Z6154,Z1977,Z1977⟩,⟨Z2806,(R Z7045 u82 82),Z2806,Z2806⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z5073 u86 86),Z941,Z941⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z6200 u82 82),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u24 Z2877 24),Z7127,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4060 u76 76) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1183 24),(R Z5340 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u108 Z2269 108),Z6490,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3100 108),(R Z7262 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4456,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1400 32),Z5627,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2454,(R (R Z6748 u82 82) u83 83),Z2454,Z2454⟩,⟨(R u127 Z3252 127),Z7649,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,(R Z4798 u86 86),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6028,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,(R Z6906 u82 82),Z2668,Z2668⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R (R Z5161 u38 38) u102 102),Z990,Z990⟩,⟨Z2130,(R Z6246 u83 83),Z2130,Z2130⟩,⟨(R u113 Z2946 113),Z7170,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4128 u86 86),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z5376 u86 86) u100 100),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2329,Z6556,Z2329,Z2329⟩,⟨(R u63 Z3138 63),(R Z7351 u83 83),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z492,(R (R Z4607 u38 38) u102 102),Z492,Z492⟩,⟨Z1447,(R Z5780 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z6777 u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z7739,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z722,Z4902,Z722,Z722⟩,⟨(R Z1763 u102 102),Z6068,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),Z6943,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),(R Z5206 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2158 u44 44),Z6312,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2997,(R Z7199 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u15 Z318 15),Z4232,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1293 26),(R Z5397 u86 86),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2360,Z6626,Z2360,Z2360⟩,⟨Z3195,Z7435,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),Z4704,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R Z5810 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z6838,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z7794,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4944 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6122,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2768,Z7006,Z2768,Z2768⟩,Z3641⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨(R u24 Z1089 24),(R (R Z5280 u38 38) u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 Z2178 108),Z6428,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3049 127),(R Z7237 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4290 u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1311 26),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2393,(R Z6714 u82 82),Z2393,Z2393⟩,⟨Z3222,Z7578,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),(R Z4774 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1519 26),Z5869,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2595 49),Z6882,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3433⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5018 u76 76) u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z2004 104),Z6162,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2821 63),(R Z7051 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,(R Z5081 u86 86),Z974,Z974⟩,⟨Z2090,(R Z6212 u82 82),Z2090,Z2090⟩,⟨(R u104 Z2891 104),Z7137,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4084 u76 76) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5345 u86 86),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6500,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3109 108),(R Z7271 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z447 65),Z4504,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5650,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6753 u82 82),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3256 127),Z7683,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z705,Z4810,Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6036 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2678,(R Z6914 u82 82),Z2678,Z2678⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3817,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),Z5187,(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨Z2135,(R Z6260 u83 83),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R Z7176 u82 82) u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z275,Z4172,Z275,Z275⟩,⟨Z1248,(R (R Z5381 u86 86) u100 100),Z1248,Z1248⟩,⟨Z2342,Z6566,Z2342,Z2342⟩,⟨(R u127 Z3153 127),(R Z7359 u83 83),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4620 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1471 u31 31),(R (R Z5791 u38 38) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2529 113),Z6784,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7756,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4917 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,Z6092,Z1788,Z1788⟩,⟨(R u49 Z2719 49),Z6970,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1077 24),Z5218,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u108 Z2165 108),Z6340,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3008,(R Z7216 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z334 79),(R Z4256 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1297 26),(R Z5402 u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2369 u38 38),Z6668,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3200,Z7444,Z3200,Z3200⟩⟩,⟨⟨Z567,Z4720,Z567,Z567⟩,⟨(R u32 Z1504 32),(R (R Z5814 u38 38) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2548 49),Z6844,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3351,Z7817,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4948 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),Z6130,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),Z7034,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3651⟩⟩,⟨⟨⟨Z164,(R Z3988 u86 86),Z164,Z164⟩,⟨Z1093,Z5307,Z1093,Z1093⟩,⟨Z2187,Z6440,Z2187,Z2187⟩,⟨(R u127 Z3057 127),(R Z7242 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z390,(R Z4306 u86 86),Z390,Z390⟩,⟨(R Z1366 u31 31),(R (R Z5478 u38 38) u102 102),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2398 u102 102),Z6722,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3226,Z7611,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),Z4782,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5958,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z6888,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2010 104),(R (R Z6170 u82 82) u83 83),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2840 127),Z7080,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R Z5085 u86 86),Z980,Z980⟩,⟨Z2107,(R Z6224 u82 82),Z2107,Z2107⟩,⟨(R u104 Z2902 104),Z7148,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4098 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5350 u86 86),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6524,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3114 108),(R Z7289 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z459,(R Z4576 u100 100),Z459,Z459⟩,⟨(R u32 Z1412 32),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2509 49),(R Z6761 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z7703,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z714,(R Z4865 u100 100),Z714,Z714⟩,⟨(R Z1735 u38 38),Z6050,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2688,(R Z6929 u83 83),Z2688,Z2688⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5198 u86 86) u100 100),Z1023,Z1023⟩,⟨Z2143,(R Z6284 u83 83),Z2143,Z2143⟩,⟨Z2965,(R (R Z7186 u82 82) u83 83),Z2965,Z2965⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4188,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1283 u90 90),(R (R (R Z5385 u38 38) u86 86) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,Z6588,Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z7368 u83 83),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4668,Z512,Z512⟩,⟨Z1481,(R (R Z5798 u38 38) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2534 113),Z6808,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),Z7766,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R Z6102 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2733 113),Z6983,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1081,(R (R Z5238 u38 38) u102 102),Z1081,Z1081⟩,⟨Z2169,Z6402,Z2169,Z2169⟩,⟨(R Z3015 u90 90),(R Z7224 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4274 u86 86) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1301 26),(R Z5408 u86 86),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2377,Z6696,Z2377,Z2377⟩,⟨Z3211,Z7459,Z3211,Z3211⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4735 u76 76) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5832,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2568 113),Z6852,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3359,Z7841,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),Z6138,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7040 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3660⟩⟩,⟨⟨⟨Z179,(R (R Z4016 u38 38) u102 102),Z179,Z179⟩,⟨Z1129,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1129,Z1129⟩,⟨(R Z2214 u44 44),Z6452,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,(R Z7247 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R Z400 u88 88),(R Z4332 u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1390,Z5491,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6731 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z7633,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R (R Z4789 u86 86) u100 100),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5972,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6897,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5033 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2065 104),(R Z6182 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2849 127),Z7101,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z938,(R Z5050 u76 76),Z938,Z938⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z6192 u82 82),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u24 Z2866 24),Z7120,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4052 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R Z5324 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2224 108),Z6480,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3095 u44 44),(R Z7255 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),Z4360,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1397 26),(R Z5611 u100 100),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6745,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z7642,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,(R Z4795 u86 86),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6008,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2655,(R Z6902 u82 82),Z2655,Z2655⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z987 24),(R (R Z5158 u38 38) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2119,(R Z6236 u83 83),Z2119,Z2119⟩,⟨(R u49 Z2932 49),Z7167,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,(R Z4116 u76 76),Z247,Z247⟩,⟨(R u24 Z1198 24),(R Z5360 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2303,Z6540,Z2303,Z2303⟩,⟨Z3124,(R Z7333 u83 83),Z3124,Z3124⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4600 u38 38) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5771 u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6771 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7733,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,Z4892,Z719,Z719⟩,⟨(R (R Z1760 u100 100) u102 102),Z6060,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2698 u100 100),Z6936,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1063,(R Z5203 u86 86),Z1063,Z1063⟩,⟨Z2154,Z6302,Z2154,Z2154⟩,⟨Z2986,(R Z7192 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z308 15),(R Z4216 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1290 26),(R Z5393 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2354,Z6616,Z2354,Z2354⟩,⟨Z3189,Z7423,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z531 15),Z4692,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R (R Z5803 u38 38) u102 102),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z6826,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z7791,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4940 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1828,Z6112,Z1828,Z1828⟩,⟨(R u113 Z2745 113),Z6992,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩⟩,⟨⟨⟨Z146,Z3882,Z146,Z146⟩,⟨Z1086,(R (R Z5277 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u108 Z2175 108),Z6412,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3025 63),(R Z7229 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z354,(R Z4284 u86 86),Z354,Z354⟩,⟨(R u26 Z1306 26),(R Z5415 u86 86),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2386,Z6710,Z2386,Z2386⟩,⟨Z3218,Z7488,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z622 15),(R Z4768 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1516 32),Z5857,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2575 113),Z6878,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3392⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1989,Z6156,Z1989,Z1989⟩,⟨(R u63 Z2814 63),(R Z7047 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5075 u86 86),Z970,Z970⟩,⟨Z2083,(R Z6202 u82 82),Z2083,Z2083⟩,⟨(R Z2880 u40 40),Z7131,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4064 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R Z5342 u86 86) u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 Z2271 108),Z6492,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3105 108),(R Z7263 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4468,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1401 32),Z5635,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6749 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z7651,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,(R Z4803 u100 100),Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6030,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2669,(R Z6907 u82 82),Z2669,Z2669⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3810,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,(R (R Z5164 u38 38) u102 102),Z1016,Z1016⟩,⟨Z2131,(R Z6248 u83 83),Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z7171,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z271 u38 38),Z4140,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1205 24),(R (R Z5378 u86 86) u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2331,Z6558,Z2331,Z2331⟩,⟨(R u63 Z3140 63),(R Z7353 u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z503,(R (R Z4608 u38 38) u102 102),Z503,Z503⟩,⟨Z1452,(R Z5783 u100 100),Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6778 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7740,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z723,(R (R Z4905 u76 76) u86 86),Z723,Z723⟩,⟨Z1765,Z6072,Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z6944,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3862,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1072 u86 86),(R Z5207 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2159 u44 44),Z6320,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3002,(R Z7200 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z320 15),Z4240,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1294 26),(R Z5398 u86 86),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2361,Z6628,Z2361,Z2361⟩,⟨Z3196,Z7440,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4708,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z5811 u38 38) u102 102),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2544 49),Z6839,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z7795,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4945 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z6124,Z1871,Z1871⟩,⟨(R Z2774 u38 38),Z7007,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨Z160,(R Z3976 u76 76),Z160,Z160⟩,⟨(R u24 Z1090 24),(R (R Z5281 u38 38) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨(R u127 Z3050 127),(R Z7238 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4292 u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1314 26),(R Z5470 u100 100),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2395 u102 102),Z6716,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3223,Z7587,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4775 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,Z5870,Z1536,Z1536⟩,⟨(R u49 Z2596 49),Z6883,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3434⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2006 104),Z6164,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2826 63),(R Z7052 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z975 24),(R Z5082 u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2102,(R Z6218 u82 82),Z2102,Z2102⟩,⟨Z2896,Z7141,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5346 u86 86),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6504,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u108 Z3111 108),(R Z7279 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4512,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R (R Z5676 u38 38) u102 102),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u108 Z2492 108),(R Z6754 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3257 127),Z7684,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,Z4835,Z708,Z708⟩,⟨Z1712,(R Z6040 u83 83),Z1712,Z1712⟩,⟨Z2680,(R Z6915 u82 82),Z2680,Z2680⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1020 u82 82) u83 83),Z5191,(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨Z2136,(R Z6264 u83 83),Z2136,Z2136⟩,⟨(R u113 Z2956 113),(R (R Z7177 u82 82) u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z284,Z4176,Z284,Z284⟩,⟨Z1273,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1273,Z1273⟩,⟨Z2343,Z6568,Z2343,Z2343⟩,⟨(R u127 Z3154 127),(R Z7360 u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4636,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R (R Z5792 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z6790,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z7758,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4921 u76 76) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,Z6096,Z1789,Z1789⟩,⟨(R u113 Z2727 113),Z6971,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1078 24),Z5219,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u108 Z2166 108),Z6344,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3012,(R Z7217 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z335 79),(R Z4262 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1298 26),(R Z5404 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2370 u38 38),Z6670,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3201,Z7450,Z3201,Z3201⟩⟩,⟨⟨Z576,Z4724,Z576,Z576⟩,⟨(R u26 Z1505 26),(R (R Z5815 u38 38) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2549 49),Z6846,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,Z7837,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4949 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),Z6132,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2781,Z7035,Z2781,Z2781⟩,Z3652⟩⟩,⟨⟨⟨Z165,Z3992,Z165,Z165⟩,⟨Z1094,(R Z5314 u86 86),Z1094,Z1094⟩,⟨Z2189,Z6442,Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z7244 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4310 u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1370,(R (R Z5479 u38 38) u102 102),Z1370,Z1370⟩,⟨(R Z2399 u102 102),Z6728,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3227,Z7622,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z658 79),(R Z4784 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5960,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),Z6890,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2013 104),(R (R Z6172 u82 82) u83 83),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2841 127),Z7096,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z981 24),(R Z5086 u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2108,(R Z6226 u82 82),Z2108,Z2108⟩,⟨(R Z2907 u88 88),Z7150,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4100 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1194 24),(R Z5351 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6526,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3115,(R Z7290 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u26 Z462 26),(R Z4580 u100 100),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u32 Z1413 32),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u49 Z2514 49),(R Z6762 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z7704,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z715,(R (R Z4873 u38 38) u102 102),Z715,Z715⟩,⟨Z1736,Z6052,Z1736,Z1736⟩,⟨Z2691,(R Z6930 u83 83),Z2691,Z2691⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R (R (R Z5199 u38 38) u86 86) u102 102),Z1025,Z1025⟩,⟨Z2144,(R Z6288 u83 83),Z2144,Z2144⟩,⟨Z2977,(R (R Z7187 u82 82) u83 83),Z2977,Z2977⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4190 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1285 u90 90),(R (R (R Z5386 u38 38) u86 86) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2348,Z6592,Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z7369 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4676,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,(R (R Z5799 u38 38) u102 102),Z1482,Z1482⟩,⟨(R u113 Z2535 113),Z6817,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),Z7767,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4930 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R Z6104 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2738 113),Z6988,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1082,Z5244,Z1082,Z1082⟩,⟨Z2170,Z6404,Z2170,Z2170⟩,⟨(R Z3016 u90 90),(R Z7225 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4276 u86 86) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1302 26),(R Z5411 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2378,Z6700,Z2378,Z2378⟩,⟨Z3212,Z7460,Z3212,Z3212⟩⟩,⟨⟨(R Z589 u44 44),(R Z4739 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5835,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2569 113),Z6854,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7850,Z3372,Z3372⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4981 u76 76) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1920 u102 102),Z6140,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7042 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3661⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4020,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1130 24),(R Z5319 u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2217 108),Z6454,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,(R Z7248 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z406,(R (R Z4334 u38 38) u102 102),Z406,Z406⟩,⟨(R Z1392 u83 83),Z5503,(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6732 u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),Z7635,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,(R (R (R Z4790 u38 38) u86 86) u102 102),Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5980,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6898,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5037 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2066 104),(R Z6184 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2850 127),Z7104,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3742,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z939,(R Z5052 u76 76),Z939,Z939⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6194 u82 82),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u24 Z2872 24),Z7125,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z194,(R Z4056 u76 76),Z194,Z194⟩,⟨(R (R Z1180 u83 83) u88 88),(R Z5325 u86 86),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u108 Z2225 108),Z6484,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3096 u44 44),(R Z7256 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4424,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1398 26),(R (R Z5621 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6746,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z7643,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,(R Z4796 u86 86),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6016,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2656,(R Z6904 u82 82),Z2656,Z2656⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨(R u24 Z988 24),(R (R Z5159 u38 38) u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2121,(R Z6242 u83 83),Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z7168,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z268,(R Z4120 u76 76),Z268,Z268⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5361 u86 86),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2304,Z6546,Z2304,Z2304⟩,⟨(R u63 Z3127 63),(R Z7334 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4604 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5776 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2520 49),(R Z6775 u83 83),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7735,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z720,Z4896,Z720,Z720⟩,⟨(R (R Z1761 u100 100) u102 102),Z6062,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2699 u100 100),Z6937,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,(R Z5204 u86 86),Z1064,Z1064⟩,⟨Z2155,Z6304,Z2155,Z2155⟩,⟨Z2992,(R Z7193 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4220 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1291 26),(R Z5395 u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2355,Z6620,Z2355,Z2355⟩,⟨Z3192,Z7432,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z550 79),Z4696,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,(R (R Z5804 u38 38) u102 102),Z1497,Z1497⟩,⟨Z2541,Z6827,Z2541,Z2541⟩,⟨Z3323,Z7792,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4942 u76 76) u86 86) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,Z6118,Z1834,Z1834⟩,⟨Z2750,Z6998,Z2750,Z2750⟩,Z3637⟩⟩,⟨⟨⟨Z148,Z3883,Z148,Z148⟩,⟨(R u24 Z1087 24),(R (R Z5278 u38 38) u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u108 Z2176 108),Z6416,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3037 63),(R Z7235 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4286 u86 86),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1307 26),(R Z5416 u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2387,Z6712,Z2387,Z2387⟩,⟨Z3220,Z7567,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),Z4769,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1517 26),Z5860,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R Z2593 u82 82),Z6880,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3420⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z2001 u40 40),Z6158,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),(R Z7049 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z971 24),(R Z5076 u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2084,(R Z6204 u82 82),Z2084,Z2084⟩,⟨Z2886,Z7133,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z213 1),(R Z4072 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1185 24),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u108 Z2274 108),Z6494,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3106,(R Z7264 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4480 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5640,Z1404,Z1404⟩,⟨(R Z2477 u44 44),(R Z6751 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),Z7654,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z702,(R (R Z4804 u38 38) u102 102),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6032,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,(R Z6908 u82 82),Z2670,Z2670⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),Z5166,(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨Z2133,(R Z6252 u83 83),Z2133,Z2133⟩,⟨(R u113 Z2952 113),Z7172,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4152 u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,(R (R Z5379 u86 86) u100 100),Z1235,Z1235⟩,⟨Z2338,Z6560,Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z7354 u83 83),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4612 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1469 u31 31),(R Z5786 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u113 Z2527 113),Z6782,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7745,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R u49 Z2712 49),Z6945,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R Z5212 u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2163 108),Z6328,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3003,(R Z7201 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z328 79),Z4244,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1295 26),(R Z5399 u86 86),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2364,Z6660,Z2364,Z2364⟩,⟨Z3197,Z7441,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4712,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1502 32),(R (R Z5812 u38 38) u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2545 49),Z6840,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,Z7796,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4946 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,Z6126,Z1885,Z1885⟩,⟨Z2775,Z7008,Z2775,Z2775⟩,Z3644⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,⟨(R u24 Z1091 24),(R (R Z5282 u38 38) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2181,Z6436,Z2181,Z2181⟩,⟨(R u127 Z3051 127),(R Z7239 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4298 u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1341,(R (R Z5474 u38 38) u102 102),Z1341,Z1341⟩,⟨(R Z2396 u102 102),Z6720,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3224,Z7596,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),Z4780,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5883,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2597 49),(R Z6884 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3436⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2007 104),Z6166,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),(R Z7065 u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z976 24),(R Z5083 u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2104,(R Z6220 u82 82),Z2104,Z2104⟩,⟨(R u104 Z2897 104),Z7143,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5348 u86 86),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6512,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3112,(R Z7287 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1410 26),Z5688,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u108 Z2493 108),(R Z6755 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3258 127),Z7695,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z711,Z4847,Z711,Z711⟩,⟨(R Z1733 u38 38),Z6042,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2684,(R Z6916 u82 82),Z2684,Z2684⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1021 u83 83) u88 88),(R Z5193 u86 86),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨Z2141,(R Z6272 u83 83),Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R (R Z7179 u82 82) u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4180,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1274,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1274,Z1274⟩,⟨Z2344,Z6572,Z2344,Z2344⟩,⟨(R u127 Z3162 127),(R Z7361 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4640,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R (R Z5793 u38 38) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6791,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),Z7763,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4922 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1812 u100 100),Z6098,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2731 113),Z6980,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1079 24),Z5220,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2167,Z6346,Z2167,Z2167⟩,⟨(R Z3013 u90 90),(R Z7218 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4264 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1299 26),(R Z5406 u86 86),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2373 u38 38),Z6672,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3208,Z7451,Z3208,Z3208⟩⟩,⟨⟨Z579,Z4732,Z579,Z579⟩,⟨(R u26 Z1507 26),Z5820,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2550 49),Z6847,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3353,Z7838,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4950 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,Z6134,Z1897,Z1897⟩,⟨Z2790,Z7036,Z2790,Z2790⟩,Z3654⟩⟩,⟨⟨⟨Z167,(R Z4012 u100 100),Z167,Z167⟩,⟨Z1095,(R Z5315 u86 86),Z1095,Z1095⟩,⟨(R Z2210 u44 44),Z6446,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3062 127),(R Z7245 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4312 u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1377,(R (R Z5480 u38 38) u102 102),Z1377,Z1377⟩,⟨(R Z2400 u102 102),Z6729,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3228,Z7631,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z659 79),(R Z4786 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5964 u82 82),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2622 113),Z6892,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R Z6174 u82 82),Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z7097,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3769,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z982 24),(R Z5087 u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2109,(R Z6228 u82 82),Z2109,Z2109⟩,⟨Z2912,Z7151,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z238 65),(R Z4104 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1195 24),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2295,Z6532,Z2295,Z2295⟩,⟨(R u108 Z3116 108),(R Z7291 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4592 u38 38) u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1429,(R (R (R Z5757 u38 38) u100 100) u102 102),Z1429,Z1429⟩,⟨(R u49 Z2515 49),(R Z6763 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3262 127),Z7730,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z716,Z4880,Z716,Z716⟩,⟨(R Z1737 u38 38),Z6054,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2694 u100 100),(R Z6931 u83 83),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1039,(R Z5200 u86 86),Z1039,Z1039⟩,⟨Z2145,(R Z6290 u83 83),Z2145,Z2145⟩,⟨(R u26 Z2978 26),(R Z7189 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4192 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1286 u90 90),(R (R (R Z5387 u38 38) u86 86) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2349,Z6598,Z2349,Z2349⟩,⟨(R u127 Z3166 127),(R Z7376 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4680,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1490,(R (R Z5800 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6819,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z7770,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R Z4935 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z6106 u83 83),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6989,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1083,Z5245,Z1083,Z1083⟩,⟨Z2172,Z6406,Z2172,Z2172⟩,⟨(R Z3017 u90 90),(R Z7226 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4278 u38 38) u86 86) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1303 26),(R Z5412 u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2380,Z6704,Z2380,Z2380⟩,⟨Z3214,Z7467,Z3214,Z3214⟩⟩,⟨⟨(R Z590 u44 44),(R Z4746 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5836,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2570 113),Z6855,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z7851,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z6146,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7043 u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4028,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1171,(R Z5320 u86 86),Z1171,Z1171⟩,⟨(R u108 Z2218 108),Z6456,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3073,(R Z7251 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4336 u38 38) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1393 u83 83),Z5506,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6733,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7637,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z680,(R Z4791 u86 86),Z680,Z680⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5988,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2645 u83 83),Z6899,(R Z2645 u83 83),(R Z2645 u83 83)⟩,Z3463⟩,⟨⟨(R u26 Z875 26),(R Z5038 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 Z2076 104),(R Z6186 u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2852 127),Z7105,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25581 ok25581)
