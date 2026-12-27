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
private def s33279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 9002839863767970807850) (lf 57349)) (node (lf 1826971) (lf 1135030264486920288) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 119858981978166) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726059) (lf 1062960575552520266) (lf 15906726059) (lf 15906726059))) (node (node (lf 40134926082057) (lf 3391835) (lf 8117513257211776352326) (lf 40134926082057)) (node (lf 11745452171) (lf 9298140877041540218896) (lf 11745452171) (lf 11745452171)) (node (lf 16443416787) (lf 9298239993616737894484) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 9002857859474782650376) (lf 2007157) (lf 2007157))) (node (node (lf 2214731789) (lf 963877532305375248) (lf 2214731789) (lf 2214731789)) (node (lf 7852040213) (lf 6715371533333206204444) (lf 7852040213) (lf 7852040213)) (node (lf 68725987057693) (lf 1004413777510744084) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 6936777493816350752788) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 107214061240366) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 954855485617012776) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 1004403883919212594) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 1044928579017981988) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335431) (lf 3424565) (lf 9002920932959310135346) (lf 1335431)) (node (lf 794657) (lf 702640711539064848) (lf 794657) (lf 794657)) (node (lf 16040714383) (lf 136351925076026) (lf 16040714383) (lf 16040714383)) (node (lf 16175177957) (lf 1099008064269221996) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033271307) (lf 3178857) (lf 5033271307) (lf 5033271307)) (node (lf 3154468903) (lf 92363808899096) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 860288693024784392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 7305577262904345001996) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 1335320) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 9297942725255005323292) (lf 1515577) (lf 1515577)) (node (lf 1008927827197329564) (lf 105015306240036) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889558109) (lf 7305757411287486660628) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51129505521677) (lf 1135014320695902262) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441222253529727008) (lf 9150512894450206359592) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1892455) (lf 1004406083345154104) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 990893079265738788) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8560172056890246201400) (lf 2483200005)) (node (lf 1384489) (lf 7895990169053459496976) (lf 1384489) (lf 1384489)) (node (lf 63228026183699) (lf 1008926169741606984) (lf 63228026183699) (lf 63228026183699)) (node (lf 16040911055) (lf 8707529810309797806088) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206973497100812292) (lf 3252619) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 925713) (lf 1008906378532012056) (lf 925713) (lf 925713)) (node (lf 16711950549) (lf 860285394758287372) (lf 16711950549) (lf 16711950549)) (node (lf 16577880279) (lf 1098955282677284876) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 878297595318222876) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120639529) (lf 131951865233436) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450695200) (lf 127556167467044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719085) (lf 8707754996888236507156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730843) (lf 131954482479176) (lf 121508719730843) (lf 121508719730843)) (node (lf 125908377182341) (lf 8855274920576303972398) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642313) (lf 1004410481660166204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 1098987168514752548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 3342667) (lf 9003002003250161090620) (lf 2617434119)) (node (lf 7046766601) (lf 123154966773776) (lf 7046766601) (lf 7046766601)) (node (lf 8929188018558074372242) (lf 136353804124246) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17248952553) (lf 1044909887320277000) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 7852204083) (lf 16912449560) (lf 7852204083) (lf 7852204083)) (node (lf 138003407855771) (lf 105013292875796) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775554745) (lf 909808493555646484) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159251) (lf 878297596123529256) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 8855220874082240544808) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 122610311200806) (lf 1925349) (lf 1925349)) (node (lf 1056887) (lf 97859890626596) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615890572) (lf 963886881576763476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 963883583311200390) (lf 8855392014166615818286) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9150666052579048063144) (lf 1044957722250641476) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408153) (lf 1062950674377408550) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548869) (lf 3211559) (lf 9002920928561263624234) (lf 548869)) (node (lf 1564815) (lf 702640708586242064) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 138550679928886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 1044950575089516626) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760605869320014209028) (lf 3375457) (lf 8560280150977884684358) (lf 79791760605869320014209028)) (node (lf 15771984011) (lf 9150666003643397701648) (lf 15771984011) (lf 15771984011)) (node (lf 121510330785941) (lf 105013293342740) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389599349) (lf 7748524298456525225992) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956873) (lf 1116999919636250640) (lf 9731956873) (lf 9731956873)) (node (lf 11363716799950965997588) (lf 8043537106642709839900) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 12839492372788973043740) (lf 1004423673115541524) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599027) (lf 8560090972305744085012) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 10537361547) (lf 10537361547)) (node (lf 1024061) (lf 1116985074618269736) (lf 1024061) (lf 1024061)) (node (lf 7315693637) (lf 882810542271004722) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 882803388063301668) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3506487) (lf 9003074055346641010738) (lf 1597579)) (node (lf 303139) (lf 8264843985735028801552) (lf 303139) (lf 303139)) (node (lf 16174932113) (lf 8855446063959214129210) (lf 16174932113) (lf 16174932113)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3342697) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 1080956277062172696) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248672278) (lf 1004410478170505224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135041812513980628) (lf 8707529812508821061644) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12013723795) (lf 117658683621400) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 102265050841116) (lf 8120639543) (lf 8120639543)) (node (lf 1135030266232471708) (lf 105015977410596) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68726792364093) (lf 8560136008302017871892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 1008913531397734458) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 8265123222106065813544) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1004411580903374904) (lf 7047274535) (lf 7047274535)) (node (lf 17249018081) (lf 891816085010481188) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 8560181064089500958776) (lf 10000343173)) (node (lf 3825541159) (lf 9297942718657935556624) (lf 3825541159) (lf 3825541159)) (node (lf 102158438020455122562727954) (lf 119860592590926) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 801715503818375176) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720907) (lf 3449251) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319406406267060242) (lf 1080966172666970136) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16644751572) (lf 1004410478438940684) (lf 16644751572) (lf 16644751572)) (node (lf 16577650871) (lf 9002857861673805905932) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747794) (lf 878304192388087836) (lf 116558702747794) (lf 116558702747794)) (node (lf 136351858475176) (lf 8265069172313467502620) (lf 136351858475176) (lf 136351858475176)) (node (lf 17248821469) (lf 134153237332004) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653501) (lf 8707773011286746021908) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 14228676692) (lf 103914654638221) (lf 103914654638221)) (node (lf 1026937276495052932) (lf 1008901980485648430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820872) (lf 990896933999181884) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326217) (lf 1098999263142838308) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 8117459212916736180292) (lf 10134560903)) (node (lf 15570763945) (lf 7896161305839299887120) (lf 15570763945) (lf 15570763945)) (node (lf 51132995625029) (lf 136354072559706) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 6936804508817045258248) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222795) (lf 89619861536784) (lf 11745222795) (lf 11745222795)) (node (lf 3422855189) (lf 981901273039798296) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029675162) (lf 860285395295158292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 1062930883167944724) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 107213658587176) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 100066832859176) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 134155384815654) (lf 1925351) (lf 1925351)) (node (lf 1007711) (lf 108856349081636) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 981902379597906006) (lf 221207) (lf 221207)) (node (lf 57729259987013) (lf 8855446057362144362542) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621449384) (lf 1099000917779185732) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3522841) (lf 945863679390810150) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 8560118010396182773810) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 954842291477086224) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 9298239977124063477814) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314408036) (lf 1044956072647655516) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 79174032212100) (lf 3490145) (lf 9003002010946742485066) (lf 79174032212100)) (node (lf 15906201741) (lf 783712100156669976) (lf 15906201741) (lf 15906201741)) (node (lf 16443482325) (lf 860268901815189512) (lf 16443482325) (lf 16443482325)) (node (lf 112434676557187077582389332) (lf 8560280116893024223240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10805715081) (lf 107212852920344) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 6862972507520915324956) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766869) (lf 1062972117538930708) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315739) (lf 7231952420594004721684) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 1135014320159031342) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 117659019165736) (lf 16980091067) (lf 16980091067)) (node (lf 6778560549) (lf 1004413779524010034) (lf 6778560549) (lf 6778560549)) (node (lf 8658067553) (lf 1044932977064558628) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3506491) (lf 7748479288848530505784) (lf 1089541)) (node (lf 1400995) (lf 6420223621556246741008) (lf 1400995) (lf 1400995)) (node (lf 16107815056) (lf 14630469704) (lf 16107815056) (lf 16107815056)) (node (lf 7449960495) (lf 6272559592575707807752) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476885643) (lf 3342701) (lf 11476885643) (lf 11476885643)) (node (lf 130854635823246) (lf 11677319192) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430134423) (lf 1044957718224109576) (lf 14430134423) (lf 14430134423)) (node (lf 8121147495) (lf 801717702841630732) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 123158389325848) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 10469572636) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 108864469516324) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 7748515297854340235284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280076) (lf 1335368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 9150666016837537234984) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 990896933730746424) (lf 15638257863) (lf 15638257863)) (node (lf 3187075) (lf 891820483057057828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 7305793462074738245692) (lf 13221666949)) (node (lf 57727112241161) (lf 7896044212248988041232) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211795902611) (lf 119860995244116) (lf 118211795902611) (lf 118211795902611)) (node (lf 8657969257) (lf 891787497707962376) (lf 8657969257) (lf 8657969257))) (node (node (lf 9731940485) (lf 3219847) (lf 9731940485) (lf 9731940485)) (node (lf 837769598262853778) (lf 138546787188760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398278219) (lf 1004423672578670604) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122665) (lf 9003056020057410568204) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 954870333855924252) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8855446047466539712540) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 122607492284454) (lf 843877) (lf 843877)) (node (lf 139104127525053) (lf 9002956945263654748180) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572181645) (lf 16107462768) (lf 121506572181645) (lf 121506572181645)) (node (lf 47833655336967) (lf 117659421818926) (lf 47833655336967) (lf 47833655336967)) (node (lf 136905372803303) (lf 1099000917242314812) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293453) (lf 828760191729549350) (lf 3293453) (lf 3293453)))) (node (node (node (lf 891795199122014343) (lf 3277139) (lf 8560235113882099269700) (lf 891795199122014343)) (node (lf 127555698237576) (lf 9150539902853831098384) (lf 127555698237576) (lf 127555698237576)) (node (lf 46734814781461) (lf 138553498501216) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662547) (lf 7748461248061741924360) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892968591) (lf 878297594512916496) (lf 13892968591) (lf 13892968591)) (node (lf 4094107669) (lf 1008926169741606936) (lf 4094107669) (lf 4094107669)) (node (lf 53332555817045) (lf 1004403881905946644) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 945837291111497748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330320810210796666888) (lf 963877533915988008) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150620029098) (lf 9150404808059149271080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 1004418177033715754) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 134148203528228) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 1135024766928781398) (lf 1319067) (lf 1319067)) (node (lf 1477237857281687560) (lf 9298239972726016966702) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7315742763) (lf 1004423676470984774) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 1098987168514752550) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 8560136024794692288562) (lf 1335429)) (node (lf 270361) (lf 1116971880478343184) (lf 270361) (lf 270361)) (node (lf 16040714443) (lf 117660227125306) (lf 16040714443) (lf 16040714443)) (node (lf 1639378441600868452) (lf 1099000919389798492) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 92368641532036) (lf 3228003) (lf 9003056058540317540434) (lf 92368641532036)) (node (lf 15839084684) (lf 1080949679992307736) (lf 15839084684) (lf 15839084684)) (node (lf 16443416725) (lf 122604673597448) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028069) (lf 666609713080860684) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 100066497314840) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974287311026) (lf 7822203199355556839452) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 123709890928797) (lf 12818104356) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 8560117993903508357140) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 13087719478) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 136350717116456) (lf 1564859) (lf 1564859)) (node (lf 16443613413) (lf 1044940128856637490) (lf 16443613413) (lf 16443613413)) (node (lf 1056889) (lf 882806686598234148) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 7305793459875714990136) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 6862972500923845558288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 16912449608) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 7305577260705321746440) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 925743) (lf 1080959575597105176) (lf 925743) (lf 925743)) (node (lf 9076798001593970114710) (lf 1004384090159480844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130803) (lf 1044912086343516172) (lf 16712130803) (lf 16712130803))) (node (node (lf 1677893637) (lf 138551552344088) (lf 1677893637) (lf 1677893637)) (node (lf 991289) (lf 116558702215196) (lf 991289) (lf 991289)) (node (lf 1827031) (lf 115461539381284) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 7453376399873705295892) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 103914386186389) (lf 117660831105096) (lf 103914386186389) (lf 103914386186389)) (node (lf 11953868501719538221060) (lf 9150404811357684154414) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1908841) (lf 1062954527768805432) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 1062957271447273508) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 8117459208518689669180) (lf 1543577607)) (node (lf 31338833158153) (lf 113259361976336) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605092909203) (lf 138552693194836) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194345) (lf 1062924286098178056) (lf 16175194345) (lf 16175194345))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 14630469656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694811) (lf 1098983321835044876) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259417144) (lf 828743699055018004) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838675991) (lf 1116982328255512604) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446215706) (lf 6862972514117985091624) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942187) (lf 122608700391462) (lf 942187) (lf 942187)) (node (lf 9445872513899808129212) (lf 8707908119275567382548) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117288054694580748428) (lf 16913031292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 136351119769646) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 1004413780731969604) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457297) (lf 891813885987192870) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852209157) (lf 3424599) (lf 9003056050843736145988) (lf 40133852209157)) (node (lf 10994736881380318601250) (lf 8855401004873196158992) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327672045589) (lf 8265105228598277226574) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 7231970428395444469768) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973581) (lf 10939924496) (lf 1140973581) (lf 1140973581)) (node (lf 7852204053) (lf 1135030259721961496) (lf 7852204053) (lf 7852204053)) (node (lf 51133398294557) (lf 1004410478975811604) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018041) (lf 6936741465019331723284) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345582600) (lf 1080971124227833896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1548349) (lf 7822257249148155150376) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1044957720505810986) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 882798990016725028) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 1135026965952036954) (lf 1826977) (lf 1826977)) (node (lf 12175256455500754599946) (lf 12214403126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7181262891) (lf 1004418179181199434) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 1099008059235991590) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 9002857878166480322602) (lf 90117)) (node (lf 1237135) (lf 1117024662070427760) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 123157516910646) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943819) (lf 1098989372571549770) (lf 16040943819) (lf 16040943819))) (node (node (lf 79790579942186610048679940) (lf 3277149) (lf 8560235114981610897478) (lf 79790579942186610048679940)) (node (lf 15772016811) (lf 8855446040869469945872) (lf 15772016811) (lf 15772016811)) (node (lf 14295916693) (lf 9298167937122211463254) (lf 14295916693) (lf 14295916693)) (node (lf 68727597867123) (lf 7748515291257270468616) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035172900632860393480) (lf 981891930814890000) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363464596172407341076) (lf 756690504137375772) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 68725718556701) (lf 945860935041040404) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 7231925398996240449556) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 11678277678) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 963862685005971496) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 860290894866645042) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 1098971775351734308) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597575) (lf 3359031) (lf 9002956961756329164850) (lf 1597575)) (node (lf 10805813393) (lf 85771570872336) (lf 10805813393) (lf 10805813393)) (node (lf 8781650092016033906830) (lf 138550948364346) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980517101) (lf 1099008066416705644) (lf 16980517101) (lf 16980517101))) (node (node (lf 5033517067) (lf 3211625) (lf 5033517067) (lf 5033517067)) (node (lf 3154468879) (lf 11274616856) (lf 3154468879) (lf 3154468879)) (node (lf 1761367) (lf 860290892048072712) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 7453151215494289850380) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 1597464) (lf 10403094675) (lf 10403094675)) (node (lf 466999) (lf 100066027552796) (lf 466999) (lf 466999)) (node (lf 9298167940976811344028) (lf 122607492284452) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727329366109) (lf 7453331363877431509012) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537050976269) (lf 107214866546746) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 8265096200508301541416) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 882810542673657912) (lf 7449944167) (lf 7449944167)) (node (lf 17249050865) (lf 1044936275599491108) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 8707746009480191049784) (lf 4630683653)) (node (lf 2751782949) (lf 8264925050528321617936) (lf 2751782949) (lf 2751782949)) (node (lf 102158438020456222141603906) (lf 1080987063388209224) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 9002677715489687502856) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206980094371930122) (lf 3375481) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1369155862459121680) (lf 1116992771199516696) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 136354475983060) (lf 860288693293219852) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577880247) (lf 9002812825677532119052) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 819744752848519196) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639513) (lf 136349911810076) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088922144) (lf 127558314950692) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719069) (lf 9002902902068126203924) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88521223348365) (lf 138551552344136) (lf 88521223348365) (lf 88521223348365)) (node (lf 125358554259650) (lf 9150422825756193669166) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642281) (lf 1004411581171810364) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211529) (lf 1098989367538040868) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 9003056046445689634876) (lf 4764917767)) (node (lf 57728185999369) (lf 131951059927056) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206032956583854226) (lf 138552827412566) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837160) (lf 1098953083654029320) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 4094058533) (lf 1008919572671741976) (lf 4094058533) (lf 4094058533)) (node (lf 138003407790235) (lf 122605478920212) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130793) (lf 945837291111481364) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642899) (lf 819747502097350696) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 9150368779262130241576) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 127558314950694) (lf 1990885) (lf 1990885)) (node (lf 1056879) (lf 101158828163108) (lf 1056879) (lf 1056879))) (node (node (lf 270363) (lf 1008922877850550356) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 8265105211006091182126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 1062957277017636932) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424537) (lf 1098979471933243430) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 90119) (lf 3227943) (lf 9003056036550084984874) (lf 90119)) (node (lf 1826959) (lf 783705503086870544) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 8043708257722201391158) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 1044957723190165586) (lf 15772246187) (lf 15772246187))) (node (node (lf 92918464454791) (lf 3408225) (lf 9003002008747719229510) (lf 92918464454791)) (node (lf 8633913991695749628042) (lf 9298239956233342550032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470319301) (lf 107764958093380) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131109) (lf 9002902895471056437256) (lf 8121131109) (lf 8121131109))) (node (node (lf 88520417976457) (lf 1134996725959720976) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 8264898035527627112476) (lf 1499191) (lf 1499191)) (node (lf 123709890978005) (lf 1044940126843371540) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599019) (lf 8707664924895688933396) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 1008913530592428078) (lf 12550643867) (lf 12550643867)) (node (lf 8389107741) (lf 1134999473396187176) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 1004410480989077554) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 891810587452260388) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3522871) (lf 7231970454783723536440) (lf 1335443)) (node (lf 319523) (lf 8855139796094808195088) (lf 319523) (lf 319523)) (node (lf 16175079569) (lf 9298167921729048674362) (lf 16175079569) (lf 16175079569)) (node (lf 7584211023) (lf 9002641686692668473352) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 3178861) (lf 13624254603) (lf 13624254603)) (node (lf 104465350082702) (lf 1116985074618007576) (lf 104465350082702) (lf 104465350082702)) (node (lf 12618104422856248573974) (lf 1004413776705437704) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982748884) (lf 9002677717688710758412) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14161207443) (lf 117660831105048) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 8264979100320919928860) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 122608163455012) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 8707709960891962720276) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85835946946058649289785356) (lf 1080971125435793466) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 8855446054063609479208) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 909832140437930040) (lf 6912794663) (lf 6912794663)) (node (lf 17248952545) (lf 990895278289027108) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 9002956965054864048184) (lf 13221568645)) (node (lf 2751782921) (lf 100065222246416) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020456222074355730) (lf 123159127523406) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211049) (lf 828737101985251336) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731940491) (lf 3506553) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 589848) (lf 102816619585683) (lf 102816619585683)) (node (lf 16644833494) (lf 891817738975625228) (lf 16644833494) (lf 16644833494)) (node (lf 9150697582724241866934) (lf 7748524300655548481548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 116558232961156) (lf 107212853280796) (lf 116558232961156) (lf 116558232961156)) (node (lf 16644513974) (lf 8855392004271011168284) (lf 16644513974) (lf 16644513974)) (node (lf 2105569) (lf 134155384815652) (lf 2105569) (lf 2105569)) (node (lf 139104664527069) (lf 9002920916466635718676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506840682637) (lf 14362894422) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 1080959575597318190) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487820840) (lf 1004423675799896124) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178765) (lf 1062977062656868388) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 9002902928456405270596) (lf 13355786375)) (node (lf 15570641032) (lf 8043735258429244735504) (lf 15570641032) (lf 15570641032)) (node (lf 64327672045651) (lf 138553095848026) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 7231952413996934955016) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706443) (lf 107212047581200) (lf 13892706443) (lf 13892706443)) (node (lf 7852154917) (lf 1008923970718318616) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956933029609626) (lf 801722103908155412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018101) (lf 1098959680723779604) (lf 17249018101) (lf 17249018101))) (node (node (lf 963870385950048390) (lf 11275624488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 7896026211044618059816) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 860288695306485802) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 120952453382180) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 1008923977362178134) (lf 221199) (lf 221199)) (node (lf 40136939708425) (lf 9150593962542034059310) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 1004413780866187334) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 1044942872669356070) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 8707691962986127622194) (lf 1106053)) (node (lf 270365) (lf 963849490866044944) (lf 270365) (lf 270365)) (node (lf 12322920488879339913230) (lf 12482838586) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1639371844329750628) (lf 1044957723861254236) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 756683911430455428) (lf 3514795) (lf 9003074068540780544074) (lf 756683911430455428)) (node (lf 15906349197) (lf 10469212184) (lf 15906349197) (lf 15906349197)) (node (lf 14832803989) (lf 666607518017028104) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028083) (lf 9003001974662858768392) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 720655664502898824) (lf 92369915805720) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 783712101901647900) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733455517) (lf 1098983322371915796) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315707) (lf 7305739396888977145876) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 878304194132918326) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 119858042454056) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906709733) (lf 1004418177570586674) (lf 15906709733) (lf 15906709733)) (node (lf 1056893) (lf 1062947375842476068) (lf 1056893) (lf 1056893)))) (node (node (node (lf 872488965) (lf 3522875) (lf 8117414170323392626744) (lf 872488965)) (node (lf 1466531) (lf 92368640737296) (lf 1466531) (lf 1466531)) (node (lf 131956429406352) (lf 15033172040) (lf 131956429406352) (lf 131956429406352)) (node (lf 7449731119) (lf 6567707497755597504520) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3285391) (lf 13624369291) (lf 13624369291)) (node (lf 385065) (lf 927837185984806936) (lf 385065) (lf 385065)) (node (lf 16577650887) (lf 1062972116733624328) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 828739301008506892) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 131952334995480) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 1008892084880998428) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 122608834625572) (lf 778319) (lf 778319)) (node (lf 114852565098911132447113276) (lf 8117450179329202356244) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 1597512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1004423675531460664) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 945863679390810148) (lf 3195139) (lf 3195139)))) (node (node (node (lf 882786900221427845) (lf 3342663) (lf 8117450201319434911804) (lf 882786900221427845)) (node (lf 3825541157) (lf 8264979093723850162192) (lf 3825541157) (lf 3825541157)) (node (lf 133605361361107) (lf 123159530176596) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323242088) (lf 909801896485879816) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537279629) (lf 3375485) (lf 10537279629) (lf 10537279629)) (node (lf 1089973376620322978) (lf 13825064984) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278171) (lf 1044940126306500620) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445950943288) (lf 81366410887188) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910035) (lf 981891931620196380) (lf 1677910035) (lf 1677910035)) (node (lf 11584825526706189451290) (lf 9150666010240467468316) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 876645) (lf 105015708942374) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 8560280123490093989908) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730837) (lf 16107724912) (lf 121508719730837) (lf 121508719730837)) (node (lf 98531217785703672605851654) (lf 119858445107246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 891820491177246788) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326221) (lf 846774590507466790) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3293523) (lf 9002956971651933814852) (lf 1122313)) (node (lf 1400875) (lf 9298113855443775946768) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 136355548954736) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662515) (lf 8117396129536604045320) (lf 16443662515) (lf 16443662515))) (node (node (lf 7600842263877932630150) (lf 878301992559493136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236857) (lf 1080983764853276696) (lf 7852236857) (lf 7852236857)) (node (lf 68725987057755) (lf 860290892853379092) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114361) (lf 1044916484390043668) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345598996) (lf 1008898686447255592) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029082) (lf 9297978760649094119464) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 990896932791222314) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 801734195516096548) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 1008926176385433690) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 9298276001523035996206) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 1044957722384859206) (lf 7449960523) (lf 7449960523)) (node (lf 3522845) (lf 1098989367538040870) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 9002857882564526833714) (lf 1597573)) (node (lf 6509830169) (lf 1134986279256260624) (lf 6509830169) (lf 6509830169)) (node (lf 13893197967) (lf 119859250413626) (lf 13893197967) (lf 13893197967)) (node (lf 139104396091627) (lf 1062977070374420584) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1138699) (lf 3260771) (lf 9003056064037875679324) (lf 1138699)) (node (lf 129754989936780) (lf 1134992876326060056) (lf 129754989936780) (lf 129754989936780)) (node (lf 121510330671253) (lf 122604673613832) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028053) (lf 6567707499954620760076) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570224147) (lf 107214597963800) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 8264925057125391384604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103322218653) (lf 14965588004) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298289549712696230074) (lf 8707691946493453205524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 954870335600754742) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 138549740404776) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 1044957721042681906) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 891813885987192868) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 7453367412465659838520) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 783705504831881232) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 50033618231379) (lf 1008922871206674504) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 7748299118475156291592) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559947) (lf 3195253) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583686673) (lf 1116988373152940056) (lf 7583686673) (lf 7583686673)) (node (lf 15101255893) (lf 105012755988492) (lf 15101255893) (lf 15101255893)) (node (lf 16712130791) (lf 1062926485121433612) (lf 16712130791) (lf 16712130791))) (node (node (lf 5704458261) (lf 878294296783290396) (lf 5704458261) (lf 5704458261)) (node (lf 3825541145) (lf 117658213859356) (lf 3825541145) (lf 3825541145)) (node (lf 1827023) (lf 122609640030244) (lf 1827023) (lf 1827023)) (node (lf 139105067245757) (lf 7748524305053594992660) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572230805) (lf 119859854393416) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940559313576148996) (lf 837765193034842158) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243913) (lf 1098983324787834936) (lf 62129454243913) (lf 62129454243913)) (node (lf 3293443) (lf 1098986069003108388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 8560181066288524214332) (lf 2617319431)) (node (lf 57727112224777) (lf 116557896908816) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605361344659) (lf 119861129461846) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303419347177) (lf 1098953083654012936) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3154255887) (lf 3539325) (lf 3154255887) (lf 3154255887)) (node (lf 4094107699) (lf 15033171992) (lf 4094107699) (lf 4094107699)) (node (lf 104576584825608357357961242) (lf 1099000914021089292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710125199416) (lf 846758097832935444) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3691175955) (lf 1116999920441557020) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648939) (lf 95668786282536) (lf 103916399648939) (lf 103916399648939)) (node (lf 876579) (lf 122608834625574) (lf 876579) (lf 876579)) (node (lf 9335178535360133824700) (lf 9003056024455457079316) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939732) (lf 954876383787122766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393151111) (lf 138550143057966) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835899561) (lf 1004418178778546244) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490065) (lf 909828284765110310) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3473751) (lf 9003074065242245660740) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 9150548910053085855760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135043605) (lf 9298167932724164952142) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 7305757404690416893960) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973577) (lf 13087408144) (lf 1140973577) (lf 1140973577)) (node (lf 4093943829) (lf 1117024657037197336) (lf 4093943829) (lf 4093943829)) (node (lf 68725718605853) (lf 891817739512496148) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712016057) (lf 8560054943508725055508) (lf 16712016057) (lf 16712016057))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 1269787) (lf 1269787)) (node (lf 499771) (lf 8264979106917989695528) (lf 499771) (lf 499771)) (node (lf 8929278100447367282850) (lf 1098983323848310826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056431) (lf 891806189405683748) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 1080987066810892384) (lf 1269911) (lf 1269911)) (node (lf 12175328513094792527882) (lf 1008906378532159542) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 1004423676739420234) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 6789203553321033809962) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 8560172049193664806954) (lf 155653)) (node (lf 1564823) (lf 1135039060579942512) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 131953610063926) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943787) (lf 1099000918181838922) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605864921497911300) (lf 3293533) (lf 8707809067571555745862) (lf 79791760605864921497911300)) (node (lf 12550758539) (lf 9150593946049359642640) (lf 12550758539) (lf 12550758539)) (node (lf 121510330785989) (lf 9150666047623862812768) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867109) (lf 8117450172732132589576) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 79724190736521) (lf 1008913528579162128) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716799950966112292) (lf 92369446043676) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 12839492374438441861204) (lf 1004418175557320724) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8255266907) (lf 7305712375291212873748) (lf 8255266907) (lf 8255266907))) (node (node (lf 6107389979) (lf 13087653934) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 981877083783888936) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 846774592856358962) (lf 7047258149) (lf 7047258149)) (node (lf 2023615) (lf 828760191729549348) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204363) (lf 3408183) (lf 9003001997752602951730) (lf 1204363)) (node (lf 15100813469) (lf 7600761199080276983824) (lf 15100813469) (lf 15100813469)) (node (lf 16175079631) (lf 8265069188806141919290) (lf 16175079631) (lf 16175079631)) (node (lf 16980484325) (lf 5460866824533992112136) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3228009) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 927833887449874456) (lf 3154436111) (lf 3154436111)) (node (lf 65426780905495) (lf 1004406080123928584) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863572) (lf 8117234002149041668108) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12013707411) (lf 113262784528408) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 8264961085922410414108) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266232520860) (lf 105015708942372) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366077) (lf 7748479269057321205780) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237020685) (lf 12483584058) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 9298113868637915480104) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1004410481391730744) (lf 7986815079) (lf 7986815079)) (node (lf 17249050849) (lf 1062950674377408548) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 9002893914660080746552) (lf 4630814725)) (node (lf 22542605918217) (lf 8855220860888101011472) (lf 22542605918217) (lf 22542605918217)) (node (lf 102157552558725185994768402) (lf 1135030259721961544) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 74769341120520) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206980094170578948) (lf 3408249) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466419) (lf 1135007169977434136) (lf 1466419) (lf 1466419)) (node (lf 15034138836) (lf 1004406080392364044) (lf 15034138836) (lf 15034138836)) (node (lf 16577781975) (lf 7231952416195958210572) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 878301993364799516) (lf 85771907383428) (lf 85771907383428)) (node (lf 136901614297257) (lf 138548935098396) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843421) (lf 129755190755364) (lf 1843421) (lf 1843421)) (node (lf 141304224719037) (lf 7748542319452104507412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 13826023502) (lf 103914654638229) (lf 103914654638229)) (node (lf 116561454579844) (lf 11677532206) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129453998121) (lf 1004413780195098684) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227913) (lf 990907372917112868) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 9003074060844199149628) (lf 4765048839)) (node (lf 128105521160329) (lf 136349106503696) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206034056095482002) (lf 123159932829786) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 9002776794681489833992) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 3506559) (lf 11745239183) (lf 11745239183)) (node (lf 4094058517) (lf 1080977167783411736) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029675210) (lf 860280997248581652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775456441) (lf 990873288056274964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159239) (lf 878301994170105896) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393243) (lf 9297942731852075089960) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876163) (lf 129757338239014) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 103358119854116) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 1080980471888609364) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 8855401021365870575662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 1062972120760156228) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473689) (lf 1098981670956531750) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155655) (lf 3309863) (lf 9003074050948594499626) (lf 155655)) (node (lf 8191210140627507527822) (lf 837748699420622864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 8855446061760190873654) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 1098993770618060882) (lf 1941613) (lf 1941613))) (node (node (lf 92918464454789) (lf 3440993) (lf 9003056051943247773766) (lf 92918464454789)) (node (lf 12684976269) (lf 9298275985030361579536) (lf 12684976269) (lf 12684976269)) (node (lf 134704470319253) (lf 860264503768612872) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121131093) (lf 8117513223126915891208) (lf 8121131093) (lf 8121131093))) (node (node (lf 9731940489) (lf 1135014318145765392) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 8855193845887406506012) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 1044957719029415956) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 9002812830075578630164) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 1080971124630487086) (lf 14698127515) (lf 14698127515)) (node (lf 8389107741) (lf 113260972589096) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 891817741525762098) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 909824986230177828) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3359035) (lf 7305757431078695960632) (lf 1597587)) (node (lf 352291) (lf 9150287701274697891856) (lf 352291) (lf 352291)) (node (lf 16107962574) (lf 9298239979323086733370) (lf 16107962574) (lf 16107962574)) (node (lf 7584210991) (lf 666607514057605128) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 130854635823274) (lf 837765192095219736) (lf 130854635823274) (lf 130854635823274)) (node (lf 14430134471) (lf 1004418174752014344) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 76968364376076) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 119859854393368) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 8855274910680699322396) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 107764957872164) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 9002857866071852417044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127537679366701088780) (lf 1135014320964337722) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 9150593959243499175976) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 945860937456959544) (lf 16040927463) (lf 16040927463)) (node (lf 1157563659344281824) (lf 1044938474622779428) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 8560280143281303289912) (lf 10000375941)) (node (lf 7046766631) (lf 8855256889685120040976) (lf 7046766631) (lf 7046766631)) (node (lf 120410953392339) (lf 131955220676686) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584194665) (lf 846751500763168776) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537246859) (lf 3539321) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 123151745351704) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644833492) (lf 1004411577950584844) (lf 16644833492) (lf 16644833492)) (node (lf 2039929) (lf 9002902897670079692812) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 10940022812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 9298113862040845713436) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843361) (lf 122606955348006) (lf 1843361) (lf 1843361)) (node (lf 139104664527037) (lf 8117513229723985657876) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121508719763613) (lf 14631329882) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630279) (lf 113261375242286) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 1044940129527726140) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195149) (lf 1099005860212703268) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 8560199085085080240196) (lf 13355835527)) (node (lf 127555698237576) (lf 8265096187314162008080) (lf 127555698237576) (lf 127555698237576)) (node (lf 51132995624981) (lf 131956428636256) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896691) (lf 7305739390291907379208) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 878287698908119056) (lf 11745222791) (lf 11745222791)) (node (lf 7852154901) (lf 1080981565829988376) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956382669815962) (lf 1004400583371014164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 846758097832951828) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 31337759285257) (lf 13087604776) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 8264961092519480180776) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 882810541734133802) (lf 1892547) (lf 1892547)) (node (lf 14093889000144529899614) (lf 127550328455204) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 9298167915131978907694) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255283307) (lf 1004418178912763974) (lf 8255283307) (lf 8255283307)) (node (lf 3391773) (lf 1098986069003108390) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 9002839868166017318962) (lf 1138821)) (node (lf 6509830173) (lf 1008885487810838544) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644899552838074382) (lf 1008908577555415098) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1639378441600868458) (lf 1062970471157170268) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 92368171745412) (lf 3539297) (lf 8560280157574954451026) (lf 92368171745412)) (node (lf 12617859212) (lf 981870486713761816) (lf 12617859212) (lf 12617859212)) (node (lf 16443416773) (lf 1004384089891045384) (lf 16443416773) (lf 16443416773)) (node (lf 136905641320661) (lf 9003056017858387312648) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 107213658325016) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 95667980976156) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 1098959680724262932) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 7748461254658811691028) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 12214255651) (lf 14698111115) (lf 14698111115)) (node (lf 16980091037) (lf 123156577386536) (lf 16980091037) (lf 16980091037)) (node (lf 16443580645) (lf 990896933328093234) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 1098976173398310948) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 8560136028093227171896) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 8855193839290336739344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131956429406352) (lf 16107044936) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194347) (lf 6936642379230459625480) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 3154452497) (lf 963865983540641816) (lf 3154452497) (lf 3154452497)) (node (lf 14430036119) (lf 1099000913752653832) (lf 14430036119) (lf 14430036119)) (node (lf 8121147447) (lf 846753699786424332) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946361877) (lf 131954482479128) (lf 1946361877) (lf 1946361877)) (node (lf 466985) (lf 1080949679992668188) (lf 466985) (lf 466985)) (node (lf 1843423) (lf 111063492804644) (lf 1843423) (lf 1843423)) (node (lf 114852675792886373586534460) (lf 8560172037099036901396) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736230924) (lf 113262784528456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 55531042054213) (lf 7822239238048180518958) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781959) (lf 1044940129259290680) (lf 16577781959) (lf 16577781959)) (node (lf 3219847) (lf 990899676335603748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3424585) (lf 8560172059089269456956) (lf 1105927)) (node (lf 2751766537) (lf 9664266256) (lf 2751766537) (lf 2751766537)) (node (lf 120410819158163) (lf 131955623329876) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192107241) (lf 990866690986508296) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246853) (lf 3391869) (lf 10537246853) (lf 10537246853)) (node (lf 1089971177395601554) (lf 14227767320) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978123) (lf 1044957718492545036) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259515448) (lf 765693303332306964) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910023) (lf 1008913529384468508) (lf 1677910023) (lf 1677910023)) (node (lf 11585104750433446281258) (lf 9298239962830412316700) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 876647) (lf 122607894986790) (lf 876647) (lf 876647)) (node (lf 9445872513900345131196) (lf 8707854076080038838292) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730829) (lf 16644595832) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 1004411581708681284) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375377) (lf 1098976173398310950) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 8560280149878373056580) (lf 13745036271623)) (node (lf 58827026554891) (lf 8043744265628499492880) (lf 58827026554891) (lf 58827026554891)) (node (lf 64327672045637) (lf 138554572243056) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 878304191582781456) (lf 1187857) (lf 1187857)) (node (lf 3825508373) (lf 1135026961187029016) (lf 3825508373) (lf 3825508373)) (node (lf 53332555816989) (lf 1004406080929234964) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018089) (lf 1098959680723795988) (lf 17249018089) (lf 17249018089))) (node (node (lf 10330428896601853558792) (lf 1008913530189774888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150619963546) (lf 837761894499958824) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 1004423674591936554) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 828755793682972708) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 1080983770423492698) (lf 1319055) (lf 1319055)) (node (lf 58829979639883) (lf 102266795671606) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960491) (lf 1098987173548294214) (lf 7449960491) (lf 7449960491)) (node (lf 3359007) (lf 1098993765584617510) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 9002893911361545863218) (lf 1138823)) (node (lf 270353) (lf 6420169578360718196752) (lf 270353) (lf 270353)) (node (lf 16040714439) (lf 123157785346106) (lf 16040714439) (lf 16040714439)) (node (lf 16175177963) (lf 1099005865245966440) (lf 16175177963) (lf 16175177963))) (node (node (lf 1006739467) (lf 3309923) (lf 9003074078436385194076) (lf 1006739467)) (node (lf 15839232140) (lf 783718697226534936) (lf 15839232140) (lf 15839232140)) (node (lf 134705007206549) (lf 860280996443275272) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 6936642381429482881036) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 5570256915) (lf 107214866432024) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974287310998) (lf 8855220867485170778140) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 139103053717661) (lf 105014769303588) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 9002839851673342902292) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025429) (lf 1008913531129298998) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564847) (lf 7896134297435675148328) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1098983324385181746) (lf 16443547845) (lf 16443547845)) (node (lf 1056881) (lf 909828284765110308) (lf 1056881) (lf 1056881)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 7748515317645549535288) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 95667175669776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026200147) (lf 1080980466318344264) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943823) (lf 8117233999950018412552) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 3277173) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 335889) (lf 1135002771930857496) (lf 335889) (lf 335889)) (node (lf 16711868629) (lf 122604942032908) (lf 16711868629) (lf 16711868629)) (node (lf 16712130775) (lf 1098955282677268492) (lf 16712130775) (lf 16712130775))) (node (node (lf 5704491029) (lf 783712100156727324) (lf 5704491029) (lf 5704491029)) (node (lf 8120639513) (lf 119857237147676) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 120959097602084) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 8117459186528457113620) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186381) (lf 123158389325896) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681115941660810297348) (lf 102266258800686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 1099000916973879352) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 909835981346619428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 9002902924058358759484) (lf 4764803079)) (node (lf 3825541129) (lf 117657408552976) (lf 3825541129) (lf 3825541129)) (node (lf 8929206034056162730178) (lf 123159664394326) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175177961) (lf 828737101985267720) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 3359103) (lf 5301739535) (lf 5301739535)) (node (lf 3825623077) (lf 16107044888) (lf 3825623077) (lf 3825623077)) (node (lf 138003542139083) (lf 105013292859412) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554793) (lf 882786895388770324) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659603) (lf 1135014318951071772) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648923) (lf 7600842277067709333544) (lf 103916399648923) (lf 103916399648923)) (node (lf 106994141370981130044981282) (lf 122609103093798) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872510601273245884) (lf 9003074038853966594068) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414157133615939724) (lf 1008919579315667022) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486173319) (lf 8265069182209072152622) (lf 127007486173319) (lf 127007486173319)) (node (lf 136905372803241) (lf 1004423676336767044) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326229) (lf 990893079265738790) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852274697) (lf 3490135) (lf 7748542346939895201862) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 9298122862643030704144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832804051) (lf 8265123246295321624660) (lf 14832804051) (lf 14832804051)) (node (lf 16309182643) (lf 8117414143935113560072) (lf 16309182643) (lf 16309182643))) (node (node (lf 18143082815497) (lf 927848735286345744) (lf 18143082815497) (lf 18143082815497)) (node (lf 7852236837) (lf 1135039055815114776) (lf 7852236837) (lf 7852236837)) (node (lf 68725987057749) (lf 1004411578487455764) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 8707628896098669903892) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946378259) (lf 878301994572759086) (lf 1946378259) (lf 1946378259)) (node (lf 4094124061) (lf 9297996775047603634216) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 1099000916034355242) (lf 1876069) (lf 1876069)) (node (lf 2056415) (lf 909820588183601188) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 1080987068958376032) (lf 1269903) (lf 1269903)) (node (lf 12175328519691862294538) (lf 116560447045686) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 1044946177043005514) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 6936777505910978658346) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 9002902914162754109482) (lf 286725)) (node (lf 1826967) (lf 1135043458626453624) (lf 1826967) (lf 1826967)) (node (lf 1053962173196812426) (lf 136351656640566) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846250187) (lf 1004423677276291154) (lf 16846250187) (lf 16846250187))) (node (node (lf 79791760605869319544422404) (lf 3318163) (lf 9002956972751445442630) (lf 79791760605869319544422404)) (node (lf 15772115115) (lf 9298167898639304491024) (lf 15772115115) (lf 15772115115)) (node (lf 134705007206611) (lf 9298276037806919712880) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 9002893888271801679880) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956877) (lf 1080971122617221136) (lf 9731956877) (lf 9731956877)) (node (lf 11363716799950966112276) (lf 7822176177757792567324) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 12839366271999406669852) (lf 990896931314827284) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8255135803) (lf 7748434233061047418900) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 954870335063883822) (lf 10537361555) (lf 10537361555)) (node (lf 499741) (lf 1080956277062434856) (lf 499741) (lf 499741)) (node (lf 7852630117) (lf 1004406082942500914) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 846774590507466788) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3424567) (lf 9003056040948131495986) (lf 1335435)) (node (lf 15100813457) (lf 7822122127965194256400) (lf 15100813457) (lf 15100813457)) (node (lf 15101190289) (lf 8265105217603160948794) (lf 15101190289) (lf 15101190289)) (node (lf 1135039063399416036) (lf 630578717038575624) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 11142328842320922066958) (lf 1008898681950502936) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12618104422856248672326) (lf 882810539452432392) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1117027414004498644) (lf 8559955859918876213260) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161191059) (lf 116561319460888) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 8855256896282189807644) (lf 3825655833) (lf 3825655833)) (node (lf 1135028616763703452) (lf 122607894986788) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329235005) (lf 8117414150532183326740) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 13087752250) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 8855401018067335692328) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 891817741928415288) (lf 7047274567) (lf 7047274567)) (node (lf 17249018097) (lf 1098979471933243428) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 7748524324844804292664) (lf 9463472261)) (node (lf 57727112241189) (lf 9150368766067990708240) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438002440724053245970) (lf 116562057658446) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 765686706262540296) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1206980094371930116) (lf 3424633) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3959873587) (lf 12482723864) (lf 3959873587) (lf 3959873587)) (node (lf 136354475983060) (lf 882810539720867852) (lf 136354475983060) (lf 136354475983060)) (node (lf 16577781943) (lf 8560117989505461846028) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 837759151358033948) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630952) (lf 7896134290838605381660) (lf 12416630952) (lf 12416630952)) (node (lf 17248821469) (lf 129757338239012) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653533) (lf 8117477200926966628372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 14227767331) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357547602052) (lf 954858784151896110) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500509225) (lf 1004418178241675324) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293449) (lf 1098993765584617508) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 7748524331441874059332) (lf 9597689991)) (node (lf 12349415560) (lf 138548129792016) (lf 12349415560) (lf 12349415560)) (node (lf 1744981) (lf 131956025983066) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 9002812823478508863496) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892722831) (lf 3539327) (lf 13892722831) (lf 13892722831)) (node (lf 7852236851) (lf 1135020364117164056) (lf 7852236851) (lf 7852236851)) (node (lf 8191345281055680184474) (lf 1004396185324437524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130745) (lf 1044916484390027284) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429642887) (lf 878304193193394216) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 819747495990444072) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 134153237332006) (lf 1876131) (lf 1876131)) (node (lf 1007727) (lf 107756703236132) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 1117009268907638868) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 8265123225404600696878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465768) (lf 1098986074036666436) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490073) (lf 891820483057057830) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 6936804531906789441586) (lf 155659)) (node (lf 2214830105) (lf 9663873040) (lf 2214830105) (lf 2214830105)) (node (lf 43435743043599) (lf 9298167919530025418806) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408036) (lf 1099000918718709842) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 756683911430455428) (lf 3473761) (lf 9003074066341757288518) (lf 756683911430455428)) (node (lf 15906349227) (lf 756690501989793816) (lf 15906349227) (lf 15906349227)) (node (lf 14832804037) (lf 1004379691844468744) (lf 14832804037) (lf 14832804037)) (node (lf 8389566549) (lf 9002956938666584981512) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805715085) (lf 89620666875928) (lf 10805715085) (lf 10805715085)) (node (lf 11437512781245968695318) (lf 9297915703657241051164) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709890977949) (lf 1062954525352886292) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980598971) (lf 6936804515414115024916) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 1116999921649516590) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 116559507521576) (lf 12685107357) (lf 12685107357)) (node (lf 7852564517) (lf 1004411580500721714) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 990889780730806308) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7453331383668640809016) (lf 7158066364012550996100)) (node (lf 417827) (lf 9297861653864642740240) (lf 417827) (lf 417827)) (node (lf 15034073232) (lf 14227767368) (lf 15034073232) (lf 15034073232)) (node (lf 7449960527) (lf 666607514191822856) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624270987) (lf 3309933) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 95662343831576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650899) (lf 1004423672310235144) (lf 16577650899) (lf 16577650899)) (node (lf 8121147507) (lf 765688905285795852) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 123156241842200) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 9297996768450533867548) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 122608700391460) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 7305793440084505690132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 589859) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 9298167911833444024360) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1004418177973239864) (lf 16577798375) (lf 16577798375)) (node (lf 3162371) (lf 1098981670956531748) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 8707908139066776682552) (lf 13221601413)) (node (lf 31338833174537) (lf 102264245534736) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092925651) (lf 117661971955796) (lf 133605092925651) (lf 133605092925651)) (node (lf 8657969261) (lf 882780298319003656) (lf 8657969261) (lf 8657969261))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213598867) (lf 131948912115736) (lf 133603213598867) (lf 133603213598867)) (node (lf 1794139) (lf 945860934504169484) (lf 1794139) (lf 1794139)) (node (lf 66528440393833) (lf 9003001976861882023948) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 116558702747780) (lf 13087506460) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513960) (lf 8265105201110486532124) (lf 16644513960) (lf 16644513960)) (node (lf 17248821409) (lf 105015306240038) (lf 17248821409) (lf 17248821409)) (node (lf 139104664395965) (lf 8560235087493820203028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386137229) (lf 15033983072) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 116559910174766) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751456828358694338600) (lf 1044957721713770556) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244301) (lf 1099008059235991588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3227987) (lf 8117513256112264724548) (lf 13355901063)) (node (lf 127555698237576) (lf 8855391997673941401616) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135158341) (lf 136354475212896) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846332147) (lf 7453313342881852227592) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892706439) (lf 878294295977984016) (lf 13892706439) (lf 13892706439)) (node (lf 4094107685) (lf 1135024762163740696) (lf 4094107685) (lf 4094107685)) (node (lf 1810525) (lf 860288693830090772) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 882786895388786708) (lf 16712114409) (lf 16712114409))) (node (node (lf 84626873552489231146975240) (lf 927848736896958504) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 7010609527555859234970) (lf 8855256902879259574312) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 1004410480452206634) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 129749620146212) (lf 2105595) (lf 2105595))) (node (node (lf 10551960966120767406094) (lf 1117010368419266646) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 57729259970569) (lf 9150666020136072118318) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 990900782491205702) (lf 7315742795) (lf 7315742795)) (node (lf 3440925) (lf 1044943972181000230) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 8117414167024857743410) (lf 1204357)) (node (lf 2214797329) (lf 1080943082922508304) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 116560715481146) (lf 13893198023) (lf 13893198023)) (node (lf 1639378441399517284) (lf 1062972122370768988) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 92368641532038) (lf 3162467) (lf 9003002015344788996178) (lf 92368641532038)) (node (lf 15839232170) (lf 1008892084880637976) (lf 15839232170) (lf 15839232170)) (node (lf 14295802005) (lf 105012487553032) (lf 14295802005) (lf 14295802005)) (node (lf 139104664576213) (lf 9003074032256896827400) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3422724115) (lf 107214061027352) (lf 3422724115) (lf 3422724115)) (node (lf 855785096552530070) (lf 7600842270470639566876) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 139103322218709) (lf 1099000914557960212) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 8117396136133673811988) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 12214362166) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198940) (lf 131952670539816) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638241477) (lf 1004423675128807474) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 846777889042399268) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 9002857885863061717048) (lf 2483101701)) (node (lf 30239724216359) (lf 6715398548333900709904) (lf 30239724216359) (lf 30239724216359)) (node (lf 16107962512) (lf 16643981384) (lf 16107962512) (lf 16107962512)) (node (lf 16175194343) (lf 7231790284410349322248) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 385041) (lf 1008901980485435416) (lf 385041) (lf 385041)) (node (lf 16577650839) (lf 860268902083624972) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 882782497342259212) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 136352529055768) (lf 46731190542357) (lf 46731190542357)) (node (lf 466969) (lf 113260167282716) (lf 466969) (lf 466969)) (node (lf 1827035) (lf 122609103093796) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 9002893894868871446548) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86322065875085) (lf 116561319460936) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910847266882) (lf 8855256906177794457646) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365787996358) (lf 1044957721445335096) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3260675) (lf 1044942872669356068) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 7748524327043827548220) (lf 1006706695)) (node (lf 7046766629) (lf 1080943082922901520) (lf 7046766629) (lf 7046766629)) (node (lf 133605361377491) (lf 136353669906516) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194349) (lf 1044909887320260616) (lf 16175194349) (lf 16175194349))) (node (node (lf 702640716170477700) (lf 3416479) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376418857106) (lf 14362001432) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398212635) (lf 1062954524816015372) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872496543863466164280) (lf 801722100888141844) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3691192343) (lf 1080971123422527516) (lf 3691192343) (lf 3691192343)) (node (lf 11585104750433446281242) (lf 6715398561528040243240) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 942183) (lf 122608163455014) (lf 942183) (lf 942183)) (node (lf 9445872513900345000124) (lf 9003001981259928535060) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6936696433977169445004) (lf 16912769148) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 131953073193006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 909834889686761540) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440913) (lf 882806686598234150) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133315338247) (lf 3359063) (lf 9003002007648207601732) (lf 40133315338247)) (node (lf 10994520702000933650442) (lf 8265105194513416765456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51132995510293) (lf 138555109113976) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 8707691939896383438856) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 107212047974416) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852204069) (lf 1080987063388209176) (lf 7852204069) (lf 7852204069)) (node (lf 68725718605909) (lf 882810540257738772) (lf 68725718605909) (lf 68725718605909)) (node (lf 141303956185273) (lf 6567806583544469602324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345598984) (lf 1080956280485314600) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 102265856147496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1044940128319766570) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 846770192460890148) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 1117012567442522202) (lf 1564833) (lf 1564833)) (node (lf 12175328519692063694914) (lf 8264979114614571089974) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8255266891) (lf 1099000917913403462) (lf 8255266891) (lf 8255266891)) (node (lf 3440927) (lf 1099005860212703270) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 9002902918560800620594) (lf 1204359)) (node (lf 6509830161) (lf 6862891436130552741904) (lf 6509830161) (lf 6509830161)) (node (lf 13893165199) (lf 131953878499386) (lf 13893165199) (lf 13893165199)) (node (lf 16980484331) (lf 1099005867393450088) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885787659) (lf 3342691) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 819747494782369816) (lf 1433647) (lf 1433647)) (node (lf 134704470204565) (lf 1004396184519131144) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 7231790286609372577804) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 13086818328) (lf 5570453523) (lf 5570453523)) (node (lf 1107989974220161174) (lf 9150368772665060474908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1135030266232520916) (lf 122606955348004) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727732084829) (lf 7231970434992514236436) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129237069837) (lf 1116999922186387510) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 8265069178910537269288) (lf 499769) (lf 499769)) (node (lf 1099008067021611204) (lf 1099000916571226162) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1056865) (lf 945857082320945188) (lf 1056865) (lf 1056865)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 8117450199120411656248) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 7822203192758487072784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033483997203) (lf 1008923970718318664) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040943791) (lf 8559955857719852957704) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 925737) (lf 12214255640) (lf 925737) (lf 925737)) (node (lf 16711950551) (lf 122604942049292) (lf 16711950551) (lf 16711950551)) (node (lf 16712130743) (lf 828739301008523276) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 783712101566103580) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825541145) (lf 123155772080156) (lf 3825541145) (lf 3825541145)) (node (lf 1585337444088922204) (lf 122610311200804) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105067180221) (lf 8560181044298291658772) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230797) (lf 131952334995528) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 8264979110216524578862) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500738633) (lf 882810542942093372) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326211) (lf 1044943972181000228) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 8560280145480326545468) (lf 2617368583)) (node (lf 7046897705) (lf 119856431841296) (lf 7046897705) (lf 7046897705)) (node (lf 8043744303020015894674) (lf 131955757547606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952557) (lf 990866690986524680) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 3383707) (lf 5301985295) (lf 5301985295)) (node (lf 3825623061) (lf 16643981336) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139035) (lf 122605478903828) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130805) (lf 891794094777729044) (lf 16712130805) (lf 16712130805))) (node (node (lf 5838921751) (lf 783718705078321192) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393267) (lf 8264925063722461151272) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892581) (lf 122609640030246) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 93461307244580) (lf 1056891) (lf 1056891))) (node (node (lf 8117414155484147122316) (lf 1080977173353726030) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575865442498) (lf 8265096203806836424750) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 1044942878508122180) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375385) (lf 1044936275599491110) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3539287) (lf 9002920943954426413126) (lf 40134926016521)) (node (lf 12550791339) (lf 8265123208911926280208) (lf 12550791339) (lf 12550791339)) (node (lf 14295916741) (lf 8855446078252865290324) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056519836713138) (lf 8560136001704948105224) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957193) (lf 954870333050617872) (lf 1140957193) (lf 1140957193)) (node (lf 7852236821) (lf 6420223628153316507676) (lf 7852236821) (lf 7852236821)) (node (lf 53332555767837) (lf 909832138022010900) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 9002776801278559600660) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 878304193596047406) (lf 1946378251) (lf 1946378251)) (node (lf 8389107771) (lf 11274879016) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 860288695843356722) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 945849385739436068) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 1117015865977405536) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 117659958689846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 1044957722653294666) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 9002812842170206535722) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p33279 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45021e3c3ab078d053e1ce814ea357013c86450cb8b2e432a85ec5152179436602890d8855b0e7415644238a76108a272c53709c90f161d583c487870eac1e14409875e1022201c3af080510061d78400a17308cc85c431987360c6218ec39b06390c7e1cd831e88bb0ec422e437787320dda1b8c39906e10dbe1cc836e85a308cc16842d584660b52232c3b108c9117e1d8845e87cb0eb41f244b98a7212e218bc39b062d0c6e1cd831a85b308cc16c42d384660b4a16bc23305ad0a2e118828a87cf0eb41f343e3875a0f8a1efc3ad07bd0f861d683e0880b0ebc2024407875e101a231c3b108c513b629b84ec89d314dc27444e78a6e139a275c53709d542c61d790b0a3030ec48c0512d846644b2882c39b2209433e02790ce90bf014442f51a982e6469e44687e391921f8a8d2c1270299468e02183bc90fb224c43e48279192209a8d0c63b0cc53fb60c581d69ddf3bbc7f6519f892602621e5c59b0795467607680e9005d0ef61d183bc9fd314b43cf85409de31c3428a875688c30ec42304eef9dde3bc423d8fe89ddf11cc2378eeea3370e74072814ea33311cc837507188f611cc838519781c208323f9c8410fe546563878370a2f345e47d98edd08da3ed22a1c52d0a850f2602583c8a32718dc31a857aa3232234463c8c9118d463e296821509fe150254fc34106860cbc54f518d81a6077a8c5cf5720ee11c484b4ac38ee21de43a944618cfa1182555cac315553fd63d186230ea93fb677a8ff508e23fb28c4cd171c1e11c46f44461826211825b8c3af0c1615ea1b9c39906e5205e41a881695870cfc1968b7095572b0c1958aaaa30f049c231408f8036008c0475185803e023a8c1c5390a6a131a8c0c5370a7211728bfc27f06e145f61d8812708c145ee3878372a2f345e477184691dc945e623b84711f8944ce3d19132a2ef0ec42305175914e1f1e44387c6a2e70eb42d883e2a2e3157411f87c1113d0dd61cc8374a2df0e643878374a2db062c0ee516b8f1e1a2439742b1873a0ac28b4c5830b9d09de116809f04ed459e15691658c8618fc2bd43b987460ee213ec22d013e09f28b1c3ef0b060ef28b0c03f22b9457e11680a304f945762c483be902316242f883a3045a027c01f827d10220efa425c8871095456e3a784910d491f7642688350fb9456609e81aea2af1e4c1d0515590e21ff28a9d1430f421e2a8a8c3ad0a7614e41f346e58dca1bdc3c5514f814609ea40ec8cf103941ee83d8259049e3d9a83dcfd7048a3e627dccfb90b1e162c83d4fb99f72161c7dd514d8af61a4c313514b826211923e1c7c31089452601c83baa28f02ac201481991be20628a2c88b0fdb235c3f651438e161c242bd51418156101289fc607080a100401387110af517862ca86f10bc144f638685150eb144ee0558406a27320f4448c893112144de383818506ad44d61cc8717226718d43c551318a6e0e6438c878a878f01441e3512f8d361d5a896c67d02620b520f0c66d0af61aec35341df83be07c40f0510f8aba443c30b512b816215bc2b685690516063c0175129848a449e11a9125810a23463ff87c391a21f0a891c10d01ad4486387878aa23f1e8c3a9511d8c2a446e4568800a23321dc46f87dea22f096c11a51158e46185a889c257046944462ae910f9156233c44b510d8bde184a885c5f10c25442640388aaa20f185c881c847115b23044564811a2062042882c6c902d20c6a42cc8592207233c42151018c9210c287fc1a5018943f642c88cf0ff943ee0148015078d43e60868090a1ef1634021847b077d43d632d86550f1543ce33d871905ad43c610a81ef0a821fd446f8888a1df216446787caa1db1b74374878aa1d7056435990e982ee439e36c90e58fce224c46550e389320262870c1f503e60ac43c0831c829f18ec15841498e1a13a204cc14f002e052204bc0990026025a86fc5df21af1b8c37a878a8c330ebc86b46158c32154c30a50dda16a051286dc5ef0c2d435e30580b5080942d6091812104190abe1ce82ae8ebb14ec32284228eb71d6c3b7875c901f08cc85a40098012000c86b47c18f82203a427c8cf10b11ec63d8884e800f001c00085a90479217e1d5885e90e3233c40847b98f7221c2451c5a707a51ed63da88a290a31ed442850d98756125c1e250d78bde0fea86ac7bd1029434e30b90d190b2233c455480991a2202242fc59d10bd433e1d58597078d217e24f83c885570e7415547bd8f7a217a866c80911a2204a865c4971d730eac1e44eb79d6e165c75c4807919e201a864c3ab078d431e09384830299431644787d991721f62067c223019e0762861c16302ce00ba860c16502c200ba85fc53701ce038c017845509d2139c3038404a17b1c340c684e8a17720b446f88d2a173049416a46ab8116023401746a58d56158c35250b786720c8c19b8ac2a16b049433982d4a16707cc0fd81dca16306240c68406a15b11d4234904a846b08a411a50a99f0a42a48568faf05ba406a7c2cf8505e60b6c1778f94a15f273421d89caa15b0b8417b8f86a14b42944c682b7120d42a67c290a8a1570494017857705ad3e1685582e705fa3e12855cfa705c6405251cc2b9058228e2854cf97201e0bac81b50a7866e0ce449b50a585720b0447850a3930a0ae44e94a4785720b0452350a1809a053284fc2210741) (ReplayFast.packedGroup 6 0x1b52959c157254d04be0c381d6825704bc095820ca563113426552af80960252956c20d02a205da955c15702b22ffa954c015003a0252953c79723f3086c8fc52a584320e243c9833707414a8e1cc818b04194a860c58374a46701f4919525f82be497a94fc1c521694a7693890a8a537034c14e517b831645ea94cc6730d4d456628d822522d917a60c184f922b1179e2f3855f0bd148e60c59238a52f057c35b81ef10520c3a94ac0ed05614a4e2968159229f453c2a147ef830208443f781ab01f203fc3fa87e302dd1fbe3f787eb0fc61efc07d816ea5230a441ba528f8b321a8a946c05b047d4a2e21892618c8a4982944c28f236a10c2943c07d02ed4a160f48358a50704d410781aea5031f9c414527f82e60d5c41787e0906320c40d7527d98de14045a1527b8092024293cc781056149de0b08316a4eb219c4475273858e44da936c15f24d949c609282d0a4df46bc8b1d1630e5d49b629886b7058e49ae187882b0ed949a623284a0a2cf1e448b35267a33a0ac2932c3b1075e139a931c62903d5498607882b0a4bf1adc18747d98fb2067c081525d803e05128e6c68f027a3d5a435d1cd10c91fde3fb886aa4b7064410648318fe220c292cc7e30fe9495e3f9872ea4ab09cc1565253855a0aac3c09252a43f487c1fe525384060c728dac0f1236949463e9884ca49f1eec40a524d8f6a2112925c77f0eb1492602783caa48f42d40a552238732488a913c049229a00ba8dfc623244d469e02583c4835b083c09b8179237e06b28c7c215026e469c8c7449f893e3ae2922c18d0a1e0772921c125029549060cb8372a47b0a1491e523f8fe220f28efc77b23bd48f6165802ea477061c0c486aaa47309fc8b7520d8302483291bc07302ed48d60c38189005d48361c2920ca467055c0bb52318a86469e8d38178a45f1dc43bc8758a45b185c915c7d3116148a624c814aa44f1c3c3ac52258d821e2a911c71306e619de33b878aa4431ed43ff52118316484290fc7bd0ff148760358090a4371c5c1ba521984fe477c0fe916ea42f06041be81b0a42b21541f852138f2246ba908c27f23be483e3bd8374a41b1c0c1ac520b84421e7c2a152098e62481e45e8838a40b16e48d0520390ae223a900c31d0406053a8ffc835113d47f644e91cd90f212aa0f5c0d903d647328fdc21f00fa47e62a191a702ed47de02783c48faf1f8c3eb51f5900a21328f9c3a1237a05da8f8d0c1063947be06f8412a3db1c6427651eb8c4215ea8f4c0d1019600ba8f3c4ed09d6113429451e582be12aa8f1c713031e0b3c1bb51e181ca477e13f82ae8fe71fcc46d51dd830a1c1c1ac51db85160a628ecc59b0785475e0ac8176a3ab063427551d3a236185a8e8c1970e3213aa8e7c137035d47361ac8273055d472e41e88910a85472607282aea38f03948db51c58b2a17928e1c70d09d5470631583cf082546fe3f687e0a37b1f9c41e51bb879e0fc2049d14d012546e6072827f236f18ec15751b58c8a0aba8d9c4bb07c946c62cb83c2a2ff1ee442444db8e02136a8b3d1af0e62458e45e888aa2bb205c3fd514f8f7e22228a6c06700d208328a4c7bb0ff144fe0f7889ea2671e44897c501235d44a671684731cb5445631d82ac906720cc44a50f1826219f416b50e18026007c0a650bf917a1cd2855c0e1217d2aae2cc914c953f14b487848e7873a459a472c037225115063cb854091c7161c88a48e1846642aa46fc03922c5235e385913291ab0e748bf48cf953e2aaa464c3a322b923061d19148917317e48a748a383ee4382449c3a51145221e1d7913e90d31e8489748418b0a444a13cc22d04f109ee116827a87ff0e9c1ff43d5874a0f5211fc22b047d08ee115823a847b08ac11e4239845608e21fdc3a707f50b2611782c887770e8c1dd43b787460eda1dfc3a3077d111e1d4844687a70e941e943d7874a0f5a221c3a90885112e1d4844a888b0ea422244118a6610423fbc8410fed20fe420883e90672104419482b908220aa3f4c8410fd107be44981ee8fe3224c3f84835912621a23edc8930fb51f9e44987e6802320d40084805906a20123e9c8350fa51f2641a87c88f77221c3dd4885910e22123e8c8870fa121ce4438872916f22e445b48679172219a42bc8b910ad2086464882090f3232443c48559192215245ec8d711a9220646b8880905f235c417481f91ae207a44dc8df11351efe46f87be90ef237c43b486391be218a416c8df1059208e46f8822916722cc45e48839166220a42dc8c110b5206e460881a8f9f23043e74897919e225a3d7c8cf0f5d21b6467886c8edb239c3b648dd91c21db244fc8e50ed92276471876c913723743b6455d9136157244cc8990ab9225e44b855c8ff7227c2ae47f9913a15720f7c7f903dd1fde3fd81ee8feb1fdc0f747bf8fea07ba008c7bf00211eee3dd80108f6f1edc00847b38f6600423d7c7af0021126e028849b1d71136e29784da894f14c425344a98a6212a2255c531095510562998414882714cc20943f9874e0fe21fec3a707f90fde1d383f688930ea422451af8a5a150229fc52d0a7d0f2e1d583caa35b08847f45195873246521e4c3ab0791052629b814896e308c45b8517b873245ea8c3c3b1230d457e2fc915ea28f0ebc8a3514b8cfa452a89dc3af227543de1d190f6a1e708cc8795141875e)) (q (ReplayFast.packedGroup 6 0x4e166bf82eb05d2344a6bfc591008a35fc67483bf109a20149c24d29823e34a29c2c591008a33841cd823505ba09041238cef06921bc46854d7f85d216440228ce107360efc4268805046a0bd412082471afe0d243788d98a6e70e640ea874f072d34a6335844899e72ed445f8d291b060ba467953218b321aa2694cbb5117e34a2984c8bf1a930b8c6c44d39857608f2694c2e305f633a2690c5f10c2d339637986a4977320fc4664bb5917e34b45da8ce51a52349469082e71771339645f8d21197633841cc839d051a34741508bbd19c20a3468e82a107360e741638bb29913337423d8d4897734c046a44bb599760e645da8c8919ca2ee469c847119ba073c1cb4bb999ca32241cc8bb9072e075469e4ce599ca3482644cd211912339616d8d28991334846448d39177234f43a782e11a912ee623b8cdd009a2ee2644c46f08d235243a78d3c9773073c8634bb59a4232ec6448cdd19c20c341cc839b073a0b6c1708d291a92073c1cb828d1a3a0a845da83390d362ee2644c2df1a4122fe6448ce519760b6469c8d2d07320e6c1ce82d124e20b4c0128cdd0ad619942b885630ce60a2c6a48d1d26124c841cb81d5052622fc69e87231a894c866a48d391a5a337438e88bf88e20a4c6a285f126420e8c670822b115e22fc3fc86110d2216a432486cd0bbe3502990c84b21ed4c266a48cdd05fe34a26bdc807047933966448ce50b1a34b2672cc8907320e6c9848d4899130b1464485910b1e4d22644cd7b27164e146449393270a4e2c6bd8c89060232da644cc8919ca0c049c78e1c99cb4c8418086fb19c94c869a9830119c94a5e02393209a07005c01280d699cb0e641cd82f5272132461df91030c2532261cc839b1a160b4c16c8d0326e633bc9c78d130cce11bc16286fb0ae24e2467285630ad633bc644804519c208ac12182a1046a1ff44008871100e21b440d88b919fe44ec2ef85e5099e1924132844908860b0c648800d023a087407d929704714dce1cc839b26120c849b98d12a7274e3c66c5391a61236ea9b4c59326d14e3e1cc839b26114e3602d816d01054e2e1cc839b24e14e261cc839d268936b62378dac9af70e641cd9271270a0b641cc839b1af6340c65b938908de4e2a9c4c3a319c216a4123839b2712324402d83ef11be210c42288070f6a08fc8b483290d9a0d2c677538ba612344a9c4c39907360b4400f90f9808e43e29c3c047021a48726bdd385008a33842d482d907320e6c1ce830105a20b4c08a80250cca15c4339828b19b235ec706847110820e8c670822b0ffa21b444b84490be217e42678e212646380a9c2c2c507320e6c9389349060233da9c1c4170861238e2f888e2a70313441fe537fa236184a9bec0c509f6436a8bac08522ea1732646cc8d007200cc6634c8d994e00fc646537b8b4e17329bcc8af0fa24d0a9bbc2bb0c254dd624a8eb8a6e70bdc1808ceea6e30e641ce936aa6df011401c8c96a6db027c0508d6d266e375a3e1c039077a1f0c042536b853a0a54300828aa6d319742ef53678bf245748af426384c600e442688450f921ed4043833322d1385671084751c294d969b285850b0634b29b2cddf0b2235029b1c5690c4d4d86433887aa6bf1ed42e5535d8b321a842b88626a6b7056495a9359a1ca05ca9abc5ff22814d561cd8346a6a70e6c1a5535180ba021a9a7c5710d454c9604f9324a69b027c05e534b8026007c0a5534987320e6c6f393091b114d1e1458296a68b02a41455343813e03029a0c10d267f151421b533d85ba368a99dc2351006212c1dd53398b4e0fb43ff87b526654cde1cc839d266b182c05a828aa66719342e6533180264322997c5f907f54cb600b8eb8a65728f415c8a629bdf15a42024ccb999633ec0d28deea65317ac8a048d191a208d2993c53301be07ba428c8510f65440620580f522014c963dd8802a64717fc89d532181224c7e00e80d6a63b028440187d101894c6e20b8618a63312b498bc06b07c94c5605185f907f94c4e2ce83c2a6231514262530f8ce21a8216cc399073604c433e82d8a61b17fc31350cb8b2e4bc268cc051219533866708d18a61715fc3268612a61319cc1695307813e03126b3c5450a51354e012814a9a9f1f3c4004ce199c2353c16e8d5305d64c046b353058df60d2a981c5950d4d4c061cd86f306954bfe0e890a0a5fb1ffc3da8801115a161432686130aaa172a97dc3ed0b4e01741ea52f987d2169c8b452f78b620f9297ac12702954bce2ce8495079133861cc839b05a649c43398ce10602359a978c04b21914bbe3389186a5db1ddc1cd8785068e1bf2975c38922ad4ba6381889aa5cf0dfc0af86b7058e0c8c1879157104620da8fad1f5046911662b583e308b14b9611882ac88b3116425c52e38f4e177433146778cf619da970c7030e614b7e2a2842ea5bb16748d552db8d2e1a7c8b252d98c02189a96bc7710f02198a96ac6b302b212aa8b1c4f30e021e4410a9133071a458a1dcc05b0072021c3e183b8a5a7065c38c84e8a4df1e4493752d181c2038c01752cf872245ba966c6c7063d4b2e3cf92c9843e150a963c1590d6612a2962c50117494b0e2798c68a5834b0413082551f454b0673a82571c954afe095802ea57b120425c52b386664aca95dc7030c56226a95cc16909712a6e2798a9aa56f086c0bb52b58d66) (ReplayFast.packedGroup 6 0x15542dd85ca839b33fc680871d0e4a147c2948f2309be073410649af87da01747b48085081603d496f4875880e101412d82350ffa1ec42058f69099e21b4235866710ea112c25183e526223cf243ac25b046a1ff43d8840b1ed214dc40187d108d6003c20b8f3d19f6137420c854501fe21443c5886f899a1af42624851817a066c29487a1099920567748f49222e10143fe840b0f623da420b8f40887f10fc7ae8ee910a217e477e88151dd23d7417e82d706b63caa428d1170ffa213c114866701420ea444b85a71e820f8c20583fa902b0bac785443f902a3bac2358ee5087e218442787d3115617bc0508617018a1c740cd8d66887f17bc05083a91d820ff4205843b087e0f8c76f85a707da01741ea89af10a120562f780a104b608d43fe88031002213c3e888ad1d8203042ded1010c25111e2b1857d0abe3aa474c8eab04b616f423587fd10023a94456844726723a82223c3e307ca128c25a8447082e3a8a2ddc6cd0999111e205886d109e199c2f78447099e0ffc007844a888f32e420f85450a3e148438e86110c9210dc11182eb25460b5c74d40118ac215f42af8031002e005400983a91d6e004440a85bb1d523a6475582290cce16f43fe87b1109e21b44378ea30bde225c2d38ea107c60f9420584a3088e003c1fd486f880e1014267840b08863da425183e51d4116f612d857d046916ee2b185610afa157c2dd8f5d1dd216f47568f408b7b096c33383e307ca102c25182eb1e1608d42de87fd1e9221b443784068b7b028412d82350ffa213c1fc84cf09a23d542a28e2705fa3caa2ddc5610afa157c1d485bb1dd6199c7568edf07c60f949c9840b09463b842f78ec1185e271c42e87bd11661ee43fc84430b7a133c268869118ae3b9438e84bf0a3d16ee12d82350ffa1ec443a85bb1e96101420b840b1ed23d0a2ddc25b046a200445688030fa21ff44278229075202842f78f590b7611041fe487584b608d440088ad0ffa08a41d4866710ea16ec7568e248b7717bc44b86130b7630ba712c66704b608d440187d10ffa21b479c83e50946111c0078e249c4f147c290839305ad389607f80c090eb199c12d8235100622143fe886d0f62101c20284cf08161124221800d09460f9477d84c50a7a151479e87230a0921be2678442902b0ea41e8ce411c5a390c71286670452158c2be82eb05fa38cc71a82d706a20d6c7178e310b5217c48ae827c8023158c2b0857d0abe00c400b8015002604640088667102a0c0472c8e2705fe39341e88875102e0bb472482d706a20d6c13e8e4687a30ea422384490946133c1f284071ca2394c2d380a10bde30bc4e383d1229120562b1857d1cca2054180866702323ad4176855f1d7621bc42d8f5e9ed3169c1f6805d07a53d7e2af8c2f07da3e2c1f1939308163e34760c0a10bde0fea75dc44709460f947568f8a9d6b0bb47c9481586023aec33381190ac615842be855f05fe0b5c1288ead07523ad440a8873088e112425184cf07ca101c7604ebb8abe15f418086670232158c2b083a905fe0b5416b8ebb10ea111c22484a3099e0f942038ead1d830d447d48fbd06b63da47bd89c70b524d9a75dc30b102e1f047578eb586a23dbc13e8f6506b63d7a13ec5f104f93ab61f68c2e9ccb199c1d48ead1cc93abe2d4928c9d5b0c0417f82d505ae3aec75a830b06b63ab4757822b0b52094402d85f122e1399617683011d6100462b1857d0062005c0088ebd1c5639941748ec29d03169c1f685ce9ccb3af43d9c25b05aa0c2c76085a900b608fc9b98234802304642b18031002e0ea40088fcf1d2e08a412d82e920520bec16a82d720ca0c2c1ad8ff9201a16a402d809f047e20243d940118ac615f401880170022396c731c2e905f6399c74082d71cc60d441ad824722aa39927acc0a10f5e030403b8c2e8023158c2b0857d0abe00c40098f5900213e0625184c4802304641d48c2f138e0fb47e083e3082e102c7e180a10bde0fec430801100b63dc27acc11900620054009822904b608d43fe884f10da0ba417d8f590016016c02e8ff107c60f9420584a3088e11142ac84cf080e0fec7f94f5990da201c3d88031002e005400983a90f5e027c0508f5905aa0b5c1858c2f07da3e041f284a3088e11142ab84cf047e101c7f94f81a00e0d6c82e4f59802a004c8108407080a133c205844509460f9480f8efb87da224a75bc5630afa00c400b83a91d4e046475b8ed19f9a3b4474a82290062005c17482fb204e418c16b8ff706b6091402d900b264a08d275bc031002e3adc1808fca9d6f158c77d83011d6d3bee08c83a90602395c17682ff1f223eb416b835106b63db47c0822b00b617c404f924f04f93bce05085ef22913a9e7ac8f5b1dce38fc75382eb05fa3c2479482d706a20d6c7798efb048a45562f8823522aa09f29cac6c925714e4e2b0855f082e0f8c9c8c01d0809434e05085ef21a60fea8acc39322b14e26142819306dd202e11e82c31036202a8bfd17f077d4e161218234a6e720243ff4cf78f320e84679cbb90da933a646186d8996f2ed445f8cb71b120ba467b4cb799e62ed445f8ce919820ba465b4d95804a0a2a6bfc7bf106d341e379915a99d335fc6838ce908ee11ec6ca93731b39341e6bf82e9270a341c17593731a254e1623a8d1326020b746774d7fa70a35fc67483011b39))) (q (q (ReplayFast.packedGroup 6 0x1f740a2819b0a113d56658858d077e210c43686670892046408a80430886056442488830fba3d543908d0d008614d429c85370a763d7c2838c4103360fac0a28df300260f827afc21b1eb305cc3f1888d0a853d56459858d0a6a14e47a4ce2d0d213d1e2418e309e8301ac8a841a788f611bc0d38d0c9e7317bc26883f69e1711fc29b853908be46042b1932c9dfb1bcc8c14efb8a7214ec6fa4ee98b3646aa57ac49115e93b963a585350a6e127428f449b8b36126a768c0b91d9b14d40fc82010a6e148466681d69d93166c75dc48f0785394e29c85370a76100c20080250ae2119270dc377072d2bd629a85370a3d102629b853b016a182c2044ae98e9e148a13ec67305ad06c67128e1a834f38c4705413f85da3432021c1b10e3a069c29a85370a3e14940cd84670926123c23e84911a1a37847058e1f008643dc08c813e83632bd457481a70efa1dd457081b109221d520d8c53515b6069c57a8ae10a3a2a4c10a853715b2060c2338ae91c3613bc1bc874f1c3e124c2478fe91a1a3784444888b0086232441687ed05da210c0d88d9b226e21c4563827d06b635e257ace530a7214dc56c8ad50876382c8c084611c6219c46cd8d0d05da387a578c8c70db12ba657881a70a6e3aec57a874b1c3e43642498de11c622ba42378e0a9d772bc40d384931ca638c456a843b1c152bc65708d0d034e1d2c3a88e1f05fe373a0d3c1a715e13ade903872c9d6b1344756d1471bfd3aa629c85371c4d069e0d38e130a6a14dc5498adb09ea2b62753c04523ea0efa752c31f0695069e1ca81a69d47014424b814a9d4314d429c84ca834f1df43ba81f90402373c3ab81a71d4207740268d4305c6366c09292289d43069c3be877521c61d5a0d3cdcf1c2607e41008d0d03b6069c5494af19c2614d45788adb15f313cc5704af18a6e2b624d7c9af15f22bc42808af495f313d427d8af89d3714dc29d91470802100c7128cd50bd615a400e8e1b22a237cc1d28589220e458274bc5390a6e316c2798c628fbb0bdc6a1413f8fba04fa732c663041607e42cd92f11cc746ac08947c58f9e1f1272cc3950eb1394e29c8ad69c9b03d421a4e4987c20f7c009855f2191391e150823c9c831b342634e318a7214dc7184c8f991e3352719c671230138c6093845e9c4f0ec48a54c8f991e095c65e4d398ea2074c2914cfb8b9a34e40424c8f991e389c2c183bb108a1ed467d8e2f8a6a14e4716c6cd099538ae2498ccc9c4f011465e4e258a6e14ec711c5ff0801333629a85370ea2147a647c5390a760fbc1f48c8f199a37d603583e099f7160c29c853b25f2333465f85a90b9e0fbc1f0806b191d324625583ed0db12a6e2f78a958b1232424d7ca9515362a5a43ac7a3224121462a681110869205692685cc8f67098499945098a12141c39091f88cd7019411e46318cba189a308c23d047e18c435a926a8b7b02849c0457d8afa0bac1768e2c8afb38cc1808e48888f197431385690bfa17ec3729368856b17e404f83fd10c2205c3e9880504f6030415a8234802300441e143c18e1a13920e6c4d118a101de2ff840480eb182c2034011809e012c0288031002e005400983b30afa158c2ce859b0782165c00881cd08e6111c03a8e972252398c71540758026005400b8031039a11cc223807500ed0ffe1ca829c80ef11cc2be846d1d7a157c2b180770cd61ecc76140779d9e096c11a87fd0f62200c3e389af1d9a0f94251886d0232112c26782e91d8601dc17d8ec880ef151471340758026005400b8031039a11b4239844700ea3f3c7e485610afa01dc7e18405081609842be93930a8a3f042d383ed00ba3da442987b10f92228404285cd01ea16f203bc5ef00ee1f2c3e9884f11623b04309840b07a31924044c545085901de050843f018a03d40cd92df0a8a14a4205871d21a501d60098015002e00c40e68473088e15842be855f04b60f4403a9093080a102c11a87fd0f623da420b908e80eb0284239846d213a096c11481190062004c1d482350ffa200c427886d0f5e1f1c3e8805d211e0f8c1f284a3096601d403b80ff011101de205805d211e02847108e2300ee02f42a2841d0336148429484cf10a215641ff4075826e01d405e43d18026005400b8031039a11cc223825b0afa08d43fe880310021ec443687c70fa2206c45683d08b7b192421b45bb8bde3b042de843e87a311cc23685610afa157c308840508163da42b08405080e03fc29b857d2726106c20c8df5211619342a284dd07a210dc0898223098a21bc25185ba8c23184484880ff087d18464d780ff0a8a10fc83f83e307ca107425184b30c9a10fc7018e0505860a7c2dd819b017a027c804828b071e0a722ddc5290a421c7442885590c21111e08c85630afa0ea4768443f814203020e6c5630afa073475343d1899a21bc3d3878a839b0ea41e885630ac215f42af8447087e20540e68eeb1e96096c202823508161ff43d88f69082e3d0a0e6c5610afa157c0e68ee1080a09842358ee50b76102c45087b11ed2105c76f45bb8afa4e4c2a28edf0b763a020e6c25b046a1ff440188010ffe1f1c45687b510ea11ac7a387b10a8a26bc79c83e307ca107c25a864d03992146267870d08961e2c00788508e4b147c0c68528839b3d1c21c81cd0e4a184438e89c78a3e14a40c684ec839b3d1c0e686110e4b) (ReplayFast.packedGroup 6 0x10c2c183a31e8e14ac05080f71c1e016423a83ef11be015c421884d108a201c42787d30f6a0ff407e811b1abe16a402d8eaf047a0ee42e785cd0d6a18b40ab86d109ad03de01f84690b7a21641df40598086160c7a385350a72383c65684751df60efc6f688450f6a132c3668d5f049a4be2006c48b027e168c01f80430b060e8c7a38555001a37e470780a10be617dc23a83bf108621343e98059195a3bec6f680f700ca357a07bcf471bf202842ad87af022a1c8202ccf4701fe11d402b803f0b060efc42687d301fa0fbc42287b50a5602fc0cf8d3b04b61edc3e186cf0da2016489f405787de160c02b80f70f86046e12d8d3a801b1564245813f0b4600fc02185830a5611a41df8843109a21b43e9815d1c0a110c65583ef09a61124007800d023604747b7862f01fa141c07b87c304b634da283c7f7082103f601f81a101fa02fa269c3ef007e160c23483bf108a1ed442188070aaa14ac38284d31aba016c1288eaf047a0ee42e787c30b9a1ad431681570da203dc07e913e888704fc0ae8e050916168c01f80430b0611a41df88491166156429a853908863bec6f583e90a0e13cc7a445078a6a30ca221c03f0b0611a41df884d0fa6210c4368449001e0454283415d891604fc2d1803f0086160c23483bf108621b440385590aaa02e40fc8201014217e42688d0d08861124006811502ba35f46cf8d4b0b4a32d402481451ad20774123823f06b60c2c16845a5908a1ed442687c9007e160c1f7825b0f6e17342d280870f2a0cf49ad415d8ab204fc24585a308d200fc0218583077e210c43684d1089204542fc85ef108a1ed442488b3109a1f4c2aa815d0e4238bc34887270f6e329464f828f19651ede2c183ef04b6173a390c0a10a0f01240a2819b018905762ac813f0916168c234803f0086160c1df884310da1344224811d0886057408a884f01420fe44248883116621343e9852b0f6e012471786910e4205140cd80bf0a0e037410f914e8f6f04fc24585a30086134429b8c9907de30c22d1c5350a72376471685a28e3f16a46ac45a5834203f43e280be8b4737a47a38ddb08d6199c02185810a561edc69782290b4615542f785f91bca35bc2d288bb0f6a095c2e745a58d221c9c1478dc08b4711ac26886670b020e9c2de885d0f7a22cc3dc87f90d22110c22485a30b4a169c38f872102ba47f23dbcde91e8e376c23586670086160405087750f063a8437e8db71baa0fb42d38ca91ab208ac0328de11b1637fc3db4de19ab208ac02480a1017207e41008125028a066c0ee8de105a237cc6ffc03d1a5d37861d38de09be70c2c1a2809701ea34bc05f82470f96201c11f4de186a20d6c9b38d6e9b6f3d1c6ed80a1017214e40fc82010a760f7c1f08d590ad6004c02a801f00d608ac65480330f6e362c16b8145071e07723dbc3a71a1a047c3db44d789ae135489f4d799e8e381a245c13f034e010c70c848b092e37742c08467077e21343e98dfb014214d429d842f01ea03026a1c5350a761f0c2e68d2981ea1924219448b807e125c6ee413f827e069a15ac5350a6e13e427f8c64827f010c23384991a12340409f8d11056a122c67c8583007e0efc42688051082337a15acd09017207e410081d90a6e34142688cdf0b0a0ad467a81a916790ad601e828f056a339a686c4d11a5104fe0508467008615fc2f78d0d1a0a122c67c803f077e210c4268847109e1f4c456813f07f934362f780430b7a213c4558cd58bde4c2a658c6731817049416b413f81424df2021c1a7027e36dc6588f551bc2350c2c8804319aa00fc0d384671a1a302c1df4d0d834e124409f4c0b808637cc7098d0d1eaa378466a803f109a1f4c60580c51af2028474d4df3834e126409f4db789323432658c04319aa069c09f81a50922384a605c04319aa3d546f0803f034a4c1a0b6d30724a22322021c1a7027e14dc29d84810922382c70980431d6a302a021c13f034e126468680430a6a14e426586f31b6e05b487c8cb0981704fc0d384991a1a010c29a85391bfe132c3798db702da32c475682070f0614dc29d806b1be60c741e78327181537fe0d3813f0922384c2408e0b1f2637fc7bdc4d11ef53e4e29b853b228d3dee29b8c309edf14dc29d8c489d5b14dc29d8f6f1d592276463889c9edf04fc0d384911c26120470585390a6e134462d4f55834e125409f47c58f8a021274dc4091bfd399603285ab07a5387e6bf83a09b9f0434217413f827e37846cdc7870eea14d429d842f1cca10b23dbc7b90f6d1f7624784c4890b14e429b848508be460400f856b22a1142623381a78a6a14e4262413f9c3e04fc23381a6827f04fc0228d42827f387c09f83011a8506c68c886d8827f06c46868e1f027e142434487dd1c26134474d8dfe8fbb387c8cf81d31b9e0bf46a141b19c3e04fc33385090b1a0efc42488b30d2206c4686871d1c2614d429b84930a3d06c62688723036237fa09fce1f0a7214dc09f45099c3e14e429b8509027f382c1d8914b1b363d1c09f45099c3e16341df88491166210c43686670886112408c8d0d0a12384c7aa87dd0d221b3463e4f558eea1e0c19086fd18fb124c8c147dd9c26343402185350a6e1f742498c7c8fbb056410d8791235246ba284c0431c3e16341df88490cce210c436844308920464686811502b2220c7aa80730092)) (q (ReplayFast.packedGroup 6 0xc744078d5080af16a42d085bd00ae35543328d69092a1b3c17a80628d9f169c2d485b9001a03f465f806305ba0bbc6c786cf1b85199617b806280af16e402b85a10b7a169c2d486651ad21254379859d0d4e19cc6c782e900c51996180806280af015c07e45f98de63a822e7c1d10a4116f629c853b07bd0ede2a883ba82bb003402185bd0b5232fc02185bd0b5205746b483b701fa0494026849b0b9d16f602183b70b0a03f40928ea902ba003429b85bd19b6383c02693231c0a35a412381450296073c0e884671c3213441488ea91c1e0ea4114877d040235f41ba85f905ae199444b87f90ffa21cc11a8005089116f602183b70b0a03f4092815d0efa1dd410085bd009a05140e881cf0eae0a44066825706ea238493882d700aa0c2c2b885630c4e19242e688a1100e08fc2e7c2fd1aad16f607e800d191e3a8c66443b781fa3aa40ae800d008632f46a58d3b0b02199c1db449b839e05121dbc537264634dc7548d3b07521df4100829305220dd468f9271045a17e41858d1b0b52093415087fb0f8208ea0aec0fd001a010c3be82010a6e173c0ae8d3b197a4c8c42f8ee51a6e34bc69f858308d20edc421886d1a1a348c65882932521057607e815d09363b942f98db305ba0bbc6cb8dcb024a073c24c90a0893703f4006849b19a10576021858501fa003429b815d0b7a4c8c3688f7b1bb2011423483bd109a20146ae824704691b462e784990be636bc16e82ef1b26371c367c125039e42822f9c6f30be518be31782dd05de361a317cda105c63602308c7c910a5073623481cc8bef119c26145f38a6a14e424c84c28b9f123471845bd991e33220aec85f01fb00340218cb919be17cc68880fd02ba161407e85cf092a492207ec0fd1dd233e20aec00d197217cc68880431b3633e466f80451a2e16f42c283bb0a6e4c8c68083a70b0a08a40ae8843112e17e41488ce68be7003465c85370a7617dc02185f301fa366c67c45f399be08a430885f31a2e16f4021815d0b0a0e9c3fc884b1b3633e4307c045077517ce0068cb9008617cc07e860f0b3a33e22f9c04319be16142f9859d0b9f173c67c46118bde17c4680840919cd183e07e860e8be7337c0068cb9008617cc307ccf9009e4dd22fbd1471a0117ce2c285cf808a0eec4268805222516f629c85370cce19a46828e2719d916960e885a38a6a14dc24985208ab7074c04c449b991e126c66444d7866e134e0b984a7a37a0e820d4c1a90189121e2438e32891700fc1d185f1045a226444b910f0f9e210c983850322c112163468c8088870e5404c444180b6239207ec0fd07d233f221ec7d3268500360068e250f0e1dd429a853b0cc610b21fcc5350a6e34e21fac1250289016601e8840801b003402c8493034d0f4e0e9852087730fbc46042638b52016c128823c845f161488b415b8b0a08d208fc1d30a6a14dc24e8ae8817f122471840638b52346a02cc00d1a0201646cd8cf9007e010c2c183e90776211c456884d0fa6028405c85350a6e14ec03185210a3e3b340cd871d1a2202fc2f78d290c1d018e6cd8cf9007e010c2c183e9077621143da8849116621343e980a102ba14d429b853b08ce124423e8d171a0a199c71785c90d22192438e84330a4a03d40cd80be80b33404006804319fa01640318cf9023e34442cd813f8a7214ec99883e0823f338c77d8c9500b6094401984851a0a08ac05083a702ba15fc2f7811f0ffa08d466f411f8f5e110444b4063801a340402c8cfd19c608ac1d3804302ba160c01f80fd023e0eec4258ed11a2217bc3fc86652302341421e8062823f010c67e80fd007e160c671815d08ce0efc42287b5049a3bec64a805b1a85018e6808063008503f629c853b07de0f840358c9480c700fc3268a9a80b333f405084ef0172010c29a81f9040214dc02c819b03ae0de407e8cf90b0600fc03184670a3a0efc6328c6b1086213442787d307fa02fc2f785f7043e459a031ccfd03f2080405c805903ae03f467c804300c63bec64a4063807e160c671822b01420e9c0ae852b04a2016c1f780630776345c42188451c66201c42787af0f6a341411f83fd02b6047c2e785cd04c617dc3ca861081fb338c11580a1074e010c0ae85350a6e1214682848f0a3e33343a78d111a2e15fc2f78667243d01660218cfd19c602840ae85350a5614dc77d8c95006603f467c83ef00c6160c1dd8d1710861244427852307fa1d2c02c40fd8a6a14dc247852080c7160402d8251006602841f783bb10862114403884f0f6a08fc11e83fd07f2173c2e686b501be18b42fb86d123fe104a006c043027e00346848d0101fa345c6848cf9017207e410081d900c608bc68b8d0919f211d429b843909423142117c5390a6e34141d8914b023b33b41758cde80c7057423a8581007e0efc42488b3109a1f4c42187b101420e9c29c852b0a6e134426a8d050762452c676822f0cd2047436786d1112e17cc1fa889f10fa0ee425384a907d2018c1e943b98a6a14e429d8c7909ea2d1a0aec5a919c50476334869109f6031208dcb4309ea31ba07ec5390a6e14ec7858d0509a203dc67e8c5b18920f3c61840f78a7214ec72440598bde3442006c00d00af125c0d3400d891604fc0218f470b460e8c2c1803f001a015c6fc8e0508d2199c1df884300b2225c1148d3680b316a46ae4057807e) (q (ReplayFast.packedGroup 6 0x21fe0ac8f8b10f744640bb48678a020e2c6f540c3865e030a3f4c34b04d1079e0ab83cf0d6e12ac43d887f10ce1fa48e081e702ed3e2e0ac8f8aa27307ec18f513782ae32aa899c5c1044236ca7c5c3cf0d6612aa462c8bd11893b9e4708ee691cb23947c551298a1a13aa892c5450ead448e1c38df2a24307b42094fb187de0fb47d851178b8236ca889c045077d443e85a816aa20f1e243c38781063e0d9c106510180e609aa87fc6b506661b626d9c79b1b66150a87ed25902e543e63c98fbca1ef1e7c8fc44a7843204d41c384a702e943a68de8174a1cf04b410650bfa17e20e2869c6b502ae43a2866c79b23f1431695884cca17b120c25c50ab832e063c23150a1806e08bc1f6805d2249427e0bb90e50da9427645088070cd5156e249855a9af735ec3fe5093803e0242847c6870db541fe022933aa0cb087c2a190c5020519ae2d5866aa0bb0b541b9500d906a104a805c12d1e814026109838b22ad332666481129103220441c4d4f807a353c9a14ea3807a000c6a7cd4f04691eee37d8ea28afb15f472182e91ccd078e87e83fc836706cc0f181b482f3010411a417582f207940ba417f83d206ba0bec17d02fe1eea803c50119ce45140da4ff9951629bc6a88a2a9fef0f8c07682aa9fe31334265847d09713fbe0c786aa9f97097c1248f6c9c8b1e647de425d84ba09247224fc195da0f3c5724fbd843247ca7d4c48f07893e4e1768ed49f173f0476f82ed1f153dee03484b89ee3065c1bb4f6f9c8a093472b4f618d6a439c6aa4e5b8afa396a7aac21915e137863bd87731bc13d2634492b4890b1a242424e95a4ea150a745ce8b1d2a0fa47434f4780de12d41f24f4186ba0b5a785c21b0d6a055c3cb8543111a1f8c41388c7195605cc17686d49e0b3cd44958f5a9dcb04ec34683089993089c2164ae995d23322769c78f0d121b52768c069063d3b363cb8eb58436150a757cf711da60bb47b04ead82ae47e211ed0cd04793a8e379859e9d3715143a94e49891e47da720c6450861362e00a8d8a90cb48544324e318a8a1c92716d2030a8506c63cb81b095e30e84578883a9c4b08646f24e1382520832705c3cf095537fe0b98df983d206aa6f9c2211bc937b610181129bd746b489c8ce29bcb1e7c8e58ce29bc3145c3a94465825611920d8c1b10a85376e0b4831c9bb3106430c4dd58fa210fa6e7c4910999031e37984cc81871ad436c4003818e000c0614dcb80d645ca6e1c37302521aaa6e0c8c7116936de07282aa9b67223c45b86529b5f1bec2f34d9b86720cdc57d4d8f8d1231ca6c5c01d012135f60f881fd022535be11181d69ad310648a04d6580d60f8a40ac815077533ee11181128f93016c421884d108a201c3e487b519f5358e15d85cc9abf07f485548bb806e22ea6aed1650561356e10d92309ab3086c949424f849e4e323d9c57f0f65355e12b92fc9aab085c9194d518a06473262dc5ad18b521ce09688729a9b00f411a46658b06199243ac39910e9350e01f83be9a73162486d4d29871e48422a0c52d0a81183e2c8860e9a23059418e47fb8d921fea117c037045d34061c8923899db08949224ce7842a44ca46fc3a311bd22e611688b899c71e7c84f448d891a4bba666c5372179069e0d38d628773160c1dc4cc9a582094c12f8e56997f027c2f8827a829b42d40a64cb989e246b2659c049029532b62d685af0f1532ae35a830e995346bc93a8412994b06342744c9f8f021dec33f9192993715b42b285de991f01bc1f04c7983f607cc0ec4459803e058c22c4c5b8bf6164c2bd4c4984ca025a618c5b307c52d1e036820c95d301cc12e92c0925711d423d8f52925316a411e48e591ca0bac1748f4291cb3c14180901e91c3238481383011e11238617582e91eb523061f783eb1fdd22ee12288d10105220e1218ce090e708040ff885d8cee0b5a42cc53b01ce0832429c21902e51fee24092b88ff324a4495857a8fef084c10e821914111f1621d84f91e991f0e16383068f8318f42bd47bd8ee61dec3a947278a6e496a390c215035d1c7e10992168e0b1e5c95a46d186020bb4691466587d2468a284c37903ad126e29a853b1b9d122e1788d2a876f21dc46141a78b72069c00680fd197e346c02683b71ad20bac17e8d511aae049424d43b7840e1e0c2f986651aa9069e38281a71ad2346c17a8efd1aa9069e382850902ba1b446ac83e9034e160c1de884911660edc6af85350a72199c245871d1c821a42245c057076e357c3688d590b061c1433385350a6e14ec28f8d61039a35742048e25228e35346b2848b197d1c163828d61092235a41808d1a8e0b14240ae86d11ab20fa40d38583077a21343e983b71abe14dc29d8f7b1aba100c8a3809b21fe32fa368c5b91b350ede29c85370762452c6a886d109020eda368c5390a6e0ec48a58d511c660ede1768d68834f011468d415d9a36069c3688d69076e326c2dc815d07de1c7a0aec6d11ad20edc64d80570b721c146b282eb060205746a8471f9ab2125c18080fc8e0b00dc2c287b31152201411746d18b721c1400680fd197e12642f986d11aa91c1617a85f91aa91b4602682ef05ba355c6a881cf024a0532367c3e100263ae21dbcefb1ab5018e02380a92245015e2d085a90b4e015c64d8f411ab5015e2a880570e3e00e41f7806304b647d41db466585ba) (ReplayFast.packedGroup 6 0x500ca078379072250525a8c4a716a1505603987890f0e04240889401041a504e14c941181624f82a07c77b0ee61d546e7cdcf0eb1500e029817127f601cc08481110f121e1c14c829d06f20e5c1b0940282e3014c03993a515f64ee49eb822102e250366cd879f094d05c60298afb274a01cc3c0879b28160c8485b8543111a1f8c0b881510639502e3cd8d5aa81350146f993d0a80f31d44338b40a80b01cc3c487870222500e106940182a239129ffc16909954ff69de82689c5b38b41f853fb821a014a9fcc233025a1aaa9fbc56f0aea191a709c2971c2608c435553f58f320e82709c7890ef61e1c14b8e1327c14fce9f98b4506fe2ca29f9c86706fa308a93ed27d18ed4fc699c8b5080a7014c32b93bf04d54fbe54c886715f94fb615c8bd8a7af2bec09a93b8a73f0ae45f64c11a47a4f5c9f04c0da73e2382593cc11164e219c60653eb8ce60b52578c79915e14fa6071807088b7116c33f53e78ef60a341b993e0a24f017401b91269eab1e647aa53e585722f529f1c7890f0e43729f0c60505154f7e2ca9280a7bb165c94053db802a476a9ecc22301a6044a9ebc02505ad4f3e2d983de9bdb07cc6f653c981c64afe0b2807095f74afc57d53bb8abe4eea621c4a10991014e9e48053084e310a95fc2b915754af615c8aaea4730ce419b8adea17b084c10c8a9905722a42029c053021e48e485e80e70196034426593c9257a12c413592810ace4afa95ed3950696099a91cc41d217b4f242164053899a132c9e4878127860a6414e8c4301ce107491c81130aca07cc11192bd1fe212e485e87bd08fe114402993cf050a0e5a9eacadd27a70ae455853d1a7962bda9e7d3c300e200ba91cc78101ce107408981f3097248e41d887c0a79b207c41c53cb85722ada9e4c65904d52cbe1bd838707122cba615c781097248e41d8919296570dec615838d16554f1e0ac84d2a78b1334265878124724af425c847f0b3e464a9e1c2310531310e9de826a97932f246214c878f261e746434b35966a0ae458953c1986a0ae45e241b5870e4d8491f81b4a00f16b41354215842a401a9dfc59325014ee658f82b916a52d469dc8b50a77b1e243bd87870ee632b494093bb8ac2191a9dcc2b916354ede4168352a76b37ac67184ef10761ef4463939ea7671a7c3de53b184260e1c9b0923f03554afe3c487870f0201c425c83b1257d2c461c3837b16214ebe1c3837b16594bf62b692fca7574eac15c93ad870e0e2459053ab870e0e245aa53a99be63212844c603080941de83b909b07d2422a748c5c11d2242241f59074a74f039c21653a5990a0ae45f54bc985722f22053c3871295029605380a50419448603683e289571acc1e791210955497e163925e9f2308547c852938d664a4a8aad155106d47361e791cd1c1542f685e84caa57b4af426551e3805a00ac8f19192a7470d2c9ca816924920c7a9d0c49108fa327a9cfc6810dad32461a18c90a73b0d0c9985359a6b21f7a9cdc457193d1fce38084fb03061fca54fc4f503062a7a9ccc1590d66494619e925088a7142c22992d2a47348e425c539782b239129c6c69709994ac627f92b0a70313bc250537d870e17a29bac7811a2244140b48c31249212e29b9c79f1eb14d9e3a686a8a4eb0f3c2a1927523dd3a6e3bd87730cae3a6a9b0c213070e0e829acc1830f7d4cee2b585710c8d4ce609a838702fd32460ac86b304321e641c591571f7a20ec43c88c7192105fe107817f07414cce276861906ed4cc609b82190716140c8ab817f907620f43f187f102fd1fce0d787f322d545760ab86b522b9446688c92c6a65b0e2c3818181241a1cb40d5858b1a9d4c961c491fca6231dec3c082cd25f74bec18f4cf386864a943448cf2a6170de48fe52318f1e085491852fd8ae6191a97dc1fb06ed4bbe34b8752a5bf01340a252b984660c62918c38d24614ac610791af111a222c3f187ed02ff05fc0b952318a021a2491891aea5274ba4381838511a61cba948c3e327293c5e2a28f16a50316b42ef47c18c821f0243fc21710fd4036806883ca4d71e3c34386d4a4b70cdc2694f8ba1ca214a6f0d2db1bc133a66748f8a89a70864269525182761a348ae524f865a079a926c3232245134e09a838709a5492611983b10cfa15ea922c04701293efe7df83eb1f6d33a6359887719d148e622784cc8db708c46db46d78db61d8436b52338d661b62918c88d1116231c45e86d524531d948b5521fa5020c3a90bc4ed03f612e290ac0df10d7057c435521182b23ef2901c70306a947fe46388bd229147f61a18e24a3e70fb420951498d124522435c3cf0d6e21aa8e6d3610825472e23e84eca38320fc95251a991823faa730c257048639828d1c79123f142fe3c792a507121a2485f5191871237ca8c0c47f09713db6130824b04aa3db28b8c69f1bc1458628a91d490ff01f443f515da6b21b528aac6b525d1454631c842e8faf040c3eb8d54a29f04d47c84b19826a04ec58c472181fe04d41c68ce70a02223444587e30fda05c40f487209f230e348034ee7826a04ec5a54b6b82b22daa72dc4ef036523864708ee71f223f32308c05d25f61844042457d8afa396a8a5c78f0fc21f9c45e88cb22931cb43b286d49b83194c6e086da9f230bb41808f9090d721ac209514599c631b2709c18f1c260dca89fc11110b1))))) (q (q (q (ReplayFast.packedGroup 6 0x27ee1c38a28933f0e1c57849338572290a45bc2c11dcd009e00c802701ad22d6009931e90f30adc5e546538ef61dcc97740b783ba124c0eb4053816e10ac029452d8ef61e0490b448987d24dea029c053016e12240458639186218d431b887900a6044405b8657021212242b2852d0ca64ffc3c48787041a0d848cb487989961e049d193748ca70a74065810b020a384a2a1c32f123514b60868657053114561f488e48913122405b44a9865a267a244c6590fd105c61f48f10816f014c045862902e218342fd88b70ca6088c0698b53016e30c499d92fd27764fdc91d8c2915f64f443cb84a9159e2ae45728d9b044237cc93a837907122bb40ee81d715fa4e542448515230d12a657d88b527a102de45b80b727a6366a05bc053116e194c57d80d3084e4f443cb852d01ce10645a98223011a1e243bd862913f624cc49a8df3247608841bc88590a8605440b490c1111a222457680b710f21acc2548dc3113610e456484ed0e0e2bca4fdc8b7084e4f4457d81710c1a18a445ad1332579194e45b805302e24efc2fd808d011618a44fd822716a62bec213933b25fa4fdc3238b3516a20c8445a92cd02d2194c54c8acf15722b947e080df0f3240349b04653a57a170432948b5844e0c44608829502122f22329c795044e183431492cd04064f8c32988b5118e30324fdc8b702e2183431493d115f6088456e9117257922de0b885fb00a627ec11388b701a6109c97e93bb27ee48ec614c6270a362eee1ca81dc916f27ec113805316a62d4419088b7084e31cc5dd8379267601cc084940117912eee029808b011a05c44fd8b5316a20c8445b842726764bf49fb8227166a31cc2fd864700e61e0414a8c11259a4fc49c48151275e39125a8c42727f922de029817113f62d4c21393bb26762d4411385fb0c1a18a43138bbb0722042445b8bc98f121e1c3c0831f041a1a9c7a048b780e622da5ddc1710bf6014c4fd8b53084e089c9fb92fd166a191c99d8b510c1a023404580730c521e0414a8c11259a4fc49c488b782a222dc7224b5180a64ee403993ee966b0234065810521824a9a45bc795217a0ae40bb87e5116e194c2e08b3506fa2eea4fdc171277e09a45a9805317922d446cd8171011a01cc64287991b8207ec1018311274a27ec4fe940521820de41bd93891851370606985fb011a022c3c487811b820c7c14a8233072a43349dd8626a19b088c42c86270aca48ea642c0d3011a022c0398c850f3e4e946e0829506f24ea25a9c171277e1fa25a8cb5300a62f240b893bf00e61e646cd90cd16a209a41a58799227e4ebc6f952a78f121e1c3c0831f27f2083289fc08d011601cc3c487810722043414a93a504620c7c91e8367227e4bf2866c0531792366c5a9879900e6501c5a84b539792014c5a98c8500e650325e4cbc902e24efc1344bc982e2014c046808b00e60c84953822301a60d2c8668bc9072a0a546e081fb02c2506c8594dc18462088c3c48781063e465c0c5923d10b24bf25e4c7950c1a18a49568bc9273e17043448dc0a55b1e5430686290436445c9d2930b01a6088c3bd8295255a465a9d2c15123f14ab6118916d03160dcc91e84ef217e270a866c321254e034c111805300e64e943cd90cd255a05446ad839502660a546b7818b232d4ab63cd821b0a86225441f9414a54f05c402980730c524ab43ca860d16a2088495352ada74a4f5ca0552a7a22e4f02851c5990c4d1a9e3c487870252439a0b8d40315ba014ca0193fb02e2366c9e1808d00e61a9c21392fd247631cc956822302a2505c10187890f0e42cc0eb8519248d1a9e02993fb02e2088c95390a30d4d4a9e029940327f6366c9e180730ef605440fd8203283a4a9c4fe940906f20dec14d8dc31851507687b93a4a80748e4a01541b83ae14740a55403a7a6014c9fd81712806507472c941b00e605443ca941f06f23ef2a0fc5452165507602993fb255a500a72cc77b0ee6146c72c541b82a2014c039879d05723ef41c48bf2a807500c216541585724a945f95403a7a6014c9fd8171214605440399403254e4f92851c22327861e2442c8189030e428c355540382e2039c11193fb00a601cc3c48787274a1e6c8fc815110b24a8ca094171a82a366ca0a817115b94ab621382270d4f023414c829d2806465a0b8c171084e4cec9dd92ad06f21a9c9d552ada17a05c4a0a8c7327ea20ec3f193fb084e014c046829d28064ab2a0cc285016d505e1bc8e44a82b05c421394172829465e3c4878727c250448cb5415a7a605c4213933b277650543538379283242f49fa883b0fc60e44956d3fb044e014c03987890f0e0a649f0941101c24ab27f7c1931fdd370e1428dc2a83305c4213805300e62bec9dc93ef282f0c849fe46a78ef61dcc3aa87590a2e1a9aa0ac05327f605c4213808d053a0e5ca01d2fd27861e0414c828506b64ff49f8c34b21820c7a9f7c79d094d2c9e3ce83a082e3014c03981712806366c5938add0f3247f45a84b278f02014c9fd817128062c9c6cd877b0ee60de43aa875927de0e1c54c53ef89de1e649f884ef00e646b444687e302ea12447734b279b364eac59393ef27a12c9e0398e4502a2055c5938299053a503e1cb835b063d500e91c81710f2a500c9e892bd044217042a18895107e5054a0783792769505611093ab27e9500e029817127f6) (ReplayFast.packedGroup 6 0xa9e118829482fb1e3c1079157107222f441b882d107a1fc441d882102fa1a2409a93c70a5a0c2425d932d14a105f61079157107620843c7877b0d1204d49e3852d060e1fcc25d82c5248229d2018c9fb1216014c5178afb126618e406182410aca159c2ec86210fd20a7414c839704e60d6c142830b0f1e083c314878122ae20f441b8835103229642998a4308260e9451e82a7045601942d5831f047e0544860880d03de00c40be4a4383da134a485c053145e2bec4fd820f043e24cc31b8635121624343cc93f5026a4f1c41d883d14fa20843f88a430af612ec3528ab914e60c1c9be82c527362a02521c93301861e042ec86210fd20a7414c8169281d27ee5ec89fa9483055c6bf49fb80a62bec02989fb0f26087c9e38a7b097629c24fdcbe5151914b604c86a51e5911368789394843f24cc31c80530ef6290410f8a9900a624cc31c877b1482087c5448a43042e3f0415b89fb17c64a9458d8bdd107a4e7409a883517be1fcc5f3844d0c52104c20883cd07e614b2390c065047d087e02989330c721dec520821f0442291c58f8be50e42453a520c24115f629045428a150f322a1c51487f7145e4fd434493c7026a4e7441d883d106e20e453b87f314da20843f8882d117a29fc1838309089a0b149968a53032e4cca520cafb044228bc3cf83a1107a22445328a671482288a521c2b717d924ce0618053148623445058a5714920e545378933044a456428d8dff03b929be10b90a5067a3c2c5158bf3072a3fe43bd818b25420dcc11882cd058229bc19e87970276356c0398a7905393fe63bd87730a3a1d5c24c81de9c2701f40ba4dffa8220a52521cdff00a6282c4688a57067a1e6415b8b1d094e03fc5214dff8582295a608c503239d29063c7912e946f145c3ab4a2b948228da50fc38706f6287a061ca2b0cae384c7fc82250186014c60881bd1bfe1e243c3914d04d5419610c879927ea299c41d88c70d124ad452e4c1180a628ac7098ff90c6a030c1128c11268a0a5a608c7890f0e062c608826aa01b143c8ea50078c463962608d14d15e52f8e15b8bed18222f8a7fcc05322a228aa7e0c0dd01b62f727b0ca8915093d0603e85451c7906d609a81b49dcf0adc55846538a2e45c432991929c27030c029929704d53046344878f043a0ce49758bb9256929369148ed29457293406180530ef61dcc51580d5019a42944998a490a360e5472c87570fd210c4320841d182200846ffcaf304d530463c08c11218219c434b8c2989721322524ca4915160b04524c05314162bec53188d1149230a46fcc6890dae47044664a2b80a623445158a0b0172290a53cd0071821290e19e8799148528ae02988d115f602e43cc8a0b145629e26e1c2c114dd2fc64618ed297c30adc5f84a6f856e2f82515c7f7145528fe53782b9147d37062fd8626843f0ce410f82b7275a37926cdcf0f201e0ba47cb4a4d949a18e429e8c8580a610ba614c5c1142d2fce16082b71bca0dec5e04a4d949a2fca608c5fb181b18942bd4bf3818609a2526c05314162fbc05c8321149a295e029932a8e5722f43954a4385820adc52b8b1c94830b045204a2b8572290c515883d026a134c1c387f11bf12f0e353802e931f0adc6f9837b178524264c7890897df2f645f54b1f856e2c7a5f5c05314c92f6615b8bd897cb0adc5f94bcb9a064b7a242d345072e0a5a061c053090a1e040618d1115e6099a5a9c13108c52d46286875295f70cdc19c8a188187196485b84850b72014c50588d115f6030c51b4b358d6a0cbc57840c384321e640ab80c31196099c3f3923695f70d0c43c82c1056e1e647b08bb695e7011c0484abb8b5a176431a863926e9293655d8878946f28dc52647d780fa1f5a55cc6890d1a29ca242c659090928be1c48387145d29c650c8a2d151a4cc4538498f856e263a541c2b7122d290615b8bb6890b4ef464d93bf0b5a177c2b384850ac62a0c5204a37857228da541c225019a03543c0834b21823a94541829708422f22541c63d268a48f40779106948312149de8c9b277e16b42ef85670ac64f7c9ee8265019a03543c0834b099a132c8608a411d4a00bc608814102620a5c0ea84a0948303bc86188b787b601c2242c5b904ca4efc9ef85ad0bbe158c55c8a4110f2014c46883210ef61dcc3c08a0b069601f424291710eaa1324681839102d20b5c7524485842e0b049d58ae5150612ec45b8099090a390a572c6b315e12b2610781351bfd290619080b900a61dec3b9878111a2282c52084bb069629e40b4831f15921d54681839105ad2b2604c82b914563fe43cc84ef26712ae69df85b90172014c55c832111a224cc43c8a0b15771e5c03e91fb03da419255cc32100a623444998a0b14f20ae455c8a2b070e4ed255cca490572219c5154a8b856e2f5a524ca4905722a2a43cc2c110f1267e109899e94f3291450e879d14af04d426981e92761290602988d10642290453c8159057228ac3cc84d29483291450e8a410f3a4f1a50bca1714ad28ee5418a79148124ce51d893295070adc5414a3b858228ea541c2c117c924ce4998a8294f30ae453c4a99856e2ada544c2b717d5291e15b8aba94770adc5f44a17857228ea468c8d1148e0adc5f748d1948e2a22043c8d1010d282e50b82c10572282a521d3611455285e50b82b7157127ee4fd82b72759)) (q (ReplayFast.packedGroup 6 0x16d43c54bef995a177a50bc879142d2fae16082b914612fa61588645279d2f9e972926694eb29d48388f0497cb090c1298fde97c713dc21d9096918b23143964be19e76420423b906697bf19c422e4bdd8ad6177a53aca7520f12f662b59120978713dc343918a9773181c200417d907620dc413882d02fa0c3a5d5c69b175314743ad4b6f8ef61dbc3314b558ef61dbc590866296a7175c2e891429643174c2ec9142963f16c42f14b1984aa2aa2586c05d0c9a15fc13085a707da45d257fcaff05722c3258bc59b0c4d2c4e19f832b15812c461bf8b5494db2ea45d784fb161528b627f8a2c943329b450c4b09988a0e2c5994afb85722d8a127c035049d28263068a0895931c348944abb8caa4efa55cc333226d2ab631991ee88b31b0422c4aa98b16353254cc70d22c12a5e3648dda9523180c6b44a8d872645ea283c5330a0d111e2c98446951301ac7bd4a87883a30c250dc6551435289615f82b916b50d065128341150d046e08d8c68950f0cfc56f4a85802e007c04a45ad8b5a165c2f14a8380963ea2540c10d053929fe582837d16ed27d64f689f50876279253ec0190042025253dc06b186129e61598bd694e729cc53a4a778b364bc253ad09908e23d6a539c46f08f629cc1238f4e94e711bc23d8ee294e31e549ad4a6f81ca044a536c2b3057e2fa2535caa905722a72534cb5705722dba52bcaa314a70cb45b4417f826e05fa528c5b3083a191a524ce2907de3b12523c3ef07d64232051c0a3265d290e7c18f7908de3dfa517c7890f0e04ac8bb4a2d89e22c22514cf6d1cc23dba513c58d1f992896551833d173128867888f1d08de3c5250fca1f08f611c48254a1fa08a11cc81e4a1d943a38dc71d846f1c85287650e847b08e23a3a50ece8708e63a0a50dc5ad0b26178a50ccbab05722d7a4c6ca19057e0acc4c64a1992f20ae44b048bb80b622ea2e3c5c70b8a31ca50ac2331785284e33e8b529423163c6a74a0d8be2027c91680c0941316247dc49fb865a30124c7c4f518a124fe2669181099524f6199915c926704ac22f45438442086456644a98a8612a2485cf4d08de3cca419c59120fd150e1a1854290330a0406582988fe7088410c8213152d1fa613f818b071e0dd23edc27f07220a5a357cce710664832254c4a9126d194e9dd8dc08b7f2f64532452d872a44f20a9c15325d5134e3c487870c0a0a2ca0880ad041907a6655817d83d20d5a0aac2c117c1030e288875280a71a1c27e926e806300c4773805280632fbc1a1817d126600c402982b7200e18e45ed8bc5179a4a9443f883b17a21f8c25d8e1302762f3a029c053141e24cc32b805311f600c40be893301864f0c31b8635044a2fac1a1821909a605543f9857b00a64f6c3cc90070c721e04975838919e620e48328765117a12ec22c916b029613bca0981d889a705f44998031200e014c533421f856e2f520bec9330c7232120aac031071e14b2018c6af1dce055435780c3006224cc31193c30fd2087c0be84d30ca60cf410b82b70f322c4c5888b19074246f470944d3856e25020bec6af043e0cf410b8799070e05f49fa421f97b21aba0aac6af09a6291c10f85bf02aa0e0419c82b71be62ada2dfc6af09a62a0c2df44d390320cf43f489330062188c3f987db06f21abc26982b71be62c6a269c9330062188c40c87e909a51f6e06189330062188c9e186370c6a1dec7fa829b27c200a43ed490987220a722dfc0c30b7e24ca40cc6af018600c44998623278618e4029878112123d8440c898f064242dc6888c3109962aec0b493c4903324cc0298909018616fe0188623278618dc31a877b072216fc3ed8ff48d5f030c01889330c464f0c029824115f61fa43578819141223ac50c8a0d0ca61fdc3cc838727ea0604508883b106e1a3409e8821118e20b49d883090daa1b5c2c287651a9e0d6240cc6af0fd2014c06180311266188c57d93c30c7218a410c8beb103228744768a251442287c9fa865301be20ec41e8a270fc6231c41a868d027605d48f986d690330864311880d06f21dec3b9879927ea129c99c883b00e613bc46387530d021b5c2dc826a901b188c14e46af80a62bec3578a1522462822357c7e900a62bec3578a29143e3892357c053126600c43118afb0fd21abc269c7f31266030c018862327861dec3b9879909a64ce40a884ef09961d4c9c68c2b075a464a3f9c9330186014c2ec829927c2362c13547e9926600c431183910a591f6e9c6857a8d5f3d8451683871c4916fe310829c82a72ee4769403182a60adc0188ab0843f0adc5484155856e2ab20a9c0530062282450d838b0fee28643c7821f15f64bac344883b1072231c45e8ed3256a1d94509916b0976140c50840318062014c4998a23163e18e4314821706860adc3cc8b21127a24fc58b8b1301ba1a241c492a500fa20ec41e883919e639143f188c70fb620d445e86af0d62054c0aa81750dae040c2089149027216fc779452d81860a72229c4bb17a100c64fd84530061142e28584ea88a70d0c15b8799275a4d840bec83b107a1f8c3f884a701fe2b22018c9fb043e24cc0298241121600c43c78a2f15f64e740be83970a5a23e4229452d91fe4f1c25d890088a7083c8ab883b10424e743c786370c6a15ec3448135278e0c1c3f982c508a612ec352939b14d5114e534845314e9) (ReplayFast.packedGroup 6 0x2d663618a7894431d941ab438384e60d4a0f4c38303d1287e50f8a208e2b1c547714b0d94264e5253cc34f063924864918921005d28c615c8c04944f17542ed857a944b443c1064841944a29e45cb48138ade159c2ef48099cae40741748f368ca316442c290408beb160c51345518aea159c31345078ad215842ef43f386720e24344830684f30e6c0b090e7047b1afc18d42398f3205647c59232834748d40eb405fa326198a003cce107e608f4653824b00b6068c45f8d89000e378c02f8d6d0be22c34696858b006e08d43fe8871100e09e4163823887e7068c45f8d8900be2c340038de307321e243bb839b073a377c331864d17820b1c5db423d87e6017c5868399073a141c132823d16b1141e69681a3117e4cf46c4423d80be068c45f8d89161a0e6c1ce82c716ad068e02f800701720a6202fcd2d00be331c11e80ff194e0fcc0d1839d07324cd46eb80071bc617bc6708aa904ee1ff43268807109e377c3358ec11ba6102c6e5423d847a0fce67082431a59068e159839d07324cd46eb80071bc6017c66385ef047a0aec13b8d2c818b00ec0d180c484ef162c9bf8aa8847b017c663839d07324cd46eb80071bc634b4554803d02033754401405f9a5a0a3402f8dbe817b009400a814480c316a42e640079a5a001c1cc839d00c235b4300828b004a35241cc839b05a10186696837904e60a5402fc0b92611001e6708dbf051e35b45868007194e016c1258293198e32342a98d2c800f36fc003828f161a35b46708293198e34b4668936d007a090c6eb823d1172019440988711ba620243fe85b1046a15442c793690476379c9a486f1061a368a003cdbf051e2c346b68ce11916377c2d4824d000e0a4c6638d2d04d24db401e8059064208f43fe880310020194030805f10e2201c3e8881b1ba622e413b823b1bae0fcc08086230a0e0b0c05e86510426060470f450781ea4e0a080c28f161a040420b8d8b00ed0fce1cc839b0ac60b4c1638d88820303d416186492619001e6df80070526331a003cce11bbe09346df828f161a35b40808dd71172204c43888090ffa34b4003884082034db46708ddf049a16a4645839907360e741f993371ada2c345ac8b571a5a4d9401e88410aa61ff440187ff00ca018402f88710fa21ed46e9827b0bea040407a80bd082e084c0c0850716b9040651a8a3117d6188c08085cb16ca0cbc3cc915527e9334699b8d2d007a4db4670823d00ca32bc6e9423d9ada33845868243047932be20b8dca961b33841508d6c90e71bbc8e2449fa16a32ca24dc36b10e50e963199214845b2ce462c850118a5027e116809f0f5d0e8e1938a2a80a3014469f413f81fe2c32028c5350a76014421641158a7214ec84b405180a204546ee804f21de04546ee90cf00a1045608a8caf1b2e045e2c8825520fd045624d805180a2090c6b0405199a2014465781151bba045c97983011c31045e865800c822b334401e8591046a200c4258d430a6a119c08a8e191c66381c238908d0019045623d846f1af23422028ccd1007a08a429c8537220e014470c858f022e37ec2048d75013e095411a87fd1006212c09f8ddd0746365c1de87af08ce11bc08a845f1c0d04fe29b853b0802100c2b090fa822f014470c858f19a2095405083a7220e00f41148235222e1ff46ee87af022e342468c800c80a3334401e822904aa03fc09f8df1074a428402185951c2e37ec05091171bba030488387cb0f5e045c6848051093d385e29b853b081235d46a7858b1c46385a894c2a10aa504fe12a813f1bba445e2c88d9720fd04fe2ce813ea20f016c6b04d978a7214ec1f783eb0086425c6f841178232045c6cb8ea91c0d43be3c387751d62198a783c7930672455c41d91ff10713a0633384489af735ec786846f1e0d35ee23d84712045154e04f823d9af6154c2a8823d04f535ee11a83290ffa1554438827a97e3161412d822f24423a02194cd7b046907a619482c70d6a1c0c5f88823105a07a2866ca8d031645b40ed804d24851d8e0a887610ec61e743cf8799172e2e545cc8b7f097e2e44215842514662e3406e91cca17b4d640b9469d8276086c0b946958d3a1a542bd50bb873a190c3c550998446034c0ee50978b620f7a7e6c1951f99423637784cca0e31cbc90393f4a0cb19bc3388ca4a097065c803c71906e506d619b81b49ff316c498b4fdf8a06495c6084fcd832200ba7e2d20907413f062d884b89f7f065c8f647158d1a1a3c63b47118e221c542bd4fb3a7da31ca059c0b3080d3ec62d786c10af53e4e025921c9f13013c05580d69eff07448cf4f7b815200ba1fec5ef07f93de62c893849ee70e6c35f878a9edf18748f54075816a01d27b0c5d70ba215ea781c6bd0df9395e7b0830105d63c0a728cee921b20762727ce4f1f623efa727ce571c9e0fa47284f619dba0bb47c44f4f8ad215842f248318cee0b4a33cc1811062483233ac6790cea1e2a788c6c10f1619e425c4ef388d63eca773c46f1f893b8e62c868918ad3ac62cd90c89d3316c4890814e9d1f1e3c381920d21761cba743c66f0cda1e2a730c5930bbd37fe35d86b90af5376e31d8dc38c464b8a606c61f181935fe21f90ef1d8135a610b92869a231e843a94c859d320bb47584c699f263dca5b0c337094d28d65f58b61056e28d251fcdc3147d30ae1ef93cf17e7))) (q (q (ReplayFast.packedGroup 6 0x144c67647d5875a0ec435986b51d9d040e3ea8102a21f14c429789e8a1cf0d0c80440db81ba036c873491d875e0ec448e506787da0fbc83349a1875a0ec40ac815713411c163cb83ad07621b5438286b5134126261d683b112fa4e544c4472b8e56222a883c98b057227f287dc0e7084543be315862d21cf2774765898a93e3037406d89f093cf279c28c895aa1430e2c941923f2549425601680230052006c490508d84021e2a686c0450b2245fc68650898d7e0c62842c18b06dd3a9e2c88ea6a1071e4c6f989eb242224c254fc791153d154e01e8552a0ff00dc2c5937f046941be4b883cf12dd41a62c88234a0bb18b431589f1930a3b2c4e247218b561c824d0c9a1272a27c282cc223005a006c82b851d01a6052c53d50578726062c84c440f881e43f26a4c50d0781350e6a48d42923b24b47df891c9fdb0ebc1d889a31f7e26ea7f5c3ad0762055c0ac8ecf933a4e544f54e83a72a2662501c7970a7d1e6e74189ff0f36280a741c7950f2e27f21e0c3af07620f024a8c9511d06252a749cecf01fe3a4a7a9c50f19d93cf61c292e09d9719141d683af01e2108a746c1fb03e6076a478ce8d057a0acc4784e8d91de0adc4b04e8987560ec4744906f08e63cca744c3ad07623a241f4908108e23cf2744d09508e23d4a742c3ad075e18e42114e839222008c1d5801b11da024403e8be11c763a142388e3c9c7711b42348e3697c30eac1d88e3b1d1a11dc74144a98856008c00d80910951276e1d583ad076241a4833846d1e5d1f5e1d583ad076227344e289cb08760f3c5f044a9803600a421589db017210940168023075a0ec447d89c51366037410e8e89139612fc9ca8921133212a43eb4e8999da27342bb83ab075a0ec421d83cf2102419c744847507de421c84186ef260533b60c6926493b71094112842b004642cc0ef8ced22da49ec4ed89cd13b226cc4d384f706fe0eac1d6905320b20fac73e49db8c920eb41d783b10e3a188c91789cd138a26cc25c89cb08760f3c82b90811d96421483e8e890066185491581a8930f0eb41d780db01ba261a4cdc3ad0762055c0ac899a8ebb03c43ae499b93364e544f0498793b61d744c34ed784fa43c409681489d371e8474d866290cf157c2b585d100bd0ede3598343258e0edc36a439f90ce2e5212fc25f073e3eb274ac503167d29a61cb829c80a70dfc02942b194d201ac1584c7f98fe2e5a536ca6d05fa350a536ca6d1dd60b9c76b4a6d85ca0bfc7ca4a2d945a29b26f2c221066e3792618c37f1bd52ec63a3873d0f150ac69308c310562039404b4b8b882e01da5b1ca9b1a6929a6534809696af19d42314afb9fd628ca54ec3391be529ee1c78fec94d32a745c58a6904421e7c1e68bb094d310a45344867960a219c5cd4a69953a29ec5c5807314d62bec95991fd14d20e7c5ab90f702a229e25abc5b50d924c5a54ec06b150a4aa49228a7b00e62a745c58b571bea0f8c1a7856b152e233c5b1842b14d62bec53481570d6a08643cc8fbd213e1a0416a8f8496c7233c5d68aa7173e2db43cc82190a66037c31986b502ae05dc7de87df06f21efc44d936b02f61bfc82e4b57884e10a450c4a9d94f601cc5c58b5f16c62a742138799068608646fa834f152e2d5c35a8157213e05dc7de87df10460b9c55c4b8ba0fe29ec1a78be48327064ca0c4b758f3617047164aad96ea07a45c5486590ca2ab25d8cb8d16b63a545564afb95f62ec283fca7b0bce10a46e54fcb871e0d848f3852494f729ec4204e578f421bf434d84c49bc716d435e9316995318241b1828a97cb2f947e58de294f701ac54384290856043408481110f4e372c3318df5097a4aa46fa8efb00e60f343118a7b16b62e345c78aa317362e5406f863304321e4c27e8ca894f70acc53d84b517b62f54558879309fa0cfc8c78deb162a0de4951936a94f70acc5e749778c7229ea404ce571011257e4bb82b912bd17ee2fd85fd0f15403e0ab8333256d3fae15b8b5a9903157c9b143bd8b220ef263fc2c1146530b62cc86710d512d2e5a58c7f10ce3202596c5fb0c024722588cb11165a0e2c6164b1186fa2c427b3d26121123d9a7c5c2bf057a298a7bdc561269d21ee4318aac8d6f1adc0ac887b23c93d9e30c82ac9dc722b430a4e338d261a642bd43bd808a47d41de4e1fa4c21862545ca8b14c53866118806b075a011c7bd4e17854217c4494800b04f50e8e1d18a0a9c0f1afc18f4dfb9bf63d9c1268fb69bf7095c1218fea9b7f15c46df4a45857e0acc5224df1857a0acc51e4a45857a29126f3c0e701c210126f1cbe51ec609347d14be584ae2f926efc63b0061377614e80a9052d375e31182969bab1d2c8514dd381ca0ac2008c011078920264048fba9b7f0a0c473413f806604fa26ec60709ba101a6d1c5d71bfd365e2b585630bbd362626780749af34e4c20b90c9002600546f783e29aeb105c1f14d6d8b2e3aea6b0c40b1ed1352617582fd06023c026a1cd4305d20bec80d4d439e5a0b8c786444d889a441269fc5610ae21aa2696c015008e476a684c25b214133461508cbe90bf217c00341a9814206a2318c5930c61331e23a8d42994f0b1c8074c978a724892646c56b0ac61792645c5630c4d0d56139835497d705a4364831e88ab064422a84e6978311a45b24bb795760ac25b2c5911a852d76670824b192d) (ReplayFast.packedGroup 6 0x266435a832f24d51c1643e86d900a627541d783b1135a3efc4fc84f11406223446383390e0921f64ea887d0db1227e02983af0762269c7df89cc876f0edc4d986d90aee159405386a100a627541d583ad075e0ec44d389d9138a3efc3438425139a326c27b854520ed1f9e3f390ae913b0eb41d8889d08ea11bc840489d875a0ec48438469211521f634389d88fcf014c1d783b11f7e269a2a3c3af0a8a4242108c21105a9130e38783911fe90f0694c875684234e5426140db8ef21d5a06bc0a70985014e4ea80db0aee159405387e70d420eb41d8805301ae3d4c4e489cd0d0e08449ca89cb0a8a2f8a1bec2171279035e06b894e80a7029c4ea80db1392014c4e7421193aa036c0f4899880a71c0c110805281af066c2bb8565014e1f9c35089d5005a0eac00d83b101ae149c06d89cd1392051c5e140db8fce276206bc7e701ae1c0c4ec40d7876e0ebc1d880db01ae1de42a284e481b70ebc1d8876f0a8e139206bc7e713aa029c1d683af0762035c93284ed09de1dec06d86d506fa27644e489c50f1e1a1c2998e8f0e5e09cc45e91c9130a18cc43e88dd272a0f0206dc181014e1f9c4ea802d004600a400d89d9139223ec3c783850d0e08447ef892081af066c2bb8565014e1f9c35089d5004600a41d5801b0762036c06b889d13b2272447d85030d0e3a4c93d918a913b0eb41d881fb097207fc29b889c81b70eb41d881fb097207fc29b80db113b13bc26f878b0c5221f63f389d5014e27644e489cb0f1e1a1c298929281b70edc2bb8565014e1f9c350842b1936066c4ec89c91366140c06d47e78fce35241db47e793aa0edc4e6852f0e0e1f9c255889f014e272427c864b936623ec4e4819b005a008c014801b012224840a381371e8112ae01680230052006c1d683b10856274c4d9879520ba192c2e0887d106a12ac4e593951332248435a889d21fd227e3f3840b09520eda415c157066649646aa44a9814e27244a7851b08620e5425447e7876e1e6e3b689c51d961094852476d884e27120bfc799068605fa36cc0a71391192e3ca83ad0762417444f853f8d661ad474189ca87831ad44cc43b7814e133206dc02d0756006c1d69077028e3a22053c9d5014e036c1d683b1076e4e5484a899906663c2a1dbc4cb014f029c25d89ca81b7029c29f83ad07621f544f59395133a24c419980db076e1e6c4fe90ef0782255432587e711961b642e089bc8c9724c410783ad07624e544ce8157026a05ca1e0c99d078227cc29787d50aee00b416a8a8d13521c1c163876d10562ae21dbc219085227741998157078227cc29783b72336262c06f87bf030606144aa89a90a3a415a1dbc7d50fbe05cc32589a9026a0dec1db464b8c9604d44aa464b8a3a0e4c46140db92620eb41d89395133a0ccc0ab83c113e6241410b80db0fbe35544de40db920a036c29788230f7e192c6558185058a2a344d448cd9bbe198a36ac3ad075e43ea325c955120a060c06d87be878314441e042398446034c53740a7a12a056419e86b30a7e1e6410c93c7076e0de41bd864b111a08e4053834f119a1b5449d82bf12ad23361bc88cd118634044c648cd86f60de42bb802d05ae259c7c282bd093223b2053c53f0f320cf49e386b302b208641db864b111a08e41bd8379014e1e8c6ef86d51186188c33185b9253643ac4d1807d11e9230e3d191be8dab1e8c8df89488c970cf43f188c702e60bfc36a43b784321e6419e83ab07620e8426b883b107a04cc46388910daa1a04250823989de147428b91ad12a903ee2bb802d05aa25145468992814f08643cc8159067a1acc29884a30a7e0eac1d884cb19361e946a485170a9a029c34084a10266135c429823906f20dec3ef87570dfe1c3c44d864b1355029e3cc833d278e08640ac86b30a620eac1d683af076e4ad49ad909f1196230c466813300e621f441f92d507420de41bd80fb12ae029c4a983ed1d220fac268906c81f7076c0bd818b0f7e03ec476d18d11e91506107821711d914fe29f8a0712720cf44d085770aca1a8c1d583b10f3227bc10c895d0a82128409984d706f20dec4d6818b2132243416082b7057a28144c8897b1bbe247613f82ac8a83086419e89a109de14645008deb0a8222343f188c702e60bfc38249119daa3bdc1758efe82e305c4789453f931215dc2b285730ada429c4ad8937225e1e3c76988c30a7e24c425d87f90a62244444d92e9123924463168633126a1094492453fa25e3b4c46588910f1e48c44888ced125a13cc29f495b93ee429c2bb85650d460e24952883b0fc627fc4f3895a93ff4a9441d88c70f261a2495a913693ef429c2bb85650d461e4c4f7491d8e0224724c4d0a70aee15943518989126e1e4c89949e799da279c4fb89ff09e637aa4c4c5770aca1a8c3c7868913123b2c89e86b3256a33cc46588cd124a21f441f92eb03ca382c565513d8aee15942b9856d226e1fe425d9191126144de1c486890f1e0eac1d683b119e60864356876520e213bc250813309ae054425c89ca93131e3c48b8cf30d661ad44c45133a54a20ec41e87e3112227bc4ad89e719da27fc4fb84f3235927be01683ab00360ec40cd9339028a4e024f3c46707560ec44f384a1097604cc4f7815910a544be2bb85650ae615b41d683b10d661ad43fc93951235445e13982c524053b3e319927499db)) (q (ReplayFast.packedGroup 6 0x29d41f683b680f701ec4988feb03e60f0425380e5046d0f0626a8028846f00a4324910683e707cc4f189311fd600a42548023003601cc0488111021a1e7492d8fbd12aa0de41bd80b7031626a20f9c4670052014c016801b075a0ec411b89eb272a1af44ce8931029612e40ab81fb03e6080c1e084a709ab0b0448244a780524f643ce925b12a90f0649880290952008c00d8073012204343ce84a71f7a14244aa423788ce3e0203dc0290c9201ec21a8ecb214906761f6903880f700a432484a91be60ae41c4838706f601ec2168ecb128241644bf407b932225744d680e51a5100a64e9802300f6006c01440fb90121454470407b80f6014c06cc5dd04d5023e03e890c80ff088c05b4029812210ac4e7909500e600a4254879f1be63ab46ad81350daa0dec07d407b8046006c04a802900f601fc04780d90ada15942f18a2881b3067447984a90e0a23c447e9115029e14cc13f80d903fa23d44758157043205dc87b87df120a1efc2a281850db10676254919b056625f4215898b0f3e3ab41e0408f857a01fe03d802912f2259403f88ef12d212a4029891502ae085c3258975097e10944b8906f0d6d01fe215891502ae12a487b897480f700a403d807f033a466c047823709520eac1d68fd907d63f5a047d19b12d20acc4c0407f80f626cc02986fb00520eac1d6807f2336023c11bc96d0102245c11b891a811f46a446083ed1fcd01fe49a808112f100a602983ad07624e540148345011e1bec03f893512f202044e0407f80f601cc25483ab075a10ac7b6891512e225a44ba81591c9e1e7c71282fb1ebd01ee03d891500fe247a047c05300520d1400d8023012a023a197ceef1bf60934539408f811e014c01483450df628a44b4408f80a600a41a28023003602543b6891500a600a410c83ad068a006c011809507561bec72786f31d160ec49ca84a9011e0c046f981750fbe1f8c43b883b07421d84197870509aa1db44b881591c151db602986fb14511c16765842911e113564ee896f08560af447e432f80a600a41a283ad07624e544f6898d02b2382c76589de80f70cbc47b807b12d10cbe040807d11dd023e1d583ad1c9e0bf474540298052023c0cec979126a12a40118565075615b400d83ad138202542f180810a7e39aa047c02900a6067404780a680ff01fc475408f84063a141d683b1272a023c25483ad065e2454477896920de1352197c4a9075a0af448088eb11fa0cbc47b419d8052014c05383ad08520ec49ca8151040610ac8cd819d122a25c44b7896912c225d410c879f1d9d067600d8023012a12a49ec87f30e0a247c4da89b9137a26044a5879f1be63d6406f819d1ab11c1625483c10566020487b898a865f020419746d9a4ca240a26ac07d1cd900a60148935075a0ec49ca84d504ce27b40ac82190952014c1d683af076201cc0bb89c10fbe21dc32589fd0982109c4ef83cf1c16411c3b089f51f7a3efc7a98d491621192e25490f689ab00a4011801b120e02440148935075a0ec49ca89ed02b212a426a89fd0f3e47ec4e044d5926a0eb41d893950952014c01683ab003613044e089e5095601f44fa8e6b1ea611c423481471e2d0cbe1e78e6c8053008c00d864b0122192c03980530d7e0cbc2ee83ad07624e542bb802d00461594014801b09aa1aa42608921075a0ec49ca84a90daa28041c490828dab12a487b8df307122682325c0530a8f1774138453f9cda0fa473a452f87d60fbc82444d58856395a255c4a907560eb41d89047207a0fac73844a9866e248a1e0c9150566245a1dbc053098200b400d93d9028e151444e89da865f1e9c2ee86fc835f1dec3ab40d7830a06044dd894b19da3d4c26240a78d7e0c72029c05301ae253a029c053134e00b405390950036066c0a3832f043627543cb81af07560eb41d783b11f7e2724290813709fe3d3479984c708de4e5449e8998865f06bc4e7421181b2261a06bc0d700a6269c54681af014e15dc01683ad076208420d7c02d004600a400d8921076e0eb41d8832f272a035c02989d5014e15944d389c9113e266438783c10a5e1ad40ab8333129e083c09b84f9030605cc87e87df0fc2208c3f6830f035e0b141bc919506e607ec25c87810daa271406f827f13090ede1d683b1065e4e5406b89d5014e0edc28d89c9113e266447d8541129e14bc0ab833313e204dc85e43b79366008c00d8091076e035c02980a7005a15941d589a7139223ec1e0807d028e103471d81371c79103e27c807d1c791036016801b028e25421dbc32f075a0ec49ca80d700a62754053802d00461594014801b134e272444f89991242055c19983c1129e0edc27c876d0c950f0638787a50726146c1e08a8c876f227c2978023003600b40148921014e27241d683af0762253c0a38183041e04dc7a2840f1e750cbe3cd832f014e1f9c4e4432f93660cbc1e789ca865f102c06b8d49221e275405383ad075e0ec483e85452102272444f84f909aa12ac25440d793b2035c36c84f7113d035e1c4832f0aee159405386a10db2275434380d70a8e0edc382840d0f1e14cc1d683b10e5e234c29f889a8e0b0eb42a2908a81af1b644ea86870f1e035c02983af076226a43ea8fbf13e61c0439788d9118e0ce4935432f8e02227a06bc3ad07620cbc9ca853d01ad0cbe4ea86d90e0a13f4501888d118e) (q (ReplayFast.packedGroup 6 0x367c1748d4a856b14dc15a84f189e213fc4c744f1967a13c459c49718a6a14ec216415d80b601740ae46bb8b0216146a542b58a6a2cfc29a82b518a51ae635d86b90f022464971467188c619c438487568207085c081472f8d1e140c397496f867a37e24b6c219166a055c2dc910109a9250647b89408127011c049496b84321e64869496984d2025a4b2c577046625941508f631fc60bac7e8496782b2135a4b2c23304623fec7ba82eb200125865f5834a830713ec0c1495f897e0f924aecd2121a24c524adc59926cd25662ca86a880df01bc5a348f591ea07624abc92703b1255699184070c0e1d624a9cfaf05da3e1a4a8c0ef005d220619b8dea89b7035406688d88307060c26d88812011040607f803702022c622b7c56f0b6201c4017487b8bae07cc38881988fd721ec3f5494f86ca0e5a4a6c71106da06624a5c7810ee61bf2081c0dd02b201f41e0810292930e540ef49478c1215ea4a2c5b317e5054e19c81528037006c719494380363032433c01b10cd250600d9266927b006c6d1493b803636fa49cc01b144d1a5600d86948e23006c388493780363ec202fc01b00bd24d600d8fcc8347006c0d1493180362f9a496c01b16a9249e00d9234924b006c590492380362d4a490c01b1bfd247e00d91f09237006c7b0491980363dba48bc01b1429245600d923c921f006c7f7490d803648ea483c01b27f11f0600d87c0920b006c6f0490380364e82480c01b193d23fe00d8c5a91fb006c96d48fb80364b4247cc01b1ab923de00d916491eb006c91348f3803647a2478c01b2325239e00d88e691df006c8a948ed80362aaa0f0c01b03c123ae00d914291d3006c86048db8036357a46cc01b21851aae00d86aa805f006c017457b803615ea469c38b2012481c20644a9907620dc413882d0951232e6428ebc9187006c87686090d292306391861490cb0f3c4324325864a0cec48c489f83fe42322b3c5670ade179244ec4691a1922361c8921891070de453640c38e1a030a43ec0451ef11f663cc87d890ef02a49f34733889e1cca165c18f0595218e02290688ff3220c5ae47e78b1a331a2fac5910be91f9624a93128fc3006c14f857723391f661a193c68faf083c60841b5843206d23eac3431ea91f1619c899e8edb0cdc99c47338ad64a42308c3ed0c211c5e19e8ee48e0b1e3c84744d5868639121b8c3331aa9009e01384d5054f23e415b8576804f0a9c0134019805600640a242a78e0a0dc415385670ade043435b85de8e0b1c141b88577053e257c1538575821a09aa255c5670ade178a1b8c4ab06e114265f584ca894b0dec1918ca686e312941b8826904620a5c2b7857526d10dc64eb8389054e0dc40cd8793064208c414b860d0e2e1424381872d11b620fc3b691568a1314244d247178e2e15dc11887c486e30c841c487330e2e08c414b857706e21f161758f7705423d921b8d009107222f43c9860d06e21cb23cdc2a11dd91cce1c487170e660d144a182c70f36251a399c5770af2159c11886a30e6625623cdc50912991db610e821911d2034c4874371846608c437f870306e2269239ac233068a4222399c6891fca0a8480147178aee08cc1188ffd05423f4a2bac5670aea09a42ee8626894b15dc159896a887b10f443044158a66218c97487bf094a1052382c2b30aed1b6e01f93068db308c488a46d589820d3a35bc5670ade178c325c6fb04cd15de4c185738db649841189115086115b68308fab05d6405a2b2c23304620e448ca454195860c7a28ac70d0ead14261198231071e421226ac0d3054d12ae1188dd68953288418740d7832e035a253c3952319103e112851903b1103639a875f0e650f061e7886310ee104c3b58e0a876f387c6db42cb85960dda1d8c6df0dd61e2a1d7c6570cbe3a1a1d6cc45166613ec62043ab8d7616da11bd1d90cc508461c48b4483e7006c38987171ec1035e11982310e320dda013c027054d023e5228a3480f70e241c38b4c80a705a43648ff0805b3e2c63f40298b26189a011c0231cf20fb482a402387d60fa473f401b80a601ec25f84c10a8a00a4108807b0a8a023c0298023003602440148427098200b40a584bf0fae2722014c02900a61e7425f84a90aee00b41d783b11f7e139493282d70ef21bfc0fd831f20ba272c4d3926d1331023e03d80530982151425f808f1ea608440f980d68423006c016814b0952014c1d583b11372247c4db89bb027610ec78a8f311e9a1bcc23a8f5081af006c016814b01ae27241d5813b042208dc03e89010876240a11bce3b1c7908461d583ad07622f8479d83eb1e61035e02985770aca15cc1d5856d075a0ec449387f9125a10ec2558be10df61bcc8338a74811f006c02984c1005a052c2a284bf0aee15942b9856d076208dc20680d7011e249c3fc813d0f8a24b46a486a91aa224e2047c053097e12a42a08135011e27844cd88ff0a6205cc03e82110fca38f43ec90fc811f04d402984bf011e35241db89e9081e24021dbc3b10f8a2732047c5770aca0eac1d886a9143a354404740d780a61304206801b005a052c25f84a9076226e448f89b702b2150409a87c502e626ec7f687e11a92035c1c087ed1822270a11bc5451366014c26081f39392109c00d8053098200b40a584bf095215dc2b283ab07621f5c6a492650d5207f450f8a1d0df6) (ReplayFast.packedGroup 6 0x1ff44018801109e1f4445685ba80231ffc3da937a801b003408d80510ab6047401d811b00a218cc01a80bf1a96337c2398ea10d9a1bec02186bb00ae34bc247801080af015c08d80510a7619941f488450f6a0f442e440bf807602fc18084f501f902fe08d80510a6a14e43ee803b09ea010c12b811d023e010c01a8d17017e462433288450f6a0fa402b8e2f22d100d605f811d006a0b7c08a8efb034e010c07e8207048a015c35d8301008203dc08f918911be0fbc3e44035823a18cc1d4800d0236014429c853b1a96082c6998d1b19be045477d84730232010c64c86bb04a2057401a822b1086237c69785bd091e157c367422b80ae08ac40388970f5e24a415a82751a8e0a3c68f42df823a33f41808df6840f047465a83011929047e08e8de9060233e208ec2df001b003408d80510922003477e803a801b047c6a58dd105f604746cf8d17024a00ec08d805109264bfc63e8cdb0df6003208fc03b0236014429a8539040e34ac1808cf5023e34ac1808cf5023601440068f7f1989081e08d805105fa0bfc66f8207001a169465e420785fa0bfc66f803b0236014429a8539023f1bec24984c6817f046c0288439090e02fc319403b8076047c6de82071b420bf469342078666081c14c803b1a4e04746c0811f1b7a0c04678812502360b8402843338076046c028811f1b7a349c1808e2b19e1081e01d811f1b7a349c1808cf1023a36041ad8783040e0c7493842e189264bfa08fc03b023a360408d8051040e14e43c1853b0ce6047c02181a7063a203c16a801f0916349c3a7824705c2157c2ce83e71b4a36a4172c3e910650b86339811b00a205b624886a8823b047417282e300760b9c6a58d27023601440b686f10922460a0b6c11b00a214d429b80fd001a12742e78cbc823b00ec0b682ed023a36842fc8dd0823b05b408e803b05da36f416fc11b00a21d3c57a411d82da04cc162811b023a0142100ca0b027628fa0b6c2c50076046c028820102da33c408ecd0702390b6e009925c840308043348d2a840333d401d85f31b41047e08d811f00a107562498cb282db046c02881d30b45047e248820080770c841038783063a047c190848b0236014416d874f090e14d429b915b09221bbc29180fd0336075417a82df197a34ec691803b0ce61aa499082d30b3a351c1ad8d2f1a3e11c40b642db85b6352c17c8cde85b70bd417b8d16823f0c843c18207063a046c02887750a6a14dc08f849305b61bf468c82e105ee0bbc1e98dd085c3047c170811b00a202fc69d8d4b1a4634bc179812524e211bc69592ff06a20d6c1fc8cbd1a3e20446a342db823631f4028411f8642046c028880f023e18bc69182db1a550cc6199833126a1122e245896719e20bbc67a496785ea0bec6d0448b9a4e122c66f42e185c20b746a5478784aa41fa3bec335066e2a82368c049028919a63348dd105c6367a334c2eb05fa361a319c5370a72047471386d11a0913d629a85390df6132a204c3fd001e3a02105c6670cd2082c69d42b58bde17c469b84091a3d082e7548d2284031bbc8c141f98432259a0f5c6fb069d046e0f5877d02361dd427787590c4625c20f5c11b03d613bc0fc82010a6e25d474b81db026625f410d815926e614dc4c281ea8237046c1ca81eb0a6e26140f5811b072a0de429b8e2512f9046e08d81eb09de1e1c3be820b0eea14dc15a897b0d361d4c311828f055e105427a852b96820ae458a441598ce0ae45e9411b86f214d429b841502362a740f5441586f207ac29b8395153a25fa0f5c535130e30740f586330a56105463746338a6a226a0f5c98d0a6a261c60e837b03d614dc63284ef03f2080429d81dd1b8e451c4c54415931a14d429b8c65130e30740c281eb0a76312c29c8c5d0f0e082c1ca8c710f2626441578bd501be18cc4c984d1082a263a4c9c5350f0e082c1578bd51ae20ae415982a118da2e542ee81a6932314d41ca8c7106f614dc63281850e0e09cc1ac882d131f2b6c41b92a4931b14d44c38c1d09de1e1c3be820b0eea0ad44bd8b3f042626342958c6f0d361d4c311828f18da0abc9f2452b86f614e429a8c5d0d660ce43cc93f50a5620da4c6c535130e30741bd81eb0a6e3194277877d0eea14ec6e3875909a2388c6e249878a6a07ac29b8c650402261c4bd8b3f07224b3c1c384091b8e262e2688dc4930f14d44c38bd509de08041c79099056e29824c3c77d04021fa413f92cf12f507ae29a8ea9131a307429c8c5d13160dec0f58c6f0d661e6429588370742226e10c8ada8a5714d429b8c65030a1c1c29d8c4b041614ac416889b06b218ac319827318da46dc5ea41eb9d5214d44c68c1d09de1df43ba85390a6e07ac63889870eae21a45ef49878a6a3aa44c68c1d03d631c4729853718ca0e5415a869b130d07ae1bd85350a6e31940c287070a76312c29c8c5d0f0e14ac56d815904324a9441e883703de4c9c41681eb17a926363be820106e60e441c7897a9317081c29a878306420c6c4c4c3231805261e4c3811d090626242688e0505d636424c4ce0f05d6364a4c3cd3709a234ec75484830239261619b897c93070de46f9498194ce13cc52f497fa58631da4becaf915b125ee29a853712f325d46388c6509f62cfa4bac975168a13cc59e497589ea140463546d19c1e0c0469d411d8da2047468b46d18da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec89682d502c612e25f0cbdd1c96092c7b14bdf9c9e267c17d802297bb090c12a82531cb92f4e491849e9787090c69249fd93fa397c1218e548a430d7c23843c1831a0f0222bc6570de61e9c8d384c50f76148402f845712012ec60ab90f8974b0fe49814ba192461bbc5134b9d913245b24f3c77b0eb10f060ff889f0316279a0bbc15902ee0f043ef4b79a6f2442a5aec79316c12d5e83d8e6a96ab132c364893e96a71e4c396920725492d3601381dd03be01244934b47926a139a3bac1ff0ee92c1e9628b06967305a464783aa96430e6c474802f01ee04b418f4b1f82d603da293c5250982149a588c93501652be65148b7e95eb2de45d18c3117492bae553832d16d92b8e106887a89e313c46328c5309f22cfa56ccb0509fe2e3a362c6c50b6d11f627584ed08fa45da560c1510ec63ef45514aa5954a2e849cb8b9c956f056426a4aab873203da54ec02700361d520a6c04d0299014e02984ca94eb23644748a3494e72a8c3ea8b9893d70e641b389ea9023003440880f687cf235c78183e694db2a3c7128b0a8bf30e6c0b485f922092926265834f152d29161ae89d6946b16bc3654a278f461d52512c65d04d128865608ae3156e0e945754a15980631745ea83a518950eb64ba83ac941319741354a0795c22b1c0f48abe940b2b7c63791a318ed280e37d823c94031b0c18f49ff8bba0d2a4d4c3f9135127f612a824b1ed517861e885e093f3402c07b49f78b1a16445048fce93eb165439d84648d4716541fc86a293e7158408e49b5a19e32da2bec8e510120fac2be411f873203f408f89b493e3132c54b90b693df0b6c93d49ed91d20d2a4f5c0f702521aea4f4c90f11b203da38cc7191ee1279e29b871a935717cc4d549e58f46198a354c599075e1aa24f1c3f9251d05ae00e816a93c3139c38d49df888e45da4eec1f70412044a4edc00d07c902964eb80a50331076611181d893b31de41af831e93af043c08380f693ab1b0c07e49d3954604d458249cf801a0f824e6c5290a4a11f47df49cba7fe03da376cfa50dda3c6a4e4c54b01f927163d083d2938718ec14f8577073a1e9c49080fc93832c143578b76937b26f47da84791f7526f623b847b1f9126ee23b85ce9373173c23d918a936f20248bc85cf05d235ea2fec5fd136b1c4c2bd49b38276173a4d6cc970d8a15ea4d5c86f094212bc26544b78992153425b80f69353111c25049a792ea37aa4d2c01b1295268e0959176934316941f1499f933e3cd471f83eb1e7d267e4cf83ef07d238e24cfce3707da3cba361c6c70d8615ea288c51109c92676388899b926a13aa3cbc60701f913d625e84f48dcb1e5c37246ed85d2404a370c6e10dda03f24cccf991f460fa47cd49938c0215ea0b5c02502d5264609d8174931f04ac250498d896e03f215ac2b5038a06e443d498b8e7e1d2407e49878696261637386f901f9203e130880e92ff055c92d497d924a1d624bdce6920560fac8164971952e132a4b3c3e11aca12d489580f692a71ddc3c48662928b001c65183ef1b9921d649086fc8047008c43a905092672924763490b8b6e23aa483c94b25c523fe35f86fc91eb14942948711239523be3d0875491bf153410648db83fa07d40ed48d78ef21dbc37e48c3839606fc07b4899866644c428f48978d9a0d3a43dc16b01ed21d682d83ef1cf5217681b83011e1d216e167857a90ab177c422c921036d20c63a083f8902b011412b85a707d2203a408c4b507c1203e2c188148feb4cec47f42f985f23eba3eec5dd04d11f26111818b03b11ee60ff81f703b11ebe2f793768f2f02c4483478ba49242221b0c29906c20a723c1c6f1069d1dd63bf84ea888b162c2c78f5c87fb213c43683fd001e1112372c12901ed1b3e01e843e83c717bc0f146bb85be0b52010c01f004200742e8887a89c3138444f45878e2213aa2aec36d051507ce1cc81f301f910265408299072e0d8c35043a78b0e17bc1d384d10cce22642ae885b0f721022350c0fd0ea60e641cb468790aa1fd233bc32d0686301a33ac51311b506c63568771240a06c2336c7a70bba46820cac025032a43cc27646699a86254c76d466582760cdc3cf8387256118ce2c98b1e8c5f03f40068a86881b1a1c281840c8bf7164488945f986ce03da2f9c0490235173e2e785f31ea211d479845f388d211ac79b45cf92163d5a2e4c79721fe43948074403880a100c30384e880df1a84037866d0cde19642dec66101f901be5ee86a0801b00340374093801a024a2d2c00d1289168e00688f4875f00341d7453b801a230a1d8c00d076114e600688308a6f00342fd4535801a2d5a291c00d176113d60068a24898f0034923449f801a435a24ec00d2175122e006849e84f3003413c4487801a24ca239c00d1e2111c6006885c88cb00345f740a5801a0292223c00d0ce90fe60068e8687cf003461543d3801a3dca0a6c00d02990f460068cac8667003443a42e1801a111a16fc00d0ced0ad6006929e84eb0034951412b801a04aa115c00d24450836006914c8417003446b4207801a1b920dbc00d11dd069e00690ec82bb003487a411f801a44d208ec00d21bd046e00690dc822b003485a40fd801a1e2a07bc00d041902fe006867508c9015e00681b721b90146006806f07c5001600780050181010e88d910c807715ac2b185e2806b) (ReplayFast.packedGroup 6 0xe3c12f80d780f603641cc87a701ae009c14e861d0c422484214865702f62c2a06bc07b01b22f94039839906f2035c1b0811102122b0407b40d781b20e3c1bc839900f6187431084290cae05ec1d583e701ae269c4b943e78f4e248408f417b8f4e0f9c6fa84bd0d51036603d817b0b46034c2de88cf15d2263c06c45bd821a168e3e685a302f601ec14e8ae906f216f23e6c61d0b4605ec03d8ae90b7a0de4597829527b208e4396c0e10515168e0bd88cf0b4519be954828a8b7b233c6f980d88b4705ec03d919b17ca0364954898326d5167e03d8ae904a512464c788f4890b4aa454280950996083454490c50331097e03d8be504a7233c1cf417b8f4e05ec33191a10c6a094c069848484a71e9c33191a1053a0a641cb93e104464aa4568417b80f605ec069810d15d22cbc5ca8a571be505ee32b84290c4218743d3807b0a860e5c0138295124221d430c817b1afa277407e86a907f2124424089e082f701ec2a18111021218743d38621072e009c43a8681052a09cc30692a9150a438c9b5937105a2270c35486ff097a2b8c0bd8253165e167c575825e8b3f1e7c9058889111620b445e83590e5a2df2129c2531626097e59583971b35094e1cb898f04a6097a2a1c6210c3a1e9c03d85431afa2774574857910ea258c19189648af315e4354454380f6088c32b84290c4218743d38a7d25522a1449088750a861dfc33786a9078212442d1454381fa227c10285430af3124424c81d88a874c8461684c50ad6359425c4527a5524daa22ccaeb13d10d964408aa280f74c141a3857500f6188c9828909068e09ac03d87a30c46468433193c3022204241a582990de60d9426941c1986e304c61c81e917f1064e32c8429212e12cc2de407ba60a01ec0868c0c81b32db45d78bad03d22dea05bcb09038101ee215807b016e31c46018adb167e1e4c4bf40b781b20a7406c834706961b9c3d3822300f60c8430680b713ba35f432b81dd130a13bc37f8adb18e208641c48a20816f18841118429004e022c046890d052a466c0d180b7192e32cc262845911e103660c980d9068d070662283ad1441064e1a38265038210a414c8619021204444a993c3233601cc03d834b0de64b8c3148635136a03dc0a88365071e064c2a189ff10d6496c3c9890286cb1a9c9f0816b097a12c48d3859f120107060e0828f068e0994039807b072e0d2c21485430a4e12f432b84290dce1bcc1cc8a7704ca2614088810906ca1c4c4088be28a4f01ec039854306961b9c3798a770c4213146fa85270af21b4407d912d094115e63d3802b23c62c2a293c34b0dce1e9c29386572261150e6228acd16ba2cca0e0c4290696070425e838f233601ec4ff8b1b043228546228bfb25ce30fa0e0c34b071e0d1c306837900f60c8426285430cae0e3c1118429169e1b9c3d386cd03360a3c53b808d01160994120864901ea04240e08579098e32cc9b280070f9a0094015812708b21ed403b89190b42172c6cc8e111a8237f444e8e088af3088c4ab81d90af20f020e0c109071e088c2148b4f0de61e9c366828f14ee09940e081d316922c925a7c2d108b20b4a5a4c0f50482001c0cd87cd0f6a4d94214864901f635942d085cb11c12c963798539102203ea2a1cc45187630542a187030d1e19d2585c3ab023d27a65d78aa717464cc458548f5942a30ca435cb25169227a44358b4e845b23d4116889e963730546128bf7177e0e946134a218f263f124ffca21159927a658d80df169126d64878c5a9207303c63d8bed074a320a33ac7931d6e455a067c38f27b21c6c33a85130286033a45dcc0315b625b4637485b945225ca03dc34713fe0d1c2ba807a88af33840038bb526de164411a88bb1002327440d82a1058501ee1a3834b0bba09ac03d8623068e0d2c6e1877b0de6289c1ca87bd098617749e1853d011a04240888fa90d4e1eec48184568bfb02e44da895289bf0a1c42d837281b303641a5407b869601ec6428346845b137c292407b97de01ec14e4193811a0e640c989e880f70d2c310834717de009c2ee86f30852195c03d89dd130a08b45ce85fd18fa326416d8099097a0f841d54c99852a0da44414b9d845a2cbc63e422d8cae01ec6be86e70f4e2fbc29e823904464f6405b8b9d01c24daa03dc65708521b9c1a385dd0f4e18845f780270a7a0c84045808d14ee042408882952336325c64c84bd0a5208b464d896718fe02c403d4c9b9b920e64597407b897a08b429e852901321bcc19080f7096237cc629807a99331e9c6fa83ab1be6047c5974c978c3a009c4868d6f03ba02dc5ce8d9503a93256013828506e60b3c355498fa7e637ca49ac935005e14944c74c85821a036263fc08d0d56236409584b898fb0c846f94bef8642260a3e6c7cd0ffe218c5f78cba98cf009c49186f11fe91156277897508aa08b262dc0b10515314e8c589b92332173a116c53d04592bbe1b4829495cf009c489c3791c4a244a568cded09a60a62038c8d9095a01c229ac12b0a6908b611684fd09fe2d12562cca905311e465738ad115de2af41d28ac48e571e4439591ae98972dfc1598bc49823249407e46c18f463042227c6c1089e081425c4c31952e3fe2615c111021203da4d6c9ad01f930466e78a26981b09ac1a34bf387123c1a353c6a705a12fbe68e8be7807e4d325f1c4c50132)) (q (ReplayFast.packedGroup 6 0x1b0c06c8ee926ae188c06580d101a6035c1a2839b099a14241fa810504d6174c32a865b123208b44d44105821604140458b20842b035c03d834509962fac03d80d901ae0d1426586c9021a466c1cd823304d6176410a87a30416249401889ac842b036406b807b068a132c0b480d3073629141cb40d98902023404580d700f60d148cd84cb17d608cc06c8295122a4dac012842906660b5a06cc07b0736120406b8345099605a406c862317d608cc10a8c2a8903282406c445980ee388c01290f288a34dac07093d881b301ec06b834507364f0c06c92d708a2022c046811102120a6459080b11395115e5028df309aa2b6a228c0d904d50d963c790708667132c39984cc81b34f0c03d80d7068a0e6c2e985d90cb20a64330850906260b7c4a380fc81af289406c810d01ad0c9695c891e81b301ec9e180a50bba1e9c9718867120e18d434a8a970989035e2a380a592e201ee052807b04ce043405280d701b20a741bc83251175036632e80d8864b42dc6f94215921a243c1cb41b3940e2b7a06cc0a500f609a206bc0a500f61f72052c0a5119e029406b83250b45035e06b80a501b21bbc31187a312461d4c0d985d70ba2034c371919f0bfa19640db41b381ae029406c86e30bae174431193c3036619644ee81b68367035c05280d90dde188c9e189230a86289a06cc6230f4601ec33186350c6e26945f285a2814b0ccc05283651e9e159c06b80d92336034406580d30b72188c03d87f3020e085443984c317c24d1414b83791be606ca1b2c0a500f6035c311833317c21bbc3d1825312463fd43a9837909de37ac5ca4333821a0362129cae712e5036612980d9014a16e406b862300f60a745f0837914e62e6435a8b6884a70364052865913ba035c31193c317a5036605280d70c461c7403d864901ea432c8cd86590222094c7a780d906660d9469692a9090a0a2c1ca829a86cb36e40038cc3007e162430a8a0d115e35ac3e89337087e36aa129c62327861e8c5d085bd053103667a786230b5e17942ca8299098619ba052c0d70c461e8c03d866312a64b5c5b786350c6e036408692c104a60d94548810f01a2032c06986230d821334265839111b2114454384ad003e14440524253953a094c4d240d981ae1e8c31191a10cc618dc31a8b6f25ae01ec9e189a501b237b431186c107221144543801d27c20a62228c4cb099a3fc425c8481223d036603d80d70f46188c33186350c6e4f0c4d292d712a64684088880d07220e54696848481af036406b88ce86eb009c26f8374842b16bc2d884cd0996236425c84510add06ce5b68b351759047e09680f681af124406b90cf01a2032c06980b90852036432c810f020e23d410a85d10f4e1b8c2eb8027023e2cbc37781b3093e338445f8d83061a2da210ac0d711ea1244083810f0cb21aa406c84590852034406580d301ea0de414686ef0dc6433c2eb85d1017208540d9c77f0d7a168c443877f15d61fcc3d3822d0e2224044ba80bf098a3fa4250888b02661fb40d98888842b2bac86780b90c92127c5cd85fd08ae04cc10a888091eb124406b86590d5203643d384290bae1744069872b0dc623d424f4901897a236429a84b891eb221c1928711045a27f419f89ae8d7b17443d3909722e6014435e8021113d22762f7878691132a3c440c32d16011abe670824b19410366354849100f62f8406c46a9821a124624888cf01ae1aa432e807b17c20a741bc83e68923035c354865d2786198432c86e303e6124444091c7047209cc357833f15d627045cd46af95b62b1c57086af1525220606b865d053a035c354865913ba198432e93c30dc607cc24f839727b221ae0708ac48923466c06b85d70d5210a42e8865913ba127c443865d27861c4433086e303e601ec24893d901c2476c42dc60905311246116839f092212f427888119ce6092c7ee46a98d52116414e4791887e48ac88646a98d521e4446747cd86562afa3c8c0d708b21aa42a1c2990dc6466c3d386590a86295c395c24919c11aa606b90cb00f6116414c837901ae466c21486610cb2044408486190b7a0f9c7a78c8d0532167c954854319520a2c2d786cb0d460e3c7e589aa8b7b0de41f386e30a86167e5e18ce08a8703f49548ca888b3197406b43e79be62e520bdc18f13ad035e06b810d01a602e403d8ae9172a274c5cd8f9116090366069839e81af05ec14e80d9071e05ec96b80d7085201ec57482990c32167c3d386fd139a1a048e88b05172a2e6c8b18b9282f705ec467817b01ae01ec574865f0cae188430e860d085203648dc839907ce009c4908875226203f434086ff0a862bac3f989750e562dcc9268b0e87cf197c310861d0c1a0e641bc838f0b46248443a913101fa1aa437f84bd15d61fcc4ba9167066e1e420bdc0d700f62ba40bd8365804e094e489885a82f705ec03d865f0cae188430e80d90732094c14a89e30732132c4d683692151094e0bd80d700f62ba412980d882f7035c03d8ae90a860e7a06bc0d900f6035c0bd93c325ae2f9414e829906f20e3c14388cf0f4e219c12f869508b22b641b2417b919e01ec5f285a30c42187449083990852195c0bd85b707cd168e191896284bf1e9c37e40d781b201ec5f280d704be0a74129c38f04a5097e06b807b01b20e6412f82950222042432b865f13c627ac854425f81b2) (ReplayFast.packedGroup 6 0x1136216926110810bee6348f8285671f042114171908236dc13f82d10aea1a5209cc171069e119c27280970a8a0d042f380f50aea1fb48268ec71e323e8c82081a50ca2000c3e78139108e0efa0b8c2b1069e0d0427285e7085a17e44cc844d24c22f94535817105f604d42b38395056505c60b88f18889b0d3c27285e705620d0404b85f9133210b4265844d00e649845f286b705f61aba226c11102120e6c8828169272a113433e8c2b20160a522fcc4e50d5111362fc844c8d2b3c647d182e920210cee19d8a528b8f3b847e182ed1f19100630184008a6b2f9434a44e189c214d2082c105185501ee088810907361afc03d8c2b20160b5c1b3829a8a4b0e6c474872701ee061c292412d825a04a455582d28aeb15d42e38b970b822e623cbc3370fd9151e78288810a8d180e3018796865f118419744e9878a3ea4203847f09d1240e3798f7b214524061118a7a91f334fc85148f5836e262c01348f1824e1b42473c0cf05ad22ee1cd86bf0a6d22be31288749117498404447eb808a1faa444c80b0051221e7948fad0602418a440cf05125611dc84d4877987a0ae45e34867882e37bc6b2485b8f421d5a0a4d0c5029120361cd89d48d833d9c36042b385660afc57f480b8ad215842f147f5971e0afc62a47ed95ba0afc55147eb807a010474f47cd987a0afc5c0478f8b8a2d2a397c42d00ea49849f084228e570a2c1cc80fd06da30aa38fc18b18b51b660358a868d8301d482593348d7b1eb489846b794321e7c6ad8a6a8d5f37cc5b68baf17622a9a354cb7f057e30d234acb5b05722e5a33cc6df0dd614dc851466f8c02428a2e1c2bf18d916f68fc8ead16d5168e30080288b3f2f3c15c8c548af31c3c9b5457596fe30dc2e18c348acf40b481a83e920550ace57f82b31639151e83c847920e9150e62b8ad5156e313a192c6c30649149e2b88c8a8a43005c8c245118f020c7a272c021012d137e26f82fb05c63c2226fd01905d23ca226bc8b921aa4c520f9c7a703e5126e1a1896a89230e3439741a3804e068a242c26503d5120619e899088db19543fa44598ac224ea215c6d9125910a62b988f8878315cc47343af8e561aba1c9c72b0b3d0e1610c84d686eb0e4c8664361804210b21adc02119910c6e35b881284bf0e147474253870a19e2105c62100420a9c48c88f10b6d06666f88afa83270bec17e8f1c81b3063c1ba40218856008206bcb990d122e6a052ca57067e1f3203dced11641008606c87a7014a188c03d86bf0736082c01080d703322dbc8d086630c6e2a7418c83910642064c12f80d101960c7c514825311d1097e03d80d70042036435f80a50c460e6c10587a7033246845b786630c6e2a741c8825f03273b446968094814b064c03d80d90d7e008405280d101960a4c01382e791d20c7a052c0d900f6029435f802104bf37b418f422d85fa0b9c7c740a58326066403d80d90d7e00843d380d7073610a432b83d3233608b42b580a5167230aa052ced1248a0f044a780a50a4d08b68cd807b01ae008406c8199032629f435f8ed108520254024862125e20e6c48c8d65075e08b20c9c19900f6036435f80210f4e035c2148b6f2342198c18c8e0703f6080c0b4816502c2097c6f693d910ee064c479425f991e025495780490de608b607d8c4a8333197406c807b0d7e00840cc80d101961bec0ca419980f6066406c87a70cb20f4c06b8ded25520a6414e919b1951066606c807b0042280a0cac31b257223a20c9ce1b004d04c614e8361072d02961b682948043064c05280d90f4e01ec1cd86bf01a6041c065823301a223a408780f7025a23cc0108663152246845b7810d017210a406b8131025a43c40cc93e104fa139414b894b09de0de41908a29279237cc5368b5f173e0f345bd87eb0e3d00863d38659004203f20c9c0a501b21e9c0c986630c6a468403d8b6f032a10a406b839b053a033c56882150446005400e8025028a0e5c4d0827d1a2228a47d48b7f13a6267a0c9c07b01b21afc3d380a504660e6c0c9419581b21e9c052807b0d7e035c1cd81952342198c31a92a9042b0a64067828a832b1e9c119819390ce19642eb80fd05be216c2bd413186ba0d9c14b410b88da26ec83940d980f603644b840cf85320d6c14e40a580f60e6c30e810b0f4e0294065823301a223a431086c3019d042e052807b019608cc06888e90c42187436180d714f1033e32b89d7093603f2052c42900f6033c32e861d0466029431086c304be19cc3d388f107a6035c1cd810b0ce6188c1af900b0af20e5a085c10b1bda0c72085ca85052a0da423840a5814a033e310807b04661874361839b01b2033c48d867b02b9033e067807b01b21e9c8cd861d0c460e6c32b82df07a6116457790f10e3606549b540cf851e035c03d80d90f4e0c84310861d0c4608cc1cd830b01ea19240858d7d0cae28a416f83d312320d7c29085a1072e43c46058017019e0764864895b09de2bd47778a1d00b64a34405880705421ff4521822f10c64012085c0d90f4e035c03d839b150a195c29083d281b30d3c06bc42900f6035c1a280d90a11041633e90ab21e1036603d80d701b203440698345020a04340658215004e23a41cd84cb0216174c2ec829702624e548b9801f13ae25340c94131895a04c49e488f2821715d406c41058c4201ec10a80270c3a))) (q (q (ReplayFast.packedGroup 6 0x2e6a45bc023128a22da075c0eb12a122de29b8a5101f90bf601390990286249a0d7c773035d09f61c38b3081b71dc406d41c784fa0bf472741bb838e06ec07b4883802a354a43ac21714e121ce2d785229023081c23247ed935a16f23e4cccf08de33623cbc0270c4a23ac3ab46dd804e189436e436b81ee0dac19d46dd8eae1dec48546d58bea163c2c290788b9f1b542e786dc8e5f39f482983ef20bd1b767798fba8dab3f247738fb48d972c1c5d146079de219c22b6c70f0a7108b6116856c8b9f11d42348fc68b6b1a5c39b85a512850b8e0508f7c845b08b47e482e3204914fe3bc87810f0a26b2059c5ff016504b609682d48a5f181c8a043bb8776184a13ece8b148e41ac1f6907884573a54638420b84561b74105424ba4c23a62105c22b0b9d0676092847081f3008415387970f5603e4125819d0c3a09bc310827d10ea24842128657014a0e6c2da83f9041509f607c826f04f9126e1ef83e10ad24e421d7c4bf07c109f61a0824b833a03e43cb8021075e188c137824b020624cc21285b525822da45cd8a331546066407f81570f26445413f827d1f790ebe0ce80f9004209bc14891150331092e07c87c8833b03e413787970f5646843f54103833a14bc29f40f98cba126c37180f90cb21774052839b2112029c0b087ec81f3126c2ee8797098212fc2e888730bae1eac01082a70c92109432c8545110603e41d78b570d96204424f871117721ba436a90ad0bde1cbc12540f982062dfc5c88a3315462e3407c821700fa05da441c02101720974081cb7f172228cc5518103171921fe01082a712f9126e133887f0b72008412e8a3317322a8c5bf84c900fa2a5c24d8b6890ff48e43cb842504ba099c0108a3317322a8c5bf8b8d097621fc5c8488194aa0adc5e2480f87de203a42ec02122a2198a423cc09065a2b8235bc3690d6d1fd6825851e8fdb1e9c01082a703e611c2301c603227503be0b380ee8fd700840cc47cd935249a23e4c26f25822dfa125ce2904963afa360c0b50d811e5e133876281df03bc45b4763804210bc9308198833b41040ce8e6a8e5f00fc54a43bba2060eea395c4930a511bb61bd8b768d3f1a5c34f857a8dd3111c22e46dd850e15ea36acfdb049639ba365ce7704963f8235bc6090e351abe04a82d48d2b0fbc41944df8462137a334c021085d14ee2d889da89bf14ec26f44e189c203da12ecbe117ba0972328c3d10af517e6361831c8b6b2a5c1ef8c8f0b6a0c722e7d21b0af516f607e85a50d95159e361831889cb102c72644df8dd21b740db83f912b1118642e8f968677025416b432f86f60e2461140f3841a03ca17dc91105f60ba41808ffe83072ccc6208183188909f61bf8b76847b14dc0144211827a04ec54941e786220d7407b41c9910619a20dec3870421063626f8fac82731d0439b880c80f7025c086807a82631afc5904129839206f407b411f8736025493b410585ae4cec23840958252047a03dc4e500f6012404a85e7150a052c260844c812b025c088810900f601242728073020a109c54280950da2052c03484c104ea1b5425d813117ca079c3544131862e2d64605410580f601240988105012e0444084807b00922a1404a86d100d209d409c80a709324bb461581b9253904e6158807b0092025403480970212044454286d104ea13949548347073630ac0dc818d0e5e0a52082c07b00920414098ca850295041603d8a850da2025c0848111009202540348275069e126424184cb14922a249388785215206e4615407b820a025c9578069150a4aa453b82990272469c978855f0ac2158c473807b062e13042a5854509761b2c09893b31ba61caa098c1050562432c04b813925e2158c03d8be500e6109c53b84e5255e2a041bc859d234e13041a08a85022212ec552806911ce0c5c0988901047a239447086ed079e19345d3423d96ce2ab45c4413182620e5c1cc820c827304148d3810525e629dc04b84e5255e2a041bc80690562432c039848f02722f9411e84bd014e252c6e98a1914d61e7c19d423d927e2d541a08ac30d5d04e6082807b0ac64bc203dd2af00d22a149548a7d012e012c53b834f00f60d1a082c56709ca041401d85e7150a04e42a286ef097e45dc0b8c7f50217314c2e78479021504162b38097084e13940398105068e05c425f8be50bf2079e3f68b69171a2e5c3cb81e7172105c60b88105865e159c2a28097150a04e415884e500e60414230823d04fa1f243f68b970b7a2c1211ec6f3047a31e43f6876316c22c122dec79d16c1118604b832f056204e408286f317c90416264834f02090cbe2b385450a962a1409c82b109ca0cbc1a384610b7a252c32884bf0d7603ec35b45bd865e05c61a38097150a13940b84461865e0d1c5f24171868205c2197c5670a8a152c04b81390562139418585bd069e0cbc25f86b70fea151c34a87eb0b0a08d43fe88070f9a118407d47cd98a6173c777847913761c8483546b78f9a2a8435b846113651ade5508b871706220c3ce813b03f116f608288ff09910cbe2b3854502720ac4272834f097e0cbc35b87f4865f1f3419785bc8f9f313c5e78c47074a2ff2082d105073605a408293948d6f151c12b8695937a3b7c1f48edc8b7b238412b824d1d5d04e609c84c10acd0cee19d85bc8cfb498421646518f0a1ddc37e456789ca) (ReplayFast.packedGroup 6 0x8061de802300f6080421b820b068a1bcc25f84c107c210c42a68545084206bc1c8839501321a9c07d43e18b664c5a105c023040201ec10584308403008c03d82a70c3e18940398321086e0f8449083450de612fc26084430e7a0e741cc8a3b1456282c10081750fbe208c92f8a39183d110e6c5806b01da4c5c57980910ad6110c00b804922ee17de0858a3e87c310dc3d28023054e15bc37b87a51b160a9c30f862500d62bcc2219371126a15e439b83e08af315e43ab44438c3e18942fb43e190621fb21dec3e10e9224cc1de86f30ef6008c03d83450f42109c3c7933b097e1bcc3c4877b044e1304084854510ee1abc517885b088626da3c7cdb7051e44921dec3bd12651d2633e93c08e7b0eac47a444f8916075a1f0c02300f6113c3b9878107c224cc1a5872f044e1b9637280308e5f13342658169272a2fac3fd896b072243c2372c0e50ae602340458db706960a04590444f889e1e941f085e10b6a15ba2f0c7a5004e1bda2b7c61f0c4a1cfc2b7444f87c2133426586c5086e16d41b9c373089e250a1b9c023085a0434088810906e516d62bb82b9137d0dce211807b0116023430f8625162217844b882950e1e0a141b986e50d55113631290c707ea24421f0c02300d611342da83e10b66257a1f0c5b50046113403583e10c63109c1d7462f87321d449b8802505a207540e4444d804616d403d8933004601ac9a98a87011a374c22645f78ea24dc40bd45b5804601ac54383bd086d05ee3a8802702f511460468dd326a611363d2806b089a1cfc21389a0889b089c0358427021a04244b3829487c324d450b43bd9ba64f02105d2610061071e3a085b482f71cf43a389ad0b4a4c5a0a4c859139d04e61cc817a804704e401181490526277417081390b260a4c4ee81838e7e1d242fb414980460ef401186fb0272009c01185930bbe16c42d7814901960344087810708a20d2a0a4cabb1ba6164c2ef85b113ba260c49685930bbe16bc55d89dd0a460a546be85b1085a039c211814900e9014602883e1134215ac38d84ad09cd008e09c802305260a3c48d8182804704e4011829104d636dc420418384d62102011c1390306071c0118227084e254c0898c8122422042011c1c7125609ac420826b052a04e46be8183064208e41058b2f00461bcc98d80ed097a12b404c8d6709ce221c397810b0f1e18c20e3c92b04d60a5430081391afa277401381830c4a1e84490844d044e24ec08980e105161c3c31788b70de6071a365c0ef099518c651686ca8417478413f920e8273082c37d820b0a0e18c4105859302722aec28382a70bc31cfc3a4856e8417082c42a45658bc22342236c0f7129e03f2105d289027323fc37d8139041623fa09cc8ff0df610c421b87a50c3e23fc2c982a70bbe2aec2b585b10b5e04e423685450aca1d5c681870f0e1a0b5c991842304063a9209cc139069523fe945885584d6023a408c1c700451bde1a5861f0c4a0e6c361813912b5063e8da818e81db2fa407680f107c1178634481548783128451f418f8782157c7fb418383061bec0c7820a88db0e5401382250a361e9477885652646035421181fd01d6076c0a088ff0695063e0c186fb0306063c9808982831f11b42f0818f0f4a060c2c985df052616c42a28107044e1d5c3bf86f7012a04540e446f7804e23cc9e4834a8bc3060c37d846d0522060c55d82ad142d11b60c1818f0f4a164c499822713ba24ec213811301c211b439f85f688db164c013936b08da1c3c408456f901a0d2a2b2c9351259114695f8b20831f060c0c783bd80521bec283420b8a0e00a20fdc027041625c20c8c7370e8217820c7c18f1b5e060a0c7c437030606441de83910aca0e6430f85930522032c068916f1b6e07ec0fe818f11e615bc9f48a5110a90ef60c88391030610dc14a842d01ce0ef437b8abb1cc216c42118075218a4b4a1dec1910732060c38785930e8e17da0c8c43703220e5411c80d308a106460c183bd12ea0a4c37b81909307164c4bec7370e82119237bc6f10dee17543cb4191885a10dc08380d10196060c55d8e610b62108c991814903f606442b74975830610dc4ee842d0df62aec73085b10b5e262c4b845f78df611921dec183086e164c3a8874b0e7a1d1c4ba80d1019602e412081070df6164c73084650b6216bc1028007196e2ed42b78127077a12e42fb497593ba0a54232842d068a081c32293e1002a00941688145039125c6930829526d625c44b9ce1f266925c605684228fc31f84155496b8c3e009c31284cb0a7e3fc436e49658c320a524b1cc1d03d231c24adc5230db925662a2810a82ab05545334953a146180414a495186160d2a4a6c2750515251e0ee916d18b524ee1138a6e926b49846e984308ebb46d403a875c926729541608c34925b0a543d285450a9a1d5c0d7870f26d64cd40568423022610c2495c26b069d06ee0dd90e08fdb04e43f6491f821e24d44eb4123a5be2f2c091812113ad0eb65ea82b918d902de1d680b6923746d448ac0e506b50f068da83c117b20aaa489c4751e3d24464a188eb0cfd242e36e873d0cfe250c3e083aa92134e2417344d98a3a25220c1ca2904d62dfa05bc7f31bd631140c18b3318822b3405b84d92141241e0fd835d063d02be057807691ff220c0a588e9024a0c7a1b5c36b113e03da1c6cb05071a)) (q (ReplayFast.packedGroup 6 0x644818023008e043400f817b003200ac05b838f01e60d1407d811b00a631e208dc39b18561544486405382c2014a07dc34507360de4039860d064204cc0dc8c2b02a20c540b484cb084e194c23680fd0dfe03ec1c284d5190d03ee56f879905c603ec34488c5256903ee55a82b915d903ce01580b7071e0064079852705a503ce011804706961b3405b828f0056066c08680f5048205ec07982fb11c2239440492f9114e22a43e8880510c62f9c46540f38046011c1a5802b016e043404680f5003e0ef4120832101e6074c0cd80fb09824bd417540fb86f237cc1d640f38046011c01580b703720d2c0848111011613d424540b78056008c023810902220434045808d169a068c05b802503a902de01382330d5500ae011804702120444086808d02f60064079811b072e0e6401580b702aa03ea05bc02b0032046c1cb83990046011c046810d02220424079817b028a03ea015c01902360e5c1cc8047004602dc015815586220d74615402b823602dc1a28019072e0e641478023008e02340868111021203cc2da802b121e0ddc615876f02c210e205bc01902360e5c1cc828f06f2008c023808d021a044408480f302f60c841a580b7028b149c35740b78d9a0e641a882410c1a1c6417d88e111ca20242da92f9121e2284454837710e220143bc876f22be218c2e380b7084e100208dc0190046011c086801f004e0a5430089b5011a0434088810901e6046c14a802703920514012937101290516355828505a1046e1cd8c2b06220722079c1450242046c9f180250f0a1ddc0b59370808f12cc023802302f6006422881c501e60d140aa838f05a203ea0aac52705aa0722079c34b0736071401184510966011c00f817b003201cc3068321006215940aa8a0b11a203ec18980f306f20e3c8a5847121e212043d68549078103ce1cd845105ae062c07987ad0a92153c0ed41c580461144023801f02f601240a581c50417130421b41c5a4f6019c03484510092052c6c5834b07360714241939509960894106827500ae4daa0e2d27b038a06e410640f3831603f41b48437052a08941068af2808f007c011817b003227bc079834508a2285c02380fa81e7007c22182fd051e0e6401189ef003211446c5834b08da082c3c0877b2622241c97d8311084221440798bc884170e64105843987322fac38c84cb099215143e642fd8886008c4f7801f06420d2c01882fc8843108425780f685fb4a5c14a8073096a132c2648545094210e417e44b587321b245f58369139210da259c01f142d12be2a6843688db152c3d644438046007c00c839708864a5c14a44438c02362c145437389a6108a023c52705a9007e00f828f06e60ab200fc023003e011c14887e11b6e114216bc52705ad014e02985190a4e132416b8bea855311e4489401f9116008c14a827f24c215cc1ce80190a4e24d422184310552005c00f811106762d349f181c888a3005c849444d95121322221c64506e610c41f0c2810d550ef636a85f51f7616047db43739b6e39021b5cd3d034a33721afc4b1095e138217eca0b11a228ec10c911923ad0b8e55e82b915f908ce9b8811484170c4c1af80fc83f71b0414a417b80461b6400c81fb02f6008a0fdc20b004601ac0fd863103f6008c035801919020f9425e83e31e8e4c642a8807b1bc61be41058dd301ea0904086841705c608cc0cd890d18564d94175c59f000e1f2475185ce8467008c64093191e8e01ac1f1841705c6044408680e70aa201ec6e9816b04660a54615853713690b8e28f872505c613b20fdc023041600640fd8427190235920fdc0230032082c0fd84b50966008c0358c810a4e0f8c073811106961eb41cd836b063d0b8e3bf8c2a85b30e64168420b804601ac04880490032320421b893526320f942a284bb097e4d742fb420185021f820fdcc81262d05ee0358c810a4e23e41f284bd251d05ae1cb839908d90066011807b04160d14379817b040200643c4877b0ee60ef4088810902d613042a2878f084e216c99d839501321abc07d416b82120444046842d02d60e441ca86a703f505ae3228109022204343c4877b0ee61e0430f8625004e0a543e089b5192a21649f086a702d612c4485420b82f60804011807b00321dcc1a5872f044e00aa0fdd3e301f505ee100802300f6022c543801880571e0437240198c4a0064373802300f60804045802b084e0ebc39e84c11ba61bcc3d083bd021a151436e83950132001c2cf852b0a8e0fa4665402b877a05ec31280190dce008c03d873d03fe16dc100808d0de61e84086842d03f61d441ca82d90056082c250402b889a00ac36842d9840a131404c84b904170b6407d417b804601ec1008dd300320d1412086f301ea0434216841702f60e64003936504160a3c3a883950466119c25e93170ad60b4c1718cd9176a0bac66042e3807e0efc42687d3100a03049a1886305c508ce3ba8007098a026427884ad1372167a105c77f0c5e216a0bdc10d00f6374c1a286e7130a262c105870f26d612d40b5401985fa05ec3d283bd0bc21d341ca856f0466006407d42fd840205ec011845100f505ee10084cd099605ec3628373046625820bdc20126a6008c26584b5095a12cc266807b0116023430f862502f6262c01381c709420bf41a583f5063d082e086861f1856262c01389b50529) (q (ReplayFast.packedGroup 6 0x81414584b9011212ec012899b08c5094e0108252850f0de401084270b7205ac129c0fd0f4a11b20b5c39b0042132c7d992ab09a901de21390cb0212043403d8265044e022c04682410b7201cc01080f50baa176c3d48077046209cc30c84bf01121bbc26086e3133a10fc5408439089a17ac2b88609050e1814169845d093e0f4c2658007084208643e48e1502d6173c2048133095e3a8c196850304a62fd2226c0210baa176c21f86190462267449c844d090e0e741cd878907320a2c012845f05b219fa243c02101fa121c99d867f1032245a226c77b0efe0d8c33d8dd3211202b221fc601051e1e5c3134421804230bc6238ad517fa31549278c4e80ef01ec6db85db0baa109c08682650b7201cc01084c1097e1b8c14c843f0bfe01dc986842111060084265844d0b3d10fe21f84bf084e36dc2dc807309972b5c5658ab110ca2b4a21fc07b04ca043421390cb0baa176c3d48db7098212fc14c86e30dde00840448241052a10fc39f861f072a191c2108099278227143e7844d82760cdc677443f804203d4014823d0a4e22ec003877508ba167c2e787c9081216447518d4f108e140c6b943f58f261cc21b6c77313cd0d9e32c81a7834e2e921a6c02122a10cee2c988451cc10c6e2d88d7485c311a42fd42cb889a0242043c037010d08e62a286690111081e421884d109e1f4c76084e5087d01be377806e83cf188c00f4183895a1b120bdca4b141e25b45324149962a0adc511413980d649ea091c4c10699043e5c28b8109f22c0a04ac1e7012903263ce81f8812b032c010826b1a32007c1358095019233ec070822314de008414e8299071e21ac14593e10ad227ca064c0cb017a0d2c1358095019203bc0108507042a1422077c0210cf9032613580cb012a0a7405e834b1bda16e4010893b0a0e085418f86ad06f200847d987c50faa2a4a04ac095004e032c0268107021e048c02b80f7019227b2065c26b0df609ac07780cb1bda0524010817b003e4da42d785b1127d03be0a4829d019704e4077826b0042141c6cb90cf0196052401380d1069623a4010801f052e041c08784e113ae060c1b683670eaa1dc448440ef84d6052401090cf003e04e4069875b01a2032c07784cc8273043c083826b02920084867801f052e034406585071b2e009c213834b11d2275c0c1813906ce23cc5f583f52791060e62d833b0a22374a0a4c14904d6008410385930305081e0a4839104d602546f68021053225cc103842d0df6498414c80211b2e141c1a5828b003a00944738beb063e4bdc3c090fa840f0a641c88ded0042089c49d87a50226134c070886b0516081c2b08464829309ac04a82e11bda008414c8149044633ec11c82d701c221ac14584d3040e141a0a4c26b012a0b840108ded072e033c0f3834b259a177c2cb8509019e2fac14c827f004237b411381490afa4f020f3c6fb04d5025613580210df6365c18d80cb01a20d2c474809509962fac80589d6812b032c068802106361bec1a588e9051a36dc14980d3084e079c1cb87a5044e00840838545012a15020f3c427044e032c06888e9051a276416588f311f64f240f38beb07e903be010842d219e204c265810701dd14563d084b30ada23ba27aca3117650c462cd801e859b0ae45ed417b844e008400f8ee91d6247645378295002a18041458b170e1e05ea082c4bb142502561888095020a0b344fc44f18a962632276d33500ea0e4435e40ef91b203bc48f44e780424f02270c0cb021e041c1a5852511e60084365842c89b30b7c35b80fc896f13444ae44ab8bce202c2558593143622244908522896b2a343fa44b38ee61dec3aa44af8b16474c554449d91ee1b821f2c5a507c90f9e6cb9302876329fc1f342f38dd61b7c29b88ed05e6190439b83b085df1d2c17740b18162227c304855c88fb170436b446b961a4412230c0210bcd116642783f688871cdc3a085bc887327dc7dc44218c8e23d2204cdad1b75100e076875c88031ddc92543f5a12e09aa1e0c01f05310dce14280b506e505264ee8d7d02910ef601093a702250e9e143829685b30b6435d43858a3e1c944e384ad08f90dde20184e686bb1b1c24e4315862a4caa10fc21f14c10c561608a8a8627220c20242ff8036248424e414b809a052a06cc02501b20a2a17ecadd0582283a17dc7030e02306a17cd14112c902b61458c5b015a2c7a17bc98114c104860a592f502410bd671a8f2904b63b6a179c67926b90bc67d08833207d0bbe30f8747115d015e0ff805685d7093470b42e3a53a03ea0bdc7a5146d05ae0bd84ef02d50b5e069890085a715cc22c42338462264a112c2a7004227420f8c10d0811075625b886e80e3004c03841d38e8a27d20e2c46b074d01be2ca806e80af07c402b41b9815625520c9c7a11539062e1c48b5282f70ecc4dc416b876626ea0b4c039101d058607d83f52151055649381dc8287050c0a0802e8243048425c41458f4a143428a40fb828a03ec0aa82f91db5055617982f11dd5051623081931f4e0bfc76c411b8ee214fa07dc2f505de0bdc79640f394ca0b0463940b78b360f1c26c405394ce0b0463a4047803e00ac2cd820b078500ae01585070052007c2cd90c9002a2aec1e18ee9054e10dc49a85170f4a15bc2bc402b869e007c53b826a804706bc6e0401f8046121400cc02300f6) (ReplayFast.packedGroup 6 0x46d406d854d0f4a146c08d877f0eae0f9c134808e823701340a581150992107c08d8120831304b486c80cd009a036c0f2839515321e9428d8e5908021d6c3ac922f093212345d283f90e1e302c0ca8189072a146c3ad8499025a034c0e6c451196506261368ae9119e0622096c395025a0a720c4c6ed039904b61ca86250c3e43643118a990a3615340ee8187044242cc8ac80db03ca009c2fc90b7025a4d2c24c82e2825b07740c490b3004e050c5a684c9039a04b41368ae90dd90676134807a81b7146c1ca8253033a1a6406d8401004e39640db854d09820dd465886ef03ca13049a5831907560ebc213927b04da2ba45b484a516ed094e2a684c10a36067434c86ef26960e540f280270f4a188c30f873705fe094c1428b4d04d90a160698af304e1094e3778534833b1534260851b06ea0e540f287a5035e1d5c3bf819c83cb0e5428d81e50de61d6c86c81e683cb0e543d2851b03ca43640f38e5908021d6c24c8ba5269649ec49541e5804e426406981e48467277404a419d833a42a206dc6df01b508863d2851b090612343034205807a4c746a641fb8eee1dfc3ab41e59afa243403d41d58f46165439b861b0caa20c432841cda05e40c481981cd2055057e334842c8263055c193869c825705646b440bf94ee007a056c335066e2a8a03bc07b011a02fc2ed90c9025602b40888109021a01ec05f80770042057c0ea892f15ee0a6409893ca83ab0cdc05641318116023414081311311057e0ea81e5015a0444084807b017e022c04685b903f61cd409883370042057c56782b9040a2aba0afc79f00e6057c15c82331c5a0f3c1109261156108ce1028ab484432acc102c2811b6d07ee0108077015a07ec21641d5815a01ec1328a9703aa07ee93081fb057200844fd8adc83f72ecc1968ab083cb01dc0b5412b80ee04ac0b5c2211135057e0108adc825704ac05685b9066e008456e860d1b6618a43168dd3156104ae0568077066e2b6a056c0ad03aa4984086807700420eb46f98379052902b60ea812b015a1e2499b90fa815b01ec12080ad04ca02fc2ea85db011a022c08681d5025605ac753823124c20444084807702be18f44da88590dde1e0423384c518fe12c44418a1e82d708c4205802101ea001c762803d02be18f420c903b1afe1b3c82187d111da200c0b5823482bf08c487d84df016a182c5b8897300ea00bc4908713059e116a095c0ad0462075403d92610816099405f85d50bb60434045802101ea2a1c6f18caf02be001c762903b036e00f46bf812b2085057e65780bf1bc601ec0458a87079a08c408685db0baa01dc0468265048216e4039859110c620cc02288030fa20fc442b888f02be330c37a8f47016230aa0afc02101ea3a8c06086cf0336026c6d587f3005e0eb40db84551fd102b611881d5081601ec13280bf0baa176c086808b004203d46928eb31f3200fc0568a871bc632bc0db8f9d1afe3e94095c527046502b603d80bf04ca00849308077075a3d8c0868eb31a4a08c420581110212176c2ea86cd048203d47cd86ef1f4e057c7cf812b0d560dcc142828909621e2c056415f8b1a01942d5803f08de199c1df8843109a21243d8880710da1f4c45983d70cd61c8400280030d22057c1528a9f0891075603b836082d7163c2c8904482ab001c7538bb4825b204c28385931cc224dc7e040bf8042204c6cb850700ee01ec04682650482432c0868109022210b405f81550b26398455d86270b5e16c487d812d051e262c67080071ad6330c6d38d2500ca0114894415580f6008403b842d24c20444084810d1026365c045808d15020a640aa816b083202d403a9337005e1c9c53a84ec82d700c487d415580f6008403b842d24c22a041bc80bf04ca16e403983cd186205ac0aa839503ca115a096c1fb052a02d4192812c82d71fcc0aac021075a3ecc9e08b7515ba172460240bf80ee01ec13289f0811311d4753407780f6099403b80bf09922a5c01084270112141c0b585930c4e1e9473085af02122edc55d88131b96432c08682270116023412093c1216e167c0ea846506be262c63f87370216055405e41d581ea08140038cc31b62349425c83b508ee3a8c677819b234902fe03b90cb00f609941208467017e0e6c00390b703a73a9c69240bf89760084213808900ee141c0b585930c4e1e9473085af00f604245db8abb1026432c086822701160234232898b0e6e1c343878155017e4dac05e84a082d7008403b88130a0e109c6e590cb0212043403d82270b7201cc14c8a8106f2094c2ca8089050e26d47d981d3097605ac2658c2b02a213520e9c427219601ec1328dcb00ee008440982530b2a089c0848089050e3ecc264859f152e42dc0e9868d1b75074e03b807b084e432c6e580210a0e204c12985950992043414c82270212022414389b50abe191c30c8a810116023461581d503a613c2143c08b011a0e7440c8dd3005e1e0408a812b18fe310a129c42700f6043414c8a8100ee00846cb8dcb21960424045808d00e6177c94084290b5e44ac129877f185605441bc84270532186411385b9004202247d981d30976135426541d385320d8c3bf876f0042204c6cb850709920d7c2cf8b470e36074c090810a84a7008403b85df0b5e365c084807b08524a0421386191026141c6e5808b011a01cc14382530732))))) (q (q (q (ReplayFast.packedGroup 6 0xfdc5ad84f704ce025499f9024806b027c8148f950b163f54121803d006a2aa202bcf95013e40a42c58fd50486015c7618aa9100620043e888ad00c640843d786ce80c73e5404f90291faa090c02b8ec315521ff43d882a11ffe0a7c6ce931b0c161b0430c8075016a37644b9901f1952102c0cb85ab00ca0f5c73284a300c6407475383e908ce409c24f84c880c73f547ca824315521ff440387210616200c3e38d9d00c6409c8658e670312261c80a4063827e399c02584e880af3f541508fff00ae408414686c080af027c8148087204e19347ea82a11ffe3e54021901d034e02a41188f95013e40a42c58fd50486367411781791cce3c348d3806300ae050a021c58b008621f2043cfd505423ffc14f8f95013e40a42c590cf203a21f440088ad010e399c086828d0d824084886864905764caa043d0cf203a02ec80f83eb010d02ee7ca8fd5219e407443e8801115a0a847ff809f2052162c98d90210572443204fcfd5013e02ec15082911ffd02ee7ea81391cce016c08c865d0b263e5405d901d10fa1ff440380450b22090c3358329203e1684319864b0bbd04e608c8f951faa02ec80e887d0ffa201c438809f04860a447ff82a10cd622e480f8caf204104667ca8fd50176407443e87fd100e027c1219027018a399c09c829104d23ffc15882a10cd6407a062c5a910fa1ffc3da87fd100e164412183ef04c6358c22040bb9dd2027e7ca8ec31faa090c05d809f203a164443e8d4f10063ffc3e880c50329027e05d8f95007a3f542cd8a7721b23aec73391d91e1a409402d847f034a408c00183a902321f2c04f8fff051e072205dcf951faa03fc7338a77203a21f4401884b04863a9c23380f51b3a02ec8118d7b178249ec812806700d206ea05dcf951faa03fc7338a77203a21f440187d10b22090c05d86db040a3ffc81080c5851e1b0205dcf951faa03fc7338a77203a21f440187d104863a9c233819b017623c47868477018a409480d87511acd069e40088ad19a906567618f950d9e4082043cf9504aa433c419901c8023161412d822f07da004202ec58504b60fb402e8086831303fc1278d191e19061e03b809682970fbc326857f02d215541dd4139829631247ca902702723f54454880510fa016480e8ee91d85052e01080be82733f542d482570b0a04e42e68649017d04e653b901d10c6200c425858507d2407c035813915e63c346c58ec317164084102813d16c9015e16d80670026015c0e1820c828b2aa413b87ff0aaa4d7a0a0cf690c92102c21840b7935a0f92017c0b701a600640598023005e10da05bc3ff0033188c05b80b300be006413440b780f6188c01184370046088c06983bc816702dc0a083ff0b3a12540594141872a0a741ca8ba923ed046e25989e480bf008c02f822301a601dc1de40b7816e476202fc05f004610da07bc37b24e503363a1873907f2194205bcee9016d02ce06a8eb881274c0407c405f8042008c2178623072a0a7402f80930a3a46c431c87a3072a02e465b80b3034e3fd2059c05f012614748d880b9196e072c0df80cd0c72188c1ca80270e1e1c2c26e80b301ee108c26d853a816703c49a340b180b6091404340938c72188c3d1852d072a009c3ad87591292165447581b90b62236c211405f80be074431183fe80bf0e543d1862310fe1d6c2ca805f01261e0c07c4093878e4b744a4405fa196188c1ca802f18ce09941a7402f872a00bc3c4836d00be0a7401081cb037e024c07c405f872a009c25986350c6e006c1b6851d0c760a5c6ee828b151a19cc9818268805f1e8c1ca8027005e198c14e887f124a07442fe851d06ce3fd2017c021012e03e2011c7a5004602cc01082a7005e046c37786990d26017a017c141004600bc2a687a50a360e5472c81db245e02c414b4141816600841538023005e15343d2851b072a252406a91a103b61d6c43f8595191a061c4a0412d897628d2059c02f0a3602cc4a4412798aa0b0452d40b38166109c1538023005e15343d2851b023614b41ca8e5901aa076c3ac81b903fa249c385842307ba0f6c00d869f0991048613585748237008c28d83950eb5036e1bd8c16816710c4017851b094d008e1ca851b005e008c8c686230861008e0598a99005e15343d2851b084a109c153839503be3a340ed8ee903fa07fc0c3862503ce187c06a89270046036c0e386970565036e153867105e6036c21187811851036e20e83db0bf20fe422140238c4a008c08d40b3805e153428d85ff21620e540ed402f81b602cc09085ff005e109c189402f81b604842ff90b10a9a146c0179357177500be06d81210bfe42c42a687a50a3600bc2b5839503ba1e5c8329322805f036c20c841708160a9c09085ff21624364059854d0f4a146c1ca81e50c4a250c0ee85a101724c8c055804d199a1c340a2812722fa20344d693eb005e128c670800707262ed402a88630ffa1ec440383d7047e369c1868d8c8243036c09087a50a5a01d2090c0db0f4a146c0908ccd072a100491786030535048605987a50a3614b424691870e121d4a059c0db0a3612642418ccd02420e542a6851b0eb602cc0ee4121a646073c3ad40db8f4a146c1ca8027025a034c02680cd0312188c21880db028212640a180eb035e046e3cb83dd0845036e1ca8027025a0624312861f03ca0a4431180d30862) (ReplayFast.packedGroup 6 0x1f44456805d032e3d2c7a191a700c2000c21884190012390c978856100960a6403a80b508fe4b4c22889310515000e2d38eeb15521ffc3da8801115a200c3e887fd0f6200f42c2800101ea02ec06080031dfe002c3268d570c324dec30a8add1922102c1eb406180122a0c721405d8012390c7758a771eba01645548801115a200c3e887fd109e00f47ad85850b750166004805d1c85013e0508aa903c617bc10284fb095d00ce2c28861109e2014455815b0b8a4432004c0091d563d6c7748f5d0c9a061c77540099eb600cc07f80091e96028406087d1100608bc77540099eb603fc6bc8f431a123baa000c6490012390c0278f5d00b23aac01980ff00023d6c2bf813f1e86013479b8d790f223d2a000c0091c86016475580ff0066013c7ae864900023cdc0308eff1dd60954419810107d63d2c98d8f4280c316245bc40059002140c77140018012390c02c8eab01fe00cc0278f5d0c9234547758255088a2c643fe8803100220743e387d1103622b4161829f1ada3d5c3c38d4f1d46001406086150ab217ac77f819f0342002c04d809d0516020c1a880cf00020b2452092a480b33bac02c8f3700ce3d2c86780091c86192403040678012390c12a804f088a00dc11a8801115a3d74324910c80c33d6c0088d791e8501660048e4304aa013c2228037046a20044568f5d00421924689910d1e9601641f783eb1eb63d0c2d8831b26363d1c03688b502520a5a02cc009022e390a027ceeb0012390c32e804f1eb50026775805b1eb6002477a824700d63d0c0d2806900ce015400980210c92344c53b8f5d00b206745b792d7029e02142b08fa91eae447c0308eab116a04a47968729028b051c5334061803a161405c8145042a1b34768834a80b3091c2c28061114222a445287b1100a22b44498d4d221a184c2058eab26523d2a004c0091e86069402580210121002602d8f5b1dd6161400481831d563cdc01e80590ffa200c400884f0fa222b453b81971eb9002615881a91dd6016c7ad897703063cdc7748f5d25c606546bc815f1e96102c66a88ab1162213c402800902b5060e01081a703520ecc775805b1eb6016475387ff0f6a119c4bb81a900b63d6c77585850c923bd42d485cb0d9a1334264842507c6060c4ac41afa6363d2a0d4c05b1eb6095c77541a795e63aaa0d2ceeb1e6e016c7ad86491029061e0088787009a3d0c2f78f371af23d2a058ce4300b63d6a042c05b1eb60fa49788f3680bb090403d405b80b6432c79b405b80b601dc0c3824104ca3bac77a8f1d10fa1ff4403805d1e8619ac390829f06160e8a02eceeb1dea21f43fe884f00b601dc1538d1300d61b646578dcb0b622bcc7a5840b1d56028476083fb1eba17ac2c9833b0c4d016e33086590cba3d748658f3700b63d0c77a81870b5601943248d13048209942e985d91dd63c7443180430ffa3d2c40387211c8e0c3477f800105be2dc202dc65d1eba19246578eeb1e96010c77a404f9dea094402d85a9006e16140ad83290ffa201c427823f00ba02c475580851e6e013c6bc83c51dd23d2c2338f5d034a3ea423f8f571ea23ce426883a507f9069612885a9006e056c3ff87b50f6502c677a805d006e09440ad8801115a200c3e887fd109e16140588f5d032e1a5479b41979af216ec7a5405d84a216a402d803702b61ff4403823f10061f1c3d880731e8601741f68bf100220f54684833110e902c601b8ef504a2056c40187d10ffa201c02d85a9010a3cdc2cd8eb11d7600547ab8e4701fe3bfc684828f1e863cb45c581a91e95021612885a900b600dc0ad87fd100e08fc3ff87b510061f1c2c283ef0f6e021403080b10f2a0df20cac7ab119906262c98abb0bbe21cc640417995e64a5c0338069118505564f7826a82970cdc5654147856e2f6a063c499018e02640118ce4809b00e40a540359efe01340e780350efe1e243bb878505261a82026c035009a436405c88bf0459013686c8007012602e45da803519c221f4401884b009a0554170846708ea4bd470640c589fa3a9a049c24100f61fe201ac0350736051c052803526aa024c6da8d2519c23284062885e828f00d403d4093806a061c68c86ef0126179a01ac147260205e40a386ef09324c042ca8785009a099c01a82cb099a008c987417980ee099a0a3d30104d100d60268147006a11420aec2e7063e03446f641398b3207544be405d9c8601747a14119843a455a05dc03d268502a62f891112215027e7a381b70e22136418b4087a3be2352038c38706f62ca2031c65b0b260084153815d07a224f42f240578c46210201ac0770339003e07c85e680033f547ca8243013e40a42c580010ffa21f40bc901d21b23c32000c0012042015c7ca809f2052162c7ea824310e2201c436866b203e35e498d8417203a3ffc02285f1197e09ec761800b001e451c19484cf0936155c251844b095a408a000c0351d86015c7ca809f2052162c7ea824300c621f411a901d0002433c8138cd5221224a2031c0351d86015c2bb809f20523f547ca82430ffa200c4008871100e212c45688b90cd633547ff901f204e02a42d890cf203a4e1c031917304720f7c81282e1204644840384063806a3b0c04f90291f2a20044568cd5204e433c80e8fd50486367402b87fd100e19ac80f93871d4e162c88686490bde185c427840b24c2)) (q (ReplayFast.packedGroup 6 0x11fc025810d1f1242c46528b6f0122237c21b40638e1a018c028404f8b16013a044c589221901fe2c1848880a31e9403f404989fa012200ec021003900360068050810b00d42fe40838036344203fc70d16a101d6069839500d101b64868d7c80d3008414e801d0529019e010801f062209ac26083c880c3139c440405d8bba188c3ee86f31d35015e311805680b7176431183990722130c43f83a7019901661c587992012234c1b2883b0c1a1d9446381950b721b4a02bc05f0f462172024c21b242500f60828e26806702541a3401d8066089c00e8291007a29ba019c01d005349840af401d8c0200cc00e8049051e00a458b801f0a8a1cac07d40298092180401480490c020a4402b8b1700f637b41478059003a00cc02e80a700660074024828f00b2015c3008b17014a2f9402d405d97ca0d0402dc38d206640ac81b80891f2d015e02c828f003a00cc300805700b20a3c00e80330732016c08481110be603ea02dc0490c0200a4138405980921804188862680930a44019860100921894147803d00b208cc00f90c9002a0a2c387885b069d016601e82671081015e14580bd01f501261488049007a2772024c75100660124249848f003e03ea024c54523b2007c11884cd05de01dc13384aa803b0064147801d01ca0e74111823105224f64140807b0d560454097401d84461804148871f00920074147894703ae189c293831127b2379c2a2851f0e5a12d47df90b9024a2a5c8bb40498c021c7c148828f00fd007614882230c0200741478545128d007602483cb00ee0a4411180330c021334262801d00ae016401280e1016a0a3c00f894711ae252c293815f070a108a02cc2310092249c03d82910446180414786ab0516068c09290068093180400a804905ae0a2a00ec223003a038c0b3894c80af0a3c14882230c02147c4a34033806600f603b8a77007900ce01986010462015c39b8741052227741e8801b0271015e2d18033851e16643008231052227746be805904e22f94019866f0e961cdc3a080190786078404c80fd1bb2470c02b8bdf083a245452840578efa043c178403380b209c42cc86010c4e166434b803300ad016614785990c02007c6ea90a307861cdc434892a807b007c0ce40398cba24d200bc0590c46007c9e0839d002e00e40c885ad1ba6011a00bc623003e016c9e086252192005c01e83c7078626c430f805d0e9a1cdc3a0869f11fa06341ae82d880bb007c53b8ee9186a011c11982bf16fd016e311801f14ee3ba42dc805b008e08cc57c405b8b7229dc31283c30c461a6c09040598c4630d415f8b7f007209a201ec0b304f900e602f8623186a26c4312861f27820b041ce8a5500ee0394214856b1b2e0cec476864506b60a4c068809502c100ce072842880271154115400b8f3a1e4c63a4009a4f6075a002c96904dd000e20b823880033bac0018e43007a3d740048f370002344c02c800b1d5601344198f5b07d63d0c2d880051e96105c548852f27260472002c03d1eba000c72180091e6e00140058eab009a3d6c02c883307d63d0c2d88f4710c620044568ea708ce041c01c8d131a721c740098545118614a2009c03d1eba002479b80331ead002e00280f50006390c02c80091e6e00f47ae85891066353c1f58eff1e86004c0d74005800a00240058f3680b3091477a4005800a3d2c0048f370006390c01c803d1eba00041f783eb1eb63d0c2d8933f1eae00cc12082590bce178c3dd8f1c806717bc2c482351d4e1ff4400884f115a34e408584f7095a0fdc20583de802700f47ae8003002500160018e4300123cdc000800507d64e0c7a1400580123cdc30788430f620004218840b082e3d0c7328ef48007002479b805b1eb63bac0018eab021a01640028f4b0156219c1728f42800b3bac02d8f5b007a3d740048f371dea193402140039dd6002479b803d1eba16240018f57000a016402780331e95016612080968067000c775805b1eb6002479b88331d4e0fa40858f43095a105c6fa4005807a3d7477580091e6e011402d8f5b0b1203d403d8241046a3a9c751864d0009000e02d8f5b007a3d74000854500663d2c21b823900f6105c12080031e8500ce01e8f5d1dd6002479b804500b63d6c2c48001040e183c0198ec1081610d407a864d0f2100f60048f370002007c01e8f5b00b20fbc1f48e431e8609a4158405980123cdc775800b801620ca01ec05b1c860004004801f1e6e00f41f58f4304ce18ca01ec05b1c86000401e80f501fe10c47558291236a21e201ec0091e6e3bac02d8e430b22110477a400b9dd6095412b80b08013002c004805b0002344c21b815f24c22104065826680270404721400b8012165c1e180011a26002c7ae854b098211949b492810ef2320402f870f131601c4796400b8012165c86480130786002c7a185b12365002e775858b0012165c8648017002a004c8678eab078600046898ebb0976152c2a684c11eae11942f3850704822aa40278ef50ffa3d2c403840709c61014390841b061621ea004c0011a263d6c0048e4300963bac2c2800b1d563ba47ae810d235647dc153843708621584724847f0a9a3d5c7a884511b162bcc94b820d01d601a4094827521624984796828b1e961ca425b8efe801700247218eeb007a02e47ad8585000229dc7ae805915521ff44018801109e) (q (ReplayFast.packedGroup 6 0x4cfc0378f2708ea0002009c00300262a0471a4013800e01a4001829700263c7c76d80451e56162407a825510c6200c400884b115a005c79480391e4216c498d8f23119234e4233871d00de3d1c00089d7055238c4793403987d6449a00bc0031e56004c0268f1e8027004c7948597235601a2009c0f500063cac76d8a811c6a34241178f21100235e44568cd51e45000e00b80031e52197403b808e8007001c01c8013002e29dc78f854507d23c840018f23007e188436c802700d6187432f80b70ef200841588241047205e49308edb052a362c1458ea708ce226201cc01714ee3c7c0488021017e052c78740179c6a005c7948261012600e40428f1e8127004c1f78ec91e3d005e00380130cba005c0c480391e3e0fac79082390dc61bd420e85230479005e32e8593002e4b640498f1f219e0a52049c65d0b26005c3138091165a0182009c01300733ba453b8e351db6095474e80ff00d228cc504808e80273c7c01c8021002619742128f2901220fbc1f48e351e420ac46fa8241095a02cc76d409194aa0af4042c8331db5004e01c86491e3e197479480131e42205476d40138072057c205865d1e52188c3248f1f1e4e105c79180131c6a0fbc1dc8169186630e4421855509e61162009c0070072057c20f84170cbe195c310861d0c46008478f8f27004e0ac40358241016e021438883d90122024c23384690026277c79240939d4e3b6a048caf303bd0216120862300423c9c4bc82f703be0a448db8edb028e031410f403980720214047c43124c20c52042c01d021a0a5201fc15f086e102c07a801d021a3be474e80a3007e10f201cc0851e4600e40af84370816007477c80a310c2205c3cd88b8807338d478f8039084e007c787814b07de0fac7948f210b62425c25f9368807310c418a864512660fbc01c8f28810b3c7c0478e35010a024421884171e420fac49940918bfe109c6f3935706b502160af843701ce105c20c801d055e0212047cf1f0122057c21b80e7082e106400e8077055e023a048c5ff0122109c17c409188620c5420c8934811f3c8479483e900c1021e84e807e810b3c841f5806080cf039413f82aa80ab0cf47a4404784fe0dbc0fe8086806b0d3421b4007800e015401a8267219609a201ac035008e0154033878907360d2c971820a806b011c02a8007073629dc13582670cba00d4378834a808f07fc023810d000e019c247849703b212543bb877f14ee1d4c3c4878503e1011e02a8007041207dc13585971cc500d602a8007008e00d202ac39d0122023c0428067000e0e640fb81ff00aa188c758801526d6123c728839680ab02441ce808f010a001c3c487770cc60a7468c8067000e1dfc1cc8777091e125402a4085800e3ba40424091873a00844204067800e0e740488067011e01ec8fb89dc80cf019c00391a704d5024603380070f121ddc11b4067a362001a02ac7b90ea60e5a01ad0cb04cd001e05d809d073a0e6402a9335006a338412680070b060e6c033801d06961b34379809119ae351470082051d4e02d40cd919f1c29024601a8ce1049a16a400385830c9a172c45488a5100a22b443e80cc80cf019c02a8399073a02441478d8b26d5024601a85b9073a1e243bb86630629019e01a85b904d64d5202ac0350b720e6c0498c0d012600d4670824d0b5216e41cd80c7176a347415080bd114221c44038cd11172391c3358d451a6a01546988867082e0ac400a815f0122019c1a540bd99c2024c01a824d0b52001c2c1839b017a0d2a063c09307360d2c67080350b52001c43e87ff0f6a024c1268583017b1b342e586490781024e063803519c209342dc8269012635ac6618d2505620a8405e40c78642027205ec55300ca369a04ec0350b720674049c0350b720e7413780f913ba023a01ac09d006a02f46bb80bb19a60e741cc93351bfa37340498d4126ca08140cd8070817b02ec063839d019e0a7205dc0b9017500d601a8273013a32dc05c8294806b09cc04e80350529027605e809d073a32dc05c80c70196033e32e8314819732dc05c80c7073a0c541ce8cb70172031c0658198819b443469a40cb8c920e741cc8cb701720a6499a8007007e09042ee80cb019e119c35280cc819f3a9c5b18d44819b338464480b5008633fc23d8e0281970904324839d073232dc05c8299266a031c003803f19c21c7402f80cb0e9e05241b5887d0b223a9c3fe8803100204f442787d1115a343c2dd8cfe8197032c6a28d3519122a6a065cce110fa447405a409d817a00d40638209019602742ee8093006a031c003935304ce0e6c0e690b708ce074a065c035018e0e7418a40c780ee277205ec0cb2716366405e8d41018e0b746da40bd9a82001c70e80cb017a338443e880310961f9c2ad8e108197350468580cb1c3a4e3c1748d98819735041808d0a817b334c05dc035196d02d671083011a1d025637d80b50176025428b8437021a01a205ac0bb016a0d1404a8517091e25140198436812b1d6c0fd8094816b02d405e80c18c46025205ec39d00c102d63ad848f01690256312801f008e4bc404a40bb8c46046a05ac3450f4202d40f3875b0eaa467c3bf8515039102d60f38ba881673c7c058cf271e4a11a475340ab81a601b40ec40a78cc2196435140a1857a293a04ec199029e00b204dc135070e0c2204bd13b234e) (ReplayFast.packedGroup 6 0x31cc15f8b98803f004c31f86450c76190c2b989a50062189400f83c3007313040af40318026190c31f8573134a0c8431d877b0106064c2778379072a0e442a283b11bd6170a013c4bb172100060cd8099004e1c540004027833604d41088ad480031a940004013802600fc7d98799009608640188045004e4e642cf4027807e00c4022802700960c540098fb30072013c3ec852a8063009c009803f1f66012c1a18315007200c42cf84bb075a448c295804f81a6088c1ca851d00324f0c03681dc8063012c10c8013007e3ecc3cc8031009e1ad40ab92508063009c01f8315006201d4295404f807e13d2018c007004e00fc01c801300621b2402784ff09f20eb43d280fd0e1a1052013c027007e0b3463a404f802600fc7d9804b0f321db2026c68d08f9009e01f8027075a004c7d993250095009e01f80131f66012c10c8027008a1acc0a9404598be0ae45e84027802600fc7d9804b0946009c295939d0976167a013c013007e3ecc18a8061009608641a18427008a03d401c824101a64f0c1c4868917e625bc95281530c9a20e43b2876b17ae313445e916b01be13bc01381330155012e01f93d4808b183401f80131f6601140b58bf2808b183401f80131f6648e4025838b201220e445e840d0b3e011415c8ab10fb2114a022cadd0fb20112025c03f062a089c38e85510c1a004c7d9803900960ae456e8b410d1242fc069818b09de01b438181dd071e307a025cab1162a1a2485f80d3031613bc036870303ba0e3c5de40458976317a021c217105500fe0108043007e08640108045009618343118bf30289012e0108045068619241128039002600c496b8195006a087c8c88144807f008402180450c92089401c8013006216e401f896f028a1e8c02d403f8042010c02285b9007e25bc0a2403f807216e40108649044a004c018803500be1ab4038803e8093188c96b8034808b004c2df404395620adc507403f8faa16fa01ac0070c461e8c6088662804f20ec41e87e3118e20d40ba86d7082601e430840138072090401380130c92008401a8149056e00fc530805d141e299c19b8793254a20ec41c8821117a130452d85030d1e12440da88d3013617b413b403f8026008401a8149070e009c15b8de5141d00d600980210072009c15b803514c201742608a0f14ce296c3c98389027607e425f8a5c806b0084507853d00ae0cdc010919114cd004e18a803500ea0c5401382b915ba00fc62f81590a6200d410c8337168204d41c38043075a130404c801324b6214c1c8875f0fbe307c41681810f7e0a8c1ac404382b21e7c92d403f806a0c5401382b915ba12f462a80751682199425f83ac806b009c15c8add18ea4a9441e8891006a317c25f83ad009212f462a4035804e0ae456e8c75254a20ec3f1838904320cdc0ac8df3075a05cc09d84c118a9009e01c8027062a2ac410c8bd70f3a0cdc01f83a1107a224490583ad0f3a13045e7813b03f200d201fc389070e2f6c03a8b1480731fac420402780c2009c19b8ab0804f008451e821d004e087c2128ab1179a01f406e8177006b12fc5e84027804214f48c88147006a370a00bc4eb12f10046120807b1451000e0088f29002e3c7c86780111e52005c78f8e9d0006432c71a40039db6000c7958b191db6095400b8f1f00223ca42cb80271d763c9a013c0171e3e00447948801115a200c44280031e563b6c009804f1e4646c423380270c9210dc29e803900021c8c47185051b123be201cc0170fca3c7a013c801115a000c79580171e3e23043f2800080233b6c00b8f1f0026000c79585b9004e38d417a80391e4e00fc74e8aa9009e1ff479187b11af200440a08f20807f00e47938edb004e38d401b85b905ea000c795858b002e3c7c0ad87fd10021ec445691ab25ba1584000872321b63c8c6bc91411ac23c8201cc0031e5619342dc802705ea3b6c0018f2b00223c8c2f7803904ee3a7201cc0171c923c7a008c0271c6a3b6c00b8f1f1af20044790402780060a740038edb0452000c79580171e3e4bc42ce8001004e3c842d3804b1f523c9c8d3847f1e4a071479185610b72025a013c0171e3e004c7c940179dda000c79580171e5219340138f211db621f402187fd1e4621c440382eb26363be2013c0031e56193412683e900ca021c03f82a11142229477c87b1115a224c044840b0071005e00b8e35090a009a01cc6191e45009e77680171c6a004c78782491db621f43fe88070072009c790872106160c34780804d008a158c01f852105a9013600380031db621f43fe8f2100ca16ac7878249100e391c77c8721061a3c040098569053a4d141b483d10cc2152c21b404580060a7478782491db621f43fe88070e420c34780830b008a44b405840459e1e092443e87fd100e1c841868f0100ca16ac7238ef9000e005c71a80031e564d0411c86490c72198402182df16e23c8a013c0171c6a3bb478782491db621f43fe880700723fe454b80171c6a0ac47878027007f176c85b40278b623b6c00b8e350026000c7958297053a377470c80270c163c8c02186490629009e013857b05161c4c06c40399dda0a7c930866b1b963c8200bcedb002e3ca41f7807305ea20ca00bc003052e095443188031096005c79083eb0c1d005e0038863100222b400980031e564c6c7538f2308ce022469c86490e3a)))) (q (q (ReplayFast.packedGroup 6 0x2b741098323007100ce1398db680070b1c1c0818100260c840018213006618ec56e82fd00732c9c41b882d070636da019c00f0026370c6e982fc8007001c19082c706160e040c0800f002615cc09a81570952000c01c804b00661cec34c8693093900ce0038013001e19b410783210302013c019807302de36dc3ef8273276d013e10783511266013c03e87ef192633ac22882d0809f2c9c531404b8e9a012a01cc00f01321a6c01c804b800e030201cc01301321a6c3d080c3097a100c01c4003801e000c04c869b012900061c0818106a20e5c0008c77008a302419182c715c204d40ab8003095249c49b0800b004236143f78a66808b003c00983450d7e228c900803d011d00061098351072e0e0400986cd0f320ce41d0883b104e0114604926115c2000409a87d90006318c16d8beb0e66302a022c6cd06a20c2c1638ab9036500fe19b8013001e023c0218227007e00f6072857324a6047c01e40438052004a01fc323157d00be0038013011e03940078573044600bc9ec8361011a24346158645126204540b180ab0806144c262402f800e00bc2608013001e023c01f822301ca15cc9ec80d3011624342278427097e0ad411c80aa807f003c111801301ca15cc9298279007b0f84012402f800e004c04780e5001e15cc017802300164f646948073011a24346158151007a494c14088e8807b008c19792391f7a06ca017c08f000e004c072800f0ae600bc9ec8d2900e62434615815124720cbc22b403b85823012018c0f1085100b641b882d24aa480a013c2c50e310096133800e803f06540af401b804a0802008c38706f62d046808c1e801f006c3668341001e00440258df300f60044007801302be10dc07391b527b209fc03840118076003c00d86cd002600b4072822700f60d0408993d90aea179c3548011206a01c413f818f02063ba414b4011801e00ec0168013044e1aa400d86cd0bce15d403d842701ca044c1a0828d05262ba40c7904f172e2a8c5c681030c9e33a401391f6801f1d8c212807b0026006c366801f00621eac31d80110cc600f41a4800e807b165c1e192f102460972018c0310023007c32e80108063008400d86cd003e00c41a7852104b900c600380130ae6006c366803106a21eac31d86631e9e11c401e803f0b2e159a01fc01b0d9a01ec007403d802618ec3d581eb0cc500ee44b801a8063007c01080130c762474050401f802618ec00f891d16ed007e009863b00361b342b9801f172600c401d8f4f007e2e6c1bf803c807f001c3d580630e1a1654406403d807616e40108a33043a006c5cd803d27ea20ec4638705171e12ec5728b90807b1b341a0403b804228cc009821d0f56006c36685732342183431186210c3a2e6c361870306fe053c101831d0642035c33a4031804228cc00987ab00362da401891a10c4607a45cd403186a208742dc8b3506fe01c402f8b9a803f00845198b8d01ba14cc5bf801b030a007c5b480431545007e0108a33002608743d5801b003e4684306862317e62e6a00fc013099e2e3400d86cd1d322dfc0108a3301ba0874551834100fa05dc5c89395007a2faa00dc0130ae6007c2dc8045006200b431d87a70bae174401f8a3316fe087400d86bf07a600ec0f98711171a2ddc5c9853301ba0614551807d009e12fc5c881590d0e46ea027c01f008a00c40168013003600ec0af401b803600fc3c980311466087400f8045005a17442eb80130c7615cc1568273050609fc4e18b770e220dfc5c991dd105a20dc05283a0807f006c00f8045006200b42e885d7002618ec2b982bd0f2600fc1568a4b04e60a0c13f832b1386293c388837f14be4774416883707420864507403f803e011437d8031057a00b4022801f002615cc31d85d70ba21e9c1e9871100364a5401d9173007e00e40038a5914aa29741e78a5f0f4e004c31d8a5b0dd213dc21d8239210100fe25e846a8077001c2eb85730ba21e9c31d83d30e221afc8da875d0df6027a00dc0310036299c15e8b9a806300ec2a28021003600c400f8077002603949ec803f0016013a01dc021003600c400f8077002603949ec803f001600ec027c04b0426015c673403b800e013c00f80770026039401093d9008a089c25f90cf00761bbc26089a3029a05c2027c01b004200c400f8077002603949ec803f001624ec0b5804b009e46bc02bc895107e0e2c05683a0809f012c01f8501006100fe01f8b048097170c5ca403198ea0afc5cd401b8096004c6e9804b004200c45cb879d003e017c582801301ca01142b986430c8a18fc00d80ad13a64d841c3883d0fe201dc50d835b0f7a02e472d4031803e012c010805f00ee004c07280450ae600fc15f8add067e00c432186450c7e006c1c38a1b186a0d6c3ed87bd0102389405c8c1f09de170c0c084c1035a3152018c0310097011400f80130ae600b431d85d71246270c14182ac808b2e6400f84610095007e00f8b99008a012e15e8a64808b007c5cc8021057e31ca01fc2bf1681007e00f8011007e0114260800716fe01ec009893b044e03949ec8b0515462e3c0a691f7026e267c25f80ec808b00fc03d801301ca4f64056839e807f004c0148011005a28cc2128b8d01ba08745bf84bf15462e4403e80ad02ed007e00f803f0f46188c331403f803e00b4018cdd30025007e009863b003e) (ReplayFast.packedGroup 6 0x20b4931403d8062000c0108001002e00cc01a8039041e002c0078013008620b441b83a10642228c01e404b86864fd2021c003002636dc13980350042000400b8031006600e490680628073002c0098b41168a2d0c59d821924c20d0c9fa85310d662cdc95d8836806b000c009803500ce2ca201ac0330062000c0098db704fe30843ec8c18806700c400e8003002600e40198067006a2ca46108bf520122fac41d82c5104204d41f94033807200c401a801d002e000c01080010016004c019821907422c8c41b8beb105a445c6db4033807200c401a8033000500e600080628067004c8048837105a00cc906403586422a5c33b4031803a000c01080010016004c5498add157e2b84930804515a636dc56f85330c5609cc13f8ac70e064834416882f106e237480486b306422a5c56b401d8006004c00e8a930072019c563401d82ae000c01080010016004c033925b0039005e001801300ce01c2000c0170026000c033871d00020076038802100262a4c5a08b2904320cdc0ab8b27058e20ec41b8827105a0c3c3b283551b6d005e009800300ce01c40108031008a36dc6e983b7247209cc00e8781002e2a4c5a08b4316520864593883d106e22444168ecd23ba2cfc59e8ac900a2143476b91388063004c001806717ea017459140178e3a0002006c061149d000e047800f002615cc31d800d00ca000c277803124c2015c0a782d3222a25cc0fe820301d200d40218621009a2dbc00b4043800e13bc3618a0121e20ddc4bc87ab09b100d600385d30bb219842c386c309b22802018c007000613bc00680130c76003c2b980310f56010c3118049006a24943a98ba507f204b2021c00d0696003c1348043001a00c4212801300ca197474c8a69216e01c494b839712f60702021c00f001a00c402680650086012a026c5d90c420652025d2f1235609c432e8a68808700341a54031801a000c277806500e2004c007804d000e18ec2b987a30c46012449287530bb20fe4018815e8007019403887f7001a003c00980430096000c02b8069009e004c88a827327ea20dc416805914462ca45a28b3100fa1c0c94284d480b34fd441b882d0026003c88a8273029e07f44b9817f00d6308c344805880d706048ee8359241a31ac37f850b18b101a6009911504e62a4c5638ae10d12097a001c065001a01a45498abf158e000c0d94069801a42dc02580430f56004c007806500e21fdc324879927ea20ec41b8839118e20b445e806900d625b42dc8bf5164630248d0860d1e7901ae3cc90ff0dae1f545fa8b23132e265460486850d061ac479e80a9241901a6009800f0c7615cc02480350b721ab4578404b80ca00346108b4315be0604034804b180d01a6007801300ae428463b404f801e004c2b983210cee494c90082690506013a026d0b70fee003c93e93f502f620ec41e87e311224b2c56d8c0306e230ca006c0070026003c02d866d0c3a18846ed85730d7217743d3863b00c6013437e83f9123210a40b685b703fa07d407880af0019018e0008b44809b001c009800f1bb60c840de87f70ae61ae431d87a701fa1bfc336860d009a1a0433a404d800e01143d380130c7614e40078ddb072e17740aa81c880771a246c782c114c900060098063009a0004446863b011d00060268063007648e4000800f002615cc0388c21149e084c3cc93f5058220ec60f88c70c76188c0248035085616e435686d30d021a340d8911f182e145c60e404d807648e400080130042019c0388c21183e2b1c10993f50fb220ec60c88c72246307425d8c13009a305a031c00100c6004a032c01300b709fc88a403b8002004c01d805b00c7308c13f8063222a014a031c0670025016e00780131bb6016c0338c1f158e1e744bf40618582307a02dc013001e376c047403b808a003c0098bf51812376c033803b14950006000800300b6011402ecabf00b60114009800f1bb600ec5258c050f3a060409a8337276202e4030405b8702060491c805b041e04d402e8c070f324fd49d8883b01721f8c0318a4b1c262fe2031c79900c3004c5b0912300e624ec601405d826a083c91c83810302003c120801300ae01745f582c500c21e649fa93b116c220ec41b80ff104220b4183830306a61a2c6a74061826a48e40098c7305821e7453293b116c2448c05c8073127631ba02ec1350702017463980c918c101761078381002615cc3ec93f518be20f4160889114ba3b346db8dd318ba007448284c880b7084c91c83810302003c0098573157e2b7c9fa8837105a015c17e8db71ba609cc140878106a60b140ae808d05cd015e16985730c76012401a804f8bb21b0a001c00304260c8c0258039058e0e040c08013053e013c02b8a650d6a32ac9fa817d03da20f441b87670e0e20d4416926106a6296426b84108073008401c405783020e041638013053e015c41e8837095220d441681ed06a649cc1ab827309ae1d9c8da91150582104462640578702012c9fa8ade809f0b1c4128823105e20dc1ab875f0741012e16383810302003c120820f026a055c19384a9009e2094025882f0fde1da41ab404f861e1d849b04003858e0e040c0800f0482000c3ee808f01ea00e4107813502ae0c9c025830f0eca49fa025c2c70702060441488250fe2207c41781ab0f860c0c508835280730b1c1c081810026)) (q (ReplayFast.packedGroup 5 0xb1400c8e8d11b649e418f401989de293200ac0150035005e0018013001e0004017800b01e60bf410c800d0e2e4f3402540118b52004c0078001005e090414f815b0ffa201c4a8823a801b004c0078001000600bc005837b0712014c68080108017001c2b980e527b2023448680bf069630ac40c88e88007001c000800f002615cc022800d0642000c00b801901ca088c9ec80d301de34a4045808d121a02fc01184c1065e131c4ab8c2b1ba62064005850f11b218a41d08219157e2b845638ad705f649b200cc017001a0c84001800100260bf410c92a500a6008c680801906f6004600882c1149d00665939144802f00341908003001e011400980211bb6016c1978ce3002e08641d091570ec230246118c7102ae0b1c90f8018802f283c08c8ae0801b000400787dd005d000e0038837105a20ec413800f002615cc001800d002e008431d87a70cda1ae46ed805b141e03f43068ae1065e2b1c10e86ff0cea497c3478ad7097a2b5200bc001002600bc17e80e527b2034c0778d29017e0a64011832f158e09cc57082c724050036003800310762084000800f002615cc00e8027002e0034072822327b2034c077808b011a122c2a28956801b049c1c4813b0d1e00341834017800e009c00e8003002e08640ab8839117a20ec3f1800f002615cc31d87a70cda1ae402d80fd0c1a0cbc37f867507ea214c23c8c1705da00b2013c013098200a2006c00100260b14163800d071e011a00ec003002e08640ab883b0fc6004c00c8c710f3e00740778052803b008453391fb187100660ab84c118b200640108a671aaa30e200cc0010026014c07293d900e604ec0b74017906e20b4000801300460e5468080190f4214b45d58017183a03dc632401790761f8c00b813118a1005e41b882d107a224465c80db24e6305a001c83d112201140008abf00063024011839500321e84601852d1756300465c8bfc80071e4c38e883d112220ec3f180450006292c5fc812b25922ffc25f8c02800720dc416883d11220004009802101ca4f64069802f1a5202fc1978bf51d6a0a646e983b7180609cc3bd900d23ba3002000c001003a00cc0228b231812000c00b90088007000c0108321007d005e018801d00660114591820f0002302400b8013107620f441087f1006a2fd413f8337026a00e425e8bfd0d1e17a41838027180100e600e8033008a2c8c01880030042000400592ab24b500d63f8889100020074019804518122c8c018801703021f5c5fe920b0982300a019c031003a005c00180210002002c0098033006a00e41078181007a302460392ab17fe1c0c87385310d6620f441b81ef25d2) (q (ReplayFast.packedGroup 4 0x8400f8291051e00241354005800e004c005800f000a053c10182d30c764a5493080030ae6174c2ec8a010af60b7c3d58332800b002c00287ab02d6004c000876f0fd2003c3c68003216e0084197800d074220f444892c902f5001600580110042003c0028007001e004c005863b00020044012929500e6000c85b80210ae6174c2ec824b219649ec579926105a644540a7815f0af609fc0fe8203065e029c207844708e6287c2a1401180060d2a006cc6f12c6300a005c0110006004c0078001005e002c07982fd0432498400680151ece012c41d883d0fc6231c448801d00a600ec5f9896f0032193409386a5002e120444e8ff280331e6410c8bf312de01543268a6318be4b2425d8c6c802300440018013001e0004017800b01e60bf410c8321001a012c41d88c70dae25bc340868d00a600ac0938395175100460018013001e0004017800b01e60bf410c8321003200440208037001a43a402540198026003c0008003005e002c00b8127002a03cc17e8219064215cc1a5800d009620ec41c8821118e22f4011801b072a014c01d8305058a006401386ad19ed009e18f82e701aa31e2011c3210ae604cc0a18303252a059416285108037004c0078001005e002c930801b00a6007601184328037004c0078001005e002c190803b060a) (ReplayFast.packedGroup 1 0x800f002615cc005863b0006017c02440038026002c0018001001e001488a814f03ea07f431d929524c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33279 : (runProg 6 (evenMask 217) (s33279,get4 s33279 0) p33279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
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
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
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
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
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
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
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
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h76 h82 h83 h86 h88 h90 h96 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,Z7433,(R u1 Z3 1)⟩,⟨(R u79 Z750 79),Z4720,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),(R (R Z5620 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2733 113),Z6622,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z161,Z3735,Z7783,Z161⟩,⟨(R u86 Z1052 86),Z4897,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2165 108),Z5851,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2965,Z6838,Z2965,Z2965⟩⟩,⟨⟨(R u24 Z367 24),Z4028,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u26 Z1308 26),Z5060,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2364,Z6140,Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z7096,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4332 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1506 26),(R Z5270 u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2543 49),Z6404,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),(R Z7199 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z7611,(R u65 Z26 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4758 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 Z2013 104),(R (R Z5678 u38 38) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u86 Z2792 86),Z6710,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z201 1),Z3793,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1130 24),(R (R Z4927 u76 76) u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2187,Z5982,Z2187,Z2187⟩,⟨Z3012,Z6892,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,Z5101,Z1394,Z1394⟩,⟨(R Z2396 u102 102),(R Z6182 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3189,Z7119,Z3189,Z3189⟩⟩,⟨⟨Z686,Z4468,Z686,Z686⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5290,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2594,Z6452,Z2594,Z2594⟩,⟨(R u127 Z3291 127),(R Z7234 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7649,(R u1 Z43 1)⟩,⟨Z970,Z4807,Z970,Z970⟩,⟨Z2102,(R Z5779 u100 100),Z2102,Z2102⟩,⟨(R u127 Z2849 127),Z6746,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3854,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z4987 u76 76),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u108 Z2280 108),Z6050,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3056 127),(R Z6931 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,Z4132,Z492,Z492⟩,⟨(R u32 Z1412 32),(R (R Z5162 u38 38) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2477 u44 44),(R Z6222 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3214,Z7143,Z3214,Z3214⟩⟩,⟨⟨Z707,(R Z4580 u100 100),Z707,Z707⟩,⟨Z1758,Z5451,Z1758,Z1758⟩,⟨Z2664,Z6496,Z2664,Z2664⟩,⟨Z3328,(R Z7264 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,Z7729,(R u1 Z102 1)⟩,⟨(R u24 Z989 24),(R (R Z4872 u38 38) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2133,(R (R Z5805 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u104 Z2902 104),(R Z6776 u83 83),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1292 26),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2340,(R Z6106 u83 83),Z2340,Z2340⟩,⟨Z3101,(R Z7045 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z550 79),Z4196,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1481,Z5219,Z1481,Z1481⟩,⟨(R u113 Z2526 113),(R Z6280 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3233 63),(R (R Z7175 u82 82) u83 83),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z723,Z4652,Z723,Z723⟩,⟨(R Z1813 u100 100),Z5491,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2695,Z6560,Z2695,Z2695⟩,⟨Z3433,(R Z7341 u83 83),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3500,Z7467,(R u1 Z7 1)⟩,⟨(R u79 Z754 79),(R Z4733 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R (R Z5624 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z6662,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z167,Z3758,Z7791,Z167⟩,⟨(R u86 Z1059 86),Z4901,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2169,Z5883,Z2169,Z2169⟩,⟨(R u26 Z2978 26),Z6850,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u104 Z386 104),Z4044,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u26 Z1314 26),Z5068,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2373 u38 38),Z6156,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3151 127),Z7104,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5275 u100 100),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u49 Z2547 49),Z6410,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),(R Z7217 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z7632,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4764,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2066 104),Z5702,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,(R Z4934 u76 76),Z1171,Z1171⟩,⟨(R Z2212 u44 44),Z5992,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3016 u90 90),Z6899,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4098 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),(R (R Z5129 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2400 u102 102),(R Z6190 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3197,Z7125,Z3197,Z3197⟩⟩,⟨⟨Z691,Z4500,Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5303,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z6460,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3296 127),(R Z7239 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,Z7657,(R u65 Z63 65)⟩,⟨(R u24 Z975 24),Z4812,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2108,(R (R Z5791 u38 38) u102 102),Z2108,Z2108⟩,⟨Z2859,(R Z6751 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z275,Z3861,Z275,Z275⟩,⟨Z1261,(R Z4999 u76 76),Z1261,Z1261⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6064,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3063 127),Z6991,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4144,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5168,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u104 Z2494 104),(R Z6230 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3218,Z7150,Z3218,Z3218⟩⟩,⟨⟨Z711,(R (R Z4596 u38 38) u102 102),Z711,Z711⟩,⟨(R Z1762 u100 100),(R Z5469 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2668,Z6518,Z2668,Z2668⟩,⟨Z3359,(R Z7289 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,Z7737,(R u65 Z116 65)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),Z4883,(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨Z2141,(R (R Z5809 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u49 Z2921 49),Z6818,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3974 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1296 26),(R Z5037 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2344,Z6118,Z2344,Z2344⟩,⟨Z3108,(R Z7051 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),(R Z4216 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R (R Z5238 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z6292 u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3239 63),(R (R Z7179 u82 82) u83 83),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1821,Z5503,Z1821,Z1821⟩,⟨(R Z2699 u100 100),Z6568,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3439,(R Z7356 u83 83),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z7575,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z4744 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),Z5651,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2775 u22 22),Z6690,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3762,Z7814,(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1112 86),(R Z4906 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2174 108),Z5958,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2986,Z6878,Z2986,Z2986⟩⟩,⟨⟨(R u104 Z397 104),(R Z4052 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1370,Z5090,Z1370,Z1370⟩,⟨Z2380,Z6164,Z2380,Z2380⟩,⟨(R u127 Z3162 127),Z7108,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4368,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1535 86),(R (R Z5279 u38 38) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2551 49),Z6420,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3267 63),(R Z7224 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3595,Z7637,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4769,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u63 Z2821 63),Z6733,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3817,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1180 u83 83) u88 88),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u108 Z2219 108),Z6020,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3023 63),(R Z6904 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4108 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z7131,Z3201,Z3201⟩⟩,⟨⟨Z695,(R (R (R Z4554 u38 38) u100 100) u102 102),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6478,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3318,(R Z7248 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,Z7688,(R u65 Z70 65)⟩,⟨Z980,Z4843,Z980,Z980⟩,⟨Z2113,(R (R Z5797 u38 38) u102 102),Z2113,Z2113⟩,⟨(R u24 Z2877 24),(R Z6755 u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u86 Z285 86),Z3868,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1282 u90 90),(R (R Z5020 u76 76) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2300,Z6088,Z2300,Z2300⟩,⟨Z3082,Z7035,Z3082,Z3082⟩⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,⟨Z1447,Z5187,Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z6244 u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3223,Z7162,Z3223,Z3223⟩⟩,⟨⟨Z715,(R (R Z4610 u38 38) u102 102),Z715,Z715⟩,⟨Z1774,(R (R Z5475 u38 38) u102 102),Z1774,Z1774⟩,⟨Z2678,Z6532,Z2678,Z2678⟩,⟨Z3378,(R Z7320 u83 83),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3703,Z7756,(R Z139 u83 83)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4887,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2145,(R (R Z5813 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u113 Z2946 113),Z6823,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3992,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1300 26),(R Z5047 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2349,Z6124,Z2349,Z2349⟩,⟨Z3112,(R Z7062 u83 83),Z3112,Z3112⟩⟩,⟨⟨(R Z587 u44 44),Z4232,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1495,Z5245,Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6328,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R (R Z7187 u82 82) u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4692,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5507,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z6588,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,(R Z7369 u83 83),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,Z7585,(R u65 Z22 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4749 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u104 Z2006 104),(R (R Z5674 u38 38) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6700,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3769,Z7841,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4918 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u108 Z2178 108),(R Z5964 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3002,(R Z6884 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),(R Z4070 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1389 u83 83),Z5095,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨Z2387,(R (R Z6170 u82 82) u83 83),Z2387,Z2387⟩,⟨(R u127 Z3166 127),Z7115,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R (R Z4436 u38 38) u102 102),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5283 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2572 113),Z6438,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7228 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7643,(R u1 Z39 1)⟩,⟨Z938,Z4801,Z938,Z938⟩,⟨Z2083,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2083,Z2083⟩,⟨(R u127 Z2840 127),Z6739,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z4963 u76 76),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2241,Z6032,Z2241,Z2241⟩,⟨(R u127 Z3045 127),(R Z6914 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4120 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R (R Z5158 u38 38) u102 102),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,Z7137,Z3209,Z3209⟩⟩,⟨⟨Z703,(R Z4568 u100 100),Z703,Z703⟩,⟨(R Z1734 u38 38),Z5441,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2647,Z6486,Z2647,Z2647⟩,⟨Z3324,(R Z7255 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,Z7701,(R u1 Z90 1)⟩,⟨Z984,(R (R Z4868 u38 38) u102 102),Z984,Z984⟩,⟨Z2125,(R (R Z5801 u38 38) u102 102),Z2125,Z2125⟩,⟨(R u104 Z2891 104),(R Z6762 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨Z1287,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1287,Z1287⟩,⟨Z2314,Z6098,Z2314,Z2314⟩,⟨(R Z3096 u44 44),(R Z7041 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4182,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1471 u31 31),Z5210,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2518 49),(R Z6256 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3227,Z7170,Z3227,Z3227⟩⟩,⟨⟨Z719,(R (R Z4620 u38 38) u102 102),Z719,Z719⟩,⟨Z1808,(R (R Z5479 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2686,Z6540,Z2686,Z2686⟩,⟨Z3395,(R Z7334 u83 83),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z156,Z3719,Z7767,Z156⟩,⟨(R Z1045 u22 22),Z4891,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2155,Z5824,Z2155,Z2155⟩,⟨(R u113 Z2955 113),Z6829,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4014 u38 38) u102 102),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u26 Z1304 26),(R Z5053 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2355,Z6132,Z2355,Z2355⟩,⟨(R u108 Z3116 108),Z7071,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4244,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1500,Z5251,Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6340,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R Z7192 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4708,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5608 u38 38) u100 100) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2719 49),Z6608,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R Z7397 u83 83),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7443,(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4724,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R (R Z5621 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2738 113),Z6626,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z162,Z3746,Z7784,Z162⟩,⟨(R u86 Z1053 86),Z4898,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2166 108),Z5859,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2966,Z6842,Z2966,Z2966⟩⟩,⟨⟨(R Z375 u40 40),Z4032,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1309 26),(R Z5063 u100 100),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2367,Z6146,Z2367,Z2367⟩,⟨(R u63 Z3128 63),Z7097,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4334 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u26 Z1507 26),(R Z5271 u100 100),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),Z6406,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),(R Z7201 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z7622,(R u65 Z27 65)⟩,⟨(R u79 Z786 79),(R (R Z4759 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2029,(R (R Z5679 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u86 Z2794 86),Z6712,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1132 24),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨(R Z3013 u90 90),Z6893,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R Z5118 u38 38) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2397,(R Z6184 u82 82),Z2397,Z2397⟩,⟨Z3194,Z7120,Z3194,Z3194⟩⟩,⟨⟨Z688,(R Z4476 u100 100),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5294,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),Z6454,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3292 127),(R Z7235 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7650,(R u1 Z44 1)⟩,⟨(R u24 Z971 24),Z4809,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2104,(R Z5783 u100 100),Z2104,Z2104⟩,⟨(R u127 Z2850 127),Z6747,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3858,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4989 u76 76),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6054,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3057 127),Z6970,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,Z4138,Z503,Z503⟩,⟨(R u32 Z1413 32),(R (R Z5163 u38 38) u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6224 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3215,Z7144,Z3215,Z3215⟩⟩,⟨⟨Z708,(R Z4588 u100 100),Z708,Z708⟩,⟨(R (R Z1759 u100 100) u102 102),Z5452,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2665,Z6500,Z2665,Z2665⟩,⟨Z3352,(R Z7271 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,Z7731,(R u1 Z103 1)⟩,⟨Z990,(R (R Z4873 u38 38) u102 102),Z990,Z990⟩,⟨Z2134,(R (R Z5806 u38 38) u102 102),Z2134,Z2134⟩,⟨(R Z2907 u88 88),(R Z6778 u83 83),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3883,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1293 26),(R Z5032 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2341,(R Z6108 u83 83),Z2341,Z2341⟩,⟨(R u108 Z3105 108),(R Z7047 u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4202,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,Z5220,Z1482,Z1482⟩,⟨(R u113 Z2527 113),(R Z6284 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3234 63),(R (R Z7176 u82 82) u83 83),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4660,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),Z5495,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2696 u100 100),Z6562,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3434,(R Z7342 u83 83),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3501,Z7487,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z4736 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,Z5627,Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z6664,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z173,Z3759,Z7793,Z173⟩,⟨Z1075,Z4902,Z1075,Z1075⟩,⟨Z2170,Z5915,Z2170,Z2170⟩,⟨(R u26 Z2980 26),Z6855,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z390,Z4046,Z390,Z390⟩,⟨Z1341,Z5069,Z1341,Z1341⟩,⟨Z2375,Z6158,Z2375,Z2375⟩,⟨(R u127 Z3152 127),Z7105,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4356,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1516 32),(R Z5276 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2548 49),Z6412,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),(R Z7218 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7633,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4765,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2076 104),Z5704,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2814 63),Z6730,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3810,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1176 u83 83) u88 88),(R Z4935 u76 76),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R Z2214 u44 44),Z6000,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3017 u90 90),Z6900,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4100 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1399 32),Z5134,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2401,(R Z6192 u82 82),Z2401,Z2401⟩,⟨Z3198,Z7126,Z3198,Z3198⟩⟩,⟨⟨Z692,Z4504,Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5307,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6462,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3298 127),(R Z7244 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7677,(R u65 Z65 65)⟩,⟨(R u24 Z976 24),(R (R Z4829 u38 38) u102 102),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2109,(R (R Z5792 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u24 Z2866 24),(R Z6752 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u86 Z276 86),Z3863,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1273,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z1273,Z1273⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6066,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3068,Z7003,Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4152 u100 100),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5175,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6232 u82 82),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3220,Z7151,Z3220,Z3220⟩⟩,⟨⟨Z712,(R (R Z4600 u38 38) u102 102),Z712,Z712⟩,⟨(R Z1763 u102 102),(R Z5470 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2669,Z6520,Z2669,Z2669⟩,⟨Z3372,(R Z7290 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,Z7740,(R u65 Z118 65)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),Z4884,(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨Z2142,(R (R Z5810 u38 38) u102 102),Z2142,Z2142⟩,⟨(R u49 Z2932 49),Z6819,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3976 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1297 26),(R Z5043 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2345,Z6119,Z2345,Z2345⟩,⟨(R u108 Z3109 108),(R Z7052 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4218 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,Z5241,Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6302,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R (R Z7184 u82 82) u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1822,Z5504,Z1822,Z1822⟩,⟨Z2700,Z6572,Z2700,Z2700⟩,⟨Z3451,(R Z7359 u83 83),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,Z7576,(R u65 Z19 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4745 u76 76),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z2002 u40 40),(R (R (R Z5663 u38 38) u100 100) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6692,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3763,Z7817,(R Z190 u100 100)⟩,⟨(R u86 Z1122 86),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u108 Z2175 108),Z5959,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2992,Z6880,Z2992,Z2992⟩⟩,⟨⟨(R Z400 u88 88),(R Z4054 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1371,(R Z5092 u100 100),Z1371,Z1371⟩,⟨Z2381,Z6166,Z2381,Z2381⟩,⟨(R u127 Z3163 127),Z7109,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4424,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,(R (R Z5280 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2568 113),Z6428,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7225 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7639,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4775 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z2826 63),Z6735,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z4958 u76 76),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R u108 Z2223 108),Z6024,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3024 63),(R Z6905 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R Z4110 u76 76),Z459,Z459⟩,⟨Z1404,(R Z5153 u100 100),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3202,Z7133,Z3202,Z3202⟩⟩,⟨⟨Z696,(R (R (R Z4556 u38 38) u100 100) u102 102),Z696,Z696⟩,⟨Z1712,(R (R Z5434 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6480,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3319,(R Z7251 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3651,Z7693,(R Z87 u82 82)⟩,⟨(R u24 Z981 24),Z4845,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2115,(R (R Z5798 u38 38) u102 102),Z2115,Z2115⟩,⟨(R Z2880 u40 40),(R Z6756 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u86 Z287 86),Z3873,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1283 u90 90),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2302,Z6090,Z2302,Z2302⟩,⟨Z3093,(R (R Z7037 u82 82) u83 83),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z513 15),Z4172,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1468 u31 31),Z5190,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2510 49),(R Z6246 u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,Z7167,Z3224,Z3224⟩⟩,⟨⟨Z716,(R (R Z4612 u38 38) u102 102),Z716,Z716⟩,⟨Z1788,(R (R Z5476 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2680,Z6534,Z2680,Z2680⟩,⟨Z3380,(R Z7321 u83 83),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3704,Z7758,Z141⟩,⟨Z1023,Z4888,Z1023,Z1023⟩,⟨Z2146,(R (R Z5814 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u113 Z2947 113),Z6825,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z349,Z4000,Z349,Z349⟩,⟨(R u26 Z1301 26),(R Z5048 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2351,Z6126,Z2351,Z2351⟩,⟨(R u108 Z3113 108),(R Z7065 u83 83),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z588 u44 44),Z4238,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1496,Z5246,Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z6334,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),(R Z7189 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4696,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨(R u49 Z2712 49),Z6592,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3458,(R Z7376 u83 83),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z7587,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4750 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2007 104),(R (R Z5675 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2781,Z6704,Z2781,Z2781⟩⟩,⟨⟨Z194,Z3771,Z7850,Z194⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z4920 u76 76),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2180,(R Z5968 u83 83),Z2180,Z2180⟩,⟨Z3003,Z6888,Z3003,Z3003⟩⟩,⟨⟨(R u1 Z421 1),(R Z4072 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1390,Z5098,Z1390,Z1390⟩,⟨Z2390,(R (R Z6172 u82 82) u83 83),Z2390,Z2390⟩,⟨Z3175,Z7116,Z3175,Z3175⟩⟩,⟨⟨Z671,Z4444,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5284 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),Z6440,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),(R Z7229 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7644,(R u1 Z40 1)⟩,⟨Z939,(R Z4803 u100 100),Z939,Z939⟩,⟨Z2084,(R Z5770 u100 100),Z2084,Z2084⟩,⟨(R u127 Z2841 127),Z6742,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z249,Z3843,Z249,Z249⟩,⟨(R u24 Z1192 24),(R Z4964 u76 76),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u108 Z2269 108),(R Z6034 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3049 127),(R Z6915 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4124,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1408 26),(R (R Z5159 u38 38) u102 102),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3210,Z7139,Z3210,Z3210⟩⟩,⟨⟨Z704,(R Z4572 u100 100),Z704,Z704⟩,⟨(R Z1735 u38 38),(R Z5444 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2653,Z6490,Z2653,Z2653⟩,⟨Z3325,(R Z7256 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7702,(R u1 Z91 1)⟩,⟨Z986,(R (R Z4869 u38 38) u102 102),Z986,Z986⟩,⟨Z2128,(R (R Z5802 u38 38) u102 102),Z2128,Z2128⟩,⟨Z2896,(R Z6763 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1289 26),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2318,Z6100,Z2318,Z2318⟩,⟨(R Z3097 u44 44),(R Z7042 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),Z4184,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1478,(R (R Z5213 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2520 49),(R Z6260 u83 83),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3228,Z7171,Z3228,Z3228⟩⟩,⟨⟨Z720,Z4624,Z720,Z720⟩,⟨Z1809,(R (R Z5480 u38 38) u102 102),Z1809,Z1809⟩,⟨Z2688,Z6548,Z2688,Z2688⟩,⟨Z3397,(R Z7335 u83 83),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3721,Z7768,Z158⟩,⟨(R Z1046 u22 22),Z4892,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2156,Z5834,Z2156,Z2156⟩,⟨(R u113 Z2956 113),Z6830,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4016 u38 38) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u26 Z1305 26),(R Z5054 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2358,Z6134,Z2358,Z2358⟩,⟨(R u108 Z3117 108),Z7079,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z618,Z4252,Z618,Z618⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5254,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u113 Z2540 113),Z6346,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3254 127),(R Z7193 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4710,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),(R Z5613 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),Z6616,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,Z7411,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z7450,(R u1 Z5 1)⟩,⟨(R u79 Z752 79),Z4728,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R (R Z5622 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2739 113),Z6628,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z164,Z3747,Z7785,Z164⟩,⟨(R u86 Z1057 86),Z4899,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2167,Z5869,Z2167,Z2167⟩,⟨Z2976,Z6844,Z2976,Z2976⟩⟩,⟨⟨Z380,Z4036,Z380,Z380⟩,⟨(R u26 Z1310 26),(R (R Z5064 u38 38) u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2369 u38 38),Z6148,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3138 63),Z7098,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4336 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z5272 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z6407,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3259 127),(R Z7215 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,Z7629,(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z4760,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2064 104),Z5683,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u86 Z2797 86),Z6713,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3795,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1135 24),(R Z4929 u76 76),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2209,Z5988,Z2209,Z2209⟩,⟨(R Z3014 u90 90),Z6897,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4092 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1396 26),Z5123,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2398 u102 102),(R Z6186 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3195,Z7122,Z3195,Z3195⟩⟩,⟨⟨Z689,(R (R Z4478 u38 38) u102 102),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5297,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),Z6456,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3293 127),(R Z7236 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7651,(R u1 Z45 1)⟩,⟨Z973,Z4810,Z973,Z973⟩,⟨Z2105,(R Z5785 u100 100),Z2105,Z2105⟩,⟨(R u127 Z2852 127),(R (R Z6748 u82 82) u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3859,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1235,(R Z4990 u76 76),Z1235,Z1235⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6060,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3061 127),Z6972,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4140,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1429,(R (R Z5164 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6226 u82 82),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3216,Z7146,Z3216,Z3216⟩⟩,⟨⟨Z709,(R (R Z4592 u38 38) u102 102),Z709,Z709⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5464 u38 38) u100 100) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2666,Z6504,Z2666,Z2666⟩,⟨Z3353,(R Z7279 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,Z7732,(R u1 Z104 1)⟩,⟨Z1016,(R (R Z4874 u38 38) u102 102),Z1016,Z1016⟩,⟨Z2135,(R (R Z5807 u38 38) u102 102),Z2135,Z2135⟩,⟨Z2912,Z6792,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1294 26),(R Z5033 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2342,Z6110,Z2342,Z2342⟩,⟨Z3106,(R Z7049 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z555 79),Z4204,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1483,Z5221,Z1483,Z1483⟩,⟨(R u113 Z2528 113),(R Z6288 u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),(R (R Z7177 u82 82) u83 83),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4664,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),Z5496,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2697 u100 100),Z6564,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3436,(R Z7352 u83 83),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z7488,(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4739 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1989,Z5647,Z1989,Z1989⟩,⟨Z2753,Z6670,Z2753,Z2753⟩⟩,⟨⟨Z179,Z3760,Z7795,Z179⟩,⟨(R u86 Z1110 86),Z4903,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2172,Z5954,Z2172,Z2172⟩,⟨(R u26 Z2981 26),Z6870,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u104 Z392 104),Z4048,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1343,Z5070,Z1343,Z1343⟩,⟨Z2377,Z6160,Z2377,Z2377⟩,⟨(R u127 Z3153 127),Z7106,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4360,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1519 26),(R (R Z5277 u38 38) u102 102),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2549 49),Z6414,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,(R Z7219 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7634,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4766,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z5706,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R u63 Z2815 63),(R Z6731 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z4954 u76 76),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u108 Z2217 108),Z6008,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,(R (R Z6901 u82 82) u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4104 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1400 32),Z5135,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,Z7127,Z3199,Z3199⟩⟩,⟨⟨Z693,Z4512,Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5308,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6470,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R Z3316 u96 96),(R Z7245 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,Z7682,(R u65 Z66 65)⟩,⟨(R u24 Z977 24),Z4835,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2110,(R (R Z5793 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u24 Z2872 24),(R Z6753 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u86 Z281 86),Z3864,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1274,(R (R Z5017 u76 76) u100 100),Z1274,Z1274⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6068,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3071,Z7008,Z3071,Z3071⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4154 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5177,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6236 u83 83),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3221,Z7159,Z3221,Z3221⟩⟩,⟨⟨Z713,(R (R Z4604 u38 38) u102 102),Z713,Z713⟩,⟨Z1765,(R (R Z5473 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2670,Z6522,Z2670,Z2670⟩,⟨Z3373,(R Z7291 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,Z7745,(R u65 Z127 65)⟩,⟨(R (R Z1020 u82 82) u83 83),Z4885,(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨Z2143,(R (R Z5811 u38 38) u102 102),Z2143,Z2143⟩,⟨(R u113 Z2940 113),Z6820,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3980,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1298 26),(R Z5044 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2347,Z6120,Z2347,Z2347⟩,⟨Z3110,(R Z7057 u83 83),Z3110,Z3110⟩⟩,⟨⟨Z579,(R (R Z4220 u38 38) u102 102),Z579,Z579⟩,⟨Z1493,Z5243,Z1493,Z1493⟩,⟨(R u113 Z2532 113),Z6310,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7185 u82 82) u83 83),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,Z5505,Z1828,Z1828⟩,⟨(R u49 Z2705 49),Z6580,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3452,(R Z7361 u83 83),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,Z7577,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4747 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2003,(R Z5668 u100 100),Z2003,Z2003⟩,⟨(R (R Z2777 u22 22) u38 38),Z6694,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3764,Z7837,(R (R Z191 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4916 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R u108 Z2176 108),Z5960,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2994,Z6882,Z2994,Z2994⟩⟩,⟨⟨Z406,(R Z4056 u76 76),Z406,Z406⟩,⟨Z1377,(R (R Z5093 u38 38) u102 102),Z1377,Z1377⟩,⟨Z2384,Z6167,Z2384,Z2384⟩,⟨(R u127 Z3164 127),Z7112,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4433 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1546 86),(R (R Z5281 u38 38) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2569 113),Z6434,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),(R Z7226 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7640,(R u1 Z37 1)⟩,⟨(R Z887 u22 22),Z4781,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2834 127),Z6737,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1188 24),(R Z4960 u76 76),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2224 108),Z6028,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3025 63),(R Z6906 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4112 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z5154 u100 100),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3203,Z7134,Z3203,Z3203⟩⟩,⟨⟨Z697,(R Z4560 u100 100),Z697,Z697⟩,⟨Z1726,Z5436,Z1726,Z1726⟩,⟨(R u113 Z2634 113),Z6482,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3320,(R Z7253 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3654,Z7694,Z88⟩,⟨(R u24 Z982 24),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2116,(R (R Z5799 u38 38) u102 102),Z2116,Z2116⟩,⟨Z2886,(R Z6760 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u86 Z290 86),Z3874,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1285 u90 90),(R (R (R Z5022 u38 38) u76 76) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2303,Z6092,Z2303,Z2303⟩,⟨(R Z3094 u44 44),(R Z7038 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4176,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1469 u31 31),Z5191,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2514 49),(R Z6248 u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3225,Z7168,Z3225,Z3225⟩⟩,⟨⟨Z717,(R (R Z4616 u38 38) u102 102),Z717,Z717⟩,⟨Z1789,(R (R Z5477 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2682,Z6536,Z2682,Z2682⟩,⟨Z3392,(R Z7331 u83 83),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z146,Z3706,Z7763,Z146⟩,⟨Z1039,Z4889,Z1039,Z1039⟩,⟨Z2153,(R (R Z5815 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u113 Z2952 113),Z6826,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z353,Z4004,Z353,Z353⟩,⟨(R u26 Z1302 26),(R Z5050 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2352,Z6128,Z2352,Z2352⟩,⟨(R u108 Z3114 108),(R Z7067 u83 83),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z589 u44 44),Z4240,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1497,(R Z5248 u100 100),Z1497,Z1497⟩,⟨(R u113 Z2536 113),Z6336,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),(R Z7190 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4700,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1885,(R (R Z5589 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2713 49),Z6598,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3460,(R Z7387 u83 83),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,Z7596,(R u65 Z24 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4753,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 Z2009 104),(R (R Z5676 u38 38) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u86 Z2783 86),Z6706,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3773,Z7851,(R u1 Z195 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4922 u76 76),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2181,Z5970,Z2181,Z2181⟩,⟨Z3005,Z6890,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z424 1),(R Z4076 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1392 u83 83),Z5099,(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨Z2393,(R Z6174 u82 82),Z2393,Z2393⟩,⟨Z3177,Z7117,Z3177,Z3177⟩⟩,⟨⟨Z677,Z4456,Z677,Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5286,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6446,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7230 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,Z7646,(R u1 Z41 1)⟩,⟨Z940,(R (R Z4804 u38 38) u102 102),Z940,Z940⟩,⟨Z2089,(R Z5771 u100 100),Z2089,Z2089⟩,⟨(R u127 Z2846 127),Z6744,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3847,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z4965 u76 76),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u108 Z2271 108),(R Z6036 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3050 127),(R Z6916 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4129,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1410 26),(R (R Z5160 u38 38) u102 102),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2454,(R Z6218 u82 82),Z2454,Z2454⟩,⟨Z3211,Z7141,Z3211,Z3211⟩⟩,⟨⟨Z705,(R Z4576 u100 100),Z705,Z705⟩,⟨Z1736,(R (R Z5445 u38 38) u102 102),Z1736,Z1736⟩,⟨Z2655,Z6492,Z2655,Z2655⟩,⟨Z3326,(R Z7257 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,Z7704,(R u1 Z92 1)⟩,⟨(R u24 Z987 24),(R (R Z4870 u38 38) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2130,(R (R Z5803 u38 38) u102 102),Z2130,Z2130⟩,⟨(R u104 Z2897 104),(R Z6767 u83 83),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1290 26),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2329,(R Z6102 u82 82),Z2329,Z2329⟩,⟨Z3099,(R Z7043 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z525 15),Z4188,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1479,Z5214,Z1479,Z1479⟩,⟨(R u49 Z2524 49),(R Z6264 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3229,Z7172,Z3229,Z3229⟩⟩,⟨⟨Z721,Z4636,Z721,Z721⟩,⟨Z1810,Z5484,Z1810,Z1810⟩,⟨Z2691,Z6556,Z2691,Z2691⟩,⟨Z3420,(R Z7339 u83 83),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z159,Z3722,Z7770,Z159⟩,⟨(R Z1048 u22 22),Z4893,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2163 108),Z5843,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2958 113),Z6835,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z364,Z4020,Z364,Z364⟩,⟨(R u26 Z1306 26),(R Z5055 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2360,Z6136,Z2360,Z2360⟩,⟨Z3119,Z7080,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z619 15),Z4320,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u32 Z1503 32),Z5257,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2541,Z6348,Z2541,Z2541⟩,⟨(R u127 Z3255 127),(R Z7194 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4712,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),(R (R Z5618 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),Z6618,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,Z7412,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z7460,(R u1 Z6 1)⟩,⟨(R u79 Z753 79),Z4732,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1922 u102 102),(R (R Z5623 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2743 113),Z6660,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z165,Z3756,Z7786,Z165⟩,⟨(R u86 Z1058 86),Z4900,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2168,Z5872,Z2168,Z2168⟩,⟨Z2977,Z6847,Z2977,Z2977⟩⟩,⟨⟨(R u104 Z383 104),Z4040,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u26 Z1311 26),Z5066,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2370 u38 38),Z6154,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3140 63),Z7101,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4344,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5274 u100 100),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2546 49),Z6408,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),(R Z7216 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,Z7631,(R u65 Z29 65)⟩,⟨(R u79 Z793 79),Z4761,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z2065 104),Z5694,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2800 u102 102),(R Z6714 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1155 u31 31),(R Z4933 u76 76),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2210 u44 44),Z5990,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3015 u90 90),Z6898,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4096 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1397 26),Z5124,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2399 u102 102),(R Z6188 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3196,Z7124,Z3196,Z3196⟩⟩,⟨⟨Z690,(R (R Z4480 u38 38) u102 102),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5300,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6458,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3295 127),(R Z7237 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,Z7654,(R u65 Z62 65)⟩,⟨Z974,Z4811,Z974,Z974⟩,⟨Z2107,(R (R Z5789 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2855,(R Z6749 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3860,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1236 26),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6062,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u127 Z3062 127),Z6979,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4142,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5166,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u108 Z2492 108),(R Z6228 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3217,Z7148,Z3217,Z3217⟩⟩,⟨⟨Z710,(R (R Z4593 u38 38) u102 102),Z710,Z710⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5466 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2667,Z6512,Z2667,Z2667⟩,⟨Z3357,(R Z7282 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7735,(R u65 Z115 65)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R Z4875 u38 38) u102 102),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨Z2136,(R (R Z5808 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u49 Z2920 49),Z6817,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1295 26),(R Z5035 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2343,Z6112,Z2343,Z2343⟩,⟨(R u108 Z3107 108),(R Z7050 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4208,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5237 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R Z6290 u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3238 63),(R (R Z7178 u82 82) u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4668,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,Z5499,Z1817,Z1817⟩,⟨(R Z2698 u100 100),Z6566,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3437,(R Z7353 u83 83),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z7567,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1990,Z5649,Z1990,Z1990⟩,⟨(R Z2774 u38 38),Z6672,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z188 u76 76),Z3761,Z7796,(R Z188 u76 76)⟩,⟨(R u86 Z1111 86),(R Z4904 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u108 Z2173 108),Z5956,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u26 Z2984 26),Z6873,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4050 u76 76),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1364 u31 31),Z5072,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2378,Z6162,Z2378,Z2378⟩,⟨(R u127 Z3154 127),Z7107,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4364,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1534 86),(R (R Z5278 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2550 49),Z6416,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),(R Z7223 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7635,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4767,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u63 Z2820 63),(R Z6732 u83 83),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),(R (R Z4956 u76 76) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2218 108),Z6016,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3019 63),(R Z6902 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4106 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1401 32),Z5137,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6196 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z7128,Z3200,Z3200⟩⟩,⟨⟨Z694,(R (R (R Z4553 u38 38) u100 100) u102 102),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5309,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6472,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3317,(R Z7247 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,Z7685,(R u65 Z68 65)⟩,⟨Z978,(R (R Z4840 u38 38) u102 102),Z978,Z978⟩,⟨Z2112,(R (R Z5796 u38 38) u102 102),Z2112,Z2112⟩,⟨(R u24 Z2874 24),(R Z6754 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨Z1280,(R (R Z5018 u76 76) u100 100),Z1280,Z1280⟩,⟨Z2295,Z6078,Z2295,Z2295⟩,⟨Z3073,Z7033,Z3073,Z3073⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4156 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5179,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u104 Z2500 104),(R Z6242 u83 83),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3222,Z7160,Z3222,Z3222⟩⟩,⟨⟨Z714,(R (R Z4608 u38 38) u102 102),Z714,Z714⟩,⟨Z1770,(R (R Z5474 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2671,Z6524,Z2671,Z2671⟩,⟨Z3375,(R Z7292 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3701,Z7755,(R u65 Z129 65)⟩,⟨(R (R Z1021 u83 83) u88 88),Z4886,(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨Z2144,(R (R Z5812 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u113 Z2943 113),Z6821,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3984,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1299 26),(R Z5046 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2348,Z6122,Z2348,Z2348⟩,⟨(R u108 Z3111 108),(R Z7058 u83 83),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z586,Z4224,Z586,Z586⟩,⟨Z1494,Z5244,Z1494,Z1494⟩,⟨(R u113 Z2533 113),Z6312,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),(R (R Z7186 u82 82) u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4688,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1834,Z5506,Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6586,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3454,(R Z7367 u83 83),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,Z7584,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4748 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R (R Z5673 u38 38) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6696,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3765,Z7839,(R (R Z192 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z4917 u76 76),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u108 Z2177 108),(R Z5962 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2997,Z6883,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z414 1),(R Z4064 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1388 u83 83),Z5094,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨Z2386,Z6168,Z2386,Z2386⟩,⟨(R u127 Z3165 127),Z7114,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4435 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5282 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2570 113),Z6436,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),(R Z7227 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7642,(R u1 Z38 1)⟩,⟨Z922,Z4800,Z922,Z922⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u127 Z2837 127),Z6738,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z4962 u76 76),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨(R u108 Z2225 108),Z6030,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3037 63),(R Z6907 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,(R Z4116 u76 76),Z472,Z472⟩,⟨(R u32 (R u26 Z1406 26) 32),(R (R Z5157 u38 38) u102 102),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6204 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,Z7136,Z3208,Z3208⟩⟩,⟨⟨Z702,(R Z4564 u100 100),Z702,Z702⟩,⟨(R Z1733 u38 38),Z5440,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2645 u83 83),Z6484,(R Z2645 u83 83),(R Z2645 u83 83)⟩,⟨Z3323,(R Z7254 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,Z7699,(R u1 Z89 1)⟩,⟨(R u24 Z983 24),(R Z4865 u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2121,(R (R Z5800 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u104 Z2888 104),(R Z6761 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1286 u90 90),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2304,Z6094,Z2304,Z2304⟩,⟨(R Z3095 u44 44),(R Z7040 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4180,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1470 u31 31),Z5209,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2515 49),(R Z6252 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3226,Z7169,Z3226,Z3226⟩⟩,⟨⟨Z718,(R (R Z4618 u38 38) u102 102),Z718,Z718⟩,⟨Z1791,(R (R Z5478 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2684,Z6538,Z2684,Z2684⟩,⟨Z3394,(R Z7333 u83 83),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z148,Z3716,Z7765,Z148⟩,⟨(R Z1044 u22 22),Z4890,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2154,(R (R Z5816 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z6827,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z354,(R Z4012 u100 100),Z354,Z354⟩,⟨(R u26 Z1303 26),(R Z5051 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2354,Z6130,Z2354,Z2354⟩,⟨Z3115,Z7069,Z3115,Z3115⟩⟩,⟨⟨(R Z590 u44 44),Z4242,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1499,(R (R Z5249 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z6338,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),(R Z7191 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4704,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),Z5594,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2717 49),Z6600,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3463,(R Z7396 u83 83),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,Z7604,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),Z4756,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2010 104),(R (R Z5677 u38 38) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u86 Z2788 86),Z6708,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3774,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R Z4924 u76 76),Z1129,Z1129⟩,⟨Z2182,Z5972,Z2182,Z2182⟩,⟨Z3008,Z6891,Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4084 u76 76) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1393 u83 83),Z5100,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R Z2395 u102 102),(R Z6176 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3183,Z7118,Z3183,Z3183⟩⟩,⟨⟨Z680,Z4464,Z680,Z680⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5288,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R Z2593 u82 82),Z6448,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7232 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7648,(R u1 Z42 1)⟩,⟨Z941,Z4806,Z941,Z941⟩,⟨Z2090,(R Z5775 u100 100),Z2090,Z2090⟩,⟨(R u127 Z2847 127),Z6745,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3848,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u108 Z2274 108),(R Z6040 u83 83),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3051 127),(R Z6920 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z481,Z4131,Z481,Z481⟩,⟨(R u32 Z1411 32),(R (R Z5161 u38 38) u102 102),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6220 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3212,Z7142,Z3212,Z3212⟩⟩,⟨⟨Z706,(R Z4578 u100 100),Z706,Z706⟩,⟨(R Z1737 u38 38),Z5450,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2661,Z6494,Z2661,Z2661⟩,⟨Z3327,(R Z7262 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,Z7727,(R u1 Z100 1)⟩,⟨(R u24 Z988 24),(R (R Z4871 u38 38) u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2131,(R (R Z5804 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u104 Z2899 104),(R Z6775 u83 83),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1291 26),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2331,(R Z6104 u82 82),Z2331,Z2331⟩,⟨(R u108 Z3100 108),(R Z7044 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4194,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1480,Z5218,Z1480,Z1480⟩,⟨(R u113 Z2525 113),(R Z6272 u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),(R (R Z7173 u82 82) u83 83),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z722,Z4640,Z722,Z722⟩,⟨(R Z1812 u100 100),Z5490,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),Z6558,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3432,(R Z7340 u83 83),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3724,Z7775,Z160⟩,⟨(R u86 Z1051 86),Z4894,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2164 108),Z5847,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2961,Z6836,Z2961,Z2961⟩⟩,⟨⟨(R u24 Z365 24),Z4024,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u26 Z1307 26),Z5058,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2361,Z6138,Z2361,Z2361⟩,⟨Z3124,Z7081,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),Z4324,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u32 Z1504 32),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2542 49),Z6402,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),(R Z7196 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4716,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,(R (R Z5619 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u113 Z2732 113),Z6620,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,Z7422,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33279 ok33279)
