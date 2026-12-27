import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s27705 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119859854393368) (lf 90119) (lf 90119)) (node (lf 15503646855) (lf 14362001480) (lf 15503646855) (lf 15503646855)) (node (lf 15034073232) (lf 8117396129536604045320) (lf 15034073232) (lf 15034073232)) (node (lf 8121131093) (lf 12617416764) (lf 8121131093) (lf 8121131093))) (node (node (lf 9597722763) (lf 6346436645261274316816) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 945830694914506760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644833492) (lf 129751768203276) (lf 16644833492) (lf 16644833492)) (node (lf 1139548160517701820) (lf 891816088097570876) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12013756563) (lf 116555749425176) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297257) (lf 882810541734133802) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843421) (lf 8117450179329202356244) (lf 1843421) (lf 1843421)) (lf 3359007)) (node (node (lf 121508719730843) (lf 8265096200508301541416) (lf 121508719730843) (lf 121508719730843)) (node (lf 614467) (lf 1062964968028889170) (lf 614467) (lf 614467)) (node (lf 136355080093864) (lf 990899676335603748) (lf 136355080093864) (lf 136355080093864)) (lf 3293533))) (node (node (node (lf 872488965) (lf 963877534318641198) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 1135043453861691464) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605361377491) (lf 909801899304763400) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 14093811794) (lf 2039929) (lf 2039929))) (node (node (lf 95117487743115) (lf 9664593936) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094107699) (lf 882810539720867852) (lf 4094107699) (lf 4094107699)) (node (lf 8191345281055680184474) (lf 891789699818504204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 8560280149878373056580) (lf 2056383) (lf 2056383))) (node (node (lf 116558702747780) (lf 102265050841116) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393243) (lf 14093639762) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990887) (lf 8707854076080038838292) (lf 1990887) (lf 1990887)) (lf 3408175)) (node (node (lf 270359) (lf 1135001672419442732) (lf 270359) (lf 270359)) (node (lf 1026937276495052932) (lf 8707493781512778776584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 1062977062656868388) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260781))) (node (node (node (lf 882786900221427845) (lf 14227767331) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053944579064430763) (lf 138553095848026) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 64327135043605) (lf 7453151215494289850380) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615707) (lf 1044932977870307378) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 1116985074618007576) (lf 9731956875) (lf 9731956875)) (node (lf 4093943829) (lf 891817739512496148) (lf 4093943829) (lf 4093943829)) (node (lf 12839366271999406669852) (lf 93468420816916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249050873) (lf 1044956067614490716) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330428900450345598996) (lf 954848890426392604) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860077) (lf 1062950674377728056) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778560549) (lf 13153894436) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 1237135) (lf 954858784151896110) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 801715503818375176) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 8707709972986590625834) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 1008923977362178134) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460059277) (lf 1135043453861691504) (lf 103915460059277) (lf 103915460059277)) (node (lf 16577650899) (lf 76973598867468) (lf 16577650899) (lf 16577650899)) (node (lf 68727329235005) (lf 891813889074315320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956877) (lf 12482723864) (lf 9731956877) (lf 9731956877)) (node (lf 16577388695) (lf 107758515421220) (lf 16577388695) (lf 16577388695)) (node (lf 1135030266232520860) (lf 7231925398996240449556) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178765)) (node (node (lf 14698373275) (lf 9150404808059149271080) (lf 14698373275) (lf 14698373275)) (node (lf 103916332482716) (lf 107764958265412) (lf 103916332482716) (lf 103916332482716)) (node (lf 1908841) (lf 97864319909924) (lf 1908841) (lf 1908841)) (lf 3342667)) (node (node (lf 15100813469) (lf 116560447045686) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 765686711228645384) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 11946328114) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 878287698908119056)))) (node (node (node (node (lf 1106053) (lf 138551552344088) (lf 1106053) (lf 1106053)) (node (lf 126456052383878) (lf 16643981384) (lf 126456052383878) (lf 126456052383878)) (node (lf 63228026183699) (lf 7231970428395444469768) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 127556503011396) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476787339) (lf 9297915697060171284496) (lf 11476787339) (lf 11476787339)) (node (lf 7718002739) (lf 105012488208392) (lf 7718002739) (lf 7718002739)) (node (lf 67626072694859) (lf 6936804511016068513804) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056863) (lf 1062952873937961020) (lf 1056863) (lf 1056863))) (node (node (lf 1220629) (lf 138546787516440) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 1062942977796333610) (lf 136351858475176) (lf 136351858475176)) (node (lf 2105569) (lf 8117459186528457113620) (lf 2105569) (lf 2105569)) (lf 3178789)) (node (node (lf 121506840682637) (lf 783720897994670124) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 1062977062656868447) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 1044943972181000228) (lf 7315742795) (lf 7315742795)) (lf 3440993))) (node (node (node (lf 1409392645) (lf 1008913531129298998) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 13825343566) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206032956583854226) (lf 990866692597579784) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872496543863466164280) (lf 129757942218856) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95118293082253) (lf 1134986279256981520) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094058533) (lf 945832893937762316) (lf 4094058533) (lf 4094058533)) (node (lf 1810525) (lf 1062926485658894348) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 1062957271984472132) (lf 1958079) (lf 1958079))) (node (node (lf 3691192343) (lf 1008892084880998428) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 15838576735) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 11408850980) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 221199) (lf 119858310889516) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848834) (lf 6567707497755597504520) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429734148749317144620) (lf 103365502009386) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375473))) (node (node (node (lf 10134560903) (lf 14631329882) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 16643981424) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 666609718449569804) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599019) (lf 8707709980683172020280) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 954857684640038936) (lf 11745222795) (lf 11745222795)) (node (lf 11363716799950966112276) (lf 945837291984273428) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709890978005) (lf 101165002326036) (lf 123709890978005) (lf 123709890978005)) (lf 3162371)) (node (node (lf 1269787) (lf 774711499716657192) (lf 1269787) (lf 1269787)) (node (lf 1024061) (lf 891817742196850748) (lf 1024061) (lf 1024061)) (node (lf 129757943210180) (lf 14764703780) (lf 129757943210180) (lf 129757943210180)) (lf 3260741)) (node (node (lf 1318945) (lf 11677859886) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 891787497707962376) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 8560181056392919564330) (lf 7584210991) (lf 7584210991)) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 1117012567442522202) (lf 92918464454791) (lf 92918464454791)) (node (lf 103365704237196) (lf 666607518017028104) (lf 103365704237196) (lf 103365704237196)) (node (lf 16577650839) (lf 7305676342096147333132) (lf 16577650839) (lf 16577650839)) (node (lf 114852675792889672121417788) (lf 8560280143281303289912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10805715085) (lf 136347495497752) (lf 10805715085) (lf 10805715085)) (node (lf 8120639543) (lf 111057050353700) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 8707664924895688933396) (lf 778331) (lf 778331)) (lf 3440913)) (node (node (lf 51129505521677) (lf 1008898681950765096) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135011022429847708) (lf 990900782491205702) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 66528037642313) (lf 990893079265738788) (lf 66528037642313) (lf 66528037642313)) (lf 3162451)) (node (node (lf 352291) (lf 9150539923744552026166) (lf 352291) (lf 352291)) (node (lf 13893198023) (lf 107761266884616) (lf 13893198023) (lf 13893198023)) (node (lf 7986896979) (lf 111063023042616) (lf 7986896979) (lf 7986896979)) (lf 981891930814890000)))) (node (node (node (node (lf 1138823) (lf 1008913529384468508) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 116555749425224) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020455122562727954) (lf 8707709954294892953608) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 127556637229126) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624500363) (lf 95667175669776) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 1004384090159480844) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 8117414146134136815628) (lf 121510733439131) (lf 121510733439131)) (node (lf 909407) (lf 891820486144081988) (lf 909407) (lf 909407))) (node (node (lf 5704491029) (lf 7822176177757792567324) (lf 5704491029) (lf 5704491029)) (node (lf 11585104750433446281258) (lf 12819300408) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 942183) (lf 7748542319452104507412) (lf 942183) (lf 942183)) (lf 3309861)) (node (node (lf 121508719730837) (lf 7822239236948668891180) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940559313576148996) (lf 630578717038575624) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 990902974870536228) (lf 16846266603) (lf 16846266603)) (lf 3162467))) (node (node (node (lf 4630683653) (lf 1008913531397734458) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 14227996756) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045651) (lf 666609713080860684) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775456441) (lf 828760195756130354) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 774698310208405636) (lf 954848888546885656) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852154917) (lf 105013292859412) (lf 7852154917) (lf 7852154917)) (node (lf 68725718605909) (lf 882786895388770324) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 990900777458040902) (lf 8658067553) (lf 8658067553))) (node (node (lf 14429642899) (lf 117658213859356) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 909832140035276850) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 891806189405683748) (lf 7852597349) (lf 7852597349)) (lf 3440955)) (node (node (lf 1319067) (lf 138550008840236) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 7305577260705321746440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127639725) (lf 127554758180906) (lf 139104127639725) (lf 139104127639725)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898317) (lf 8265105231896812109908) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832803989) (lf 846753699786424332) (lf 14832803989) (lf 14832803989)) (node (lf 16846315707) (lf 8117450199120411656248) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892968591) (lf 11677319192) (lf 13892968591) (lf 13892968591)) (node (lf 1396180759429439510) (lf 105014769303588) (lf 1396180759429439510) (lf 1396180759429439510)) (node (lf 121510733455517) (lf 111060607123476) (lf 121510733455517) (lf 121510733455517)) (lf 3285391)) (node (node (lf 10537361555) (lf 9150359772062875484200) (lf 10537361555) (lf 10537361555)) (node (lf 4094009373) (lf 891820484734795844) (lf 4094009373) (lf 4094009373)) (node (lf 16577798375) (lf 828760191729549348) (lf 16577798375) (lf 16577798375)) (lf 3211591)) (node (node (lf 6509830173) (lf 954858786031042606) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 1062924286098178056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911055) (lf 101167015591986) (lf 16040911055) (lf 16040911055)) (lf 3441021))) (node (node (node (lf 92368641532038) (lf 136352529055856) (lf 92368641532038) (lf 92368641532038)) (node (lf 129754989961356) (lf 12818907144) (lf 129754989961356) (lf 129754989961356)) (node (lf 16711868629) (lf 97865930522636) (lf 16711868629) (lf 16711868629)) (node (lf 141304224653533) (lf 1062950674914705464) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5570224147) (lf 14362001432) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136281) (lf 127556167467044) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 7748461254658811691028) (lf 1827035) (lf 1827035)) (lf 3375385)) (node (node (lf 51131384569869) (lf 113260972589096) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 108864469893190) (lf 1564847) (lf 1564847)) (node (lf 108807456308923179341512744) (lf 882808885621522468) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342675)) (node (node (lf 12282355881) (lf 116560715481146) (lf 12282355881) (lf 12282355881)) (node (lf 13893165199) (lf 120955406614536) (lf 13893165199) (lf 13893165199)) (node (lf 16577880275) (lf 129754720993336) (lf 16577880275) (lf 16577880275)) (lf 107214061027352)))) (node (node (node (node (lf 1597579) (lf 1008913530458210348) (lf 1597579) (lf 1597579)) (node (lf 10920940896786378424328) (lf 1008926169741606984) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 118211795902611) (lf 8707745983091911983112) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 120959835799626) (lf 16577880247) (lf 16577880247))) (node (node (lf 9887580933094851559428) (lf 1134986279256653840) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133053390700723) (lf 12818939916) (lf 133053390700723) (lf 133053390700723)) (node (lf 120410684874907) (lf 8560172032700990390284) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105583) (lf 8117513256112264724548) (lf 2105583) (lf 2105583))) (node (node (lf 954848892909928580) (lf 7822194192156302082076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 13289119814) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 8117513229723985657876) (lf 1925349) (lf 1925349)) (lf 3309867)) (node (node (lf 8117414157133615939732) (lf 11543314476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125358554259650) (lf 6936606350433440595976) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040943787) (lf 1062964968028782628) (lf 16040943787) (lf 16040943787)) (lf 3211625))) (node (node (node (lf 13221568645) (lf 119859854393416) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649227) (lf 123159664394326) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 6789068428839538032652) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249018041) (lf 882803391284674610) (lf 17249018041) (lf 17249018041))) (node (node (lf 1171471) (lf 92363808899096) (lf 1171471) (lf 1171471)) (node (lf 7852236857) (lf 860285395295158292) (lf 7852236857) (lf 7852236857)) (node (lf 53332555767837) (lf 990873288056274964) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056889) (lf 990902976481296458) (lf 1056889) (lf 1056889))) (node (node (lf 963870385950048390) (lf 136349911810076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 882810542673657912) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 93466273333284) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 1269911) (lf 9150539918246993887276) (lf 1269911) (lf 1269911)) (node (lf 963883583311200390) (lf 8559955857719852957704) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130307833233580) (lf 7231952432688632627242) (lf 130307833233580) (lf 130307833233580)) (lf 3309941))) (node (node (node (lf 1122313) (lf 963886881576763476) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 1135023662652325972) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 945832893064970252) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 7748524324844804292664) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035172900632860393480) (lf 12214255640) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416639127) (lf 105015306240036) (lf 12416639127) (lf 12416639127)) (node (lf 139103322218653) (lf 129752305074196) (lf 139103322218653) (lf 139103322218653)) (lf 3178761)) (node (node (lf 12550627475) (lf 8264925063722461151272) (lf 12550627475) (lf 12550627475)) (node (lf 103916399599773) (lf 1044942878508122180) (lf 103916399599773) (lf 103916399599773)) (node (lf 1958119) (lf 909824986230177828) (lf 1958119) (lf 1958119)) (lf 3195211)) (node (node (lf 270353) (lf 12214403126) (lf 270353) (lf 270353)) (node (lf 981897982089117834) (lf 7231889363602151653384) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 115460666966066) (lf 62129856946281) (lf 62129856946281)) (lf 3408255))) (node (node (node (lf 5033271307) (lf 9663873040) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 882780300131205128) (lf 11745452175) (lf 11745452175)) (node (lf 15034138836) (lf 108861046964236) (lf 15034138836) (lf 15034138836)) (node (lf 1153060609606910172) (lf 8707746011679214305340) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013707411) (lf 16643981336) (lf 12013707411) (lf 12013707411)) (node (lf 8120639513) (lf 12818743332) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088922204) (lf 8707709960891962720276) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490073)) (node (node (lf 86322065875085) (lf 123156577386536) (lf 86322065875085) (lf 86322065875085)) (node (lf 175930450870304) (lf 1062960569982378058) (lf 175930450870304) (lf 175930450870304)) (node (lf 136355080093924) (lf 1062952873400696868) (lf 136355080093924) (lf 136355080093924)) (lf 3490139)) (node (node (lf 15503646889) (lf 138550948364346) (lf 15503646889) (lf 15503646889)) (node (lf 1835214) (lf 801715508247674888) (lf 1835214) (lf 1835214)) (node (lf 16309182643) (lf 115461338054716) (lf 16309182643) (lf 16309182643)) (lf 1597464))))) (node (node (node (node (node (lf 155655) (lf 123158389325848) (lf 155655) (lf 155655)) (node (lf 100067236446342) (lf 14630469704) (lf 100067236446342) (lf 100067236446342)) (node (lf 1835152) (lf 8560117987306438590472) (lf 1835152) (lf 1835152)) (node (lf 8389566549) (lf 108864805060676) (lf 8389566549) (lf 8389566549))) (node (node (lf 10403029131) (lf 756683907067609104) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 990866691188293640) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 9396191244) (lf 1794139) (lf 1794139)) (node (lf 1153060608667254972) (lf 8560280145480326545468) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14161240211) (lf 1117009263874179096) (lf 14161240211) (lf 14161240211)) (node (lf 12416630952) (lf 882798991828877354) (lf 12416630952) (lf 12416630952)) (node (lf 17248821469) (lf 8560172037099036901396) (lf 17248821469) (lf 17248821469)) (lf 3440927)) (node (node (lf 88521223348365) (lf 9298113868637915480104) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 115461539659858) (lf 680003) (lf 680003)) (node (lf 136355080077480) (lf 1044942872669356068) (lf 136355080077480) (lf 136355080077480)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 1008913530592428078) (lf 1409359877) (lf 1409359877)) (node (lf 127555698237576) (lf 116562057658446) (lf 127555698237576) (lf 127555698237576)) (node (lf 8929206034056162730178) (lf 8117513223126915891208) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528440393833) (lf 127558113624156) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95118293049483) (lf 138548129792016) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825623077) (lf 882782499154460684) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029675162) (lf 945832895347048460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 990899677946413124) (lf 2023663) (lf 2023663))) (node (node (lf 1237015) (lf 9297996768450533867548) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 14764728412) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 990873289667346452) (lf 1892547) (lf 1892547)) (lf 3506479)) (node (node (lf 270351) (lf 113261241024556) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 666607514057605128) (lf 1630279) (lf 1630279)) (node (lf 1941613) (lf 127551134302244) (lf 1941613) (lf 1941613)) (lf 3309933))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438154) (lf 15033303136) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832804051) (lf 7748299120674179547148) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 1062947376379822130) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 1134999473395925016) (lf 9731956871) (lf 9731956871)) (node (lf 7852236837) (lf 891794096455729172) (lf 7852236837) (lf 7852236837)) (node (lf 105181121531399715726983196) (lf 6789167512429386874900) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 17249050849) (lf 1062977063193772136) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330428896601853558792) (lf 9150539909450900865052) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 105015709433912) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 13288128548) (lf 15906709733) (lf 15906709733)) (lf 3178821)) (node (node (lf 1564823) (lf 113261375242286) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 828737101985251336) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211051) (lf 7305793452179133595690) (lf 7584211051) (lf 7584211051)) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 1117010368419266646) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884139) (lf 12818571300) (lf 130304812884139) (lf 130304812884139)) (node (lf 14430134423) (lf 93467883945996) (lf 14430134423) (lf 14430134423)) (node (lf 68726792364093) (lf 909828287583830072) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9731956873) (lf 589848) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 108864469516324) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 7305712375291212873748) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 11274879016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551150198956) (lf 909835982755938374) (lf 138551150198956) (lf 138551150198956)) (node (lf 62129454243913) (lf 846777889042399268) (lf 62129454243913) (lf 62129454243913)) (lf 3359055)) (node (node (lf 15100813457) (lf 117659958689846) (lf 15100813457) (lf 15100813457)) (node (lf 43435743043599) (lf 97865662087176) (lf 43435743043599) (lf 43435743043599)) (node (lf 1990771) (lf 103366441533496) (lf 1990771) (lf 1990771)) (lf 13087408144)))) (node (node (node (node (lf 1138821) (lf 107212853280796) (lf 1138821) (lf 1138821)) (node (lf 126456052433030) (lf 16912449608) (lf 126456052433030) (lf 126456052433030)) (node (lf 102158438020456222141603906) (lf 7305757404690416893960) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 129755526299716) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624270987) (lf 774698305577123856) (lf 13624270987) (lf 13624270987)) (node (lf 63225610002451) (lf 74774576095240) (lf 63225610002451) (lf 63225610002451)) (node (lf 104576584825608357357895706) (lf 7231952416195958210572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 7748524331441874059332) (lf 1007735) (lf 1007735))) (node (node (lf 1946361877) (lf 1135043453861691416) (lf 1946361877) (lf 1946361877)) (node (lf 16644513960) (lf 105014769909802) (lf 16644513960) (lf 16644513960)) (node (lf 1843361) (lf 8560181044298291658772) (lf 1843361) (lf 1843361)) (lf 3195173)) (node (node (lf 121508719763613) (lf 95669054717996) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 127556167565416) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 1062958370958917668) (lf 7315742763) (lf 7315742763)) (lf 3490145))) (node (node (node (lf 2483134469) (lf 1135014320695902262) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 117661971955796) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 8707908112678497615880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 15570206824) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 95118293049477) (lf 9298275985030361579536) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094058517) (lf 990868890211549196) (lf 4094058517) (lf 4094058517)) (node (lf 53332555817045) (lf 9932406804) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 7748542346939895201862) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838675991) (lf 1134992876326420508) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029098) (lf 950367) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1089999768121016514) (lf 828755793682972708) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3522871)) (node (node (lf 188431) (lf 123156845821996) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 6789068426640514777096) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314407980) (lf 107763548586026) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3408241))) (node (node (node (lf 1122439) (lf 15033172035) (lf 1122439) (lf 1122439)) (node (lf 33538124898341) (lf 16912449648) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510330785941) (lf 9395535884) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599003) (lf 846777892800528440) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 1008900880973791256) (lf 13892706443) (lf 13892706443)) (node (lf 11363716799950965997588) (lf 990873288258060308) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 139103322218715) (lf 103364025614356) (lf 139103322218715) (lf 139103322218715)) (lf 3187075)) (node (node (lf 3959660571) (lf 94569274638376) (lf 3959660571) (lf 3959660571)) (node (lf 4094009373) (lf 990895278490615868) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 15570108452) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 2214830105) (lf 8265069182209072152622) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 909801896485879816) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 8707755008982864412714) (lf 7449731119) (lf 7449731119)) (lf 3375485))) (node (node (node (lf 92918464454789) (lf 123158389456992) (lf 92918464454789) (lf 92918464454789)) (node (lf 129754989961386) (lf 105012487553032) (lf 129754989961386) (lf 129754989961386)) (node (lf 118211661586583) (lf 8117333081340843999244) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067180253) (lf 8707854095871248138296) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805715081) (lf 138546787188760) (lf 10805715081) (lf 10805715081)) (node (lf 3825655849) (lf 115455096930340) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 801722105317441556) (lf 778327) (lf 778327)) (lf 3457297)) (node (node (lf 33537050976269) (lf 92366493515816) (lf 33537050976269) (lf 33537050976269)) (node (lf 138551150084252) (lf 990900776048754758) (lf 138551150084252) (lf 138551150084252)) (node (lf 66528037642281) (lf 1044936275599491108) (lf 66528037642281) (lf 66528037642281)) (lf 3227987)) (node (node (lf 417827) (lf 9298276005921082507318) (lf 417827) (lf 417827)) (node (lf 16040714443) (lf 108860778528776) (lf 16040714443) (lf 16040714443)) (node (lf 7986896947) (lf 115461069619256) (lf 7986896947) (lf 7986896947)) (lf 1008913528579162128)))) (node (node (node (node (lf 1204359) (lf 1116999920441557020) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 1117009263874179144) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222074355730) (lf 846751504521461768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 129755660517446) (lf 16712130775) (lf 16712130775))) (node (node (lf 7453250302387237781643) (lf 9297978747454954586128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 105012755988492) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 8707709956493916209164) (lf 138003542139083) (lf 138003542139083)) (node (lf 14093889000144529899614) (lf 8117477227315245695044) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 117108525670547) (lf 6862963500321660567580) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104750433446281242) (lf 12348809272) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 942187) (lf 8117477200926966628372) (lf 942187) (lf 942187)) (lf 3326245)) (node (node (lf 121508719730829) (lf 8264961094718503436332) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115941660810297348) (lf 6272523563778688778248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 111058459639844) (lf 15906726091) (lf 15906726091)) (lf 3228003))) (node (node (node (lf 4630814725) (lf 1597512) (lf 4630814725) (lf 4630814725)) (node (lf 102815948431499) (lf 136353669906516) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995624981) (lf 6272559594774731063308) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130745) (lf 7231970451485188653106) (lf 16712130745) (lf 16712130745))) (node (node (lf 774704907479523466) (lf 1008892084880637976) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7852154901) (lf 81370236092436) (lf 7852154901) (lf 7852154901)) (node (lf 51133398294557) (lf 891794094777729044) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056893) (lf 8707908146763358076998) (lf 1056893) (lf 1056893))) (node (node (lf 12282159239) (lf 119857237147676) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 990889780932476978) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 945849385739436068) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 1319063) (lf 7822347323339725979692) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 7453151213295266594824) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104127590573) (lf 129753781469226) (lf 139104127590573) (lf 139104127590573)) (lf 3506545))) (node (node (node (lf 1237127) (lf 16913031292) (lf 1237127) (lf 1237127)) (node (lf 59927477723179) (lf 963886876006727764) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295802005) (lf 882782497342259212) (lf 14295802005) (lf 14295802005)) (node (lf 16846250203) (lf 8560172056890246201400) (lf 16846250203) (lf 16846250203))) (node (node (lf 7600842263877932630150) (lf 954858784151683096) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639155) (lf 93464864047140) (lf 12416639155) (lf 12416639155)) (node (lf 139103053766813) (lf 115458653700116) (lf 139103053766813) (lf 139103053766813)) (lf 3293443)) (node (node (lf 10537361547) (lf 783718698971414568) (lf 10537361547) (lf 10537361547)) (node (lf 8389107757) (lf 909834883244310596) (lf 8389107757) (lf 8389107757)) (node (lf 15638257863) (lf 846774590507466788) (lf 15638257863) (lf 15638257863)) (lf 3260743)) (node (node (lf 2214797329) (lf 9150539919346505515054) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 74774575611912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 103366038880306) (lf 16040911023) (lf 16040911023)) (lf 3539325))) (node (node (node (lf 92368641532036) (lf 1135043458626453624) (lf 92368641532036) (lf 92368641532036)) (node (lf 1433647) (lf 9127583752) (lf 1433647) (lf 1433647)) (node (lf 16711950551) (lf 101164465455116) (lf 16711950551) (lf 16711950551)) (node (lf 141304224653501) (lf 7305793462074738245692) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5570453523) (lf 14630469656) (lf 5570453523) (lf 5570453523)) (node (lf 466985) (lf 127550328922148) (lf 466985) (lf 466985)) (node (lf 1827031) (lf 8117396136133673811988) (lf 1827031) (lf 1827031)) (lf 3408153)) (node (node (lf 85835946946058649289785356) (lf 116559507521576) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 175925887434784) (lf 945866978798223434) (lf 175925887434784) (lf 175925887434784)) (node (lf 108807751456828358694338600) (lf 909830483788398628) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359063)) (node (node (lf 11745435783) (lf 117660227125306) (lf 11745435783) (lf 11745435783)) (node (lf 16040714383) (lf 127552476479496) (lf 16040714383) (lf 16040714383)) (node (lf 16577880243) (lf 12348981304) (lf 16577880243) (lf 16577880243)) (lf 107214597963800)))) (node (node (node (node (lf 1597587) (lf 878301994572759086) (lf 1597587) (lf 1597587)) (node (lf 12416524425) (lf 123152819290184) (lf 12416524425) (lf 12416524425)) (node (lf 133605361361107) (lf 882780301540491272) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 13556940874) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652990688889487364) (lf 116557896908816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 133053122240658) (lf 9396019212) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003407855771) (lf 8707745985290935238668) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 8560235113882099269700) (lf 2105535) (lf 2105535))) (node (node (lf 116558702747794) (lf 95667980976156) (lf 116558702747794) (lf 116558702747794)) (node (lf 138001394393267) (lf 13288333382) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 8560235087493820203028) (lf 1990885) (lf 1990885)) (lf 3326251)) (node (node (lf 8117414157133615939724) (lf 954857684640268332) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 116561454579844) (lf 7231754255613330292744) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250187) (lf 115456506216484) (lf 16846250187) (lf 16846250187)) (lf 3309929))) (node (node (node (lf 10000375941) (lf 123158389325896) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 14362214486) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045637) (lf 6936642381429482881036) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712016057) (lf 891810590539431986) (lf 16712016057) (lf 16712016057))) (node (node (lf 3154255887) (lf 11274616856) (lf 3154255887) (lf 3154255887)) (node (lf 3825508373) (lf 801722103908155412) (lf 3825508373) (lf 3825508373)) (node (lf 68725987057693) (lf 1044916484390027284) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 8560280157574954451026) (lf 8657969249) (lf 8657969249))) (node (node (lf 13745439023113) (lf 138548935098396) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107771) (lf 882806688410271800) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 11945787428) (lf 7315693605) (lf 7315693605)) (lf 3473729)) (node (node (lf 1269903) (lf 9298113870836938735660) (lf 1269903) (lf 1269903)) (node (lf 1035941177349128326) (lf 666607519426314248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 138554371817644) (lf 8117396148228301717546) (lf 138554371817644) (lf 138554371817644)) (lf 3252619))) (node (node (node (lf 40133315338247) (lf 1008922877850550356) (lf 40133315338247) (lf 40133315338247)) (node (lf 59926403915789) (lf 1008926170815397978) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672278) (lf 990868890009763852) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 8117459206319666413624) (lf 2072701) (lf 2072701))) (node (node (lf 1224996691971784716) (lf 954863182198259736) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16577405111) (lf 105015708942372) (lf 16577405111) (lf 16577405111)) (node (lf 139103053717661) (lf 9933062164) (lf 139103053717661) (lf 139103053717661)) (lf 3211529)) (node (node (lf 14698111123) (lf 819747495990444072) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 1044942872669577284) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577781959) (lf 990889780730806308) (lf 16577781959) (lf 16577781959)) (lf 3244363)) (node (node (lf 6509830161) (lf 954863182198407222) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 7305676339897124077576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 120958225186866) (lf 70926084186217) (lf 70926084186217)) (lf 3441023))) (node (node (node (lf 2885804043) (lf 954842291477086224) (lf 2885804043) (lf 2885804043)) (node (lf 16040452267) (lf 891817738707189768) (lf 16040452267) (lf 16040452267)) (node (lf 136354475983060) (lf 115458116829196) (lf 136354475983060) (lf 136354475983060)) (node (lf 1153060609606910140) (lf 882808888842813500) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14161191059) (lf 16912449560) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 12819185706) (lf 3825541145) (lf 3825541145)) (node (lf 12987084341976450695200) (lf 846758101591228436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391773)) (node (node (lf 103914386186389) (lf 11275206696) (lf 103914386186389) (lf 103914386186389)) (node (lf 175930450837536) (lf 990907373118521426) (lf 175930450837536) (lf 175930450837536)) (node (lf 1117020816129425576) (lf 103361878130724) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178845)) (node (node (lf 15503532167) (lf 8265123232001670463546) (lf 15503532167) (lf 15503532167)) (node (lf 15034073232) (lf 7231952413996934955016) (lf 15034073232) (lf 15034073232)) (node (lf 1126035163082014898) (lf 120958896275516) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 113262784528408))))) (node (node (node (node (node (lf 155659) (lf 13087146008) (lf 155659) (lf 155659)) (node (lf 126456052433064) (lf 15033172040) (lf 126456052433064) (lf 126456052433064)) (node (lf 1728595) (lf 8707691939896383438856) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 115461874925636) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476770955) (lf 92368640737296) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 1062954524547579912) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278219) (lf 6936777489418304241676) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 990895279899902012) (lf 1056891) (lf 1056891))) (node (node (lf 14161436819) (lf 1135023662652096536) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475176) (lf 945849386612178986) (lf 136351858475176) (lf 136351858475176)) (node (lf 17248821469) (lf 882786898610257940) (lf 17248821469) (lf 17248821469)) (lf 3473695)) (node (node (lf 103914654638229) (lf 1008898683024703528) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 1044956072647655516) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 1062957271447273508) (lf 1925227) (lf 1925227)) (lf 3375457))) (node (node (node (lf 2483101701) (lf 13087719478) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 117661569302606) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 945830696323792904) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13872528070710259515496) (lf 129757136912476) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86321394720901) (lf 9298113855443775946768) (lf 86321394720901) (lf 86321394720901)) (node (lf 3825623061) (lf 891817738975625228) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029609626) (lf 990868891620835340) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 8707908145663846449220) (lf 2023615) (lf 2023615))) (node (node (lf 1677910035) (lf 10469572636) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109995) (lf 15570821224) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 1044916485195890708) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 778273) (lf 116559775957036) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 6272559592575707807752) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930605) (lf 129750157590564) (lf 68727060930605) (lf 68727060930605)) (lf 3342701))) (node (node (node (lf 4764803079) (lf 14362894422) (lf 4764803079) (lf 4764803079)) (node (lf 1053944578930204810) (lf 136354475212896) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14295916741) (lf 8117234002149041668108) (lf 14295916741) (lf 14295916741)) (node (lf 8255135803) (lf 7231970454783723536440) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 94562832187416) (lf 11745239183) (lf 11745239183)) (node (lf 7852236821) (lf 909832138022010900) (lf 7852236821) (lf 7852236821)) (node (lf 12839492372788973043740) (lf 8707628896098669903892) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17249018081)) (node (node (lf 10330428900450345598984) (lf 9298113862040845713436) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 499757) (lf 882810542942093372) (lf 499757) (lf 499757)) (node (lf 15638241477) (lf 13556596772) (lf 15638241477) (lf 15638241477)) (lf 3195205)) (node (node (lf 1564815) (lf 116559910174766) (lf 1564815) (lf 1564815)) (node (lf 57729259986953) (lf 846751500763168776) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 8560172049193664806954) (lf 7584211047) (lf 7584211047)) (lf 3539321))) (node (node (node (lf 79791760605864921497911300) (lf 1135024766928781398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 107764958093380) (lf 130303739125901) (lf 130303739125901)) (node (lf 16577650887) (lf 6936741460621285212172) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658419772) (lf 8117513249515194957880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88520417976457) (lf 116553870278680) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 108858027065380) (lf 1515577) (lf 1515577)) (node (lf 1135030266232471708) (lf 8117369114535909539860) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326221)) (node (node (lf 1286173) (lf 954855485617012776) (lf 1286173) (lf 1286173)) (node (lf 138551150198940) (lf 945864786217418822) (lf 138551150198940) (lf 138551150198940)) (node (lf 62129454243881) (lf 882806686598234148) (lf 62129454243881) (lf 62129454243881)) (lf 3440975)) (node (node (lf 123156108116112) (lf 123157516910646) (lf 123156108116112) (lf 123156108116112)) (node (lf 12322920488879339945998) (lf 101164197019656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 107764488110136) (lf 7852679251) (lf 7852679251)) (lf 954870333050617872)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 981901273039798344) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 8117414143935113560072) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 13154287684) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476885643) (lf 94567664025616) (lf 11476885643) (lf 11476885643)) (node (lf 63225878437907) (lf 122604674252808) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439179) (lf 8117396131735627300876) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 8117459212916736180292) (lf 1007727) (lf 1007727))) (node (node (lf 46731190542357) (lf 756690504137375772) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 12819251250) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 8707754996888236507156) (lf 876645) (lf 876645)) (lf 3227941)) (node (node (lf 103914386137229) (lf 819749695013699628) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 129755190820972) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 108859436351524) (lf 7181262891) (lf 7181262891)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 107214866546746) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 1044909888126124040) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125199416) (lf 15838642284) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6346382602072256233604) (lf 774704900767711256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7852236851) (lf 1044912086343999500) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057755) (lf 801722100888141844) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 8117513257211776352326) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838921751) (lf 113260167282716) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 882810542271004722) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 846770192460890148) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 778255) (lf 11543642156) (lf 778255) (lf 778255)) (node (lf 98531217785703672605851654) (lf 6936642379230459625480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788191944845590572) (lf 108863060230186) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3441009))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 138555109113976) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 801717702841630732) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 7305793459875714990136) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 1116987273641295896) (lf 11745222791) (lf 11745222791)) (node (lf 1396146674501828630) (lf 1044916484390510612) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 123709890977949) (lf 107762072190996) (lf 123709890977949) (lf 123709890977949)) (lf 3219847)) (node (node (lf 6107144219) (lf 7822194198753371848744) (lf 6107144219) (lf 6107144219)) (node (lf 8389107757) (lf 1062952873400983612) (lf 8389107757) (lf 8389107757)) (node (lf 7047274567) (lf 15838576676) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 2214830097) (lf 7896161322331974303790) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 990866690986508296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943823) (lf 891806192492920874) (lf 16040943823) (lf 16040943823)) (lf 3391869))) (node (node (node (lf 79174032212100) (lf 1117015865977405536) (lf 79174032212100) (lf 79174032212100)) (node (lf 129753983303820) (lf 74773166325768) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798001593970114710) (lf 8560054939110678544396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067180221) (lf 990893080876646456) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 720655664502898824) (lf 13825064984) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655833) (lf 120959097602084) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 6936804515414115024916) (lf 778319) (lf 778319)) (lf 3490065)) (node (node (lf 51129237020685) (lf 1116985074618269736) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 1062958376529264710) (lf 1564859) (lf 1564859)) (node (lf 62129453998121) (lf 1062950674377408548) (lf 62129453998121) (lf 62129453998121)) (lf 3277139)) (node (node (lf 3020234789) (lf 12482838586) (lf 3020234789) (lf 3020234789)) (node (lf 13893197967) (lf 111059801817096) (lf 13893197967) (lf 13893197967)) (node (lf 8255332403) (lf 120958627840056) (lf 8255332403) (lf 8255332403)) (lf 1135014318145765392)))) (node (node (node (node (lf 1597575) (lf 1135014318951071772) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 1135023662652096584) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 7748515291257270468616) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 13288505414) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 9664266256) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 76972189581324) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 846753703544717324) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105595) (lf 8560199085085080240196) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670533) (lf 774704902646890524) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104750433446215706) (lf 12617244732) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 106994141370981130044981282) (lf 8707773011286746021908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424553)) (node (node (lf 6936696433977169445004) (lf 102266124582956) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 76974940848136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 990907372917112868) (lf 15906726059) (lf 15906726059)) (lf 3309923))) (node (node (node (lf 9463472261) (lf 116561319460936) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158341) (lf 81373255860236) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018089) (lf 8117414167024857743410) (lf 17249018089) (lf 17249018089))) (node (node (lf 774704907278172292) (lf 774711497837576216) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094107685) (lf 765693306889125908) (lf 4094107685) (lf 4094107685)) (node (lf 68725718605853) (lf 909808493555646484) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 1044943972986585158) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429642887) (lf 123155772080156) (lf 14429642887) (lf 14429642887)) (node (lf 499771) (lf 1044940128856637490) (lf 499771) (lf 499771)) (node (lf 7047258149) (lf 990885382684229668) (lf 7047258149) (lf 7047258149)) (lf 3375425)) (node (node (lf 1319055) (lf 8265096202707324796972) (lf 1319055) (lf 1319055)) (node (lf 127007486173319) (lf 7748299118475156291592) (lf 127007486173319) (lf 127007486173319)) (node (lf 138554371817700) (lf 11409457194) (lf 138554371817700) (lf 138554371817700)) (lf 3539313))) (node (node (node (lf 13355901063) (lf 954876383787122766) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 8265123246295321624660) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330671253) (lf 891789696731217932) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 8707746009480191049784) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 1135002771930857496) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 1564708) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218709) (lf 120956211920916) (lf 139103322218709) (lf 139103322218709)) (lf 3318163)) (node (node (lf 12550643867) (lf 95668786282536) (lf 12550643867) (lf 12550643867)) (node (lf 8389107741) (lf 945863680263340100) (lf 8389107741) (lf 8389107741)) (node (lf 1908967) (lf 882803388063301668) (lf 1908967) (lf 1908967)) (lf 3293511)) (node (node (lf 270361) (lf 9298276001523035996206) (lf 270361) (lf 270361)) (node (lf 120410416439435) (lf 93467615510536) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 107764085456946) (lf 16040714415) (lf 16040714415)) (lf 3359103))) (node (node (node (lf 1138699) (lf 702640708586242064) (lf 1138699) (lf 1138699)) (node (lf 1360147563759878158) (lf 860285394489851912) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 16711950549) (lf 103363488743436) (lf 16711950549) (lf 16711950549)) (node (lf 141304224522429) (lf 8117450201319434911804) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10134659219) (lf 15033171992) (lf 10134659219) (lf 10134659219)) (node (lf 466969) (lf 129755190755364) (lf 466969) (lf 466969)) (node (lf 1827023) (lf 8560117993903508357140) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 85837127663781805736280084) (lf 117659019165736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 175930450870328) (lf 990902975072010314) (lf 175930450870328) (lf 175930450870328)) (node (lf 136904835915945) (lf 945859281344233508) (lf 136904835915945) (lf 136904835915945)) (lf 3424599)) (node (node (lf 15503581353) (lf 123157785346106) (lf 15503581353) (lf 15503581353)) (node (lf 8781650092016033906830) (lf 129751499767816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 107764756545596) (lf 16846315731) (lf 16846315731)) (lf 107214866432024)))) (node (node (node (node (lf 873778601320824964) (lf 13087653934) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15637881001) (lf 1117015860944044104) (lf 15637881001) (lf 15637881001)) (node (lf 120410819158163) (lf 8707754990291166740488) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 120960372670546) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887652997285959254020) (lf 117657408552976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133053390676114) (lf 801717705861644300) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003407790235) (lf 8560181039900245147660) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 8707809066472044118084) (lf 2056439) (lf 2056439))) (node (node (lf 116558232961156) (lf 100066027552796) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399583387) (lf 13557555274) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 945837293393559572) (lf 1876163) (lf 1876163)) (lf 3391789)) (node (node (lf 8117414155484147122316) (lf 1008900880974020652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125357547602052) (lf 7305541231908302716936) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846250155) (lf 1044956066809085988) (lf 16846250155) (lf 16846250155)) (lf 3178861))) (node (node (node (lf 13221601413) (lf 138551552344136) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022219) (lf 138552827412566) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995510293) (lf 7231790286609372577804) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315186360) (lf 909824989048946738) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5301739535) (lf 954855485616750616) (lf 5301739535) (lf 5301739535)) (node (lf 7852204069) (lf 882810540257738772) (lf 7852204069) (lf 7852204069)) (node (lf 68725718556701) (lf 1062930883167944724) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056881) (lf 990907374527807570) (lf 1056881) (lf 1056881))) (node (node (lf 18143619751945) (lf 7822347314543632957468) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124061) (lf 1044940129259290680) (lf 4094124061) (lf 4094124061)) (node (lf 7852564549) (lf 12348489764) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 1564827) (lf 9150593961442522431532) (lf 1564827) (lf 1564827)) (node (lf 1035945575395639430) (lf 765686706262540296) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598572) (lf 8707691958588081111082) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 1117009268907638868) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723149) (lf 1117015860944175200) (lf 59927477723149) (lf 59927477723149)) (node (lf 12618104422856248573974) (lf 1044912086343516172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366109) (lf 8560181064089500958776) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1224996691971784712) (lf 1116992771199516696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12282388631) (lf 105015977410596) (lf 12282388631) (lf 12282388631)) (node (lf 1135030266232520916) (lf 6789203541226405904404) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3293449)) (node (node (lf 12550627467) (lf 100066832859176) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 1062957277017636932) (lf 139100906021021) (lf 139100906021021)) (node (lf 2023655) (lf 1044932977064558628) (lf 2023655) (lf 2023655)) (lf 3260747)) (node (node (lf 794657) (lf 963870381587365942) (lf 794657) (lf 794657)) (node (lf 1053962173196812426) (lf 8560054936911655288840) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 127555295051826) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3506559))) (node (node (node (lf 2885902347) (lf 1134986279256260624) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971407) (lf 909832137216704520) (lf 131403384971407) (lf 131403384971407)) (node (lf 16644751572) (lf 120955675049996) (lf 16644751572) (lf 16644751572)) (node (lf 1153060609606779068) (lf 8117459208518689669180) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013723795) (lf 954876376337989656) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 11409285162) (lf 8120639529) (lf 8120639529)) (node (lf 12987084341976450695200) (lf 7305793440084505690132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077)) (node (node (lf 103914386186381) (lf 136350717116456) (lf 103914386186381) (lf 103914386186381)) (node (lf 565315) (lf 1044950575089516626) (lf 565315) (lf 565315)) (node (lf 128108541542568) (lf 891820483057057828) (lf 128108541542568) (lf 128108541542568)) (lf 3244381)) (node (node (lf 12282355847) (lf 13825065032) (lf 12282355847) (lf 12282355847)) (node (lf 1687696) (lf 7305739390291907379208) (lf 1687696) (lf 1687696)) (node (lf 68727597867093) (lf 127555966140476) (lf 68727597867093) (lf 68727597867093)) (lf 116561319460888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136352529055768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515512966) (lf 917576) (lf 126455515512966) (lf 126455515512966)) (node (lf 50033618231379) (lf 828737106011947016) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 120959433146436) (lf 2023543) (lf 2023543))) (node (node (lf 13624254603) (lf 7822176171160722800656) (lf 13624254603) (lf 13624254603)) (node (lf 7717969971) (lf 1062924286098661384) (lf 7717969971) (lf 7717969971)) (node (lf 67626206978123) (lf 801717707270930444) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 8707908141265799938108) (lf 1056887) (lf 1056887))) (node (node (lf 7748434236364146507923) (lf 1135024762163740696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 990885382885965866) (lf 16644513974) (lf 16644513974)) (node (lf 15101304993) (lf 7748524305053594992660) (lf 15101304993) (lf 15101304993)) (lf 3490079)) (node (node (lf 103914654638221) (lf 9150593959243499175976) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 1062970465587028060) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 107759924707364) (lf 8255283307) (lf 8255283307)) (lf 3408225))) (node (node (node (lf 4630585349) (lf 954870335600754742) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 119860592590926) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 8560280116893024223240) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259515448) (lf 14764900444) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 95117487743109) (lf 9298122862643030704144) (lf 95117487743109) (lf 95117487743109)) (node (lf 7852204083) (lf 909804096918732812) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956382669815962) (lf 8707908114877520871436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 1044942873474957380) (lf 1958111) (lf 1958111))) (node (node (lf 1677910023) (lf 954848888547246108) (lf 1677910023) (lf 1677910023)) (node (lf 138001260044443) (lf 15570108511) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 1062930883705405460) (lf 1925315) (lf 1925315)) (lf 3359031)) (node (node (lf 221207) (lf 117659287601196) (lf 221207) (lf 221207)) (node (lf 47833655336967) (lf 81372987424776) (lf 47833655336967) (lf 47833655336967)) (node (lf 13429788193594314408036) (lf 101166478721066) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 14630469667) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064422538) (lf 138553498501216) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14295916693) (lf 8707529812508821061644) (lf 14295916693) (lf 14295916693)) (node (lf 16980599027) (lf 8117414170323392626744) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 11543085080) (lf 13892722831) (lf 13892722831)) (node (lf 7852040213) (lf 909808494965243924) (lf 7852040213) (lf 7852040213)) (node (lf 12839492374438441811996) (lf 97866467393556) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304157634784)) (node (node (lf 10330428900450345582600) (lf 1008892085954936860) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 499741) (lf 882808887433527356) (lf 499741) (lf 499741)) (node (lf 15906676933) (lf 14093533220) (lf 15906676933) (lf 15906676933)) (lf 3227973)) (node (node (lf 8191210140627507527822) (lf 123156980039726) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259970569) (lf 882780298319003656) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 8707746001783609655338) (lf 7584211023) (lf 7584211023)) (lf 3187075))) (node (node (node (lf 79791760605869319544422404) (lf 1008926176385433690) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130304812884109) (lf 860268901815189512) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430036119) (lf 7231889365801174908940) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658288700) (lf 945857084602859576) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9731940489) (lf 117653516124184) (lf 9731940489) (lf 9731940489)) (node (lf 466999) (lf 111063492804644) (lf 466999) (lf 466999)) (node (lf 794719) (lf 8560090972305744085012) (lf 794719) (lf 794719)) (lf 3375377)) (node (node (lf 51129237069837) (lf 963862685005971496) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135011022429847708) (lf 945864779774967878) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 66527500755017) (lf 891813885987192868) (lf 66527500755017) (lf 66527500755017)) (lf 3490127)) (node (node (lf 303139) (lf 8265096208204882935862) (lf 303139) (lf 303139)) (node (lf 12322920488879339913230) (lf 103363220307976) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 108863999754296) (lf 7852679219) (lf 7852679219)) (lf 963877532305375248)))) (node (node (node (node (lf 1597573) (lf 954870333855924252) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 1008922871206674504) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438002440724053245970) (lf 8560136001704948105224) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 120959567364166) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624369291) (lf 9297933711458680799248) (lf 13624369291) (lf 13624369291)) (node (lf 102816619585683) (lf 666609717040283660) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 828739305035202572) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 8707755023276515573828) (lf 974959) (lf 974959))) (node (node (lf 5704458261) (lf 92369446043676) (lf 5704458261) (lf 5704458261)) (node (lf 33539064487979) (lf 11946156082) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 891794097865015316) (lf 942181) (lf 942181)) (lf 3260709)) (node (node (lf 121506572181645) (lf 100067101294636) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940565910847266882) (lf 5460866824533992112136) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040960235) (lf 945866977925742628) (lf 16040960235) (lf 16040960235)) (lf 3539297))) (node (node (node (lf 2483200005) (lf 13087752250) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664843) (lf 123159530176596) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995625029) (lf 1062924286635638792) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130793) (lf 6936804531906789441586) (lf 16712130793) (lf 16712130793))) (node (node (lf 702640716170477700) (lf 10469212184) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3422855189) (lf 1062926485121916940) (lf 3422855189) (lf 3422855189)) (node (lf 53332555816989) (lf 846758097832935444) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 945864781184254022) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159251) (lf 116558702215196) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 891817741525762098) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 882798990016725028) (lf 7315726437) (lf 7315726437)) (lf 3391803)) (node (node (lf 10551960966120767406094) (lf 136350985551916) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 98531217821732469624815622) (lf 7231790284410349322248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314358828) (lf 120957688315946) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3457393))) (node (node (node (lf 1171591) (lf 1597552) (lf 1171591) (lf 1171591)) (node (lf 59926403964965) (lf 8265105228598277226574) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832804037) (lf 828739301008506892) (lf 14832804037) (lf 14832804037)) (node (lf 16846315739) (lf 7748515317645549535288) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 1135001672419213336) (lf 13892706439) (lf 13892706439)) (node (lf 11437512781245968695318) (lf 1062930883168428052) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 139103053766869) (lf 108861583835156) (lf 139103053766869) (lf 139103053766869)) (lf 3227907)) (node (node (lf 6107389979) (lf 8264916056523206393896) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 891820491177246788) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 950308) (lf 16040927463) (lf 16040927463)) (lf 3162439)) (node (node (lf 270365) (lf 8265096203806836424750) (lf 270365) (lf 270365)) (node (lf 12175328513094792527882) (lf 1044909887320260616) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943791) (lf 8707908131370195288106) (lf 16040943791) (lf 16040943791)) (lf 3416479))) (node (node (node (lf 92368171745412) (lf 1135030264486920288) (lf 92368171745412) (lf 92368171745412)) (node (lf 1062952877763674252) (lf 860280996443275272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101255893) (lf 765688910251900940) (lf 15101255893) (lf 15101255893)) (node (lf 139105067049149) (lf 1044936276405190712) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570207763) (lf 14227767320) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 120952655151140) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 7231952420594004721684) (lf 1843423) (lf 1843423)) (lf 3522833)) (node (node (lf 51131384569877) (lf 1134999473396187176) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 1062958370959122502) (lf 1564855) (lf 1564855)) (node (lf 66527500509225) (lf 101162854842404) (lf 66527500509225) (lf 66527500509225)) (lf 3293523)) (node (node (lf 88255274378863047984037892) (lf 1135009369000837178) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 115457848393736) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 127555697705016) (lf 7718199347) (lf 7718199347)) (lf 107212852920344)))) (node (node (node (node (lf 1204363) (lf 13087637548) (lf 1204363) (lf 1204363)) (node (lf 1333122668064743432) (lf 1135024762163740744) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 133605092925651) (lf 8117450172732132589576) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 115462277578826) (lf 16577880279) (lf 16577880279))) (node (node (lf 24740957921293) (lf 954842291477479440) (lf 24740957921293) (lf 24740957921293)) (node (lf 102266796662930) (lf 765688908842614796) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003542139035) (lf 7305793435686459179020) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105591) (lf 909834884653596740) (lf 2105591) (lf 2105591))) (node (node (lf 85771907383428) (lf 94568469331996) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648939) (lf 13154115652) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 909808496374530068) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 8117288054694580748428) (lf 7822257251347178405932) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125908377182341) (lf 6789032397843495747592) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943819) (lf 1044950569250865188) (lf 16040943819) (lf 16040943819)) (lf 3342691))) (node (node (node (lf 10000343173) (lf 117660831105096) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498123) (lf 119861129461846) (lf 129204227498123) (lf 129204227498123)) (node (lf 46734814781461) (lf 6567707499954620760076) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185273) (lf 846774594265645106) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 774704907479523460) (lf 819747494782369816) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4094107669) (lf 9932890132) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057749) (lf 945837291111481364) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034785) (lf 945866980207509578) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429905047) (lf 10469900316) (lf 14429905047) (lf 14429905047)) (node (lf 4094124077) (lf 105015306780722) (lf 4094124077) (lf 4094124077)) (node (lf 7852630117) (lf 1044928579017981988) (lf 7852630117) (lf 7852630117)) (lf 3408193)) (node (node (lf 1564833) (lf 954857686519414828) (lf 1564833) (lf 1564833)) (node (lf 1035945575865442498) (lf 8117233999950018412552) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1135037413930598572) (lf 6936804527508742930474) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3277173))) (node (node (node (lf 1630343) (lf 1008919579315667022) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 1008922872280514644) (lf 33538124849165) (lf 33538124849165)) (node (lf 990909030104334484) (lf 909804095509135372) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846119099) (lf 882806689819557944) (lf 16846119099) (lf 16846119099))) (node (node (lf 18143082815497) (lf 100060390408216) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669491) (lf 778276) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890928797) (lf 127553281785876) (lf 123709890928797) (lf 123709890928797)) (lf 3326211)) (node (node (lf 14698127515) (lf 7600842277067709333544) (lf 14698127515) (lf 14698127515)) (node (lf 68723570745373) (lf 990899676537126980) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 891810587452260388) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 6509830169) (lf 102266795671606) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 6936741458422261956616) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1076488969238724782) (lf 108863597101106) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3383707))) (node (node (node (lf 2885787659) (lf 774698303697911824) (lf 2885787659) (lf 2885787659)) (node (lf 166033638154254) (lf 882810539452432392) (lf 166033638154254) (lf 166033638154254)) (node (lf 136354475983060) (lf 107761535320076) (lf 136354475983060) (lf 136354475983060)) (node (lf 139104127525053) (lf 8560172059089269456956) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10403094675) (lf 917528) (lf 10403094675) (lf 10403094675)) (node (lf 991289) (lf 129749620613156) (lf 991289) (lf 991289)) (node (lf 1843297) (lf 828743703081713684) (lf 1843297) (lf 1843297)) (lf 3473689)) (node (node (lf 85837127663781805736280076) (lf 119858042454056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441222253529727008) (lf 1044946171204460618) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 136904835899561) (lf 990895278289027108) (lf 136904835899561) (lf 136904835899561)) (lf 3490135)) (node (node (lf 12282306695) (lf 136351925076026) (lf 12282306695) (lf 12282306695)) (node (lf 15101190289) (lf 9127755784) (lf 15101190289) (lf 15101190289)) (node (lf 16846315699) (lf 111063291478076) (lf 16846315699) (lf 16846315699)) (lf 13086818328)))) (node (node (node (node (lf 1089541) (lf 954870335063883822) (lf 1089541) (lf 1089541)) (node (lf 15637749897) (lf 1135030259721961544) (lf 15637749897) (lf 15637749897)) (node (lf 133604958691475) (lf 891787500795248648) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577650871) (lf 129756465823826) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720907) (lf 123154966773776) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376620322962) (lf 846753702135431180) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 8707754992490189996044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 945863681672626244) (lf 2056431) (lf 2056431))) (node (node (lf 954848892909928580) (lf 7822239228152575868956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393259) (lf 13556768842) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 8560280123490093989908) (lf 1925351) (lf 1925351)) (lf 3359023)) (node (node (lf 8117414157133615890572) (lf 94565516771372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 8559919828922833928200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772246187) (lf 120954064437284) (lf 15772246187) (lf 15772246187)) (lf 3244397))) (node (node (node (lf 13221666949) (lf 13826023502) (lf 13221666949) (lf 13221666949)) (node (lf 837765199746654346) (lf 123159932829786) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 64327672045589) (lf 7305577262904345001996) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056315) (lf 990889782341763122) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 1008898681950502936) (lf 5301985295) (lf 5301985295)) (node (lf 7852204053) (lf 882786897200971796) (lf 7852204053) (lf 7852204053)) (node (lf 12839492374438441861204) (lf 81371645378580) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056865) (lf 1044950570056351826) (lf 1056865) (lf 1056865))) (node (node (lf 84626873552489231146975240) (lf 8265096193911231774748) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389107771) (lf 1062954527768805432) (lf 8389107771) (lf 8389107771)) (node (lf 7852564517) (lf 12616957988) (lf 7852564517) (lf 7852564517)) (lf 3522881)) (node (node (lf 1826971) (lf 11677532206) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 9127100424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554371768492) (lf 8117414162626811232298) (lf 138554371768492) (lf 138554371768492)) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 981902379597906006) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865973856059404) (lf 1135030259722092640) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134471) (lf 1062926485121433612) (lf 14430134471) (lf 14430134471)) (node (lf 68727329366077) (lf 8707755016679445807160) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 79724190736521) (lf 1135007169977434136) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388723) (lf 107764957872164) (lf 16577388723) (lf 16577388723)) (node (lf 1008927827197329564) (lf 6936777493816350752788) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326217)) (node (node (lf 14698111115) (lf 7822239234749645635624) (lf 14698111115) (lf 14698111115)) (node (lf 139100905906333) (lf 1062957271447494724) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892551) (lf 1062947375842476068) (lf 1892551) (lf 1892551)) (lf 3293515)) (node (node (lf 10805813393) (lf 1116992771199664182) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 8707628889501600137224) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 129754318340146) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539327))) (node (node (node (lf 5033517067) (lf 85771570872336) (lf 5033517067) (lf 5033517067)) (node (lf 16040452239) (lf 909801897895477256) (lf 16040452239) (lf 16040452239)) (node (lf 16644833494) (lf 127552744914956) (lf 16644833494) (lf 16644833494)) (node (lf 9445872513899808129212) (lf 8560181066288524214332) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161207443) (lf 1008922871206674456) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 860285396771553322) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088922144) (lf 7748515297854340235284) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3522845)) (node (node (lf 121506572230797) (lf 138549740404776) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 1044950569250971730) (lf 581699) (lf 581699)) (node (lf 1117020816129425576) (lf 945863679390810148) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3277149)) (node (node (lf 15503646895) (lf 14227767368) (lf 15503646895) (lf 15503646895)) (node (lf 15034073232) (lf 7748461248061741924360) (lf 15034073232) (lf 15034073232)) (node (lf 8389599349) (lf 129754989428796) (lf 8389599349) (lf 8389599349)) (lf 117660831105048))))))
set_option maxRecDepth 524288 in
private def p27705 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c37d814b02ea1f3432186670f0a1f5c39682b30625116e275845a88bb13ac22e43e789da0f9a1e6c38107990f461c083d087970e041e54411870610427e3c4e709f513e627384f887430e141d04fb383ba3eca7d3c36d1f4d048627881209f2f0db47cb4f9f87163e7a778c55f1de13d0e35f8f429eb717e47ad4f4b87123d2a7a9c3891ea50e761c2839c883713c420d4fc5807a3bea77ec5451df93c2e1b68f0a9deb134c77a4f05807e3c121fac4f507e9127e278849e87370e141cd4399870a0e621efc38907bd0f661c483d887af0e241eb44238716108a198c36d06610cae1b6832a86530db4194442b871610aa212c38b08490ef61c383bc88db13cc23642e386de0b8a1ddc38707750ede1c383b687730e1c1dc43db87120f6a1eec38907b910a61c58428894f13c425344a389e2128a250c4f10941129627884a49dbf0e2476f43bf870e0efa790c36f1e413f0e01e875e9f83353c2208d408deb1f0437a4fbf9a9e19746a44fbd81f6047a7ddc03107251c563e087148eef1e343bb47298f821ca27dcc15503293ede228811a9f6b15742aa863c8743151c1d043bf80ae157c1df40cd819a032400e439386fa0e4a7d9c4e70d7e13ea7d8ccd51bf605ac63e4d5182ba35427c9cf9311720bb44ad4f9385f63e4a7d7c64b09a619f2213c38b084d3eb61a584b912c13eae0e78339029605d27d4c44108723a6a37fc7410dfd25860ee89609f4f193419544ff89ce13fa7d2c7890f7f1f043df48b785fa0bfc17788b68af715542bd4fa39a463a8c21b8ebc91bb1a5c34e8678884f17e421348c191ba23027d0ce0d19b610dc7104427820a109a4b0c4e70d7e13ec7a28378865b0db4196471b8e661c6a46ec2fb05da2582460c8dd05d623027cfc0fb08513e762ae85590d553e6e12e8c4a9f330e2c07d84269f2f193419649f792720ce44fb4f958716109a7c9c2eb11ad3e463cd86dd8f061b727c7c3870aa60eea7c6c55504093e2e05d8276865f0db41974f8986da19341974f8782aa066a7c2c59f012209127c1c6ad0bfe199a7bfcf7f0455174e6318c7504a632022e7c5d30b9e14aa115c1e900ee08aa7c0c895124a025c4cc4f7784aa3dda780c25500ee3c027bfc76d0dc13dee35786669e030e042c68f011ef53df60168f789ef707a403f822a9ef314e41ca4f778a72162c1be81e900ee00b4115871707291d2e3c1874a9eeb308c6148435182d3dce28f85210cb13dc628c851b0cb13dbe08881749edb150c2aa80b69ed7172405d82748f571f343e787aa9ed317242d285de9ecf1acc1bb46838152028c341804f00393d961be853907213d8e29b865f0b5918de05b86c10d5518c631886370d553d8603f82289ebf08bc11883dc9ebb26ac2d28a469d533d7429f853b1d513d766c285371b0d3d6e082842a8db71b6c3a24f59804e0e42778c2d31de10a4e00e8ef705260b8a7abc4f30b7e00740a881c68e3f1f5c38f4f558f9e1bea05bc6490c8e14aa059c0b3001602da7a9c08707b53d460d480da9e9f192c269867e9e9b17242f04f4b810e0f7220dc64f0836128a7a4c5431e8f164c2dc4f458e7a1e2e3c6878a9e8707741bd4f4180763c2400e4f3f8c8a053c1894f3d89e20db432b86aa873b00fc1ce419f8bf2041414d419d833a06c40cf4f3b811a148c28f824702b2007279cc0650f931c2c36dc7c90db53cde07380ae9e6b1e7c3864f338ee61f5c3784f31842607ba797c65d0b593cb636587429e5719dc2dd4f298a3a145c1dd4f278b1216a2792c31d038d3c8e1c885ad1e3b1d1c3cfc7bb0f3d1c5e78e87169e43187c09b82e29e3f07bc2b685a88eaf1d5c78ec7c70e853c6e3ab87c70e113c66073806c9e2f1be43c687c28243192c251411b8242003408d4073810a02b2038c073001201c278ac5791e2718bc31a86aa9e1b0e2478645af8aaa087416c8053041116ae2d7850d0b553c4678481169e1f16242d64f0d8b3e02441ed4f0b8caa0caa784c0f701ea071a140c37105013b2e27a85d507e91a0e0bc81830146071c07a8eca8d031a0434a86829d9702bc00e817903063b2a3aac7830ea93c1e34985e10faa1f5c3d4474f8f8e1d5a365c6cb0e9d1db63e387168da31b443b647998a9a0eb2366c6cd0f311d4636687509e0b0e14229839a9e071d6c3dd876a9e030f3c36a87189dff16b43ab87c70f391d7e1c2854507391b5636a875e9dfb114c1cfc385073d3bee1c2839c8dd71ec43754ef983be02940cb45bf826204d400e45bb8b7e14642dd4ef7826604bc00e4ef58c96055c2514ef381760372778c05704113bbe39687d70f953bb607c829a9dd701a4035801c9dd30bdc17382f511b93b9e631825b1b653b966258d4d04aa34a2771c25b19053b860d981b903353b7e0a9815707b93b760da81bb03353b6e169830683df079c0f74ed78a420a441054ed185423b4476b8d7b054638da6a8c69b0d2a08cc19742a19aa20ae415082b51ac13b4e76982b9056a353a76cc849080e211276bc2a7057a354a76acd3f0562374a768ced11aa33b5415682c31aa13b566b782a91c613b4e69e82c31be53b466b18e2f0562392a767c2f505ee201a766c04f1d97014c0e34b8f8076047a010cecb171e00840128c30971f3b2c5d1802b171d3b2e0118029005e2e42764c25d04a6318a763c25304b234a2762c1dd06ed) (q (ReplayFast.packedGroup 6 0x431634d836f0d4a0c0c31e50c386de0dc40258202a18317242ef4f6786923d9a85fc6430f21416e3938734a00f401c0f745f38bee17ca1fdc50107f5033600e80cd20b542f6140823103ea14aa85dc6090c4942e6304812b08b942de0b0865709453cbe3588f2ea16b0304061801c9fb73f6c1bd42d18c1a04b4168445b8256182422d50b38e261c12708ce1107863822858c20f1a9542be2a08392a15b2f946f782131a791e3e27f90a90e561e3a7a0c0851e8142ae04280b4a1530bc4094860b05a1429e63f825b1a954296639825b1a793d767ae8a42930b15a44c250a3826e11b2850c6090c4d427e0a8819481ff040c07f81c6a13b105423f509b87ea0fe284cc19b1f0e054c12250978016004403750958012004405a509383aa0d2435982f506ed42461b68155038d423e0aa832ea067017c819502f9dae40ba846c24d15a9422e69f8c75049a36a2844c1851e11421e18a872f8e5e1cda842c085210541468288390a1071654121502d86ba40b2245c645091542060aa8f96a0ff13640f08f869ed707647b586bd0e3e1cd41bd507d829a12cc7b741678c8a059a2c0c5810a2e160a0bbc1cd0dda1bf40bb478d8baa3da4068878d03e607d483dc3bd07e91c0666a818d18f9036e38080daa0db41b40ad8296a0f3098c2dd507784c641d67b483fca0e7017c0a2506d833e41b414c50718b3a0912837c2b117ed41b62fb84a2a0d700dc036506982a2044c0cb4f3f850a3cfa833c28506251c8609687209e5f3f1c79786668e4313ac3068285059e1cac34946eb8856115a113c38b071212820b3c2271ed61c8418a40d98dd6059c06c50658026045a805c6030222348a3b2d00b0ec9418e0ad81c68e431cbc39050618b923e2a37dc6f50df501ce01d8072a0bf1bfc333505d807602b227ec4bb09f9416e1178280a0b31cb436b831302460a0c1715057845a3da60688f68a0ab026c829c6e50e9941462b986cd0e89413e19683290caa090a826cf090239412e01c839aa0931bd439c837aa08f0154233855b077941160ab84cd0335410e07c811ca07b08cc81e4f778eea1e221f2cf7707c9410637e873ca07f07f481ec28f003940ee0a881531dd540e62808bf0a06f02947ab50138296404a81ac15102a60072809c343202540ce0948144a06303f4817c2dd05351c0637587008ddf15b403086ee8dd31ba406e502d82aa3e22815c15102260662814c5ad204f1b943d2467f8d86193433f502581f6111c08e50238c2e1aaa2f9c5f30d5540862e58274a03f15cc80ec6cd0e15406e026806ca03308b47fa81bb1f113dde7bb80daa02f08b434a8699065e06ec7fa50158d3e0cba809c643062940462ca8240a01f077435f84fe8cd31acc1bc8669201b1edc39b500b8eea1172804c03d07353fce35e8ff28dd31bd437450078e261d32373c71f0dcd40161bb8f9b0289400e05f83e6a003195c2534fff814e028400e4ffd874a1834096845c9ff702f41f383c50bc13fe601d80ae852b19440ac829506613fde2e48ff29feb08b41404ff39fc21f4e7e585de8dff1bfc3e94ff1829e191418a448b829e122a7f7c24704d93d46025820682ef3d440bb4fed8aaa081a7f5c54707313fa60ab84a49f93157c1de4f359e6a16b23e7cfc90bbd06a632187cf0b92089c3d4871f0e5a06a413a4fe782c2195c2524fe5821a05d27f1c1d11f8d3f860e78fdc9faf3f5c7efc73d0f1613fa7eec6bd06f13f6e376873c9fb303141404fd78d7e0de27eac16d19ad3f4e3d785e09fa3021c05a4fcf8c9612927e6c5c7074a0f9a7e5c73f0f693f267bc84fe9f371be439e41a983520c527bcc78b0f653dde3b186e69ed317541404f618b9609da7afc54507311bbe06e86ef0bc13d6636887489e5f1edc3c34f238e7a1e2c7d94ef382560502460cdf11b4e37947bb8c72916f011c02481c68da71b4c38146ef8dde1ed23efcd410a7a353a3eec43519991f6e5d1843917a51f6608285f905391f5e0048013023d1a0e01d868285270dbc14947d586fa3c8a27dc6b709f51f3e3578f688f9b14dc79747c784b23e6a3e0c8b711811eee1be8f788f630df47ac47998b1a3d823c6c3891ebd1e0e1bf87988ef31b0433e422983d208a21e9c38107a51d060ec8ef287530dfc1d443af86fe0eba1e7c381079d0e461be8390871f0df41c7439586fa0e52207c383081d0eae1bf83aa875b0dfc1d643b186fe0ec2205c3830815104e1c18412881b0e0c206448b89d2122a1f2c4ed07c91cfe3a0873e8e571d0439546ef8e821bba0d7c78d035d1bf63c686fc8ecf1e343b347338f1a1de2376c78d0dd91be63c686f8800f1ccc00347138e661c4a372c7330dc91b7e39986de8da71e0c36947818f061e02371c7830dc51dbe3c1876e8f5f1ec43d747258f821c923bac7c10ee91ede3e787cc8e5f1f3c397471d8f9e1c723c8c7d70f211b5e3eb86d68ee71f5c3b947638fae1d8a396c7d70e591c9e3eb87268f4f1e9c3db477f8f4e1dfa3bec7bb0ef91d6e3dd875a8e0f1f1c38346c98f8e1b223b4c7c70ed11a4e3ef86928f2f1f6434947958fba1a4a3c9c7db0d251e463ea86928a2b1e4c28a47078f221452382c7970a291c0e3ca8514835f1c1c0d747018e0a06ba37dc703035d1b5e38081ae800f1b5c00346d38da6001a367c6cf000d1b26364800689fb074427384fd0f0e) (ReplayFast.packedGroup 6 0x1e0a57fc51b001a2bd457f8af19b46003415782bb15e239041698e6e95ff003428d82c705660afc6ae8d6b15f30b4c14d4af59a4a32ec15882bd15ea339c1698cf495eb0ac414d8ce695e30abc14d8e4095db187c8514ae78a32145c1f483bb15c700441ed4adf80f2162477f83ce95bb0d7483f4adb805600945cd4ad98076047c56ac01701692b462468f9e958b1ae41bb8ac1954a189a55ec01701612ae607985ef08212ac62c585ac954b1cfc3e24aa18d720dea549cfb70cf12a163a4839494fb00440584a7b806a43d253bc00d002e02ba538c5430af129be00b829694d700d478c4a63806a039c80d4a278a4a0a624efc25b03dd1c8e2c587cc8e3312141e84705809641aa2f6c7190dc6436a0d7c1af0e0a1c8c57c82a30bd9276617682ff13bd1e6e29282468e471c1415e8ad48db7009c1c986db00c91c5e13882690b2a091a382c36f06e23e3410e8b108dbf1c5c1c845eb8a3e16f2143c0270dbe1d341c841af835e0a1c2f585350a662b7a2f5cb590a822bc2143c1af050d168628f85b48ae33c5c0a043058b263d4a143c2870ae20c142d08b60860b15c487d836f060a2bc45718ad907821c8c56d870514d6009c57c85e705660ab45588add0bd6196c33b8aed08760e4c3a487a721a618122f5c36d06ca0d8c0b28191031a09241318aed15262b4421d85eb07251c8e1538af88bd7414c86d43058bd617b415183048e170024009811c8e0b086c86143058e0a00cc87d8b7117162d0c2a683c1060a086c5448045144d1c1610690c3041a0dbc382830316791c161098a708bdb15c459b430586de0c122f5c57105622c322d0cadf05622cb2143c287161a15c61b6836f06e2145614c82970a42116e009820a850f0a1c59243c9810a091a146c07701350a2e07382898a02100a143c28b15aa0a1c53b90c304360a8c59c4287850e2a14861821b05462cfa143c287163a00cc87d828d041a430c1448a7b0d960f043a18390851b29d401990fb051a29ec53783c1049e0dfe0f787110e960e42146c03321f60dbc1b8804b0416147c14681ef0e221d2c58c83c107210a2687d836f06e2080c10290c30086004428f8a7b14fa0f6c1e083e10f050a1e019837d06fe07ac1e4858905120a1c38187050a2a1d2c389879f1e3e0e421bfd0fb06de0dc42a5854d0416012c53d42898d420db4354836f06e20924146851f0b42082c008823e850f0db41b78289050e275a146c36d06e20924127824115f50a2e87d836d06de0dc41bf820d0426080c1028adf15c62bd402180110a3e152c01383c7048e2b441458ae707b60f843c186cb0e861ec2145c58b06fa07ac1b6836f00fe0e443a187070d920a3414589d686ff43ec1b6837f169e2b8c5b68033078e0e443a6871303de0abc154824904b62b045a490dd15490dfe3858adf14c62bd41bf845b15cd0dfe013854d078a01141bf81eb0b120e443a1874d0e8a1b2c38386df0e45116e0138a630a9a0f14022837f03d629d4568858b13b21e6c38185710ae617bc2f685eb0d6a17643ca877707221d0c3a686cb0dbe0ebc22d806694cb147c10549d9878a1d2c3d8470b878a01141bf90fb0d520714012870b14ca2d7455089d90e222c0436e8a7500ca0fd45984aa186da07bc15782a904922af45a2836104b60634550470b8e160f143d8470b8a9a0f141b787450d9a15cc1518621060e2c421f2c54d078a011438487110e161b2c36e86cd0f06019c032857103a602f42ec83e494eb0db41b88a678b3e02441234a278f620dbc3a687450dbe1b34033857305f218841838b4293b3153402281eb0b16093c0f787090e221c2c36587070dba1c8e3668783075e17bc2f685eb00ce15c42b985c708b61ad43bb8794835f43ec0d7852d0a8a151c1b8836f0a2e0814106820b00960db428c80110a36004c14f872300120e6c51389d915c62cbc1588b70944f2bc45c582b1166927661b68371048e27645688b0b05622bfa4ecc9d915f22b6422982b3156127660f4854d06fe00944ec8b37171a11142c5824f170607bc2f790b293b30ac422982c715711c8e5448a6b056229d20d7c1af073a3bec01c8a6714d60b1c54442778b1a0f3a0e1c51f07b506be0e190fb06da1aa40e281b7037a0dbc1b8839d1f8a3bec1cc800900160034222844f21fa082c0cb851f0a4215541ee829f07ea2b145b28a2713da26fc4ec8a03124a27f4096814f039e172c05f81af0e4609da5b2c1b7037a065c5b48b65220612144994a27874a0f145138b7d090a2e120e1c39900b243ec0e181c5036e1a94222846d11e23f14500805f01da2272881caa5158205b45b451018da21d4a3e4c7c903dd06be27680bf035d43fe1f08b3181aa0ff23b7c76f0e212b165628ae7055e2cc287ec6a1037a111422784a2a1f70dbc1b890f98abe015c10550f78b263d2a87ac06d21e700440574455807e11541cd50f180f21c44371809ca1df0fa478643a98a9a0ea2876c45f21d701341de50e980f20272873c50108f1439608285f9053d438e2c985b4a1c315148634efd807e3bf23d4c7a90bc143561b6837121a9437e1b68371202143760c68360a1b701dc04e50d98a02139286bc01702394356042823ea1a7188418350d1878a153402283aea19f117c7cc50cd88be432e2a983bca19317bc079840ea18b03ec08e4305a18a0c12863c0391df5))) (q (q (ReplayFast.packedGroup 6 0x2eec5e9800b055e2fe41608c13160201e42c1441380f21c24388876d0dc602740b2816d185219dc2098be10b1a08ac18683648b530aec60382c118260abc5fc8a89151a0f940f78c2d041a0e0a0f3c079007200fc5dd8bd30dba000c00f800d0012096c16081e70b0702740b68489889e30a21c1c57d0b0614842a7829d063618c20f3c5890a76096c03c81e715160e0c37086e50dc61d3c3d2871116860f442d485ad07ca07bc24284890d5e171c7bd8c2d041a15f43e5854b0f2217a43814aff853a0c3418b8afe9603092412d824d185e2f842ca878295ff2cd45f04af5862e2bc616982969523440420547db8b2a098c20990b704891e0e18b8244882719dc20946dd80060e62369c64b093d17be2428a2c8827165413185bc87f716542dc43e58a6a07bc15782bb041a2fe460382d3161a148410443978b260f6a002c59f07b9000e01e8039007e007c006800b0012146c2a383970a8a000c002843907ca2c443ed43e58012002c006801f000a10e41f283fb082632a22b3c35f04e1104e21c852d0866318428c85170a36104c2f78b19190d104e65282130ace07bc38486cb0e221b743698ca1077a11643b480ef0826120c1578c870f060b0464a47838a021e0a2b3c249049e09646378c95048a0c5c59643fb8012002c006801f000a10e41fd8d4e881b14041fc43fb8012002c006801f000a0fec21c8e2c87f70024005800d003e001421c83e5042614b412d81ef0e121c44365874f0dc610e4219851907f60f6c1f08b4915ce38521fdce27081a03541fd8e1b07c22d0a206c3a71c350f9628d8af0874f01e404d40058a362bd4206851b0a3214b428b8005074e0f9428c852d1956159c668484189ba055c27246d589ba13940ab84a68da70f140228b4900ca0f8406a83fa8acf0f6c109825b03de1c2436583e116920fa466745638902184c23c44098d8212021f2cd27197a345420483db0e120f843658b4907d234321d3c3a71a4e32f42b1858d198a0f9465e8d2705860a7418b8cf88ac71024384874f03ce179403c83830e0e153468683bb07c20f3a204c2130ac60f961588ce8874f32ac03c821304b607bc38487110e9e1b8c5a190ff0135001628d852d0a2e0e0c6238c311892079c10985e5081210c43848c45000a30fc2a687070b120f92002c3bb077a1164233800507d23102002c3e10ed21d3c2f28589074e120c1e9800508250e9e54883f10a02137c20181df0562424414e8c36800714642968517003e0034005800907062bfc1d3840d0006311c6188c4903ce179420487090d961d3c3b4856718821624383854d187e0eec1de83e108b2103c00283ce8acf0f741ed848307c2102c5a48459077a30fa204c2130a3614b416182b103de30ec61b824f081230ca001c51b0a3214b428b80031a4e32f42b38b2f1a19159e10985e507760ef41f08459056233a42b185670e1234543b486d307b9159e03c82130ac61c243a783cd0906121469085010f060b0c67c456383de095c1268cf9198a102618b829c8007146429685170706000c65f85e5165e32cc1dd83bd15ce0f8422c8cb50b122d0c4ff88410eba1b543d386d10e06102c2b38483090a18145198cb90cb611cc26e40038426096c0f787090d96000c2048d1707b60fa41f08b491a1d1026109825b03de1c343cf87110dc61c243a781e7070601e42c48b010ac610241e840038426096c0f7870d0f3e1c240f383830bca000c66885638b121c1c2d4856313fd1e0e26e84df06ba0a72001c5e50426096c0f787110f021c243b486cb07ba0f6c24183e10822102c0018459077a1e0c23c84f70a02342458ec65d097d1b4e241840a881b2e8c5dd851b05620af45d48af917550e9e28d85190a5a145c00f800d00160024077840d0bca2c741638bd117220b145e283a70ee21c6c1598bc1053a0c3418b8b3517790e9e1c1840f0822116424183bd07ba2f245e5854d00f216244ff8841074e1b4a58ec51b163a2cdc16385e501de2ce41598517167e1dac3ad8b44969315341e2804507592d1628b89ff078a355c1dd8ae707c235645a1c0790b120f3a59fc40f08b20ef45978d56967b14045174b398566357a59bc517058e1794077851b058a0afc14d829d166e1dc42078459077a2cbc1698d66966f0c3438d82d31ada358c59a83171a552cd62c5825504552cbe1e289fe963b2cbc58e4b3185a60822597c2c7057e0a6c1698c4e963b0acc1638c4c881b146c006840d18c22c74596c2af190d2c962a683c50ae52c766308b1985762be4647440d8a3600342068da5057639c41578af91c85103628d800d081a2f4c588c2af17f22c3615d829b05a6301a580c0790d92026c02d89fe881b146c28c852d0a2e0034004840d16012c2e22c8478960303bc4ff83c51b1a0eec1de83e907c211646c980790b120f3c3ae86d1081e17bc6b083e105360a74169830d1ade0adc6bd83171a723c041f48d92881b03bc00f800d001600240f3825b042607bc15d87090e9e1da415782c1160200040228b0d07760ef41f08459081e1034289848307ba0f3c5854b0d9cc22be471d4b0b9cc62be471e4b018ed21b2c00f800d001600241c186c900ee01e4580829b053a27fc1e28b0b077a1164206848307ba0b4c7314b0b9b9a0c5c7404b018016002471e83dd07b6120c1f0840d08b20ef471d8783878a) (ReplayFast.packedGroup 6 0x69c0ba511f88ea046a27ec6b109f9447688780570baa343a88dc48108fe110c236500582b23baa6c6c1d52009355e227839a9967363465982b31aad446604380b0a22f22e4085890ca22b28c42d28a34a2271694505511182c20cc2887c057040d416e1158bd2985b1ae40ea905a983f307c61683c1183544360b0815706d1442e02a84670779442618c829ca20f075c30581290d6e13fc3c486f50e521efc6ac81410566189a882cd0319ce3492881c5d507f144060f183f8a1ff1ab42ff8626a1fb1adc0eb84fe9acf35946b38bc2a1bb1a64351863ca08b00ec822422184423fda867c0092161430e10e8ff6a17b113c80450b387de015c1dd50b1810605f405a50a98e721ca41684fa580163e92853c0450db5416e854905b06ed359e1e18d66875f1d0c36583aea1470c741224b198d6e2c62842c3a508b905ce0a081a702e5414e0ee9052a0ff063408d506389b602ca82ec1c101d93a3e1e283c71d1d390e7d98f451c85414e35f8fdf1c850ffe2ea83fea08b063408b8017015940ce07f842a96332c6427f4919821e2462817c3eb1e19402e013900aa04317542064719805a1c64731500b850e01927fdc7bf0f593fde31d85809fa709ec2eb4fc9810a02c27d2c01100d93df60d881bb01d93dee4d8833f13293de607e829a9eb7039c01a80b09e6f077c0ca4f3187d63d4a791c0c51e3f077c0764f198b9e42f2149c52905251f5629c87d4970714dc5c14f1780a640ba781d0a71c513c060e9903286831af47fb41a9868206a277fc4bd201513f619f84fc9a2b153c68a4ca9820232a24efc02b13bd3bd6016839489f7139c27d4bad8a822eb2762c34b1fc12d860128b6095b700cc56d4e81888e433a737c1e12089398e1be8f7c8f3307a43cc4e438d7e3b1271ec265210938ee2788ef49b9b0d8c1b5815506612d962998b649b2700f47e84d6f891a0f7208fcf09023d35ae01b811c9abf153c2a886aa9ab3182c1674d39807201b2693c2bb057e2f4a690c5230a3a15e268bc1b90366065a68ac58f0a8614aa687c5570775343602881c699eb08548584ce983be030c0e34ce78876110468f4ce399c60ac41578d0e99c7338c1638e3a998b331472082c719cd331615882af1a4932a60df81bd194317cc14e44f589ea031c0e34c8783aa0502637c3870abe02da3ffc7ff0a5521d60e781d903aa21d2626c77d0ed5312620384b31a31311e14282c88ddb171c05e873d0e761bb43b387af1ff6037261fc5cd0a5530ee2d286af0bbd1256047849507b930de042824498671a6434f8678985f13c48314c218d6e4282609c26501612f860c6808504c241725efc3330329104e106830a87cb121420983e48eab2d243aa8710979700d40428f36968b00e45a245bd8a4a146c2de4bc1810a090a2f7c42f0bdd2ece1698298975b00cc1c84ba988a2137a5d2c19102352e3617a8b8b82822e167cd8376970719743024b7d81f2045a5b8c39520a602725b6c19109bd2da63a78b4296cb0f1c3d84b618a6a3cc25aec53503dd2d662ca824482d3077435f8f2306f5035e016816901ae02625a7c037168b086c59fc04b00dd2ce601f83a0966f03e414e4b2f84aa436c82987ba8f271efc3c9475b89de13d41fc46cf8d9e1d6c5a14b2d8c7a11fa58ccfa50c552c460eb81410dea1e2427f4b0d8b1212141e545eb8a2e17aa580c5471f892bfe2a38af1889e0e62391c2550e452ae6292842a951b0c5c1b04a8b8066401c1ca4a89807e114c08e47db895a23ea3d2c0bf20411e0e2f4837a8ee33de42f04719a0a60e9a381c6bd06e917a67e9873a8bc70ee41db80090a2e3bea2d6c2d3060516a607d84248b070e2c7ad44898cae058419741e780ae3f22001c039007e003400586dd085a000c2f281e709122e8c077822b058a0afc5e28bc3089e2bc45e68405062e42dc5de83dd179612142c684111e060f92286c2d31dae0a6a244c003058e000c01c803f0456000c01c803f09120af45d54489801600fc01c81e70a1a160c001853f0bca1b74216801f001a00242d481ef0e121da4208848307ba2ecc24284888b530834598852115f1160e01c803f01de2e9a287d0b70946055c1b2450d8492095c1268bad0f062e92244c44f176d079e0f3800287cb01e438c4383849a2f7a0f3c00d007e00e40f3822b84560ac41598ba284572ea41638bc083cf149414d81e717460afc1698bc283cf0b1c15e82d31755000e0018039007e007c006800917762f4c5468a89045630bc12d853b0582304c0f3870903de0f9415782bb041a30b45fc8383180d079e01c803f177603bc5e986dd085a08ac61782c11826079c610800d00161db43b482af17f212241ee84830822178c57f44898a4a167c14e8be1061a2cd2115c03903ce30845e9803f177603bc36e842d0006003400584050b260f7424184890eda1da42088ab90a26178c5fc82c118261f6c5808be104560c3414e44898dba002c01c81e71842164c1ee848317a600fc5dd80ef15122a342168003003e003400484050e120abc16082bb17f2304c6038b010fb60f942d48be1185a143428784110ee21c6c1158555061a0a5c1c183010af1104e289841083cf002c01c8bd3007e2eec1578bf90582304c58081e7185e01e436e8003003e003400484130b5214342c186e10e9e0f4424284888b07007c01c86dd007e)) (q (ReplayFast.packedGroup 6 0x481e4b682ff1171177e2ef91d09fa715647e9495d91760bb44ae4951916a0bfc4a852059dca093c7734bd197a238a2696c25504ba34b25e8cbf5042635325decbd104aa096c5de52038aae0fbc2eb520192920d2c48651ff8bbe3f728fecdef1bca0f1c5f251fba302457a7e5c06302892e7e21d8394973b2e741e08b9e9d6b0f1c1e18eb48bbf3f2c2ef427780fe09da5c9c24b172547e621d842f184947de6258cab02da35228fac251177947ce2a3915ea3e3365465c84391b3d368e29e8da2a3df22ec17c897c99e333bc67b843519e13b0e29a8ec2a3db14e42998da09d4b14d429d85411d4947ae2ac8206a3d338b42208cd88fbf1f7c29f85411c19399e8f48441086e399a8f4ce570872393a5ddd1e9175e2ed421a8bbaa3d347a42208437184947a660d84391829479e5f98211177d478e8f18fa0a3cb334466a8ccd0bde334a8f1c4390882381256ac00d15a947865fa8bbf049e2f52708c46d08f12fae7088bf317d60f045f44e119c220f141e38e029b9f15bc2b68a4897a32e4c1278b90974309346e7438397420e0c5e8517784f645da79ac25b1e6946be2fc91aea053162c12a80772052026a8efc5391d5147766f28de707862f926d9ce0b1c260f0c5fa4da99b6636a28edcdab049e35026d6cd43049e36b2763c45f08f136ce7638db3049635328ecc2511d9236ca6d4cda91bfe093c69f45e98d7a17a47f04dc1895e28b22b8c2f10ae11f3e35d81d70f9d324e6498dc1049a35e28ebc0ff08491dc68a085690ee147562b485e0a3a7346421a8d00a3a31af41bd437f8a820dfa8e7c46d08fd177e35e85dea27b1a7c34c913c8fbb1f746694fdf9fbe3d0a64ec3c319393f5e0ee86bf1fad47367e58fdc916707740ea81cf11651066240841908fd472e28d829ca3471a7c0ac91a3066147261c5841d1dd5311e3928c469ab30d7c7a746a98b2e0fac1eb46a78d521a9c2cc8247233a02240e341a79ab2069c18951c7899e19e2797c5fd096e3cba8e2c7d915d9470e22884809fcb12f47f251c189aa19f237fc3550dfd46fe1728222a37b017c2808bb6a3770b6411151b98bfe1ab40ec82f71ece2a9655290a0a36f1ef487f44ff8b1e16d20edc1db09fd46d62d9852aa36700d488351b194ee45928d7c105085146b62658678a357301c1e18e56a353014423641738396042c0b947c98f92019a879c00921e5469e0cd8451032946961e08cb2a3471aa435380fd225d46861198092a00b0574802519f84360b8a8cec08d2321466e34f86990cf546660808eeaa32f04dc18351958d720dda166c1290599464e029917ca323166412351618a8a45828c7c1df015203b28c6c557076d41760d9905ca303145c8c04e31855638c2717ce4b19da0acc717518b85ee0bd447c518984660d924eec12b02522772149c1f70525248e19a83470692248a8c3c26d04e20d641234b8b82562e2a8c2c54322c1460e354869f0d4e1a646af9161230314642eb441f8d3e1a8c29485fb083e0072751cea31d820f04758517f818e0fe28bec559041545ee0418081038d3c9635486a722de455c792517982020c6414b405180a20eea89bc609074a44dc22e4919810624628bbc599048545d604681c68f9718243e5517382f202d28b8c5971ea51b5e36b86f08dff190425a814d0dfd45be2cc82409f070d2c08684b31f0545b60248138a2d712a422b507d868e41f2859c557216545a62a7857c884310842fd46d7829a1b5a8b3c5210a4a175a890c10b068e3e0e0e583770e721cf437a86fd22411bfe0ba86ff1f0515c6094860b0ae1244e1a3833512251e1e1718133040d1ac6358810b0f0d2b0617f90930bfe2b027e3c6ad03a23f1a3c3c4bb0f0d459601d8116a2b316645e04fc786aa45623c3c1cb1f8e1e243c386f51eaa44868908140a2b312ec2ff91591f8d1f2e85f864306861f2c33351638a0233ca8b0c54f0af13ce60128f3916c1457e2c785b8987f174461f515d85ea2e2e0ea810b068e2e2a8adc2ed131936261c585f90a55206640c852a923305fc05a48ad9b120f0c6c1462d9232232408888ac8c5318b4343862881a7034c0e351598f121e1c3df87b70c4e1a2c7c151578112090a8aaca210c0228523b2c12d0ec90c4632183108ecb0e943068764a2a71ca4167514f88fe453c24051518692414a8a7c41515d9441e025806c9fd3134c7f445718ae2189a82dc317048113fe35b84fe9abb129c22184e4998b32ec65983c5045524660858918923f24fc883891e9977331465d8d5d1b4508ae115905a9abb0acc1638d5c8ecb1d941f3514d83be13d2799cf330289452e25d834f1c8545260948d58a28f129424f815b1f2945161a290528f1f1adc3c751439f36321a3c7c1d70f1d450635d84fe99c704a40a04cbb998a32ea659cce3196544fe26584a4a27b140433e513b83e20c1c1115139868e414a89bc1ab07cd35f61e383c51af944d60198394a2673c2409c51318c160bc431546fb8df605025c2c1d502160d1c5c28142a25f04040e3512d8cc6197c736509da13a1202895c16102b210a2894c02516c20f140228f38a24f11445d24eb3802601b2615cc2b1d4a0f0c759437f80660dfa892c1f1060d44260809108a203440407651238c76152209fc10b027d08ae1158bbb055e2fe21e8cf1b07a1051e1cd85488287051c0d08142a243) (ReplayFast.packedGroup 6 0x14bc6c150078066401c1c950b98b3a0cb2799c26321050e460188390916b09c4042826a910304ac79990b88dbb1b741cd47ab8b2a099461b45dd8f5617722e9c33323b2174a3e3c7c71a9a095c6404877a56e22d4440806310ed22d6030805f11694ade4a4888b00ba2312157cde1055e336a948d2911b0d4ad624691ae8bdb17b459a51d781fe123422191d7255a118c29292b495232a448684f919f2215ca95ac495038d4ace1f48bc887b300147b483d8a563022c1f683d8a55f124c90d41c395ce0fa477d80090016070c1dd4b4987c22d22956c48d08514aae15882c3058e337a675cceb055e0b0471b4ceb99f60aa467551b98c1246e2954c2ed0bbd47168e28f20a253084c89452a78a8616d2952c43b1de9408e32d836489e713cc811457f8a42146c2bf52a38be60a7a950c42d023625b294fc51b0b694a7679081f1061510760ad841d094148de0ef8198a28300dc8a051758d6a1ce439d87bf0f5e48dc315508786723f840a590869ccf1a2c18946db8566353a19fc533078e1b6a0d3c33f034d08fe11f808922e933c67338cf0a53746bc57652998ff200720a1c143252f075482452958b260f723b2c5c70ec94a4e2ba85770a5544ce89981c69ef73dec1a6833713f14a465ec8e39055e34126d1c5331b454a3e28f85190af144be1b7812f225e371e30a82e2993740d40ca4c5398a6371c6c2824d19350276014816b01394a3600b800b022d4a2e7848d6aa36f3f6c33d4fd59faa30d40b78c74a0ab24bc51a84bb145d1b260f480770d91407682a87b0964b03bc21c85e508210ba629a821316c2407459241a785d20a143058643236e1c9c39681a6988f311c3985289a21e03445e452878cca1a342ee528582ae07842668198a50742040aa8f87033200ec82146d78dae0502940c1df0152066a93dc553076d494e265812082bf057c93d5195806a494a806c667201a465293fc16124fb195c196505f897a417c7f2527b82b60072820d04106ed40060b09000a4f313a42758a368ca7193c329852a9eef099c7bb527788be2b0a93ac03f073d3d6629e8f58a4e7023c1ee527189ce28ba937c4e909ce28fa936c039203549ae01e8087015d13061e6816d0eba1dfc2605269858e2bba3b7c76f24a9499e01683cd0eae0e421e9c4ed09d201fc2c683d2a4cb147c2dc5263831e02d2927c3cb249e4962930c4451501497e1618b46a4bb09647b1525b8c062b7a7bbc03b1eed0f3627684e907992b462258ad0a4b313a42738b1c9eb310d41c98f5924ab13a427585e50815313627484eb0bca10c492a8c4d0815495e0c78fb6a4ab13a4273865d086212fa929c0870039494627484eb086a17943dd8f5908150f2e27684e90b120f2a1d4c4ed09d60ea21e6c0790799493e3a7877aa28303ec00e4fd188a62ce27bbc18d1fa13b3600981f7052d37168a08f7708b9370e1b786150d55001604880049793015c5e44d7d8c2618f255ec00d15793386766820a97b3493c16382b119c12f3e5808f05032d2f1e6e18dc5078a2f62456cbc71afa22b25e4c55f07752f1e5e78bc707822f22838c31f20e1493e65882b31aa945562f982989427455430185ff1425493613080b28be317d42f886aaa497185c35585f508d935fe2188d7ea49310d46ca52478a8e3bea922c0c90501404e2aa82089ddf1ab432190131dde199a921c8e3112a01744b15241843a15ea552c1d90d722a941bd523f8c9a0cc291ec1d906f30d341bc4f61817e3d8291dc6bd1fbd1846308860f0a5546d61bd81ab0e721bd48394f0183b20bb48248f009fb716c48da40dd83b23f6c06e507383a641ca7cdcf9b23a148e63608678a46f1a3c2f0523585fe3d0a919c1df1e6e19dc0cb523188d601541de522f876e46342adc55b0d5546ae6af857893df0d244f74e61a3563982916c3c31c1948ae6f68df10cba37ca7d4c42f08763afa692cd251f524412914c1d923fd220e441896ea17707641bc4ffb8ad217247fd90ba93df0cd44f751d58d6a4752913c4b1080e3af2911c5c70d6a15a42f087ad0f661dd491152259a0e3ab421e8e8aa4471d9c89b520b8aaa15e24cbc345066a265a8dcc5690c5534966928ea692db482c7038e2708823352441c96712da46e44414ffb9ff617827d1c4b10bfa3e8a910ce07078e2fc290fce071c3a10dc66a521d807e0e6a90dc59b07ad48662c885b6a42f171c2f0521589b61a023b8c6b50ee13f7e0ee8fde8fa71af43e983749fab05b40b88cca94bf3f5463f4a5b8a8e16d24a3ca5b14be12d44a34db198fe09346d84f1781fa3c5a7e9c5991fa547b62a091eca3bf168c8ef513f8c9644fa8a4c2f12291400e2e5900293bf14ec4ef4fe98c963fa2887c55f221d3cc62cb8f30a1030d7484052059bde37941e08de6a23b156488e51ef92e6373c4ff4ee787de343a772d1ef05fa0bec47c4c93801a004c0374c6598ca324a764cee5240a3b9c1268c809b43153c2a2857c9a5f00e46ab4c6781ce09c2629cc5304b609546974c5398ce093c6294217842e1c5439c4c659d923192696c59707ad2e866d08ba1194d31966968c51049e3192696c25b1a59484e2a185b8a42311c4875520f8a8e431a906c14523d73e6c1b951e3809647aa7d0c77d0e8d349675f84371a491f768f187dd1f41482e9058cdb08763332905c43f087a3832904c0c501d9)))) (q (q (q (ReplayFast.packedGroup 6 0x121c1d28844890f140c7b78c2110a20e1c1c4838b1d5614047568627090e1caa313c1a707120e2c41790011091140e31588330f1e069c4288385070e0e241c5882f10a640042fe88491a4212c42808ea2892f125c76c44f18ad23a52271c3870716138c21d84351d59138e1c3838b1d5e10bc7584497834e0e241c59001105d0d0e14d8aed08ed073634e867c834f21441a181a1070e0e2c24b81cd1d32210c42485fd034e2bb44228501244d07360e6880c892f068442883431086125c42641a790a20d0c0d38824892f190c0ee8f2e839b05940d086f910a2006c1c2800f0716073427183431092210c08c8fa286871be442941cd8df207343218852839b18ac1c4838b0686073434e8501093d0d0e1c4838b0d2a140c24f41cd8df221440d0838707120e2c24b8227094e12a434f81cd0f8a0ce44298843107e1ab42fe84ed1dde199c11287b71fb220742e587930f2e2bb434941cd8296068437c88510036005400c800f10a6210c3f186ad068617f40e6905f2531125e1c3838b037211b40de84f10c4e12a424b86ab0b821e4e37c88510342214c42188450d5a17f427587ca8c4f068437c8d2102ca214c4218833097a189a37cc6f91ede18aa37cc851109213a4322872b0df11dde41987e31086059400d80150032003c0369299023204348de472b8036005400c800f070e0e2c42788330d6a4aac39585690eee1d9c89b884515da209494c860b0f2644c237cc8490c8a13a44288387071620fc68f881d109e20cc2e486b50ad21be4783479587ee20fa3c7c1a110851cae35a838707164aac3ca86f98c12182c5c988448d27182c412462b83421202313c01b070a003c1c38ea3023234220d0c8510c4e06841c3838b0c562bb496a878f104918ae23f86278c4e11bc42241a18c4e06841c3838b17322184576882910060bc4438886b017a1a4c408872b0df21f0c315856910751cae40181cb070e0e2c57688290252042c0a0469390521ef443384e9173214a400d829b210220c432282850d261cac8a4445d878a11723e2c3870712400a3dec4cf0da51e260ef80a92411189e96a81d50d7204ac17c845903420e141c5847f09aa189a320c3c1199913ee0e581d30fc106860d0887310120be4410838507161ae443181d5102a13ec313c4570212412464344fb83aa0be441084a909ae21bc72184fb0f121bd43df8141058a189a27ccda71a7a093c6f841a1834214a428e85270a463b3c3e288070fe61ab487f87bd09f2200c23787ff09d61fbc3c890bf0c811fbe2e4880489f31fcc87f87c30f161ab47e387ef09a2200425684f88f8b1fc4767834921261ce437a87f50f8a204a3fad0930e721efc35985ff2142206a3f8cecf0d66218a320c6410fe9068676781a1100e1acc7d947c589a22174434886d095a390a0d0c6ad0bfe1fc468f900d0c12428456087c30f8a1fec3bb873f1ece068484288e2a01b14a428e85270a46206c3ff846f22a2200a40dc3490bfe1ab41c2838707162b040ea86070d164034254845702122e34091846d10891fc635687f115821824305881a9f67424c39c873d0dea1e2c431881310ba13444368869095a3eca431c01b070a003c1c581652242045c8b5485d885a0e141c5885d08ae11bc08488630256321a3f9c5290a3a149c29183870716182430587ff15da1fca8a9cda71a7a093463944d189a23ed25ccc387071618243058b98984313ac274885e8feb0e241c587f490570f141e38e8a90430e1c1c5812b025220aa313c6b7070e0e2c3138c210c1620aa40dc3870716206c57688208e63454c39852df8b8e47fa96ecd3d06fe379296dc3f90806400e06383f490af1acc06e4823874a400a143c6bd0bc102f62e385c910ae347c41140bb817a02ec143485d90ba135c40952d9a002138296bc80d09b6214a96ac01b002a00640079298a5a7073c0a68174837f06fc35552d182aa0ca2545c54115154b3e1f08400a59b15040f752ab8b92171c143c81d1a3e20fa033c28700cd219634e867a905720ac576886487c70f8c37d4f6f89961b4a1a8c3511edd33ae9558cea8feb200480087f4905b0e241c5882d200220e2965c387071604a40958b9990522bb44304b9395da2092438cb9310da1aec4384b938d6a1adc4354b9197322e4c5c852c99bb6389c1588d488da70e241c586d2901f203c964880a9d3313347da4d1f8baa0e1c1c480d107e934261c2838b1a123a6421c8d009a130e1c1c58d1f07823ab421b8d089a3f3aec21b8d1ea5931fbc00a8385001e1f84036805f176a308c60b8437176d308e219842f175d2ed61c2838b176a308c21e8c14a58f0e141c3838b1d1a3a2c2198cfca44b0e141c3838b109220fc4228407074a48927dac157044d3b2e1e28e8c903f0e1c1c480bb017a207a413c387071604a4095882690ab03447654827904e2bb442c481f90aa3b2c40f47878c2a3ed43c352c58bea108a961d009243a065a960d28905014afe25e89349e5f0cec7974cf999f235e41638e889ac335841618cea9ac3358465f82ad1959358615582c51ac14af6338866b0d554aee2f884289f730d647dc51a182ba468295cc6c10c794a462ce831f048d2f665ec9290a56f163c2c886aa81a745ec06945a18a2e1682803c541200d47b62e7852b0b2a0a028ecc6950bf53a962c785951fb1361675291ed1b0a) (ReplayFast.packedGroup 6 0x40fa3c1c00f1ffd1a0e00786828eef003c7b64637801e18da3b9c00f1ead02de00780b68ec7003c77b45bf801e16fa3a0c00f1dd50076007801c8a57003c29542cf8e721cd4394872d059d0f6678683d91a5a4912247c5f5091e10aa2d5c65d0b551cae79385ab1d2e197474946db8db634ea390c1d5241906fe0de81be893f1acc24f4375869a0dd2143c5c9050d1bee1ad90188df30ccc6b046f78d6a46e2379c64b238d1b4e35c86d28d7f09ec35f46e980664b32373c53d25491b5e0ec91d089c7021427142f985f2247a369c2ff17151afe2cc8f248527186414946b785ea4482358c3550d611ab61098f388c87073c83e462b85da30b21dfcf69077d189e29c85a682cf053c0b3457198c6092c6254529a47e0d82293c6b32479148e2e385de8a3b11d418544fb83b24b7a24fc33b2175121e2d18ec888f73d5439b8372880f3a146bb82b11c690b3e73382ce87cf078426b819686eb1acc1ba43a5874a1d8c3b983e70d1e42121c5c45f03cd0e262e3806e870f021c7fc4385943e24a425a8a1886d310f421b8e6485e315046d14227869224ea0baced51c01050601387d482333f547d840d9894e128432584e4817b0d241a3894481772604488914b130502b609b861f223501be35e87828037006c60483c51ced006e1e183c1181d00660ea8f9b190d005629e8392801f003c00a857110050056007806f109e11ec1c2838b0d7a45141a281d5017a4b2c5c691ff22ba042408785a510b64b5c22b400f817611cc23d801b002a003c23a811d023201b42808175003205041c387e5104e017c83982f103a61ba200cc51d001e01bc12485290036006429383890716400424f82271f6a1b4c14e82452432443405680d882eb02ec23a81190a0211cc0ba8e99080d04661fb800f003602ec23a811d08e6140441981190a3a01bc12485270b72003c294801b00320e241c590011f6a1b4c14e8369048a02d406ccd6118c901be05d86ad08e611d428080d900de101c356850101b202ec00a800f00da01bc1fb8475003604742398119a44a210a037c84f01760054007806f0d7a11cc23d852900360e241c59001093e089c14e869d0c7e06e48cf92ab108a20bc390882481b31ab440b80bb08ea140423980d91d32101c08c8486880f003c00d811d070a0e2c41b87f7106a20e4087840719fe346421d8d1c890f003c00d811d0282210c1c3c385021e0e1c243805f0fce101c3f4448798462eda1c3c385070e0e2c5da8d07078633fa0a0c0bb0a52147429383850a460e1c1c587fd0ffe20042038487176a18ec4158d2481b3003c05d84750036047428084730a521474293852307161adc315817501b21ff43ff8111189220047b78eff1011036605d847308f613ec085862710b2209c3f284eb0282017c17886f7176e036437d4627821602ec23986271ede1afc42f86430fcd1afe1c58c491091189e1c2838b17763bfc3134175817611d4315800f00360474239847b071620dc3fb8835025613ec0858c49028220e441686f31ede05d419e8f551fca20f235bc501106602ec23a811990860fdc00780bb08ea006c08e847308f60e141c59225044e06ec6788bbb0c7634941e281188d5b14a428e85270a4615c440c883b0d5a11ec05d8385070e2fac31d91dc8d5b1ab442d88032596213c23d8015001e016403680eb01ce1af48ae8d8d10220ccc19a91a702aa20c2356c42d1076213c05d801b001e0e1c1c586ad10c22bb43098829100604742368129037206cc0e086b70d7e1fac35e8f008d7f213c8c786bd22ba204235bc803109e11ec00a800f00b201b407386bd170a36345ef88108d5b10b45854693878a3932333cbd9234a32ea313c05f0fd9182e0ef91a68ae311ec281c6bf1fbd138e130907089a32ff41e08c02892f0f0c1e38e5c890f11ec1c283870716396472783c317fd11ee17a87f8823302ec23a801b001e463c08c850109c64b1a1f1cd7d08f10e0e5de838283af1d043738f8a834f1a7c33e41a1878e37220bac14f029620e440584d11d3211e205dc0bb02ea203205dc1a7105e006c0d092d5001e059408c83e303ae214435b80bb070a0e1c1c4838b2002210c26f810d09723464680847b086a2bb42b8882487c702ec42643438c020bdc55242f18172207a033c02700cd05d628181a7105e420405d81a10a52006c1c3838b068502ee00d80150032003c94c80bb070e0e2c2438aed0a06069c42881a1105e210c31388250c9a125c274860b02520bc440681cb021a12cc0a681410df61bc437987271eaa0b3c0ba828306663e9c19681b908da1a8c3e2883f017e207411686b91f06205a05dc3870716121c576850310a206841f184d91086189c41287e309f62034274812905e202ec08686d687c720cc00a800f00da0f8c28181a70342006c1c2882f10861f8c24b805f023218ac611810d176d190e259805f176d18ae00d800f0232203a1f1c487070e0e2c5768503034e21440d0801b002a0064007882f1086189c412929902520bc424b880d07c612cc3ca8776892f1934361835d09b219f21f1c62709d20054007801b00324a640d08843070e0e241c5880d023205340e5810d1a220f8c683448790a206841c2838b090e125c421883f108a347c40e884f1a4220cc35a85691ff63a6c21d85011d75121e24384978342125c42144879066)) (q (ReplayFast.packedGroup 6 0x3f41984e9580223a5278cc2f117b11bfe08586fe9e2b0c7c12041c58be23e520dbc1b7038a03b24a3c4ad128d3c4e25689c69e231d6c1de4f0983be065a780c1af0cda19cc8588ef69dff146477d4ef790d2247a22dc45b053533f63378cfc9ddf03a407081c6993b18643554b9d8d3a0c6c1714b9b97362e741e38c9c9dd711cc3ad83b89dc71394270844320013b6636088b699332b548b24c9790d208225cdcc9719320f145cd4ed5887a303a767c4f30c3614aa758c52504890f8e1f184809d5f158c22b846108fd3a2e1e383c51d163a442188e8c9d5b142c280846f1d2539b62f884569caf195429544218ca61082685c5f11a0703fc7ca4cfd8cea1aaa5dccbb9087a10fc72b4bb99ca211047364bb1887633ca5d7c5570775187630e8d0317720f0c685461d8c3a0f1c1e08bb08c3b2ebc1e28cfc8c33187430c852a9d57057c2524ea38b361aaa74cc6130d553a5e5ec822b078e32ea74ac01702713a4e0e3847d170a04e407f84569d1f11a423f4e7f90de06140bd8e12863b0c740468b58985719b433986aa983b0c1c60cc6330c721aaa5eec12922b92f6e3a0879701252f1e6158e8f18320f0460e41a1978e2f740d08bda97bb0f041e18bdc9ce710648e74c0b8c2218f200dc01b181639ca73bcf7d1e6d399e30a863c81b3036426f4e65835e071c3b1891e9cbb1b0433d4e5988e2079a726c4650d5524ae34e86950c7906261a6834b125505fe0c4817f038d25161a6834b12891e3e0628371014a0554840886d0f1e31242df8d089ba7150c2ca8dd29c2704e40e34c0b9cfe0f1c6054dd38b6e372e1b8827b0aaa15e46e4c6110c6d370e01e8fc880db21ac0364dc18416247c0aa90949b5b119c1dc4da39f4a3d6a6c5c517041535ee16990f89ac3150c1fd4d5f8abe442a6a9c46503cd34c693285789a5b21a41054ca7926602c236dc0f90039198e32e86631c010abe15786da98bf329c62f852f18b9329e29a853b194d0a367bf828c9a4b02dc33c4d238b8e17a2690c2bb057e353a68fcd4f1dc638b268ec5bf08d9345604781c69a1b057c2514d0981fa04e2157c2c7055d341e6d68e129a0b42946f847a38f021e8a5dec59517790e9e01583a687a316241e84c9f9a220b1c6c74c698be60a6a62acc5518d2327c1268dca98d3093c12d8c688937126c0df4d01842e0dea67fc653094933d619382468b071f647f3858299d70b041618cda856b0ad41518dd298ab31546c582551a6105760ae8159003933a6439909499c343f47a29234998f077c436480999d6202465747a9874a1ea211cc23902ba4054140400f8a8e003a650c3170fb1326e2a091349893014c02781c6820b04142fc8af8988f179421b4c3f8646071a616c53d1f75308e88e92c1221d30860bc81c6982700dc4314c0f981e304c68e843b19fd304e21784311a09303e8e98d22981302340e3413f839e0bd409f4c0393322ffe8898a0697fb353c715821317ed2f7e3bb92a6977b098c82d4bbb84f646425dbc1c70fca218a409c5430eee48623adc75b1025155e3ad8556976b1d6c8aa40d38eb6034a5ccc75b256d2e4e3ad92ba97171d6c95e4b858eb644ca588c75b20992c2e3ad8f12847f1d6c11f4ac18eb64a8a55cc75b23ad2a963ad928a94fb1d6c8974a418eb6492a50fc75b1941250e3ad91aa92671d6c8bd45f18eb617c2494c75b245d247e3ad8ce0916f1d6c6e1411f8eb6047a439c75b19d121c63ad8d5e8be71d6c2f9486f8eb64222436c75b21211e4e3ad879281ff1d6c07f486b8eb622da434c75b1f391a0e3ad86828c631d6c31846378eb618da433c75b1e29218e3ad8f1090c31d6c78446ab8eb61aaa0e3c75b038d217e67a91e68673073c19c90411f5511ee0e7834708f6190a42ec75b0be240ca42dc75b02f23c4242cc75b10260eea429c59504c609044068fe690a3148428d857c909f18ec920484d860211fa424c25b06fd211600b82449087002483243e58e9e1da41f2483f849e2ac241ec27104da08d41b2483b85e60bd445c4839806e045a41bc5550af90f7e55c83de85f30be44a1482183aa208241ac1d511e920ce17389e4906304ac58847db8fb623ca417c4ad148e28fc25a8934895b20bc49d84ad126520be25784bb148112ae25584b91b8112ae49984ab125d20b6292851b0b7120ae2a385b89053002453e48278852191c33e44ef86da13bc361864d0aad20961cd839900123ca221bc0ef086e103a410c12b1719207e6258c710562320a40ec1290e41206e6f98d3d0562374240ccbbf20de2f8a2b9d0d30ae5205e66d8cc7056232aa40ac5c900dd204e02a8d0c90231aec7f1480f8fca065a406c0910b3e090a405cc471e7d20266bd82b31aa5033e067801c900f06ac0a24805814a3cda401d09501d9200605580a30b7d1ffe0428c1286430c841b247fd8c9619ea3fdc08322e51fe608782f50256450c1b947f786be06723fac03f01f6113408e455b8aaa087c2be45578aae156a007c00f23d91fce0078fda8fe3003c8a047ef801e4a4a3f6c00f23291fae00791b68ca7003c329415f801e057a3f4c00f19351f9e00790368fcb003c81a4611801e18423f1c00f20791f8600790048f97003c81d47c5801e46623e1c00f187d1ef60078d14819b003c0664797801e42d23cac00f1e311e4e0078f408b9f003c2e7478f801e) (ReplayFast.packedGroup 6 0x369a8cacec9062e1f1a882cd3f200e37d2673d10519ce4652751c2bb054a34ea2cbc5971d45492e2c58d28a48b15b49035241805248fe018802d18690a362c5828ca47b042c66a4d219a4232ac91ac2bd19b548be1638d4299a335141638cd0a44f0b146a74fb983be3ee2912ca2f247628c290dc7dd084e205a903d2071a95486611683649f673ecc69f521781f620e2906d1350539481e66b82c71c55205e15788169d4b147c7528f50981716cc60551df8066477a673d10519ce10f47604c9d8d82302a4edca1111ca27048a889da8f370dbc64e429f86461e6c14f51ed9ed23e1442a51b7806646da8f3c51f0a3215f2802c02d2009477e015802f1879476e0aa8d5ca3af11d482551d3809a3b9a247c96d091e1f728e7c3f907ea001493f8a66871307541c44ce1935e231c67089aaa1db1a8c34f85fb0f85260e7008ccb088237d2056c5010159257e3638f3c91b7236c4af491193060d3c488448fa1da155c22f848ea38f2a6461585708f9f17243e751bd8a8615f428f9212a3731484215402998ee00a466651b7805a312a8d5c64d0e2d46964b18a090ad6281a474c8e9240d46667b483f8a32b3a9c21f8ea0a2f7145c93251738a4a4a7a1dfc3bf221d13f64d889ab122e13f44ca515d836606528a8c1d522b9424e1a2909297bf16445ef483f8a7620fa856c6bd22a12cbe0168b2e847317dc85640c9819208e2857c033215d0c76131831ca2d71234224851907ba005c28d8428a03b009c80e515d8b924aa25c6c1d5171945561ae92828bdb09542f651518ada485a8a5ccc91a7a0b1c6f951499a82382c12d8c7692a332ac66c825b18690bf617e8950a28b38346a082c7199937566ea82b11a81257645d897d12ea1b4c48746ff92ba0bae17d82ea8397282c504892511c6280c0e586fe9ab70b0c1568d5aa2871e0c82e48bf85ea0bcc45f514185ea0bcc45d51378ec60b8a76ac26d226a091a74fc4331daa3a7a89ac26d062e09c220cc78308fe1064576490385ee0bd44814e5b9f86088a600ce511cb60f0c600513385ce0bd446b513185da279a897c35b048d448608081c6961706bc58550d38182434a4afc95f11790bae17588d891b70bec17588daa23b414c4bc415982b23bba88dc0c1048d27de52289f720a5444e0ac8782a22306bc588510d83be203a87fc7e11ab940fe34087fd09bd12b627b84a9207e12b287ec06b0e8216fc07f846c9abb023412344b789ee12da49dcd5d09c112e607f8b92896f415425b84b91275434e948826ca19f231c17f89aea0fb03ac07181c6a09b41f48264ecf9d9e1aaa157c109055d42fe456861d0582006a85ac503133942b618d8298a14f0024624891921621a02852cc49040d428e04f80a50039428623f8481088e2bb2849c917069e26c2848ced31bc634846654f2f86de136c0c08f2f08f126860ab89a0998f0dac6638362a11b04d43f3508b8a0626aa844c36b1bc542168a589b0a0fb0d1c48a4f39839e0dea4dec503137926860de81bf02aa3ce21d2c12b07491bc64d0834f12290e960a283a50de141be7eb89aa8a5314a41b548cd8c3e11da17ec2fd05f62332832d0b7084e3d0282fc20510d306bc434504da0a62672824d10f15d91fe60ea87f891d30bec17e88e89a6b36ac1e38bd498d7066c0ce80370fc930366bb8c0d04263a0a5ebc24d17ad094662d82511a69092e12b824b18d5410600b808f1c250cde19b834b124140fe84e84a09b7f0cbc0ac8c69065532466df8c91049a35da81ece95038d25be0af9272921b005c1cb46b1921a22e44b786b112d139a66008e69042635a281dd00d1c4540de14d8dcc92bf0bb44af4e1390d6384a81acfd7145d12ae2558a3f145e12cc49a5033895e281280cc85f215940565e48beaa01b2fc41e28e0ea00b00c46184fff894a129c2218f949b6b320c6a7824d1b693fee6a08e0d056237527f2c36d038d3f8e63b8d41049a36aa6dbcdb71ac6093c7244c6d849e096c63640ad815a11fa184c763061136f66de824b1c913f7e1b58dfe9fb716741204fd58b3a1aaa7e4cfd712d13f1e28189689e8b3e3c86788589a6f0db41918f4498bb317412a8d369d0f3f5c4bc4dad8eb636b40e34e79925635f44944c119cf230441e38e869f771ff42724dfd9e82486a61fc36f026e30fc79044bb940a282c49284bb18cb25845024be79bfa2f9c1e38df48ba7174c6324fb5a3b6382a63ccc7f18ee0f0463c4fb399960b1c7004fb1977e350c1e18d4093b334fc15e8e0085df276447482ef11ad15c6845857104ae09446944a998492437c54c47c78f8e34fc63a825b1bfd3eae309813895f737cc66482b31ba1190666b8641199d0e16256838495332bec8468a989f4f1e5c78f4fa39b4e37c412a8c729f3b00c465540e58a06281206fc0e501bd3e2e30c82e29f0702348514f7f887e305a7b7c03d08ad16de2a185b69caf111c2fd4cb3831a326206fc0df10c21d022a0c53d0a82477c6d246518662194472b422b99662f6411590a719662f641e1822a9edb155448f4f67887633ba3fdc03b0ff534c62a18d309eb7063456c46558ca219543f74e5f986618da602ce55180a0f0c72f4f57908641aa2dbcb990b6d1f9e04f87e69e2b167478a4f558ec60c1a7a2c1c701fa31a27a0c65722213ce65cc86589e5f04dc0e34f29926602d2792c159038e))) (q (q (ReplayFast.packedGroup 6 0x8b413d8bb51832381473791730cb1381608d86f893b7140495e49539c0a38342188e0684ff4af413f895306be0c2c23a811b060625ae169881692a709fc95e86c30a02390418185a305ca0b4c0ff854b855222e44b58eb512a5101e7b4800510a909fe95e86c30b6216cc2d184070666099c131866d06be21a486b81af1ed207c41838dc904fe44041fe4407a57a14047b581af041a1b0c12485a31c8219f40d385210a9607e4326864b17660c1c310847508e6101c94c89db182a209c4b28535203e2d827b5c5b3257a07c40fa80b7060e14043bc4895912a281c7b589be9d433df47d38f36982f07d413d8dc8855b305c75042a982ea0aa469d82ad1a9d4496892830aa5c30c0487c52df835e09e40f9822f167d44a616985149d1b459407bc0f72361105e1858417090103de07b861981ea3bba20bc5b10b660c1c23f8edb0c3207e43f984172581305e7469129182d4b5e16d83069e333c6411552d59ed203148804cff9f3216a42908cfea59b117c21352cb9a9e0dfc70652c79ed22f22960c7f3016e17ea95fc6390d8d4af617280e48fef136c3fb4f138602247a4a3cf130682251a7d3c113022a3e9a939c5a1040d49262d0891ea3f335241bf8e06a35f3524711821317e10e5e045839686ab243c1aa897e9d4f150c41b40cf9d4e1aaa065c0cb019d45465cc92030d55069e34c81a6840306747708edd022a08045db512b868e249286bca07124a0d044df41cd8d2e0732486c4231f2a24348a349578b92171c4ab4fe5948e0b0c4564fa98b921f4a797c47306153aee00590d69d4f21a42eb4e7b8aa22e2a720c5b31c6702dc33e4d719ae238cc1588e7a9b3b0a6437c4c1b8c964b12506cf2f14192fe6178853f0a6a3a9a4b2cc1b12c90aa615482c317f2084c7204c1b9b3a306a74dc213104d256e4ad88b912d645444a94c0d9eea259410988969663004c5984a0d981a285449384b5141930366068d77200e39d260acfa9182935fe48784bd12fd306e6bf8d86982b3a6c2188ea692cb367c9248d80912f3b0475084351d75209e8fc8c150862306a02ec8e512ca017444b44899f5e209a195c489235e0cac19485f522553ad60ea85c90bbd338e47a8ce313c93a4609480189c7f055c2504d5ba35e12243ec44079ab6101a71bc48920d9367621d842f1b35356e6ad8d9f055238fa352c69d0d461a947674cfb8b2649ca657cfe5053531466bb8caf02da314225dc98709750c960488325048d166e2cd8f52994f06042724c1f8306329a10ac20f042a3672523cc1f1d6a3a441e28ea6908b16741928845158127a617b82e713d1227e44f8097126912de25b92bf148d337e67d82bf054e337a67dccfb054a38da95dcdf11bca34f44248c72a56f0fc442c52ad9c0e2fc41e18e0ea1cb439432b91aea25b2f046d44c09816e19ea571c08918111bc607c8a1e8d270edc1dc851f15c5134623983b88313062437844978d26125c2684e71a25a39c43308e6aa55749fc26e515ba2b623124a7c503129d4aa64878097110946367008dff0cba37ea7eac45f231939b62388e6d0dd5394e63f83c7172933be8fe8fc697632ee46778bb119ed2fee86a8fd5186d1a4e729869317f54a9604581c6a54719341b04db788a2139266ec2ad058a33726b6c11302f21d6c00e42539ada094c6db529fa16e0d924bbc979121e25dc2578168980f24cc0574bab980e0b1c5d552998be2108a949c2350a554a2e7a084e0a50700241de52758a8a49d2922c013244d000e5ca800317dd480649780971135448643490a4a08f03f414d4fc9a08e0fd26ccd2011f9134ce6998c5904aa36624ecced313b2448224dc49b038d489e0088163189134ae5fa8bbf04b62e52129c25304b234aa8e5d1cb11ed36f662490a29adb36f46b6521f83aa474290ccc6f0d55478e6248feca397169447d51a5857a46861538d3aa2bb03f414e51219da6378a7a8d1d106f61ae452e49f9866a0d244fc498794160d3c4924985930a261a797ca15069e249a752cb99254d38e68d0801c9aab0d2451a41118222043c457472f8e5e3fc218cc2d50632071a404c80905860aa471c48099b0e0ab46aa46f98df22022113c347044d062e0dc915c8303062c0c081c6894f057c2534e9f830e05f40e34c93a1ba3f62607d22719552cfe00e80fd81fa448255cc2d9176d236e90f8c0f087e3a7a34dc6a50d3618f240ec26d243209c2248cdcf1bdd0e261c48037167d0e261c48039167d123e90289fe87134a0c02c8389091e12443ee819f0971156e6b78525255912e637f8afa8923236c6648df313c223bc162881c891f0c0c1c4c48f250646940388d2105ca12441fb850112da25cc5188a2311de27fc2b68388892318e4172861506de03ac0718479026e41f491287dd12da126c24888410d3e137c797867a891f348424783028937126c25c448f891e150c2ad448fa34a1854649928300e2038c247892b21ba18f476c86c50b4216ec23c8f211d4a3d442da8ff52395123e1b78c93234a01c407580e30c7249143ee896d091e103455c885523c60fd2922d28313fe25cc9228a30a5074a0c1108d20a507469423a928b25063482945ce5923494a0e17280e5240e45141e0922f999e48bc70a4fe5820203f47f282989a4334848a551a58b02481c6e7d1a51b9e25ec2b4897c8b2f165c1ee5265965e) (ReplayFast.packedGroup 6 0x3d168488b371da1302e2d88671181533a667488288b8b06f42e24417a1e6105a14fc08d053d3c1e36191c0864b167c19243798d660de2780c0a91f7109f62cc827c9d5b11d47564e798aa63d126e0c2671e011ea62e387a88f1f027c3c74bdb86da370242dc06b17b51c1e34d8e788b8b06c442d45c38b86171438346b58d6a3c1a588cedd1622067267fccff0a363e62648d09116fa3b424e5d0911dda3b42128c5c71395092e125825119213dd622392cc987330340b8816f18712f168fa8bc49d371f940cd4ced9d76054c8d34c89822a044c00e435386a63802606cced1c8e05b4644491381ea11b219bc337122525964b28c0d1d3630527b8c40724fe47b24c9c5031325211642286aa9ed70a6c14c81011f1109f613e91569c5f33ec95292948497092c64845cf8b9e0a02341c1af0d0529762818a5c8d4b1a5c3524d7f9afe41522bdc57b2031209e4138f7499bf337c7174f0b83ea3902771c0fd052d3b3e2a3839d0fed3ad60a980929d673acc14c4dbf8b220db47858dbf1d670dbc16b8b989d330b1c5df4e83a5b20d9271bc0070a8e38da729c47507312a960038e53154939f613d8fec9ceb0c0413d917c9ca7151c5fc83989c6f16d42ca8b0104d12a96552830a999f2e9c66b83c5199d2a960038547035e0c1c16d81f91c6e16d45528b989c6f0c1c16d82d31c0a001c2a38e0f888a4b02702cfeb000d360e70e8cd50872389a174c2e91c4533fe2d4815719fd0a5614a83649af707cc06642e997e235241748e0e9adb3f440034d5b834e13fa637cc2b0b412fe623a8402976b06140bd886a954b14243634a138d4e0fd24f7ce7d1d060f0473a449b801a3aca178cbf905e2361c2988d8288c3118c230849a928f28cc477862b13c11fe66a48a8b1c0d1fb61b6829689df238c3fc8a00832b2a940ca44ad84360e2220bca770fd9001e00383890436001a1d9c46708fd0c8670a922d17ed001e4f78321000e2fac1d98639035e105c0f183f708e613441db89290022004c061875b0b4213bc325918f02c5105e00383b317d6105c13292c70959105e0038beb082e098c96383b3095b4b8488744a19ca631da20bc321000e2f9c20b83f9018e3c7c1134417864206dc00383b30c662fac2d983f907de157c31b43b3800e2fac19083b3077f0fdc5e443b3800e2fac190847f08ce0efc13380a917ce0fe41d98783082e248c0acc36d02b10efe0038321077e284c1318beb258e0ccc7be85a3176a22545e480c71e3e11fc22f83f907d212b4250894712692ed620680c707d23c7c77183649427001c1df832117ce12047508226877f0c8400383bf17d527be2a1884e9343150c905479b89b23b7238bcf692201132e96390f8877f2f241fb841686430c8431d8321251e4a9c190854309964614947866d0ce61c5a190c00717d627bc19084cb04c64b842018473077d0c860038beb0616284c1fe83f1080627bc28c92030f36132c87c90fb05b20b6c2858509038e1aac4d0832094271e6c2da840313de43e487d82db0a122e624f7d07709951e6e2658263000e16cc2d8867307fa3da43cd8bea8997132c7fb821d0997132c00389ef221e2faa4f7ca1313de001a509ca130806132c2858509176a26865e490f921f642cc1f891bb05b645cc4d081c6976b100c2658d7b03ce11bc7024a13800e100c26586c30b6216cc3cd89ef9fca006a3cdd20321f231bc3cd44cba0ea001c20184cb13de356c5da82651cde0ff450984069ab708b483a4bb59246006c509cf2f03cd27be1b885b30b620ff42ea830b1b9207fc18144cb880627bc265837122e60ff47b485d501a2099411681f10f2a39bc7b8878d060e1b1474c49ef800e100c26583fd1ed208b40f889230036079c239830689970dc42d985b10d860ff42ea81f5016e19f476784cb0f1922569108e228dd711bc37547178f360c1a32cc1831ad9152e070909a800f152c7fb80068a97087400343939efa247a13fc7d908ad07a628088da81e73e5c38b40078a96099c13f92bd0492001c4ed8bb507ee078c07685a100a23df40db80d50b46083478989ef05a607a42168f191f4e03ca0f4ca13259503ce19990d6800f09fc2d0854b04c64af40d7800706160c0c23a82d307fa3da410386590012013c40b81e11621001e0d7827f0b42152c1318267257a092410688950fbe356c1ac81e12252205c7fd819102f60df48db8c491e2638dc509842d08de04548348447200e0e4c0f3801d1a522efc69d8d471a861d3403a81e901e601140034e3786fe353a6adcd5b08ea27fc08d8659020a1f726adc3651db63d040e54895a0ee152a32cc11b102d152e32c827f0b460b9444a85a1040a0b4c2a54bb583c603b40619272930f21b412348958cb209fc95e85a3112a2ed40548986976b168c7be85012502261e4c390d693df078c0d78bb4912b19640d7827f257a356c0f0889504ca16844f7912905a6055448f49efa5a227ba44ac65905ca09a411288949ab7083413f8249130e34fc7009105058e10b408d8cca976b3df49244a0d83363e1c6ae49db83c6482232cc65904fe4af44ed847506060b4c5068f69176a3812506c22d13df27bc0ba49db8616196695e81f1060e09fc12489db08ea19647b48a0d176b1e241fe4a0d823638146ad8e3711b6283232cd2bd03e20c1c36281af04fe18cc5cc847504ca)) (q (ReplayFast.packedGroup 6 0x428c07f80fd03d208aa0e4c0a507360bc41fb80e901c2411c37c809f014a3a7c0c985bf03910a7e1fb8bc9053e0c9428084750d024024849801b180633e2192c36b09c6106214fc6c507ee03a407090470e4e1be214ac14701723ffc3628301014e02a41fb8bc901d20384106850108ea11cc319839b0a920bc40e481f303ea1e543c18e5f03f603f437c41fb84c20a520e4c0d5208e39ac78c4147853e02e40fd8301028e157c88584cb21660c9c777414783f618e43198301053e051c05c80e901c20b9428a83f90a96027c07481c9064a36a48828fc50a2e146c5ed8d9c864b45dc19241c981d2072228ac1fb0c7218cc180829f028e02e407480e105ca0fe428a854b9ed247b413d8d371ee1145684a917d064a152c6d48d9322090a7e05c80a1014e02a40a380e901c2083406a81fb060218cc31c829f03ce36ec22f847101fa0e6c7dd8ea8853f09ac05380e9053e4b7c37c429f84d603a4070832523260a7c37c432581c21aac8e783250a9507ee2f98147817203a4070814703f6015c85981e70fce0d841b5864d08ce119422f8c191e5233f47b7848083f7051c05c8fff060218cc31c81fb09c6440c60c44e38d3e138c7ec44199832408491c41fb81d203840fd8363198e2f6c8c9851f0a963cf47a541fb81d21c9c04f81c9a14e1d920a3c0b904c20fe47b4814725c23ffa0a3c0b904c20fe47b480a90492083420c86210602051c1b281c903f6402422290b7105e0ba20fdc1c901d2038406a81fb0f0631248bc881683f703fc07e8ea8828f18e4319830104c20fe47b480a1014e02a407480e106b614543b28013189207ec9138f6d0f861bcc0a347c39cbe133c3e1842108f11d96105917d1a5a147c8fa854a88330c1c0fb84188e4f0d8484a836b0c9a34b20e4c0a906ca09842708e1d02c23c5c77740b983923df439381e307ee03b49048c49017217cc18086c51dee11d428084731b161d9487286f88e4f07243e382711efa3cdc2f98301119607d417286330c72413439384cb2166211437c47279326424c393801a93271c9c6c048cb8be64b841728639220a1c9e393868121261a048298f5d19f11c9e22792728be73b6c37c41c986664174172881705063b6c16982390be6384406292091e3e331c0e481e306c248e48ca84a91196264c16687270e6a0dca708c81705a608e476d8f7d1c22078c3628ef69c23205c76d82d3020a08e42f9912925c2465482e8f7d05ca384431c8ef7036a077c663904d2472113c5f54e118c6638422f9cedb04da3c4c89a83651d9a2ecc3608e750be54a8e13d8c18a49309b4062822d06ca1b043798471080e4402789c26d20ba3df40ef8f1f1e120d7c3c48f010182434c35392490a3e247c78982db20f61aaa94dc50112d943ee46d8beb13fd27762318d028cc719843318e2c91cf389432f8e2691af43ec66648cb9c86232a096c9dd11ce04b446b528b83be15ba939c5011f773eec26f52499e023fba4c2d081255515ae2b589851f8d488618b8ee2a173455c85c823e9e6b14ec79a89dea407300c6ff467b8c9a1b0c33d50d58aae0ef26c0c54918110ab61568d80893b43544b1408f87ea023c24e81bea1ab25f44bd8975244625c23d4c0bf0f513db631c863307ea3064047920299eb02340df859d19e926162b5898493c306f40dd8e6a8ecb236c4ff8a2b146227843b28a229b17362c1cc4f1991b608aa314c5690c513aa646d86f904c2132c78c4df9a5363c825fdcf6d044517be6fc8dfb1bea17bc6fb4327a1aa18cc31c8c19064e2fea2a0c5411d5139ae07f92209b77015c00e424f9b7635a41278e6aa30314a41945169a30245a2734ce5106d233ca48ac67925461a020c4c99f122a26240c48c03068112666c2849884230844734449d893a0f72916c8db206948866819167038925266628948a40712742cb4499915a2b6c24c51f58c960f728e0c0b70ef146c67eb89b4a34f15a444b4323811a0c8c758915ca2eb1a94236504781fa411a203c1e7080d441685f90b4a1f7335c1e38ba6a1af3b9c5f5509b9b664ab432e8320a0f714143634c118976304483bcfd71eb9411e82391670fd940f688583f4834322b40d0824d173540ce24b88ad057a291a80fcc65124a40cc5014c53926a290c80f89c689332f1c5cd902903410f7e08183de867f314c5d0833f07050f7e047849907bd38ce5d08383078a3152636c5350a6214bc6d24c5d8a363bea2b5c5030ad5289e89a8a271da929762b49174943b151c2dc915f22f6491c2c9800920f5286e2dd917b1c6515be8bf80ec8ad715ac50e8a5c8ad715bc2b58a1a930b140c4c24ba1974231746368ba09347269c4d78999135a488c4d1429f838e03f414f501f8b9217a250ec56d14393a667168ddf0566336211bc18d236108d611b823519120d926d8cdb11a9535c65d38e9917ed20264048d709fff3b6c40b4d9d86c63672334c34d0cd131a655e8dd08fdb1fb46344fe599aa376e6ed82b31c4d210626e88410daa117c7ff4c1f816600ec60f442f887610bc7104fb982f6045a727c4331c9d3e9e5cc80ce9c3b4a2c1b24a4f89ce13ac2768a4e9ba300ec08e4d5d90d2082a155cdd11bc60aac6644c27848e3574044903c982b044c3414913823a43144894bcd9c3a10d47134897982a225a10ac5b11b91084610a8c2704222f327ccc1212529) (ReplayFast.packedGroup 6 0x84c5d342db849a2f52102c2db040913be0e083fd0b7645ec0d3903c89a3312c5ca821318fd12662b888771031023e7b484cb0416247c027808e84af2e445e2825717ad10664138e8b112d0e4e2858c491d590cfe02f8826864f417407680c5047d0c7e8f48e0a8397030c40141c99c1a2fdc1e38e2a818f244c23c40b98172019406381c903960c9c0ef920906020c7c8bd8392864f019405c8843251a031c0e481cb06020c7c4168eed063e16ec8bd83011efa3e5c1058b5925a90c7e003845b04d2165419f85b4839703840748e8d02f221846de41c98172019406383010bc607240e5917b03be1b620e5c0b9018e01942f181c906c20c044168eed0b7619b49468f7d0a9646020e4c0650602098c96a8514818f019431d8065017208340e581df018e0c7c9048419064e15bc35f847307ee11d438583b90c42077c06a85010d923e1c5888f7b003e006c0e489988833072c0ef831f00ca0c0405c83270ade0ccc08483f708e611d438584d117d604b609683a791c60c94503431f8396077c05c803b01c2171404f886118920072063c1cb03be02a42b781cb01523df48c780c7063e1034940431f8396463c0618065018e11cc1dc80b901523df482e831f243a0ccc5f584ef13fd072e03280b90396447c1d38fb71e0a1a048498c10874f02e403281cb06d60d84360864d1525072e05c8e8d04e202e474681ca852b1af441041cb80ca02e4421811b251a0c041369249252239d460e41898d2e4762032c21d039601942dd85f3060e0a540c481df03e23df482e819b09ea0b6c338866b1f4d062605c928d0396019418381f12106062414a85f30ae2338214ac3070312072c03285f30b7619b43398f2b06663df40f881f705b60ab47d3915123e60fac0638beb1f9e3c7c80f41898be6078c90481cb00ca16ec36183f7017245ec0768419018219b484185710f36046c23789a280cb02e403285f303124a2c08d418980ca072c2f983f7179202e490e8beb13fe266450486011a3d01961838065039617cc05c8f7d0f8e3a840f8928d1db6413c05c818900ca072c27e8fb70d01062618380650be6072c05c87c7031108d626a86808313078c90483f71d422f240fc8f050a921574849801b031101962f9905d1efa02e40328873046a3c7a032c5f320ba0ccc0e580b9041a0b941d382951e0a0c1c0f882d31166338440c8ffb1e0646dc1e3905300c90c9e78280b8852b196c216820d01aa078c1fb84d50d8648245e488dd1e0a0c9c14a849913310e9e1b581cb817235b42f982710be602e40e5811b1d761c2c1af918f0f120d641d386c704da434c5dd82ac874f02e40e5811b0be60d643c4918f0e163aec13690d31776142415641cb8be641747be80b903960c7e439918f046b030464441cb83960ccc172823506b60c1c0f889f720a6290c502856918a508d605c85f304da3c142a480b910860c1c76d823506ca0b6c0fc831f1cae14aa0e5c0b90be63df482e81e3038e03040618c8913b60fdc2168249041a09b48698fd317923c3478282ad0d8641ec0e542ad8d560b6c69641cb85e2035425281cb178e22b45238b9b15b607bc54587110e1a0ab4371879f0cba0e9c39584f114991c9e4cc89a5135e469c4d646d9a4120e4a364cee11f0e08fa35fc4d90d0117ce05c803b01c203a474685c5038e027c7aa45e3831a3a322aec6c3181109d68ae86f8824f1bac23e40b9843a02e2092c68f1631019606a893511ea290c42589c706e6042c35e85c90e721cf439a8143171a1bd437e871f0356049c092817304ea019436486d88a9745dc60c445b8a8e001a193cf150d7e1aaa02ac055027103ce01e8fc5201242c428b846f1e2102e62a582d30a9603cc05c8327105a45ec22d432781720c9c079854b060e16ec41686c11ed609ec31988448a970c9c37c40f3864e02e40038e37067e0c1c76d81f11602491c7be800b01e50cfe2a38af11f8a491c8e08779001607d48d543278172152c79585e31efa3c242ae8333064e16ec339866d067e0b6c1698c2b22a214a48f9885317d6407a19fc0b90a9620b479585e31efa3c242ae833f0022004c7998af90a51178e2ae80b90a9603a42dd85e306023ffa2f1c33f001237022aec55d0172152c0f883070b7619b495192d48abb07cc05c854b03e20c9c1fc80c50b7603a44168caf1ed2175418e87ab18563bbc840830715aa3eaa2a5c0b904c6099c7be800725aa14540fc854705a6194416d83270ade3fac0ef8e0f06c91456003833f0012491a19fd17d04161574637432781720c9c28a854b067e45ec0f1839305a61be22a5c33f105a078c070881705a632ba28ac0b9064e0cfc41681e3018a07c465786f8867f078c0038b01248e3fac9048269001616541238a5b0c9a3c1a193c0b907ee0c9c2dd86730cda45ec0f1833f083348247be8fa705b6247a19fc0b907ee0c9c2dd86730cda0cfc7d3838385b618cc183433f87ee02e40708327105a078c0f88caf102d0c9e0f18267000e3df49048feb07ce11d4003854704c60c1c76d81f905b619441b286730cda16c406743258d7a2e32191c82508de178a14fc2d50646071a14acc550706011419f41c99c6631545d083830a9a01140328c6d1f21051e52685a5149102e605c80e901c2083406a814707ee2f2414a8fff06021b1414f80a508ea0e6c17881c903e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2694518889b13e228b40b389c4840321542ea8e4d03cd07ae41683f70a16065c55e829d102d04b6032850b09b2164c76f8197033243dc1ae8e3b02271f6440b406580ca04b42c981130a1607ac1cb83db001644420f5c12d0d8613640f58521105a0d7c72041eb80ca0fb40d78065025a164c76f81130a16071c4ee8e3b1d760f720d0c9dd038d04b67828065025a1b0c0028f4f1ab20d747c241539f420e52096d02d0226042436184d909ee196c3408c330cf2063431f86a10c96191c3788f9f025a053e4a9842f179904b60b2812d098e1dec3bf87810e921e843dc814f02a6383470587231b55054e73186e71c59053e3b48c8318ee31c454d8c7b18c6320429e837d03d6179c864858b0c4e0e3c5c186090b8615a435a412d82ca381c7128daf165e1c0208ecdf118e649946f241138226136403284471c760474361814f0cf21a8446e812d06be05ec08a847508de142c9588597038e004409c8ab90c0d053e03284d9088e38ec08e812d06be05ec229847508de142c94a86a9256200448bd814f06e20dbc105414fa52a00447498c2b05c238ba096c50b09b21a0467d819a823b43dc0c68680811f39041da83f480cb019409685b30b62023c0a786c3182a1a0c0d7801301f603d408e412d80ca0d7c35f408f80ca0d7c138806506be16cc2d884d90a16066c0a88489037a3b840a786c3011e002408a811d88fa1a942368ee72431023e0328f0506be1364285819b02a2054c0de8add011e0424361811d1d3636ec2378f07009639043bb8201025a0cd44eb89ed05ce125a096c01b0259053e285847509b24554032835f011e1b0c0d3867d0d420a82047c35f09b23c14003868080cb053c04781a104ae05ec285830706de0c2c032833f0022030455c406586de01ac032433f86de1d8c83e806484af095c14ac03b013e0c1c1b7876310a5095e1fb850b09b2066c76e824b963244020d0c08f0a161b0c26c84750e16068433e86a10c32066c6358f7c8343023c1fb8473029e11d438583b90a1613648aa8ebb0c763c140848333031a05ec1258b590cda095c14a833f034204b219fc03701c62a644104295866604244c741b7836e02e212bc63b06de0c0476c838923f603140e38123131e06841d3424b88e62934764898e811f053c28581af011e06e40e0824b08ea11cc38582d91709092e04781c1037213640a781af0a16092c12b819b007631a4058882908de2ae474a42579a6206e426c81af0a1606341858307162246ea125c6bf0212023c199814f02460b941d3824b1492228445688f684971c0c1928a5d11f1023e26c81af0a16023c08a811304961a040bd81c701960ff2125c08f08ea053c125851d03f20c1a125c08f08ea34c4089811508de142c216814f0c8a0a5426c8f05035e0b9427b865b02ca20b41fe8b3701962edc0e3801102f62d640d383f5074643ac1258999118e22344d389af03a6017c440424b85e2095c12584c710121dfc0138a84811f053c385906b1d76191414a84d91e0a06bc7f486c3158a1a7c32486470de209147cf808f1d922664463888d067e2692047c6490d3e1a7428586c309b219b48e3921322f60ff424c87270602023a562c70b1d760a5426c81af0a161b0c33e867902f62d640e383fd0d373da41f982ac8c8b06346348c1f0d423c1a14ac36d183e2b720a7c6c309b20a540a7818d034e19f4350864d05431bc476842958d86136419981a70cfa1a8432686f10541053e322882d15ba2cdc34d8d31029e3c840f38f050212462c9028a0714020a54471414f95ba191434d8d311e0a3fa40848ee9158a11bc75d814f16b2454a562cee922f604b490290eb23f91a6e32286c30d36484c3178995835e2e6234dc645132a19b40bd833308ea142c38584731e0a0424361863d0d3618545c290d503822f14819812c932b136436181cd035e2e64909863c8c8b1b0c26c8645132a26a230cc7fb1ba2186463449a9925619e24cac64508ea3aec23981090d8613643408679149a0ccc0c686490c8e1fbc8a08fa3131f269c46382951359181e0c6835d0666042436184d92316181c237898e8c8b3fa408486bf06660634322846f2316263e682880b935e269c5d388c68c8b06341ae86c309b2181e19981091d76462c0a78fa320e219e20a7d18b135e231c4d48995134a1ae430081d509d2053c322880b06ee2e34562898f0e6a06ac303905897af42347704bc797922bb25e2cd6b20fa126a244c6c309b2111c2444515805643c428a4025805600945ca4bbb841a0e2480c4ab1a1b6409c5584ba782561ae45c64ba183823f225cdc1af01712e460b08f411e2e071a184c0e701720c247774b319efa2c663e58388962321ac835819695b7146c28b8b3115f12a4e0cf90b720d9293634090712471282645b8faa93ef297436b499385f60dea465c12b1f9522b60e9805f0d720bfc8da80dc912f0d647f7487380d20e22429c0e10b8a3bba425c447023521169078006906b0a5c14c80171d61209e82d8816904321847dc8b849033477c8024803a39a0a1a3e4c1dd10691f0e17a88f483f707ec1b5479b8c2634723b2c26d231222d2395cde5151634f236ccd6915163942364c21f071117ce6f28d3d1bda37cc2aec43b1515152e7068a8b1a9d145601581ee89fb00943e4405588ce015227acddd17c6084c69d44f199ae) (q (ReplayFast.packedGroup 6 0x219442c8881002e030404885bd0482098c0038a0d125643748b983f910820fd22dec09106da08cc43690010b7a2772440c8710fca0e2471e81df0b2a3ccc3a082470fd203e493e48718b2a002c01b90831e02091a432c1df0022030c09a898690b341e471e81df0b2a137450646b190761ac237dc5431b950d0642c83a7124a281c2d181cf23fe0d0434685c10b8e26fc37d89fd13da3da4112908690b30e9c89548298b1e175a410c0c50f29206694686da827f07541a391eb027d202e58080068d671af43598a4a901309c4897826c8fef0fa4206408f8b760ff4201808f01651ee61e385330f711fb62dd83fd0806023c7c044b581ce46ca1e8c07913be0f442c4825b0a2a12d479a45358a6a1d843a787130f3a2d742b68f268f73402c000901c8f0308341c442a3854637823bbc3e9060910a62c9848d1ade1aa400b84291726146c33890e28e4f086c5cd46d98a8646142bc8e7b0b41185e0d790f3009e014c0bf44ef8c2211fa210c2f511c50ca630b842085ab067448b4253835e1c9c041808100222fe4229825309de1b64237850b1d5a02140d79045010624cc16a8329021202cc0328f7b10151b66129872717f21b6423f44ef97f21c9c277847f04a61b6605981af0306465c49944efa08a1c9c04280b300ca16ec6d44253a08a02cc0d78727010a00ec88c8bf908a2060c49984ef242a462c36c825313611c9e01d80b08e0f43b41fa4663a31a198c47341a983522712380c18f0d011b667388e4b1c8e197472446bf94ca091a35ac1af20f91a866a48c7d04b63892333c453209517ae0168b708b6f150c2f585790c6a18bc2db464f81720c2a322c447251a3e62313c0b90445186607e8ac102ba384a303c15f0851179e2c9882a8b8b29d40488b3e8b8703f42cb8e3922b9165e07e82dd1a2a00722b3c15d1f11155e74a8ae2840b1a7434b886904090b5e34b82d70fd9085e03181d50d7a15b410b89928a830d1c19a892089b31104616431d843a0c7224cc55301f63a0422f84250a36193c93d83ef10cd123e30a92b88913079c79084ca885f123400243ed9086011c00485c5030621aa1edc187256e3a7a1dacfb319d6303a1d3c3a70152059a1d3c12d0acd0e3e66e8e3119ed0df688791c486df2eec8fe92dc825b0df41b791b306fa01941b7812d04ae001c2d885b3220e00dc3fb8c9d09010df6032837d06de04b412b800706be02a43e592811e6e302c8e1437d87120dbe032840300ca077c054856e825b04b41af827106be4854804433f8d8215d42bb8c0886131b248c7425780ca059c0ef80a90d9215ba096c12d1fd507ae34b886482cf0194201412d96023b3a036c05f1109019609680650a161b0c26c806d032e2b746198ca9102d03ce1cc839b0a2e4a0a055c46f03cd01b603683f7025a019436184d90d0230cc1af835d035e2af450f881680db04b4032850b0d8613640f580ab06be0d7461986790d421924323816704ae40247e1803d02fa03cc1fe84751dde01b4070809f050245743b1830917f61f045dd84f91291095e26c80650a16095a18ec545106d059e032850b09b20d7c61b816685c30cd44f841eb83d602aa125c30703ee0c2a0f5c3fd03d604b4032850b09b2092c0be81af1dde03840738dad05c20b6418342e18d8611d4239863b0cf2306c87d424b80ca142c26c824b032d07ae032850b09b207ac12bc2e1032d07ae12b806509b205f40d781eb07fa3bbc77c809f0ec644ca0f5c35f02fa06bc036825706ba04b403284d902ca07ac127d0190446258a0f5c24f0b02479c23a8c3703d613e44cd424f841a0dbc27b865b251e07ac2a08c37049e131c3bf8749071e359418e8e54849f093c36c431d8e921e8485783a684af0d741af812d00ca142c26c84f70cb6059412b831d032e06bc19f8bc900da125c6008c05251e359c0f58e61186e131c3bf87a1058e20fc661406d8a1600d4073806c867f019426c850b063a065c12b835d06be04b436184f70cb60594239833f06fa0e2460284971802359c8f381eb186e131c3bf87490f42326c1d3c83f1b710df626c81af025a1b0c4d4836f8aee15d43178e5e867f49ec383431d82fa0b861fe824b8376092a12bc25707f90a8633c89a90c92191c3f7425784ae09d623a918a84af019426c81bd04ae055c0a8918b08e6109446d4257825a019428586c309b2065c77c80e7013e06bc77787630dfe2fec2718678837b0bd4477412d835e02ac336835f0d8604b42a1887122be219a0b3cf83032d04b605581af0cda023c28586c3025a155c494885908ca0c749639150825b13640328167015619b41ae835f011e04b47f481bc840320641ca41eb9772458c7b38cf6837b06bc285882d07fa06f423a8473121a236c0f580e123ca457415741eb905a065c884866713fd06f61fe81af0a1606f423781eb032e054421488db15da27a4183848e83d706bc070915d102d06f6285847d024e115c83480e101fd059e055808f0a1613645e7920f02fa3df41fe40ab80ca142c26c8199037606f40aa850b0d8619f43238274811f04b4032850b0d8613640b3819d033206ec0f580ab0fca16cc6ad808e83d7019428584d902ce06640aa81bd037620b413a416787ee04b47f480650d861364199835f06ba19b441681eb037606f40a8820102ce11bc50e86ea82cf20b47f5842911b6) (ReplayFast.packedGroup 6 0x1aae0d786aa838f06bc0e34933835e342a0d0c1af03412486022806692333e54486c1af22ce17c2473c1c1235123360d78ae3048d220608c85d3122d1dc628c8543225a1f1a06fc0df071103de0d780f6824b1dc42b481248613031418448718016005c6bd4311850a0c42432c30710b306bc60c4269818a09a2420c2e711b11de62068778859b1ce439482cc906f14044f748278b0240623ffc4711bf11f9e34f923904ce069a2cdc47303cd04460b2810b022223ba147c00d051e44da16ac7c702320b520dfc1af1e620fa434983f90b3636b42328509037d1a4e1f486928f33299c50946df8a721b7c3cc47e38aee3ba2197c06507f109a6116828103e61a7c1349113065d074e0e98f9b20e51ef63de90dc8cf70d6c33d47cfa40226923d5c1af007a301a134c22d04d11e4e0a78a148d9f4a5c6434381870201e436745338a6641423c7c6bd1e710976106825c8ef302a41548f0884bb490c030806310f1027612e858900f23d8c813809c835327c451a8a31035226922adc99d118a267c3e78988847f203411f8fdb22de184c35543af97d62f946f28de71bde2d94022854d075d112621687dd25363b1a1cfd16b08920e7c005800d0ab503de07b8b8e8df7039c1f6c3ed20d5037e0d780de8cb3077c3c743d18a760f421f6c1af07d919160ea899286db0db47924619835e1e4a193c6c3064d0b5e35182d68c271a8c5d045cf801e1ffa2bdc2090a42145c2e782028ad7060c0d78c208abf3d0c7a8455d841a15ea2abc58f1b7d13be01d865886e30dc460b4469a5c2088a226c1df0fcd0fee8e38ec8872714947594355835e3a32194c52106510c9e32591ac85531f2c7be424384e2003c1344127807e11347de4121a552252a05cd1f1017232fc2198d9a817310c421f8cb6803702e4181400f803604840f1800f024e098c1329209108a45cc1c4818b83e2272a093c5bb001f04840f1801b018a0dc40c586c3024e003c1c480ed039614043d587930c9a19f418b8816801f048400d812706e21654909862700d201ac8bd80c5105a003c36181e3031609ec25681f113963e0c615907d072611a408f8619102d049e09086c303c6006c13182652412140478583888243006c06283710b2a049c090838900d601a4075827b03ea090c2d980cd25be0c9c07f92c08487049c0908389095a006c0f8827b01d6483c06283710316304c41683f9195e090c33b8b8b1aa63dc2121c3890d920dc457d8ee90d824ae430983e3080e155c8e484568243049c09082430035048609382a904c616cc00d827b06aa3df406283710b2a0c9c8808b8b07f6001432581210ef242721fdc01b04f60dc409385950b6620dc42a855f1b923b9418583a18ad637ba154c01b1ba61654415812706aa09ec7be80c506e2062c88083fb09de0e8442a838b1aa62e2c090914101ca47f44bb8ef105510e8600290ef1f0a49fc5f58adb074113be1b8867706c230ac18b85631aa6400c322881687432eec6cc4355824e006c0c5826501d2039c0e5917b04ca0dc407385952426189c3d5864d01d2031413d82091db211fc1858c3e84870dc42ca80b90df6088a093c5950b76098c52d800713b1006e09385bb0b2a062c09382630036296c00385011b6e424200dc1270b2a4a9c09385950742296c1c482630486062c5dd855d1256437427788b706aa443c362801b0d6113be0c5812704c6090c1d0859514b61bfc5dd824909dd15765dd82491dca13be1aa8e471c8a392c2ae8d628743090c131818b0b2a13bc121826303160db41d080e301d6304c84843a1824e165495382228487049c2ca81b788b616d2093ce3d0b2a0e8409385b304c6090c3f181b7000e3bec00582470c9a1de418547e3824e098c4ec46a58aea088a121c12704c60e840c585950d920e2490790ff00d601a400381cd2572090c277c247251a4242121c1cd0c9a08cc1968f170cfa00743f186c321f239ca093c12707f5086e76b852b03f20a6a093c4ef0b2a090c84b821b0d4a13bc2ca82430742005c0c5812710724242093c5470a361654121808d101a3f3c808864d002e004486f867320b620e46968f21024e11fa352c4ef0b2a090c1d090110c9a005c0c5877920b620e440b45bd98723034646816b19e513be1d085950486062c9468d212022193486f859501720c2c41387788743062c7db867707690c9e35284ee831716540ef83a1025a062c71e91db04864044919835d1f0e114475d418b874204b486f806503160c9c33584db04f62e2c76c88cc864f062c06283a1025a437c03281df0b2a21043368f8306ba071c3d5813708fe3b6419386c907120c0486e418b874204b486f818b0b7a2104336867306ba2d640088c9690830e8409681df0b2a210484c45bd8b7a077c420c78f0f5516f6062812d21be077c2ca920921322c6403481c71e1239fc234827b1855062e06283a1025a437c03281df0b2a19dc26d92130b7a189c03580690f9611e40e387e70ee633b40c545bd874204b44168677018a437c2de87ab014a05fc48c8f791f2d16f61c48f22874341e41d085bb018a0dc40ef8265231e08bc1c4874110c2427a1d0c1df0b2a476c2de83a10b6a16842dd92a708b6463c111911b06da42922dec59523b638f483c860a874338f40ef8595074241e42808a0c874321c41d086c91c7a077c2ca848108f2))) (q (q (ReplayFast.packedGroup 6 0xc140478b0109ce1ddc07383f70c4e29cc5f58b2715ae084c4b445cf96022c5c58f808f1656173c2dd865b0e2a10b457e83d30eba1b443bf92550c562c842218b228e2b038407484ed0e2a49c41fb8a228e2b2f5c2208ab68c5713a427384be8c5310ec2208aca8c1f0b0c58a45cf9656173c56b803b0bf70b1c55b4265801e099404745eb87f24abc28289d689c700b47b243ab89da13ac02283c30755113637f8dc71dc90bae17282eb041a3b9430a8389089a029404f885f0ec644dc0ef80e110a221b455c444d841a0e240ef8f7d1e3e0314560885e86f32c040038267014e02a4648437594fa07dc3c1421984320edc49481551ee50cbe2f58e0c85f321543cc42198eb60ee20fdc00704e1077640380dc82e71d6c7c7414383f605cc46989d103aa0bec90f86bd0e721cf437a87150f7e1e2c4e0856d00c6403c4658219139e2734239814313a60b1c31441738612077406481fb02e617541fb8f6911de0bec17c8a57042e283a17cc0c50712463c47782fb001e05a425484ab0c960cbc91c913905f10cbe76c848082e703240ee838903f603148808095231e28c40b988e5116223f42b683471a4505ce35e82fb0c8a1ce439e873b0dea1bf43d7832f068e05ca184c1fb06120fdc51888ef0d7a191439d87af144642b44ff432f924e42b449e430983ba03140648389231e046c27290550612335447f810b127d0c2682a88ef03f60bec0b441fb819225ca0eec0c903ba25ca0f6c5c71fe50776518830903ba0bcc0f641dd83ba075447f41ed91de27fc8e887390e2a07ec031856d03d90c260fd80c905e60fdc184837903aa073c19788b10f6a019439f837512090de64ff91d10e761ebc8568a22865f239485688fc8613240450881d506121ce437a832f1196294a197c90103aa0c2439c87151422018c23991ef03db07b410c430986e60de41a58a5900ca25020fdc0c9136e253446486bd0c8a1cf439d878b0f5e266c856900f13660fdc4da41bd925e4792064c1fb138a06f406483090e4e0fdc4ff85010a122694518870314ba0cbc2e38a22865f1c0c39d87af0d7a1f4c2f08a330b4644542b089a881930c24064832f20a624fc47f8a570d7a07c45ee89e6865f07c47eb8bda819307cc27180c9018a17ec78f844d065d17ee0f981f109c603240ef8309018a1b2403584ad0f96039c2fd8773065f079c8f6832f06c517ee0ef80c5038e3a542fd800f1e560a049638f090d46244a2fdc1df018a2f5c1b18d170cea12a46be89031a0a390c4c888c9136a18ac23989b889c7077c0628bd701920c240f88b5d04562e6c66f422b83be1f2c07381948193077c062815503e608ac0648bd7100a48dc00e80fd0a022612115c1f303e2077c062886d17ae1f9c78f84e3089a428c1b68d0901fe08ec5cd81f501aa396c0f385fb0a5a083411545fb8a5617ec0c482230c1e250a3f3c1df018a2f5c2568d208613265c134833301920c241a283491375196607e801c8613077c062865921023c7c07e874084d30d1c1a2891683f7271413481fa85c343744d34269866609a417041fb938a03144a381f303f6077c3c4830901520aa45eb806b095a3c2486e90e710e21dca38bc5bf21cd07ee4e281f5128e03140fd86c9095a1f9c38b800f21ba0a0238bc6c9018a319c38b83648fcf1b2406292b90c1e1e543f9904b0a911c5e86e8ff483f727140f981f103ea251c06286270aee1e5429281fb13b641747be82430e2e0d947fa822d0ca21754687819f22ea11e238bc0c51b961c5a0fdc0c50aee1e543078525043a07cc0fa878303f6372c31b87e71ed210320fdc11b03f64242497c111125d251e4e281f1128d2f6e89888fe97af444401b803b01d92f3e3648b9b0b0106be6c181af19a610c466d4bcd9b2a05b465b431382960c4a5e2cbe51bde0f146f34bb7931211b2219c2d3047106be6c18433087e388200dc1af003508fe0d7823e885306bc2144bb5835e453208fc1af023d165e0d78596975f06bc8204627835e189a2e1c1af0b8516de0d785b68c9f06bc32746d9835e1b6224cc1af09312e9e0d78bb487b706bc1ed4ae3835e2b8a5d0c1af1dd5214e0d788528d3706bc34d4b91835e2e425ccc1af17ad178e0d785e2972706bc86a429f835e0a7a18cc1af06310ab60d782ac971f06bc85c4b8d835e411a5c5c1af24412e160d78e5e96e306bc5fd4b5d835e3b8a5acc1af214908560d78214967f06bc6134461835e11820cac1af032913be0d784ee819f06bc0674b2f835e329a378c1af0de12c460d7929895bb06bc736417f835e05fa562c1af22412b060d791e2957b06bc75241c5835e071255cc1af22b92a660d7924481fb06bc07e4181835e0602226c1af08992a160d78d0294eb06bc74f4a65835e30aa520c1af21f9287e0d78e12942706bc73c4a0d835e36b24f7c1af19f927b60d78f2893d306bc73f49dd835e3bba4ebc1af175d269e0d78dc8933f06bc624499d835e33a24c9c1af176d263e0d78c1290bb06bc42e475b835e1d6a069c1af01a526260d78b92930f06bc5c24977835e2b02279c1af09e5254e0d78a40929706bc50f4943835e250a2f8c1af0be124a60d78928923f06bc48f4949835e30ba437c1af10dd03fe0d780fe90d706bc4354631835e18c231bc1af0c6d1dce0d7877290cf06bc4334863835e218a430c1af10c1) (ReplayFast.packedGroup 6 0x14f40a941ad811e2ca2011c1ad0086008c58b432b8c762f3a187c3c307563cb426c402380462cac08486290a7a023c27483950e861b2c3b483ab164a0c3c5b7838b17010c3e595853d072a1d243bf812724b22dec5ba83b916d506b60848043165606b4314803105160c160738a7285172cac29e802b011e2abc555815382a649620d6c02b1546039c53c4087810e0214182404380862c5a0d2c2c715c1010e021925700860cac145839f0fee069453483c3158506960d68501011e2cac22081a5061e0f0c543925115010c3e3fb808f16562dbc928830e873f010c14581ad06561404595839f076229fc56383c308822d8c1e2925116e50f1627584e70886117c52843b1835a13ac27383cb024e494451c875908821d445348ac9075649da1cfc08f0c1d0cae28084e714090c3e280808f16562b0c5b38b6f088206940938b62835b009c0188a68808700ac5518043151e00ac0478aaf00622cac2208127154e14040d292511551069627484e70886123452a412787961d5c3dd40438056023c5578a95034a2aa42808127154e16241e5874f0f3a010a093c44b091a2db409341a5806600ac0478aaf24a22caa093c02b153e112c27484e7091a10bc95a8ad10d522a5c1958a9d0be20c3c28289fa808700ac0478aaf165649748938a9e805b10b4804402b96560f7c015802d24a22c841e2802b16560f7c29b83cd09ce010c0938429158e112c59e4127805a14dc1ca87490efe49643a1876d079a2dd409382c305622d2c59987d919420c3459a8b0680872cac1ef83c5005600b429b8395058e1d243bf92590086049e2148aee808700b429b83950e921dfc92c83cd09ce049c5ba402b80862c5c01583c507be2cac0d687f5034a2acc56592590efe1e8416187230562332c55a8ca115750696595802b162e010c3fa81a5080a0e7c1638530873f0f141ef808f165613ac273865d24b21dfc3d082c70e462b4c0028415064e16a20d6c405095211541cf8531058e2b1a021cb1700560f141ef8b2b00862dcc92a876b0efa49645ba8455034b2b1c1638ae880872c5c01583c507be2cac27584e70386180c31881ad034a0fe41ea8a39035a010c92a876b0efa496422784530b6d010e2388b6700862dfc2a2920a808713b4275854d21a20ec454080430072057c69c85bf0d69069623781a4835b13ac7af904b0dba2dfc3498a80834b023c19383c507be2cac27684eb144a13ac1fb8a01113a1a440d281ad0d1213ac51e8a2b1476197426486ef16f62bbc3b789de8c6349e4002926f0db22c1431887230f46496236cc46f0db918c62808b7a8c071d4c368877f24aa49642988b7b058e11545644415946a105451e45a98b5228ba015c3c516560f7c0158b168b5313a427584e71472105451f412788862cf2015c4ed16861d743bf92590da24954273812716f600ac57741278a02113c517402b89da2d0c3b086e50056096c16390e91596059409344398a6e096c92d43c5878a2c5c59583df005a494459084390b520f7c2148b2b0a6e13b458f863115ad16a62d48b228873180c59543c59656180c21685a916560f7c7828439078a16de57782c715950f1629b8f0509da2bc42808f5f073e355c697851b001a3e5422f83c504b60b1c36c43c589ce2bcc5728a6d078a281221ccb2b085a3c142db84390dcf0b1c5754693a1a22d9a2dbc6dd159116a62168b2b087610c421f85a916aa3c1456445a987be2cac32e853709da16dc2d48f0515862acc0e186928db32b7c56345a9811e13ac2738b51157e117c2d48a39064e28f22dbcb1709da3c147af904b15662b342db8a688d272b1c318c25b15bd16de3aa84c087bf023c1ef8b5f16563c142db8ace8c1f2b3c2fdcb2b0b6f0b1c57b43df965614f404785b716de17ec5c0845f07722de41e6842d0876439c5c343b988be0fa41dc8a4f07be142c3ad45fb811e16dc5b78b2b0a7a10d41e6925516f21b443fb87490dce2e1a2dbc08f0bf62e242db83c30c1d16de04785fb171200b4595853d24ce3d645bc8b810b6e2e1c37387430d960eac307c6c9150d16de27484e70b6d17ee0168b2b0a7a023c27484e707820ea49338f5908762de45c08b870b6f14042468a188a632ba4577839f15d5130612d8b60885313a4273848d0a0228fa182cb0307a62d4a047c4c1162e10a4595853d011e0f3421d8b23165614f4214808f079a10d49338531060a13ac27385b71592140451c862b08be2b341e08ac28b6f0c1427484e70a0228fc2db8f2b0b763ebc7db408f811e2a6a2dbc6710b7510a62148b1e8a6310a458f8b2b011e0c1421484c1153616dc29885fb162d16de2db862b155916de2db860f16ee18ae2a1921322f6457c2c888668b6f110421f8b5b16ae150c36c85b70c5e45ec8af86368c1f183c29e83cc8c1f2d6c2a1921322be16449478631057e2cea2fdc441079913067e88ab71656023c2148feb085a13a42738aff0bf60b1c57484c115dd17ee1638a948853164c182808f1656484c7a3854715ce2a6c5938ad7162e2c6c01583c107523d64216843b164210a459143cd879a1d5c77a45cf88be1a4a1d4c3c1002a3cb41d44305811e2cac54d8ad7060a2c8c57f82bd000e2c4a182c305162e151c1ce85fa860b1b9c21d87430ed20af4158925516262c3c0828b20811f023c56b8b2b04ce183a047c5cf1e92)) (q (ReplayFast.packedGroup 6 0x14421781e307ee1b24280847508e630cc0e580c901c209f476440c99866078c1fb869f220245c41db80c904e6459c8ac8a85228e06a41dd894506d617ba1ddc36d013e0294847886d0ec640da1dbd29b029e33fc56c41cb90a245a413980c506122a140a74051885e0fdc364850108aa0144236899880a310bc61981e30a9e1b241dd83b700a228347ea844b039611bc880817911b6198c4dd446d9866426c4d84455a2c21514729444b8d920eec0288a131e3e072a217c6990d462654909442987d60fe206cd03f01b20ccc91643b9a1e601241dc44178bc6348220ac63d1256185482f4405808e0fd21f4c365226a0daa1efcbbf1a9a353c01385ab1e3a0eaa1edc3e50dc243a21e9ccd91c5a0b1c6a643cd988631641638ca2879700dc8358ba7022d0f1623683f111cd0ee60238a7485770aec91a4067808a019c8a484fc876335045df89211a850eae29e8b9e87531ad407180eb0fc22ae21d0cf1d107d0e7e8c588c0870f48e423f430fa48233646608c35199a14e481441bd91b606f2182c50b03c90a86434820685170dfc6a6423f9dca0e82110ccab19b2096466540db8446012c6ae4015802a036a0dfc0150f2100be0178f9d1a8100be019802f1999069636d913682ff1c1411141678d820a82093c64d0de1031e40b82d31a41030e0b38127018e030c070809f014a1a0453a817f01ce1d8c00d417f8186038409380c70d0229d41ae813511ba027c05281df02fe148428d8b850ec63ba45ae8afa82ff049c063868106ba030c09a88dd01c2027c05281df157244dc25c80c3013e049c06388dd014a03840ef868106ba2ae489b8a7502fa30cc07380a900ca2dc42df8281149a11fa093c0c301c202a40ef800f105a40b455c8817013e0294073818d10a61d8c00d89ca818f030c26d80a5013e038438b817e8187077c03281270186136c825856e8187049c0ef8065034a3c7c7be80c5018603040cb8c89167249d401f88dd0c4e443c06341a581c60e24034806b024e06940ef880f10de2a220d2c1df034a049c26d904b1e0a39da093c1df00ca049c2b741ad918e26ac0a9c2f50a05049e0a981270322136c1c480e30455069676e819b16323c7a093c1271e3e01948bf412783be01941c4806918d60ccc1af906f00ca1b241c4806903be31ac1af80e302a605ec0e384ad06ba0fe40938ec91f0a184c68292b92315049e1ae835f001e20b4093415382a62cc4784415389b6134c0ef80650ade0fe41c4806b00d2038c3f4833306be0d7433b81810cea054c00b81a50fba118c21241a5828646c4139823f1d91054e1999035003a03fc3ee4135831a1c02093cd21166e063440d91a51b6902c624b8962811f094c634408782fa0f6a021c0fb00763ef40bc818321461e5c09a81c6806b00ec07d8ff90d0602c2018c03b218900b6032811a80570fa402685ea804713340ab81e1032d00560158a9b002a00b400a8b2b217a402422280230dce2cac01a803124d100d604785fa806331345954023806200548048445217a008c7e1808f165613a42758acf159a2b2456585e5249e2a4456381c3158500c600a9009088a42f4011808f165613a4273803114d22b3c5648acb01ce495432e924f0ed6010c5634031802a402485e803101ce00d400a9009088a42f40478b2b09d2139c5758af715de495432e924f0ed62ba4021c77d24d605942614035858e2caa018c015011e2cac9308a87189a2a0a011cf05002b00ac5958043002a10b40118aa316ae10fc55f8ae1058641fc5a34023802a10b4021802b165610ec3148aab15de0b0c83f8b4a802b008c00a8043165600c4013828b006a021c0d28153024e023c5958387031a0b0c5a641a5808600c401180270516005401a8087011e2cac0d68b86824f2cac29e83950e921dfc3a1874f011e13a42738153097e2de433083d3169a2f845844035808600c40118027165600d40df830f0ed2069492a808f1656049c0a98b28824f023c5c38b7b024e173c5ba41bf8062008c0138b2b0a7a1d0c1ca41a5811e2cac5b5815316dd021e0478b2b15de054c57b4035811e2cac5658153159d00c6595808f16be010c5ab924f16a600ac551801500620e1c0c6839e8063021c5954023802a010c015808f1656008c5518b5f16ae29e432e8031249e2d4c20b8035010f069455f403589d2139c0b281790306130c435877b0e9e1da404392550fe22d52018c02314f2010c5ab802b15460054595843f08622afc01a8b54804700540218b2b004600c421d84350c522a0c5bd8035a0d6485c02480470ad500c601180150086023c5958031170e00d45658aef006606b60938b75070e06341618b4a806b010c9348b2a8063008c0478b2b035a00c40a98a87011e2cac0188153002a00d45c4822116820aec57b4035806a2cac0188153011e0ea480d8b6e835b005401181ad15661c1453641ad811e2cac0198153159e1bec54340239656010c0158aab08760a2c0198a94802b0054182802b1535005601180430056023c00a8aa316be2d5c55f803b035a06fc8128b54873f497c57041bf9656197427484e724aa1dac3be84c302ca0d520d6c043004600540158aa3157e0384074842d17ad00560158b2b035a005421d84350c522aac5bd803b204900560138b2b0516049c07480e102a62dd40df8b6b07860eac796801482a7) (ReplayFast.packedGroup 6 0x205a040c403007a020c6ab8080810711d48044081817200f47e180cb14ee02bc8798083010240242378211237604e2065c0ef20123f0c05c818702fa267c0c6803d088a3f1428b80f1237607c41698a75020e032c06940f1830e05f489d891e81df0eec0f0803d1e0a066412587e481734024043c51d0805016e355831b129500e602d8fc50a2e442c580803d01e23c1401c8a6306460fc404383050171021e04380b981de02e416182c5197903be6d28cdb05823a2205cc3b71995016e01c805b0172113c36e8feb1c3d02e607785471df6002405c816b0ce619b45c984651dce29920b5c0ef0a8e3bec004816b0b4216d41de8465132905ae07785471df600247f585a1077a11bc23886c681e7165413185b881733c140b580f319d63c140b580f3033a332c16380b9192903ce0ce80f318a20512079c0f3186205c40a2416b833a074462d8d77197205ac0a240f382de0512077cf0501dd03c622e8f5e81df00e41e940b982da051202dc45f088a03ca01cc05b24da34bc02680390cce168c531910d028a123402d90c70712412c936847708ce1ad43f080eb0b46199c28c846f08e2298c670826d119a07c4256809d9dd2452a02dc05b20120e641cd86dd1ebe145c00483bd08be02e463d921d2012008436e809d104a0f8407780f10386385a05cc05b20121b747af882507c20e6428b839b00120ef422f80ef08ca442c00585190a5a48742d183a318b2070c1f883ef1b1e0e0405c8bcd1b2a051432e8adf146a0924699835d04890e8e02d90090dba3d7c41283e10732145c1cd8009077a117c077921d0042070c1e680f1193d0e0628089ef165d03c612d8b43087227fc29a82c71a3503be6cd8ebf1946309426081c30e122da475b409d98b2366c65b8d75038602746c7405b81de353c22780ef01e2114c65c805b058a35da02dc32307e2117402d8fc50a2e442c01e838081e3070c02d803d1f8a145c88580f108ba0c8c04383f1060903c6222805b01de351c7e2852d08a610b41d1832307c203c465a82c51ae503be02d8fc50a2e442c01e845d06460fc40778381810e0c1618281b121621eac130862718450c1688580870423277418281c681df114c0778cdb058238020e8c0ef19b60b0474240ef85860b1c665405b879e114c010845d089e111421681c306460f8410881d107a2336c077816d028a38fc70d8079090a0f6c1f288471406096c370838117a6016c04c43d1885a0e8c29b80f119a107462d183a318be074462b80f118c1074664185a318be0e8c07882c7098503c632e85e50b121214586875d0e9e1e9c368877f0f3a2e0c208840b097e13142d3860901e207446e242118422311465282c718b508461088cb91b3e364407785e516861d74368840f08b2079a108c21118523ae47608b431e361302108c3d113be0b1c158820d04223bc467243d18e121d3c5a184b8879f113c2298445079e346475e82c71b290f3e2228453079e070c6c78eb7058e34421e7c42d088a114c227845d08da0f3403c858900420f446cd8bcd0cba0c8c1f083cf0ec21d74372877f0132131c06a84f708050c8e19183f887a30f441098bee8987070c62044b989720b1c0e18d128973070c6c8448d92a2347c350816d058e312a23bd0c70a2e43aa236cd971a360b1c75f445d8a8a154c3af8579001211c486542a3857a0a8a22ac12f2285112e14e844c885f030c2dd43c38a8237ea1ddc03d016602bc58088b4876f0b1c6bc43578caa2c2a196ca9904110cae29d825b0a290c260ce8144838b10b40e288da85ff16ec90142ef85de0aec5d542ef9786349c5d141c5a19a117c00981c50c6a11da150c5010da904560ef902b2146067408a8e9a82a7196c2dd88c70b4a05141ab8fde828b051445782ff0d7207541bd892514ba24da0a2c8af02a624e449a8937028a1af445786450e721bd417d81d5124a232c1504145927224d44578937121e0bbc492814505ca0c0490f891d0e721dd423989311ffa0c220a2c2a1124a24dc45786c5065615840a28e671239051609581d505da183490f87390dea1dd422e8144865722bc49b832b123a0bb4854921e86572494457812b0d7a07c448d87a906130fdc49642ef926a24e449b887f124a22bc239893102560bd40e942a188e624c214fc5a50cd1086e35787ad0fa24a1a008cd61210600442ca82410c9a086c0078fa504460a8210dd0830016086c5de80170186045c40b421b853e16548418017011a09043268011065a086c84180170a362be214fd0830016003c2ca9157002e030c08b80c3102e0c0c182829e85b7003c7ec427d81f22bd20e5cbbf1a562e5400782da837b0e245f940c98192014436481bd179e42cc8c581ca837b01441fc86c907de18ec0648051037a072e8ee80e4837b01443e18ed31fad06a608d81df17ad03263648da117363bf4690405188aa01441fb80c906f22f242808c330d9206f45cd81a8837b014406480a701c202a41fb858122d211d40de41a98a02014406480a701c202a412483f70d9208340d481f1037a11d477491dd25b906f613981e3023e4a6c18441a9814e45c405481e30d3e459c8c1847508e6047c54291470379032602881e307ee153c36492091052175c2cc826c80a31154028842f07ee1b2419580c90b02460c13d91e109f23ed45e481f105de0f0c68340c988aa)))) (q (q (q (ReplayFast.packedGroup 6 0x212205cc2b7030a019c89280b8830b061415b4067856e019c0c2c03f000d02e615b803b04e20b9401f800b001232240bd819105c1019e0fa82b7007609c41368037007e00340058009224e18e431d863300ce4a4415c86ab0b32435c8c3811b017211d40ce4067807609c415b81f5103a06140bd863b04da092403381e708ce0b12033c037007e2fac0c2817b00160024644803f0076449c19987df006e042413c82d5038e27a4181812308c608340a78067064a28420fac2b7007609b401f800b01860b9c1188fb7224630cc4d381ff03ea0c0a173c27106b609b4948919110b10ade151831b00760b9c006800b226a0a5c90681f1056d0c6e01b831b063a406218dc31d006e00fc1ae831b23f90d7601d803f05ce20ec95d431d80760b9c13680091cfa00ec173800d063a15fc191d20d05450c7600686350c5e276402d82a285cf0b9c2a1920b17be0c7406186c10196447c201431d85ce2f7c2a1920b09fe2c2a173c03f006e09241b782e7007e00dc18dc305061f0af40e443059a822efc1e38d4a85ff003c61142e7806e093a170c26d044a0d6419988972522299c29284a5033627c44778a2d03aa1cbc1b9406780ce0dfc1d840679a822fa47058e030a76019a151c81b054646846a742d98d8a399a16ac2d9058b09e40e342c185b2071a15cd20d056f149476a40b98236449c22380b9253d0a6e118837084cb18542bb863684c71a745ce86f105c509160bf8388833b0e1496441878236077c8884029803e48fc0148d57247e00a4010904b04c611d413290dd030e48fc014802100720fe4801819d1a71061e2388475247e00a4010824504c609944958387088a007c1c4840301d601a44078d0d105e0014350826d030d099691f802921c20082131c021247e2d14014408186d60202122c021247e483c014423d8222332a00cc12b003108ee003819882e305c483c89d882e3100c2808ded04ca31cc032814502e205b46f18cc904c63c143158f8102fe0e248fe422b8186051210fc6c115b9084643086190e8203b20e8c14b20cd06a643e80631131020601e8d2f241e3c14040419d809a10120cdc42d12da3e7c0a741998cd619c406586770a0206641f140cb8a860324065419988a242420bed093211103d607a817d030e462c25680e71a0903d625680f502fa06640cd80c3033a37c48298f5c833b066c061817d095a061c0cc819d06c603d41c487cb018601ac17a82e707f21ad446c87630f86258425487db07aa3f9a0cdc199030e12b40be819b06d606766f18dff05ea472a0cdc6c1030e0e2436484ad02fa01a403580e701c603ac3e383610c9a0574764886903360b8411e823b1cc9066e2a48d57247106660c3834b028a0ccc09c8388832b35341588dde830f03d40d641398f96038c073860b045503d625680e301ce04e41fb8f0d01ea05941c4817d041a01a40358187231611cc23a81a921ce44320c3cde918e637c41958d3c81eb061c1b59093071201ac0f1813901ea332c0ca814481eb2df4431811701ea06ec0628b8e832b061c08588fb02a623da09cc1870712078c0be806900d6039c0ca909306d6174c48b8139037206ec4c98ccb0216231a09cc19501ce05f40c3836b0ba6424c17f83f707121b2403581391072216c665862d110212a401584c9106e3bfc1eb41398a020654073817d030e0dac2e989172126078c071898f199616f41528138832b039c1c4806900d6038c0ca81a90a0244320cac18703c6039c1c487cb01c606541b1830d07ee05f4034806b085a135c23a83e70332216c0cd831b033a34343fa839e833b05f41c4806b07ae3bfc1cf419b86c637f46e64195832a135c0cd419989ae41a20c3c0e702fa1b0c061838900d6066448a84d5030e196c82580d5028a0444187419983320e2403580c3030e2a3440b4199871201ac061818702fa039c0cc84d505a906660618199122e18b41a38cca83331f1c0bec38900d2003c03585bb105a030c0be81990ace061c0f180e315721be20ccc00f06c2057435a90310a51061e0f180e310c505f6256917b001e20b41c4806902fa4664105838908fe04dc1d48f2082fb45ec007838900d21b240b78c93041505be24785ba82b70ae415b8cda8273038c07380eb01fa38d40b68c84820f39a41b48e4e80a7014c0d981c1020e03f416e81390b5e056c10f85550366070407e829b0a3606e45b8816f0af211c46e88d2082df03f414d85f70a3603b42bc8b0b08e60ffa0b5ca650b75056e2aa805304120b74083c5af103503c60bd8185038d03be6e7858114bd01b6921825d00da22ea069c545073a0c7469040cb9616250a05cc6c10de5020613882d480930b1c15d8df2808f03e4544403d8102039c0238081007a43d2023c08101ce02047e28519241e199c01c8da31a72011c02483b904d6100c0f0928510da3d2c17c83fc81033c140408fc30196088c06980830186406405c900908de220c45d888500be0bba069c0811f86032c80c822301064024237895c8197100c05cc0391f8602040658e5b203202e45e28fc68173032c0408e5b1f863f1428d9009088a42f401c83f9017242dc069892b094606e40ad844a81a7453c3e040b99f8a14647a5900321ba02e2065c0811f864064313808307ee4024237849c8173189c77240af813e1d8c53a408181022e6c7828fc515b6) (ReplayFast.packedGroup 6 0xd4051803b030d00d604780430069028e0518c1504a5028e0c6818f02f202a408a809f01be2674099801a8087028c0218471052a094a021c18d031e05e40c18135030a010c04f80df038e2e6c0629049003504d663480a380764094051803b08e6060c0bc8801026a071a051c0a3045611c427790a1060d08ae05483ed030605e440081c7014600ec240863b0f364a24180846904f2132a09ac307204a0c2c30f81f9078900d6051822b0c76100c05183ed045611d44058135007a06340c781e7006a198c5f58792845711f41258c8884372e9c3eb41d1867a074210bc2490ee106de0db85ba83670bec10b415b82b60e3a0c2c1b303090856054842e840321cc1dc41ed802e0a3a0f0c6bd0c89076e28d832883b3170c65741d392d640620e0c38d040106fe50486aa8363095455841a383622782045c08b175d04fe17a813e83431b044d4418583822e620bbc255051905c62d9821482af118449941538b2a155a0a6ce15054e375a0a4c2a7057e32b20a3ccdb1bc20a9457d4097812e22842d288a28283051c4d7412d82561b3a092c05f10ae047e0d581d28233210c0058818822301b447a81111fad01fe0c2814480db238c47b807f11f61abc08c887900da23441a481f5217501b6036811910f20ff4092807f11f607c482b8f6911b22384112833b093e1cd4396831080db046447b887903b201fc47d86af117601b42b691411a0104661fb811911de01fc47d88f711da171c0a08145097a0d3c09685e91176047c2808bc92019047e0f1806b01c6412c08f929a82830464477812511da05043bc921d00164314206814e828323dc2e3807f11f622ec1a4812d8ada42b42f487b5028a1cfc1758702824b01fc47d88f7118e169408c88ef0d5e054c1a6812511f217f42b4821b0f7e1894345868f0bba1992092c8c7024a21e41fb88ed00fe23ec1a688f70b4a171c61d91ff0f66068c3b38fcd0281049636281e100fe23ec463834d11ee16942dd811911de1abc0ec852709f648a439b88ed0d1a17042e487b7053e199446884a9096210ec21880d111e611cc0ab893325863a7208cc27508ea046443c88f713ee23e208cc8f707ee23b423a88f9244604b2088c07f069223ea03fc07f118e23dc0888065028a3b1439c87bf0232238c23a846f11f223c48c586f6823301fc46388ef024a23bc03f88c711ee01940a2834b029212cc47983270b4607b447683f711ee01fc4638145069607b44768ec50e761ebc39b871d0d7a21e408c90c1044a3da4468414980fe231c47b8065028a3b1439e834b029221e404b8176829301940a2807f03c605c40a4814d11e60c9c89f9253105a0fdc1cb81a082e301fc46388f700ca0514762873d0dfa073c1a888ee824b23d47d6822a822301fc46383451fae23d203fc8e311ee044403f8ee506160e9c0a2878f0e721efc0e780ef11f2049437b88f5025b11bc478407f822223dc8a0807f025a08dc0b8407f8222450447b807f074e05c6077847503b503be0a2811b01dd01fe0889141117623dc471856d0d7a01fc199835f06b61c0c0a288e10e761ebc0b885c10bc105c647b914106661c0c39a872d0606185436086bd116e27bc31f864b062623cc141847b11de05c4257847511e905c66ed833880ff04448a088bb11ee238c2b686c104921af472e86810ffa193425488f311c20cd4381873d0e6a1cec399872d0f5e122c7f890ad00fe09dc2c687610e363d3411441118222462c47c81bf10f2238c4fb88f6822323dc08883a7028a0d1c7f081bf10f2073c35e80e511c61bb447681f511a207c47b4801f02e20a6c2bb854883eb1cd438f906083b748ec47a41bf91ee04441d38145037e0d1c7f0873d0f16039480788f508ea11cc477811b243506fe8c581db11ea23e41d38145039e06fc47b41db874e23e40a281cf11ee0fdc47688e30b8e15a48c5806e822323dc17281db00ca05143c7873b0f5e07d447c811107ee23b447185c723a904460fa830710f207d447c88f705ca076c03281450f1e1cd438f87390e4a0d1c11888ef022218041a182c911e20a0c94e906111a108de00180068463076c032814509aa0d1c0fa830711ee0b943c787350e5a1b0c55283270cf21a0433d88f30c7e23840a68315044a031c11b826c83eb076c23a82e511ee01940a2878f0e7a1bf44778e050c860c9c47941db91ea0b9428141bf824a238a0c2c11b0479050623988f082330d2c04b825e81e712dc82a40ef82223322072cf051a41000e2a3839915e23f4401c803d01a6483c05c833300063df43138f09028a03bc23a83f901ca406474340ef9b9e03bc71140e585ca3df4784814507ee039488e8ccf207605b426840039fa2151c578803d01723bec1cc8445241e000c00480d308060ff4284846f00da088c0798f690232296c27f8591055904661fe85471df60024552866d0d36287205cc1190611019e1b180c306c100fe17a82f7121500de0738a7a803f0bd4420400b849200dc01f803b003e002c15b8067030a09c489381f50172104c42592a10a96050476d8dd4828308c43fc854b0fbe0e5454587490e8e312c6a68d4b060a0f7c6a387a70efe1e7c32e81410f7217642ed85e50c0a3c3c2c285870c4635140df878503b62c7424183dc83eb0adc10e81f484632fa45458bbe83eb3fdc15b419d9a9e38b47068c8317fa)) (q (ReplayFast.packedGroup 6 0x2cb20b1c26d01e9041e1c480e301d6103487383d5148103c690892da819b042c0a240ad8016431202ec00b10c5015e0838cc8809f3c8467140138aaa004c2bc40178aaa15f4009d0c300ae146c009801703e20a6415140179a42005c029816300ae150c28d8555166e017446e82e30416013c078405da24e058a009c01702c615142a182570b02004c02e82611ed210347b4858118663f64056840080bb058c2c080130d82005c02b85450a86146c2aa825700ba033461992390c9605ac0c581e50659062e2c0805304c6371c5d887d908ae08aa0b5c27300a605ac1318dc717621f6422b814282d70a64809884315f503360b185810cde0334097c0c916150336201805d82c6160400980170a8a150c28d8257064e1b2423989db015a13542118ba505de33c402e40ad88e60c9c91c8475258a046c6788124802f02b40b580cd03e2150c28d85191012005c19140cd8b0205ac2a180ad04da058c02b854504ae1b0436480130c2a09ec13c822f03fa27bc355864b025e046c020818b019a44dc28580fc8317046c23c87ff038a0492097c6c10c2a1aac32589ef031604bc3b1800b043d062e226826304fd02b6056816b8fc61bfa056c16b01c2058c28d805701d22ae405080a704c2150c89b861511ba1224056416b82d6062c0f885770a8a150c28d851904ae0a240cd88dd1e420b8c23e847f025e0c9c8b286ea8317058c130858120ea004a0b5c16304c2155412b90f307fa3da410541638a86058c138851b043a146402b826b03160f220b1c54304d6146402b8271079209e445a868103d6146c2aa825702c605ac07480a7157244dc196864b064e06da0b5c54305121a020b1c54304e21a0413582571796146402b83c904f222d42aa816b0412071c53b81630a0e100a0b1c2c102c60c9c20141c78a8609c41358257179618ec32741b7899e3974240416b83fa006c30b40578aaa146c0b5835b1aa2150c3408519233619ec80b8271080603a407080a71cca12540ae805725b5066e0fb82dd05be066c1ad913503da1a043c1828883370a743ec8b37002e040440489dd0512063e46d817588ae0492009c51b0aaa1b042bb8fed1f1a1e1c009829d02d719341ad87ea82a71f74092414b86b619fa094c14b05ea073c1a38129050a0b3c1bb86850d0e1cc40e841219312002203bd29b024901c673782188013236c09240078012001c201400980122e6c42280f48023339c523861d088210fc7658a471efe1872003c0070a3206dc032845b00221b0c280867d008a01c423a807e80e3001c28c81b700ca116c03b80110d86140433e804500e201fa008c00708b614640db806500ee151c36185430a36168c199867702421704033850b07fa0fac1f985d51fce05140e780110336468c09286eb047a3d5c86b91ff140d04860038519036e0e0c5324077800e116c0908008800f01dc2dc85bb00ca1b0c003815307260cdc0ba4077800e202c1218aa4800f002403b8007241e2e6c552412181ea2e6a03bc5bb0b72164c33b8065105a0d847f380771fd6066c09240778b7216ec361847525ae2652038cf070c9a164426a81a7039a10b455280650d86002410680b31436151c022830703e2090469f8df507f62a2a004c009154a0c2c03b847500ee05ac032800902363fac059807108e61404090818f253627fa0c7d17b237a071a090cfeb237a1fb409087cf12ca109c74b416b8b7601dc18584751c09035e655821319ad01de0048402809b01345c94009846e0022022c3370c9a424a004c045001e081c2b88008808b003c03b820700120b6c022820502d501de103858f001e20ac0048045a37a0e24022818f140d0116103800f07124b54103800f05ca00242b88f2b237a36c41c481cb0b460814887824d0aca084c26891af0ada350c694804500ee05ac7f18b650e861d3436586e5075a035c291416ba3e605aa126c00f0ae20ccc2d18fa90fa6255c1fb905312b1081e10a824c80133a9c1c48f7d001e168c8bd92d516b2081c88781e30012156c9238bea849b003c2dd80e1212a45ec126909501c2003c2f180c70af509361038f69050244f41fc423d8026210c37541c788e611d47f584a121d631e20d5c6490c8e1fbc495413f86b63e5a092c9ff1462071c44d86bd0222017c0928145047a0b9406e81ab027d08f6088812505ea03ba092c23d00ca28d40e3889b14620bd409241c7828608f41fb8a23049a02fc0e3424d9aaa08f403283470289071e11e83f7144604440ea814314623f74401873d0ad21d9c5198fcd038d08f608882f5244908c62b68814845727fc4b98111036628c20e3c4731455017602e81c700c6018443d41c7910e017c45e4089811202441fa418f9b621284182824d1a6906362928291048d061624d83ca83071f841b68a1e82f3071c07f860682b7347c54541358a763b0a078c0f1108502c634e86970162119449483f708fd032e2a88a7081631a7446e8697231604d406583f708de003c0588223241e039c8a992050682268a058c3890162157424e40b18a8e2eec05841358d460b6c34b800f0d3a3a3c23f89530c3e186c53883f920061fcc2f381351d5e3ddc06d8bbb22a6253a0a4d20f0c4d051e2e491fe826b07340cc81ea822b15d413240df95f6051c15e81488147056c66f408fa22a2692021c6b508c6439a01ac03501c2) (ReplayFast.packedGroup 6 0x14c05283f706d61b0c206891480a7015c2aa804d03c601a428c8577178201ac84a89ed041606e402982dd0a52085c867406b809a015c2aa872701c2078c04f8e650ff642c4848406980ae155402680510e4e03840f1920b0d8a01a404f8e650ff61f940a8815503ee25dc06f40698aaa158456a909513da02d40df8085016e195449183671b5226b448b81cf1006262a02bc01d0c4d01363938501003a396c05480e103c6017402680691992015c5dc812480af013400e80570026088a02bc46f01c2078c02b80ff0f06142405483f700d60d9413081f317222434215406b80ae03840f180ff0f0607dc0cf80a900ba028a02bc01d1cb6140405480e103c60174026806900ae05d2026c501003a0134040806b0445013607081e300ea1e0c07f804c80eb078c4cf801d07ee078c070837508e611d4054805d0a12140403a81f30346013403f808184ce059a03fc2ab237e01ae1bc833e809b11d405480e103c60174280801d1cb601340358057017a378a03ac1f3171901a6054804d0a02029c05082e507ee3ba43b181f713ba1e0c0818101178e0b8c058847c809b078c0708069009901ae00e8365044601441ab406985ca462c1ba801e809b424c1b5827500fd00ae0c692930539007600e80e70056001c0b1402b813600741c4806900d6039c07180eb005644444c9898f191211c475a8e950b2e0a8a015c09b0d920e2400e806900d6039c075802b0292355c407816704da0202015c09b01e2038c00e86c9071201a403580e701d6024c216804d02ca030c3e58139221a0ccc25480f504920d6406f80fd15721d0442d917300ea00ac08e8d8518ca190463c82bf065d013604d86c9012611c4071801d12560e24075808b0d82123c026818316ba2bec5ec8cbb22660f040a6408b8d9211c4078892b071201a403580e301d6037c07e8741013a022c083845701b21f62083c443020e138204ec6c9125602741b29090820f129c1ea83f88127026c07886c907c61b0409184e508f2158c00e838900d201ac07380e301d61f2c09c81810ee6024c233810709b9048e04d80f108f20e24034806b01c603ac06f800908c617e40bc40f181c61b2486e838900d603ac8eb84750d8a14040c38157001103661c486c9125600743f0833105ba1ad204ec01d0712039c07180eb0fc20db442d408d811a42d204dc01d01ce03d404d800704d9026e1c486c901b2030c07a8249003a01a4035820d01ce038c07580d5048609b43368673029208ec2d985b110c621a43ef92a10a5602741498075013503661c480f501ce007413684ad00d203ac071806b22e60764151409d8492083410582731ed20fe404e8143030e4a6a04ec42d1dd21caa046d1d114ba26f2021cc030ad2050200ec09d071201a407180eb00b20074280808d008608447828ae30246053c088812508ea03d4119918b13f21c82046c0eb01c60e24035801d07ee3c34284850100d21b2407f874115c6118c8b6808d0856243411780f4811b003c755869f0b3a17d40ab84450a9207e42954043803a0e24035804307360622021c01d0a020e24035806901ce443422b838900d63bec28c8517013a003c07380e301d6020440e876521fe399200ec38900d201ac07180eb00860244002902f0b3e25bc00e8949026211fc046849310b20e2403480eb01c601ac2e280910422037a046c0e3071201ac034801d01d6252409880ff09461a540b5404387f202741c4806900d6039c07180eb008603640dc82a90fc2057c04682f909c2084401c818e81b3010c1fc809d071201a403580e701c603ac36486b501b2215496d869f094e04fc09b847f21ba03d44268243130e3424078882f1fc904de35a8137071201a41fc80d925b6174442a820a827f036496d869f07f2215435a812300860274073805912760a84305833301e211c409b86b302223ba46c640f187f217341c480eb0d9211fc86e80f5109a0d6459f40d99abe1ad2021c38900d201ac07180eb0d9203fc3a0808d15c6010c2318a1f08fe213486e892b25b63aac0c5409d801e0e2407180eb027e027453380d901fe1d040468ae30086118c6198fcf10ba062c36192da81b304fc04e80e301d6030c1c4800f131e01ac078839b0312158c2048a6701b2467467a418983d20492078c13f013a299c07180eb01860e24073800f01ea263c36481890a92115c280840d033611c436080f10c264ae40fd884d0cde2e2c026870681e304fc04e8a67071201a403580eb0d6a1a9c79d80f08337038c07580c30712003c4c7818908ae103428086c90a9204fc04e8a6708fe066c35a86a715c61e643e28465233e27bc18380a2833711fc1d9813716ba1c1a0c4c13f01c603ac1c4806b1df6146c55c80e301d6030c4c78816813b038c07580c30712003c07a898f00d201ac364822f003a03f407f819b031234bc0f884ad034202720c4c54908ae1e54267840d0312107c32384f3080d066e07580e3071201ac03480f5045e007407f80fd04e6030c007898f0d920e6c0a1854903d2236c3ca84df03b611e209fc0f5071201a403580e301d61f8409f82330cb1062e918846b2371026e920818b013606dc0cd8c3d151630c20dbcc610576323a0cdc19b15160afc627419b857e322a0c5d2410dca1b8c3a68711038207bc6c38cb1057e3592021c443008505ae364869d095a))) (q (q (ReplayFast.packedGroup 6 0x46422b4057808a007400f8017004e003c026811b048609b41f4881d00c64a4406f864f00ab4afc42c83eb019d010600b8027003a015c020404f905e48f2022c01f002e009c007804d003a4a2c41e404186ca02e200fc027003e098400b80a906ca0384074804d0082138470e816101fa267c3c14041808a010400e801a8083005c01380a9009a007c1b28261008220bc05080a7049200743b189dd02b205746dd824b0c4218ec1744041804e00740b08f4113ba01045494045882e007e00f802701c202a4074805d00de332a00fc0270152089c00bc0172316011200bc04505ca007c03a8ed90356123c00b8026803f007c022c045001e013c1998681095205a2027d053008b011402680c3004e003c0888a43028a01bc90f834719921cf494688430dfa01dc34088dd06b627d409489e500160692022c01d173601340888a43012625e2020c13308a9009e026801d004e01143e480550c9e33842af873d0dfa01c41a2804f008201de2548111028a03bc08592d3099e28fa027c04d00aa01140388a450f92157c39c86f519c2003c00e864f0222009c3408041028a042c3698cc91472178c8a98a8d009d01c6022850280ab0114013800f0d8201c402a816880e3009c360800f00e20156254805480e3009c0618111009a290c35e86b702890116013800f009a0b94061918b0d822454254804512c220cc45f848f00ea0452022c333008a3972028d18b009a140c04e8111140a0144522405581862452020c0c3004f044417a804d004e0d1484540278082003c029801d01aa01546f88de517ca05f46f180270a7205940ef808b06c6026c0768c73061a1d3406281770dca369c04c880d00f237a202ac05500ee0d8c0aa8071014a038400e80af003501c602687c9003a417478f8bb5018a3f5c5218f5d00e101de00780771bfd0156088800f009a0dac0a28dff02163d746658c990f8e4212020c053009a0074020905d0ade06d40ef8cc702fa424c8618be6808301340d6800f008237c41a28076808303a4070800f00a6007402083b506660d8c66380771d3236cc07e831900a9010601a8c988023014c00e831b0081003e007862b0022003c2a180c924160de41218575010205c41ab836480233a9c007c007003a088c5dd800f00fe258a007c0ad001e029c133801d000e088c05480e101d2218c029883b05fe42fa007c01100a60074051800f107602c4772400f801e007496a80a300fe02b4003804d0102027c4bd88b912d2445c35d8cc91062002c4218b7d12ce3c8410140ad800e007411180ac816339645f540ad800e0134056823f02de1bfa056c01d000e027c029804d19dd027e0038bba80ff001c029801d0161004604f804d0ac6004431a8abd013e01342b1801101922c2c409800703320e9c532864b0c9a12ac1e14011809a158c04f80110b76001c95c4011809a158c04f80072572004404f800721b9004605182db009a11e40038053003a2eec05a837d221e2bb40568f0121b21ac46bf801100fd02d600385a300a6007437f895b01630bfc24b40a3800e0074111409f809a120204ec5031485026e27187b1172d01060538040812706cc502408b8186085403b8df08107077c026856e8103077c026801d0add01fe4c0891112c101de026907680eb032486e4071828e09448ff406f819a0442031c0a10ec9015e0ef918f015206ec0cb405380a60394782803901a600745cd830312c60b4c662405381ca00745cd83031e0a034c0e9405194ba487a026c05300c6014402684730aee15d436280d30a022c2c23a8653024a2c440a7404d809a00747be81e307ee018c0b980d300de015c8c591dc80c7007402980570445014e8a0806f00a60fdc08881d500e225ec4e48a2900c602fc1d28a3b1ec21c7c39a8aa108e62922038c1d5243e1cf439d87670f5e01c44b8895510460a1c4ba84731b9d01c611890ad138501be02983f7022226fc4fe8a0700de258c03881e080df01d4124804d00ae014c4df83f713fa172c08881d5140e007406a820d01ca10840378de518e61ee45f24075809a015c02989bf07ee27f42e58075140e26646018065028a3b1439a871f0f4a0894210915280eb281c08881d50842177a038c7350e3e3d8202bc01d17360c2c362805307ee1404239847500ae3c141cd800d123201ae0d7812480af0c2c23a850100a60fdc00e805700ee18ec23a84730d8a0b940f18109023605ec0168ba100ea04443598125083201aa02bc30b08ea11cc28086c5000e0b94029804d03c60fdc00e868102221acc02b810900d601c403ac0fb123101c623a8125000e1a0431d84730d8a447c038841880d704b45004057809a02e2029c04d03c60074904404d80a601347fb801d00a60efc034805700ea01ac0884075800e01940548c0317a101ae0a28057003a0efc0348053009a147407b89ff021a13c46554057803a0efc034804d12c5014e029808307ee2f2400e83f7009a014c02b856100d63794034850108ea37b41d78111140e08ac09586bd087a1b3a035cbc9107601a601e8bea80af01341fb801d00ae37bc41d80e52029015e029804d01c2078c42880d30a0211cc23a8a85029e08aa029c04d0b020fdc00e803d202a23a4248404d81c2078c393805700a201340298fd903e61864690404d80ae0134315405380a600ec3939091009a) (ReplayFast.packedGroup 6 0x1ee1068007006a016642480011905013e7fb8d20808f034c6908007006a353c7158cdb007a013468f8c831c4e05b42568bf717fa2d8419587091c361b2c0e180571692385201dc9a1016a01ea013cb4f000e02bc007c035001e0af4161803b103e31cc63a8047224e31dc63e802704fa318a01dcf05009e003c01d82b1057a0dbc02c820d0b5a13d202cc03b001e0af4027836f004a00d44ef870d0f3e1c3c3d387110e960b0c29d805917d62f9c89388950cba16ac1d587cd1c123fec28985691eea053c302405993be1c343cf82c310923fec6fa912723f21c8c13e8daa809f003c01d82bd21860a8c07c8be5009e0834428920d0139013e77e8de50e564b7421a91dd013237aa007c03b006a320c782809f17ee003c106820f1fee37ca007cf051c1a277c2a588490e260c8404c814f0a021fdc0078e1a8077347c01a825b00760af4639403b806a096c40f87c7006a09f424340359a9a0f4c716803517ea0b0c0598dfe806b032401a83d31c5a00ec3e38ec904fa065201dc3d3018a01645e880c11e0a013a01ac0c500b22f44060803d07a600ec6a6804f049200d40538f5b1be2410c15a40c5818a03266f88d4d057a38b2062c3d31c5a03140ca80350f8e09248ca8066818b03040628e0b1a9a2eb43a687131c5a1ba4106819515b6213a01ac0350076092465990ab1b51031677e83d2818303047058f0507a503061e38e291a9a38b415e90c31be102fe17e809d17c902f66a68d3f0cbe353a05dc05f00a102e6782914a816f053c09240b58186012423a811b076901ee31a807a815f00d41aa409f8392067204cc4470931025604a85a114e2026404dc007015e348204cc5bb012a012404c8249000e14040018ee50be5026604a8007041a0e244134095809211cc36284750b76015c003917300f61ef449582d921ce142c04a80d1080e3fd4542850f1e89025649580db082902460038ed080fb42440d381270cf901ee3178abc80d311d438540378436022a00ac007013e3482004c0c3010d0006861803d006e005400092b317d500060008035007a064c4b680c313fe115c0348009180501a600381051d3100de1008a6a802b00f40008193006a25b40928457009211bc2c1881680130d640894001807a01ec0048069006e00541aa8091013202dc00080b880f70d5440b4069810e0054178803700120d54017820d0492026c03483050996079c1c581ef05a61164384876911ae07247fd82b3188e376200ac21d00110006139809b1ed2021c00480bb06aa00bc1068249012a001c00080151a521b7c6a283d91e82408c05a4015812a026c043824906aa0024106837f00030bc40178d411b562fa46668e0903de162c384876d0452000403e807b0d5a13f409e813b002902ee1aa8087005e002410682490136024405b8af9020a14943ee8f53228a401c69486df1a8902e62869128816f08340438249000e382c6a6831f200d02d6017804f17b20dfc92587d4809f0a2c7054009809a00f4003835500120c2c31c809106ca30cc91c864b15ba0482004c04f010e0d6c1aa803d0712026c048830b0c7602d47979065084a002205ac2e501e646bc4b680ba8017002c83140b380160612058c00b0351025e0058096815f002c0bf40ad801621d2054c00b04b9029e0058252814b002c24d40a38016227a039c00b00e502860058dc2813f002c382409d801621da04dc00b2499026600590f28127002c7d24091801629da045c00b20d5021e00580b28107002c44740818016224203fc00b10f901e6005888a80ef002c452407580162222038c00b1125018e00588aa80bb002c454405780160ff202ac00b1119014e00588a680a3002c451404f8016021a019c00b0489009e019865d0876009a026c00b051101260058402808b00ec931404191d20b647c9400f8ec2003a013c3a10f75007e0038d20803b19e411c86808037012466440178a7e04d2008ca2704da08cc537400f80164b3c5a1400b8016003c3178050801f0074313800f00161a7434b8027003a077c05487891efa2b12007c00f00a615240058017004e007400f861500361844008883c803f003c013830b003e004489a82a28023009c00884171921007e00b892306ca00743278ee51bc5002e00e801f0106002c00b8053009a0074020842909c21fdc24986ab0d8e01145858bea808b013400b84ba8083002c00f8017004e09240078053009a0354020800b002e01342724041885a110c1138e831bea37fc63a87191bed002e00f8017004e09240078053009a0354022805500ae0104005811b022e10b420e882f1c32381c712871918f901060a28017022201340208fe7009d015e0078027003a015a02ac045001e009c00f801d00aa015e8c787890182461a02ac05500ae007c00b8027001e014c121826d103a018c2a49291025e160202bc01f002e009c0078053009a1524121826d0aee03241b2895f0009015602e80050122015c2908045003a005c013804d00aa20845cd82470ab23cf435286c680ab0174002809100ae011400e8017009a01c400d864f03fe091c32b805480e3007c0388a93001e005c013881d0406210c06f4071808a007400f905d004e3e2c08c81ff048e0c5c848405d804e007c007826c80af01140078027003e14ac00e8f7d002e014c02b841b000a09bc1b286511b12)) (q (ReplayFast.packedGroup 6 0x3482000c00b002600cc00a800307a6013407283010c720abc000801d141500560098039001600cc1068621006e0bc40178533072214442a68743003e1da40f3838b08b210dc00740138026005401e800b000e09c40088816802b002c02c4013805a012400986c90b36034c00a40138026006c11184b504e1004e00d8223014a02cc25a826d0056004c00b82971d4600ca015c01b044612d413680b30096024c052804500560fa406f402b803609b4111804b06b200ec01f851f0a3200ac06f404586b6123c01f400180023efa015c2730055010600091f6807f09cc35f403b84e6461a01cc0011a9500de0008d4080670004655403180022efa016c0011a79008e0008d2880430004625401f8002350a00bc22d002d004e0f88016801f351c000c00b102e008c07285ad000200f401140018046034c0078223000e007c01180d3001e088c0058001000a008c069800f0446001c106802100261c243b682d30022019c013830d006a016c6608b35186900461698433000e0044136827b10c9009e18b88348047002c01183b4804b26b403c898d118a456c16686d68047002c01180011a41008e02791451a42001c02c800f006a016c6b880d70045003e005800e80331f2400c400f895a003a011c8491869006604689ac802f00644df89c700da272404086bd00be0bd40124013802e07ba005c013001600cc011801300164064026800501ca17cc18780130016093a011c0130016088c69e80e5060a0104024400b80262d3c003804d004e3c1401a8fbf060a002c5054013809a004c00dc04900120252009c0490d9200d477e80092186004c00d8a0b245601547df820f000a4b2c32e91f880373bf400acfb106420af48ee40139dfa026405580b6801f0aec00d400b80920026280800900163fac03292a10249002600780650016046c193812500161b0c0d7929b08fa118c004400f801600b42399239183601aa005c015001611d42378023013646140658a650075002e26a86c300ae11d4237800b001e3b9418580b8801f00e401e86790c9230cc379878d04da0224404400b88de11d426a86810666052c36186f300ca003c01180131dd202b40a2811106e61ce439a800b0e5a28dc4f98f3f13c5008e0328ee506160e245f280a912b9004e2a481f91a49003e23a8012801704ac37a810b190d00261cd803911ba30cc0068bb6800b092400485bb001e00141da800b0492029a002c00b001e36a40428249004600dc02286630009008e018802302a500c60078da90016092401880a1007d00c6018800a807f00d40048249011e003c1108035130609647e04023807a002a007c00b082e0004005c0230016003c01a40238492008a01bc2490f8e01cc6d44023802a0492007c0230b4600fc011842d0b4600243e380370b461f1c8a4800f0876312c35080970322051201fc95108824522011c5a31a3d002e0058d2b006a00240268bff0d42347c32e80bb0221002e25680e480130024061806e801309240058d21000e0924005895104920022005c0c30016046a00cc4f70091001602480c3000a0064011806314c2288435e805f004a29840318a2100be0bec176897d13d607c44ea85c903ad00960ea837b0e721bd40ee4023818601440618019115a282a00cc0c3000a00fc061890911d601fc00289f712150016061800511d611d450a8a07003211cc50b4019821e0bd400c400588ea030c0028023120a017c03b4023800a0184061802305ca0c04088805f00ba01c40878e908047001403080c30046009402f805d03aa487c23985010e72014c6f686f51de610fc6f94025921201fc36b873903ea1ca446a81f108e6237c168890680470bd40364005822201a400282f517c900160348061041a11d40038035000a04945fb8be9087640e2002c16520122efc5ca853b004a0cac0d88bed17aa001490e802280d311d48258125253601a4045406181860e2403d807500fa01841798be480fb030c4bf407580f6030c172807d12f6230c03a86bd00be047c06e407d818601ec0308ff7037a15b4525407b8186282a030c0610161016e163804680ab2fdc32e8bf0803f09c400f83b5002a046a00fc01f04e21f1c06189b0803f0ed44ec8027017900560058095009200d400f80150016025417b805b0bfe37cc02a835280b7002c04a803518060144456811080ab00042ff8d1e802b002c04a8035002a01540a082f71be617fc04188cf115a300a02ac475009100560058095006a012400a801f88ea050200ac00b136217fc02382e5135a015436b87390e4a0d2408480270595002e02480c30d86135448a80c3010e002c02d800700ae45ec237847514e2101c00f8015251a088c05f8f331dca454a005c07d00f61a0400584a9046a02d4061809105ca22cc134855f0e7a1e2c04f8e430145027e48b89ad102226aa048cc8318ea0b0c625407d80b601ec340823501862ea4848407b800e012404886c309aa01f202dc64b00b63c1c024405b80f6111c02d407b899e42dc033405b9a42001c193804880b3013c40b83b5228a481c69083c7078235c491791d3014a0b5c02d85090091011e0278047076a348403d809f00b21e045fe4059800e00d46a780591c19027e1c481c880f734840038d4f076a013c71580471c1a083403d81c9078248bc531844902b5013e690821d009d) (ReplayFast.packedGroup 3 0x18005071200c4000809c8007000c86180010006001c01a82e5000a26b401c800b00320024021400b8002000c003800b006a0c041da881700ce009c1868023001a00f40268021005201042f6400d8002011c01982b3000a0164012400380163482000c001000616046e780388007002c001821d1a41000e690801b007200cc1068047102e000c0638105001e004401b803d226a0a5c5d9800d18b9004600d80350a5e13643a187450ed21b34623845903ce007c2a685728007205c1da8d2100b200f400840018016000440b85ad1a41000600580010c76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27705 : (runProg 6 (evenMask 217) (s27705,get4 s27705 0) p27705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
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
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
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
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h76 h82 h83 h88 h90 h96 h100 h102 h104 h108 h120 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27705 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4104 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 Z963 83),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6825,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨(R u26 Z2981 26),(R (R (R Z7521 u24 24) u88 88) u122 122),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z221 65),Z4768,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1179 u88 88),Z6007,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z6957 u24 24) u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3228 u122 122),(R Z7704 u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5039 u76 76) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1429,Z6310,Z1429,Z1429⟩,⟨(R u108 (R u104 Z2491 104) 108),Z7133,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3460⟩,⟨⟨Z707,Z5294,Z707,Z707⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6667,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z7253 u82 82),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4348,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1016,(R Z5788 u100 100),Z1016,Z1016⟩,⟨Z2121,(R Z6862 u122 122),Z2121,Z2121⟩,⟨Z3071,(R (R (R Z7556 u24 24) u88 88) u122 122),Z3071,Z3071⟩⟩,⟨⟨Z276,(R (R (R Z4873 u38 38) u102 102) u120 120),Z276,Z276⟩,⟨(R u26 Z1289 26),Z6062,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2343,(R Z7008 u122 122),Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z7763,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5129 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1483,(R (R Z6379 u24 24) u88 88),Z1483,Z1483⟩,⟨(R u113 Z2531 113),Z7168,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3538⟩,⟨⟨(R u15 Z727 15),(R Z5381 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1763 u102 102),Z6729,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2750,(R Z7290 u82 82),Z2750,Z2750⟩,Z3814⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4593 u38 38) u102 102),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1071 u81 81),(R (R Z5810 u38 38) u102 102),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2156,Z6893,Z2156,Z2156⟩,⟨(R u63 Z3127 63),(R Z7631 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4935 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1305 26),Z6134,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2370 u38 38),(R (R Z7068 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3291 127),(R Z7850 u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5175 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1509,Z6487,Z1509,Z1509⟩,⟨(R u49 Z2551 49),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3620⟩,⟨⟨(R u79 Z751 79),(R Z5466 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,(R Z6751 u82 82),Z1821,Z1821⟩,⟨Z2806,Z7442,Z2806,Z2806⟩,Z3861⟩⟩,⟨⟨⟨Z160,Z4680,Z160,Z160⟩,⟨Z1110,(R Z5872 u120 120),Z1110,Z1110⟩,⟨(R u108 Z2218 108),(R (R Z6916 u82 82) u122 122),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3196,(R Z7659 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u104 Z383 104),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u83 Z1387 83),(R Z6195 u82 82),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨(R Z2398 u102 102),Z7097,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3372⟩,⟨⟨(R u79 Z660 79),Z5245,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6566 u122 122),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2647,(R (R Z7226 u82 82) u122 122),Z2647,Z2647⟩,Z3670⟩,⟨⟨(R u79 Z788 79),(R (R Z5618 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R Z6792 u122 122),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7500 u24 24) u88 88) u122 122),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4120 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u83 (R Z967 u81 81) 83),(R (R (R Z5759 u38 38) u100 100) u102 102),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨Z2102,Z6829,Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4783,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1242 26),(R Z6026 u122 122),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2312,Z6971,Z2312,Z2312⟩,⟨(R u63 Z3235 63),(R Z7732 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z459,(R (R Z5055 u76 76) u120 120),Z459,Z459⟩,⟨(R (R Z1445 u76 76) u96 96),Z6343,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z7141,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3488⟩,⟨⟨Z712,(R Z5317 u100 100),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6703,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7262 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,(R (R (R Z5793 u38 38) u102 102) u120 120),Z1046,Z1046⟩,⟨Z2134,(R Z6880 u122 122),Z2134,Z2134⟩,⟨(R Z3095 u44 44),(R (R Z7564 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z287,(R Z4902 u120 120),Z287,Z287⟩,⟨(R u26 Z1293 26),Z6079,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2348,(R Z7036 u122 122),Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R Z7768 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z5153 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1494,(R (R Z6395 u24 24) u88 88),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3575⟩,⟨⟨(R u15 Z732 15),(R (R Z5385 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1786,Z6735,Z1786,Z1786⟩,⟨(R Z2776 u38 38),(R (R Z7400 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4604 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1076,(R (R (R Z5814 u38 38) u102 102) u120 120),Z1076,Z1076⟩,⟨Z2167,(R Z6900 u122 122),Z2167,Z2167⟩,⟨(R u127 Z3152 127),Z7641,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4945 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1311 26),Z6147,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2375,(R (R Z7083 u24 24) u88 88),Z2375,Z2375⟩,Z3317⟩,⟨⟨Z618,(R Z5198 u100 100),Z618,Z618⟩,⟨(R u32 (R u26 Z1513 26) 32),Z6498,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R (R Z7211 u24 24) u82 82) u88 88),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3637⟩,⟨⟨Z758,(R (R (R Z5478 u38 38) u102 102) u120 120),Z758,Z758⟩,⟨Z1871,(R Z6755 u82 82),Z1871,Z1871⟩,⟨(R u63 Z2815 63),Z7458,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3868⟩⟩,⟨⟨⟨Z173,Z4704,Z173,Z173⟩,⟨(R (R Z1123 u82 82) u88 88),Z5959,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2225 108),Z6937,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3201,Z7682,Z3201,Z3201⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z5019 u76 76) u100 100),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u26 Z1398 26),(R Z6203 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7105,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3394⟩,⟨⟨Z686,(R Z5273 u100 100),Z686,Z686⟩,⟨(R Z1551 u90 90),Z6586,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2664,(R Z7234 u82 82),Z2664,Z2664⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5636,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2004 104),(R (R Z6796 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2926 49),(R (R Z7504 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4176,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R (R Z5771 u100 100) u120 120),Z985,Z985⟩,⟨Z2108,Z6837,Z2108,Z2108⟩,⟨(R u127 Z3049 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4804 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1274,Z6032,Z1274,Z1274⟩,⟨Z2328,Z6988,Z2328,Z2328⟩,⟨(R u63 Z3244 63),(R Z7740 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u26 Z478 26),Z5066,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1469 u31 31),(R (R Z6354 u24 24) u88 88),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2515 49),Z7146,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3495⟩,⟨⟨Z716,Z5345,Z716,Z716⟩,⟨(R Z1735 u38 38),(R Z6714 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2731 113),(R Z7268 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,(R (R (R Z5799 u38 38) u102 102) u120 120),Z1053,Z1053⟩,⟨Z2142,(R Z6884 u82 82),Z2142,Z2142⟩,⟨Z3106,(R Z7577 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R Z296 u102 102),(R Z4914 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u26 Z1297 26),(R Z6102 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2354,(R Z7043 u82 82),Z2354,Z2354⟩,⟨(R u63 Z3267 63),(R Z7793 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5159 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,Z6418,Z1499,Z1499⟩,⟨(R u49 Z2543 49),(R Z7193 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3593⟩,⟨⟨(R u79 Z742 79),(R (R Z5389 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,Z6739,Z1791,Z1791⟩,⟨Z2788,(R (R Z7408 u24 24) u88 88),Z2788,Z2788⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4616 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1084,Z5839,Z1084,Z1084⟩,⟨(R u108 Z2175 108),(R Z6906 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3163 127),Z7648,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1366 u19 19) u31 31),(R Z6174 u82 82),(R (R Z1366 u19 19) u31 31),(R (R Z1366 u19 19) u31 31)⟩,⟨Z2381,(R (R Z7087 u24 24) u88 88),Z2381,Z2381⟩,Z3324⟩,⟨⟨(R u79 Z645 79),Z5206,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1517 26),Z6535,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2622 113),(R Z7215 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3644⟩,⟨⟨(R u15 Z762 15),(R Z5491 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),(R Z6762 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2849 127),(R (R Z7489 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4724 u120 120),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5974 u24 24) u88 88),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u108 Z2271 108),(R (R Z6946 u24 24) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3217,(R Z7687 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1404,(R Z6222 u82 82),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7112,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3432⟩,⟨⟨Z691,(R (R Z5277 u38 38) u102 102),Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6598 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2670,(R Z7238 u82 82),Z2670,Z2670⟩,Z3706⟩,⟨⟨(R u83 Z948 83),(R (R Z5673 u38 38) u102 102),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨(R u104 Z2010 104),(R (R Z6802 u24 24) u88 88),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2952 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4300,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z996 u24 24),(R Z5779 u100 100),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2113,Z6846,Z2113,Z2113⟩,⟨(R u127 Z3057 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4867 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6046 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2339,Z6998,Z2339,Z2339⟩,⟨(R u127 Z3250 127),Z7755,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z507 u76 76),Z5081,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1479,(R (R Z6366 u24 24) u88 88),Z1479,Z1479⟩,⟨(R u113 Z2526 113),Z7159,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3524⟩,⟨⟨Z720,(R (R (R Z5373 u38 38) u100 100) u102 102),Z720,Z720⟩,⟨(R (R Z1759 u100 100) u102 102),Z6720,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2739 113),(R Z7281 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4572 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1063,(R (R Z5803 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2146,Z6889,Z2146,Z2146⟩,⟨(R u108 Z3116 108),(R Z7596 u122 122),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z300,(R (R Z4927 u76 76) u100 100),Z300,Z300⟩,⟨(R u26 Z1301 26),Z6118,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2361,(R Z7049 u82 82),Z2361,Z2361⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7814 u122 122),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5163 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1503 32),Z6454,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2547 49),(R (R Z7201 u82 82) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3616⟩,⟨⟨(R u79 Z747 79),Z5401,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z6745,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7424,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3848⟩⟩,⟨⟨⟨Z141,Z4652,Z141,Z141⟩,⟨Z1094,(R Z5851 u120 120),Z1094,Z1094⟩,⟨Z2189,(R Z6911 u82 82),Z2189,Z2189⟩,⟨Z3175,Z7654,Z3175,Z3175⟩⟩,⟨⟨(R Z375 u40 40),(R (R (R Z4982 u38 38) u76 76) u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u83 Z1375 83),(R Z6182 u82 82),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2390,(R (R Z7093 u24 24) u88 88),Z2390,Z2390⟩,Z3351⟩,⟨⟨(R u79 Z656 79),Z5218,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1534,Z6558,Z1534,Z1534⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z7219 u82 82),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,Z3663⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1919 u102 102),Z6783,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,(R (R Z7495 u24 24) u88 88),Z2860,Z2860⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u83 Z1167 83),Z5991,(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6950 u24 24) u88 88),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3224 u122 122),Z7695,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1410 26),(R (R Z6230 u82 82) u122 122),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z7126,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3437⟩,⟨⟨Z702,(R (R Z5281 u38 38) u102 102),Z702,Z702⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),Z6623,(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7246 u82 82),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3739⟩,⟨⟨(R u83 Z952 83),(R (R Z5679 u38 38) u102 102),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R Z6817 u122 122),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120)⟩,⟨(R u113 Z2958 113),(R (R Z7516 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4108 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u83 (R Z964 u81 81) 83),(R (R (R Z5756 u38 38) u100 100) u102 102),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),Z6826,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120)⟩,⟨(R u26 Z2984 26),(R (R Z7522 u24 24) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4774 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,Z6015,Z1235,Z1235⟩,⟨Z2295,(R (R (R Z6958 u24 24) u88 88) u122 122),Z2295,Z2295⟩,⟨(R Z3229 u122 122),Z7727,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5040 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6311,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u108 Z2492 108),Z7134,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3463⟩,⟨⟨Z708,Z5297,Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6670 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z7254 u82 82),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4356,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5789 u38 38) u102 102),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2130,Z6870,Z2130,Z2130⟩,⟨Z3073,(R (R Z7561 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z281,(R (R Z4875 u38 38) u102 102),Z281,Z281⟩,⟨(R u26 Z1290 26),Z6063,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2344,(R Z7026 u122 122),Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z7765 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,Z5137,Z512,Z512⟩,⟨Z1490,(R (R Z6387 u24 24) u88 88),Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R Z7169 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3542⟩,⟨⟨(R u15 Z728 15),(R (R Z5382 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R Z6731 u82 82),Z1765,Z1765⟩,⟨Z2753,(R (R Z7291 u82 82) u122 122),Z2753,Z2753⟩,Z3816⟩⟩,⟨⟨⟨Z88,(R (R Z4596 u38 38) u102 102),Z88,Z88⟩,⟨(R Z1072 u81 81),(R (R (R Z5811 u38 38) u102 102) u120 120),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2163 108),Z6895,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3128 63),(R Z7632 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4936 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1306 26),Z6135,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2371,Z7070,Z2371,Z2371⟩,⟨(R u127 Z3293 127),(R Z7852 u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z589 u44 44),Z5176,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,(R Z6490 u122 122),Z1510,Z1510⟩,⟨(R u113 Z2568 113),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3632⟩,⟨⟨(R u79 Z752 79),(R (R Z5473 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1822,(R Z6752 u82 82),Z1822,Z1822⟩,⟨(R u63 Z2808 63),Z7444,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3863⟩⟩,⟨⟨⟨Z161,Z4688,Z161,Z161⟩,⟨Z1111,(R Z5887 u82 82),Z1111,Z1111⟩,⟨(R u108 Z2219 108),(R (R Z6932 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3197,(R Z7666 u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u104 Z386 104),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1390,(R Z6198 u82 82),Z1390,Z1390⟩,⟨(R Z2399 u102 102),Z7098,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3378⟩,⟨⟨Z669,(R (R (R Z5268 u38 38) u100 100) u102 102),Z669,Z669⟩,⟨(R (R Z1548 u90 90) u96 96),Z6571,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2653,(R Z7227 u82 82),Z2653,Z2653⟩,Z3680⟩,⟨⟨(R u79 Z793 79),(R (R Z5619 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1990,(R (R Z6793 u24 24) u88 88),Z1990,Z1990⟩,⟨Z2912,(R (R Z7501 u24 24) u88 88),Z2912,Z2912⟩,(R (R Z4016 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4152 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 (R Z969 u81 81) 83),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z2104,Z6830,Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4789 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1251,(R Z6027 u122 122),Z1251,Z1251⟩,⟨Z2319,Z6972,Z2319,Z2319⟩,⟨(R u63 Z3237 63),Z7735,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z5056 u76 76),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6346 u122 122),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z7142,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3489⟩,⟨⟨Z713,(R (R Z5318 u38 38) u102 102),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6706 u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),(R Z7263 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4468,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1048,(R (R Z5796 u38 38) u102 102),Z1048,Z1048⟩,⟨Z2135,Z6881,Z2135,Z2135⟩,⟨(R Z3096 u44 44),(R (R (R Z7565 u24 24) u88 88) u122 122),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z290,Z4903,Z290,Z290⟩,⟨(R u26 Z1294 26),Z6087,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2349,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2349,Z2349⟩,⟨(R u127 Z3263 127),Z7770,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5156 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1495,(R (R (R Z6399 u24 24) u88 88) u122 122),Z1495,Z1495⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7190 u82 82),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3579⟩,⟨⟨(R u15 Z735 15),(R (R Z5386 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,Z6736,Z1787,Z1787⟩,⟨(R Z2777 u38 38),(R (R Z7401 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3827⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R (R Z4607 u38 38) u102 102),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1081,(R (R (R Z5815 u38 38) u102 102) u120 120),Z1081,Z1081⟩,⟨Z2169,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2169,Z2169⟩,⟨(R u127 Z3153 127),(R Z7642 u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4948 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1314 26),Z6155,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2377,(R (R Z7084 u24 24) u88 88),Z2377,Z2377⟩,Z3318⟩,⟨⟨(R u15 Z621 15),(R (R Z5199 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1514 32),Z6519,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2594,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2594,Z2594⟩,Z3639⟩,⟨⟨(R u15 Z759 15),Z5484,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R Z6756 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),Z7459,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3873⟩⟩,⟨⟨⟨Z179,(R Z4712 u120 120),Z179,Z179⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5962 u82 82),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2230,Z6942,Z2230,Z2230⟩,⟨Z3211,Z7683,Z3211,Z3211⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z5020 u76 76) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u32 Z1399 32),(R Z6211 u82 82),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7106 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3395⟩,⟨⟨Z688,(R (R Z5274 u100 100) u120 120),Z688,Z688⟩,⟨(R (R Z1552 u90 90) u96 96),Z6587,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2665,(R Z7235 u82 82),Z2665,Z2665⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5652,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2006 104),(R (R Z6797 u24 24) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2927 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4184,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z5772 u100 100),Z986,Z986⟩,⟨Z2109,(R Z6838 u122 122),Z2109,Z2109⟩,⟨(R u127 Z3050 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z244,Z4837,Z244,Z244⟩,⟨Z1277,(R Z6034 u82 82),Z1277,Z1277⟩,⟨Z2329,Z6990,Z2329,Z2329⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7744,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z492,Z5076,Z492,Z492⟩,⟨(R Z1470 u31 31),(R (R Z6355 u24 24) u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2518 49),Z7148,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3496⟩,⟨⟨Z717,Z5348,Z717,Z717⟩,⟨Z1736,Z6716,Z1736,Z1736⟩,⟨(R u113 Z2732 113),(R (R Z7271 u82 82) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1057,(R (R Z5800 u38 38) u102 102),Z1057,Z1057⟩,⟨Z2143,Z6886,Z2143,Z2143⟩,⟨(R u108 Z3107 108),Z7578,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4917 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u26 Z1298 26),(R Z6103 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2355,(R Z7044 u82 82),Z2355,Z2355⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7794,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5160 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,Z6435,Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R Z7196 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3613⟩,⟨⟨(R u79 Z743 79),Z5390,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z6740,Z1809,Z1809⟩,⟨Z2797,(R (R Z7409 u24 24) u88 88),Z2797,Z2797⟩,Z3831⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R (R Z4620 u38 38) u102 102),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1085,(R Z5840 u120 120),Z1085,Z1085⟩,⟨(R u108 Z2177 108),(R Z6907 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3164 127),Z7649,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z349,(R Z4959 u76 76),Z349,Z349⟩,⟨(R u83 Z1369 83),(R Z6175 u82 82),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨Z2384,(R (R Z7089 u24 24) u88 88),Z2384,Z2384⟩,Z3325⟩,⟨⟨(R u79 Z646 79),(R Z5212 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1518 26),Z6539,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2623 113),(R Z7216 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3647⟩,⟨⟨(R u15 Z763 15),Z5492,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,(R (R Z6763 u82 82) u122 122),Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R (R Z7490 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4732,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1129,(R (R Z5975 u24 24) u88 88),Z1129,Z1129⟩,⟨(R u108 Z2274 108),(R (R Z6947 u24 24) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3218,Z7688,Z3218,Z3218⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 (R u26 Z1405 26) 32),(R Z6223 u82 82),(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7114,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3433⟩,⟨⟨Z692,(R (R Z5278 u38 38) u102 102),Z692,Z692⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z6607,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨Z2671,(R Z7240 u82 82),Z2671,Z2671⟩,Z3716⟩,⟨⟨(R u83 Z949 83),(R (R Z5674 u38 38) u102 102),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨(R u104 Z2013 104),(R (R Z6803 u24 24) u88 88),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2953 113),(R (R (R Z7511 u24 24) u88 88) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1004 83),(R (R Z5783 u100 100) u120 120),(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨Z2115,(R Z6847 u122 122),Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R (R (R Z7545 u24 24) u88 88) u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4869 u38 38) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6047 u24 24) u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2340,Z6999,Z2340,Z2340⟩,⟨(R u127 Z3252 127),Z7756,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5093 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1480,(R (R Z6367 u24 24) u88 88),Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z7160,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3525⟩,⟨⟨Z721,(R Z5375 u100 100),Z721,Z721⟩,⟨(R (R Z1760 u100 100) u102 102),Z6721,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z7282 u82 82) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4576 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,(R (R (R Z5804 u38 38) u102 102) u120 120),Z1064,Z1064⟩,⟨Z2153,Z6890,Z2153,Z2153⟩,⟨(R u108 Z3117 108),(R Z7604 u122 122),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1302 26),Z6119,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2364,(R Z7050 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3272 63),Z7837,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z567,(R (R Z5164 u38 38) u102 102),Z567,Z567⟩,⟨(R u32 Z1504 32),Z6455,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2548 49),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3617⟩,⟨⟨(R u79 Z748 79),Z5402,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),(R Z6747 u122 122),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7430,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3854⟩⟩,⟨⟨⟨Z148,Z4660,Z148,Z148⟩,⟨Z1095,(R Z5863 u120 120),Z1095,Z1095⟩,⟨(R Z2212 u44 44),(R Z6913 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,Z7656,Z3177,Z3177⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4984 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u83 Z1376 83),(R Z6186 u82 82),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2393,(R (R (R Z7094 u24 24) u88 88) u122 122),Z2393,Z2393⟩,Z3352⟩,⟨⟨(R u79 Z657 79),(R Z5237 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1535,Z6559,Z1535,Z1535⟩,⟨(R u113 Z2634 113),(R Z7223 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩,⟨⟨(R u15 Z767 15),(R Z5610 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z6784,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,(R (R Z7497 u24 24) u88 88),Z2870,Z2870⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4744 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u83 Z1168 83),Z5994,(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z6953 u24 24) u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R Z3225 u122 122),(R Z7696 u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1411 32),(R (R Z6294 u24 24) u88 88),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R Z2477 u44 44),(R Z7127 u122 122),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3452⟩,⟨⟨Z703,(R (R (R Z5282 u38 38) u102 102) u120 120),Z703,Z703⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z6659,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R Z2695 u120 120),(R (R Z7247 u82 82) u122 122),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3742⟩,⟨⟨(R u83 Z953 83),Z5698,(R u83 Z953 83),(R u83 Z953 83)⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6819,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z2961 u122 122),(R (R Z7518 u24 24) u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4112 u76 76) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u83 (R Z965 u81 81) 83),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨Z2083,Z6827,Z2083,Z2083⟩,⟨Z2986,(R (R Z7525 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4775 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1236 26),Z6022,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2300,Z6960,Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7729 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5041 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6327,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u104 Z2494 104),(R Z7136 u122 122),(R u104 Z2494 104),(R u104 Z2494 104)⟩,Z3464⟩,⟨⟨Z709,(R Z5307 u120 120),Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6690,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z7255 u82 82),Z2700,Z2700⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4436 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5790 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2131,(R Z6873 u122 122),Z2131,Z2131⟩,⟨(R Z3092 u44 44),(R (R Z7562 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z284,Z4888,Z284,Z284⟩,⟨(R u26 Z1291 26),Z6066,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2345,(R Z7033 u122 122),Z2345,Z2345⟩,⟨(R u127 Z3259 127),Z7766,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1491,(R (R Z6390 u24 24) u88 88),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z7171 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3566⟩,⟨⟨(R u15 Z730 15),(R (R Z5383 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,Z6733,Z1770,Z1770⟩,⟨Z2768,(R (R Z7292 u82 82) u122 122),Z2768,Z2768⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4600 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1074 u81 81),(R (R Z5812 u38 38) u102 102),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2164 108),Z6897,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3140 63),Z7633,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4942 u76 76) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1307 26),Z6138,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2373 u38 38),Z7080,(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z590 u44 44),Z5177,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z6494,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u113 Z2570 113),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3633⟩,⟨⟨(R u79 Z754 79),(R (R Z5474 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,(R Z6753 u82 82),Z1828,Z1828⟩,⟨(R u63 Z2811 63),Z7450,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3864⟩⟩,⟨⟨⟨Z164,Z4692,Z164,Z164⟩,⟨Z1112,Z5915,Z1112,Z1112⟩,⟨(R u108 Z2223 108),Z6935,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3199,Z7674,Z3199,Z3199⟩⟩,⟨⟨Z390,(R (R Z5014 u76 76) u100 100),Z390,Z390⟩,⟨Z1394,(R Z6199 u82 82),Z1394,Z1394⟩,⟨(R Z2400 u102 102),Z7103,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3380⟩,⟨⟨Z671,(R Z5270 u100 100),Z671,Z671⟩,⟨(R (R Z1549 u90 90) u96 96),Z6578,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2654,(R Z7228 u82 82),Z2654,Z2654⟩,Z3683⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5621 u38 38) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z2001 u40 40),(R (R Z6794 u24 24) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4156 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z5769 u100 100),Z970,Z970⟩,⟨Z2105,Z6835,Z2105,Z2105⟩,⟨(R u63 Z3037 63),(R (R (R Z7530 u24 24) u88 88) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4790 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R Z6028 u122 122),Z1254,Z1254⟩,⟨Z2326,Z6978,Z2326,Z2326⟩,⟨(R u63 Z3238 63),Z7737,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z472,(R Z5063 u100 100),Z472,Z472⟩,⟨Z1447,(R (R Z6350 u24 24) u88 88),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z7143,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3491⟩,⟨⟨Z714,(R Z5342 u100 100),Z714,Z714⟩,⟨Z1712,(R Z6710 u122 122),Z1712,Z1712⟩,⟨(R u49 Z2719 49),(R (R Z7264 u82 82) u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4476 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R (R Z5797 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2136,(R Z6882 u122 122),Z2136,Z2136⟩,⟨(R Z3097 u44 44),(R (R (R Z7566 u24 24) u88 88) u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z294,(R Z4905 u76 76),Z294,Z294⟩,⟨(R u26 Z1295 26),Z6091,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2351,(R Z7040 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3265 63),Z7783,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5157 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,Z6410,Z1496,Z1496⟩,⟨Z2541,(R Z7191 u82 82),Z2541,Z2541⟩,Z3589⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5387 u38 38) u102 102) u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1788,Z6737,Z1788,Z1788⟩,⟨(R Z2778 u38 38),(R (R Z7402 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4608 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1082,(R (R Z5816 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2171,(R Z6904 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3154 127),Z7643,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4950 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1362 u19 19) u31 31),Z6159,(R (R Z1362 u19 19) u31 31),(R (R Z1362 u19 19) u31 31)⟩,⟨Z2378,(R (R Z7085 u24 24) u88 88),Z2378,Z2378⟩,Z3320⟩,⟨⟨(R u15 Z622 15),Z5201,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 Z1515 32),Z6527,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2597 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩,⟨⟨(R u15 Z760 15),Z5488,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R Z6760 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2846 127),(R Z7460 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4716,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5963 u82 82),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2241,Z6943,Z2241,Z2241⟩,⟨Z3212,(R Z7684 u122 122),Z3212,Z3212⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u32 Z1400 32),(R Z6218 u82 82),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7107,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3397⟩,⟨⟨Z689,(R Z5275 u100 100),Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6594,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2666,(R Z7236 u82 82),Z2666,Z2666⟩,Z3703⟩,⟨⟨(R u26 Z875 26),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 Z2007 104),(R (R Z6798 u24 24) u88 88),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2930 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4188,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R Z5773 u100 100),Z990,Z990⟩,⟨Z2110,Z6842,Z2110,Z2110⟩,⟨(R u127 Z3051 127),(R (R (R Z7538 u24 24) u88 88) u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z247,(R (R (R Z4859 u38 38) u100 100) u102 102),Z247,Z247⟩,⟨Z1280,(R Z6035 u82 82),Z1280,Z1280⟩,⟨Z2330,(R Z6991 u122 122),Z2330,Z2330⟩,⟨(R u127 Z3248 127),Z7745,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z503,(R Z5078 u100 100),Z503,Z503⟩,⟨(R Z1471 u31 31),(R (R Z6359 u24 24) u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2524 49),Z7150,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3510⟩,⟨⟨Z718,(R (R Z5354 u38 38) u102 102),Z718,Z718⟩,⟨(R Z1737 u38 38),(R (R Z6717 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),(R Z7279 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4564 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,(R (R Z5801 u38 38) u102 102),Z1058,Z1058⟩,⟨Z2144,(R (R Z6887 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u108 Z3114 108),Z7584,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4921 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u26 Z1299 26),Z6111,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2358,(R Z7045 u82 82),Z2358,Z2358⟩,⟨(R u63 Z3269 63),(R Z7795 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5161 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z6438,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2545 49),(R Z7198 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3614⟩,⟨⟨(R u79 Z744 79),Z5399,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1810,Z6742,Z1810,Z1810⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R (R Z7410 u24 24) u88 88) u122 122),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4624,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1086,Z5843,Z1086,Z1086⟩,⟨Z2180,(R Z6908 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3165 127),Z7650,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,(R Z4965 u76 76),Z353,Z353⟩,⟨Z1370,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1370,Z1370⟩,⟨Z2386,(R (R Z7091 u24 24) u88 88),Z2386,Z2386⟩,Z3326⟩,⟨⟨(R u79 Z647 79),(R (R Z5213 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1519 26),Z6547,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 (R u83 Z2624 83) 113),(R Z7217 u82 82),(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,Z3649⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5508,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1912,(R (R Z6779 u24 24) u88 88),Z1912,Z1912⟩,⟨(R u127 Z2852 127),(R (R Z7491 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3880⟩⟩,⟨⟨⟨Z194,(R Z4733 u76 76),Z194,Z194⟩,⟨(R (R Z1153 u24 24) u31 31),Z5978,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u108 Z2280 108),(R (R Z6948 u24 24) u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3219,Z7693,Z3219,Z3219⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 (R u26 Z1406 26) 32),(R Z6226 u82 82),(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7115,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434⟩,⟨⟨Z694,(R (R Z5279 u38 38) u102 102),Z694,Z694⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z6615,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨Z2682,(R Z7242 u82 82),Z2682,Z2682⟩,Z3719⟩,⟨⟨(R u83 Z950 83),(R (R Z5676 u38 38) u102 102),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z2029,(R (R Z6804 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4336 u38 38) u102 102),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u83 Z1005 83),(R Z5784 u100 100),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨Z2116,Z6854,Z2116,Z2116⟩,⟨(R u127 Z3062 127),(R (R Z7553 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4870 u38 38) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6051,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2341,Z7006,Z2341,Z2341⟩,⟨(R u127 Z3253 127),Z7757,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5118 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1481,(R (R Z6370 u24 24) u88 88),Z1481,Z1481⟩,⟨(R u113 Z2528 113),(R Z7162 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3528⟩,⟨⟨Z722,(R Z5378 u100 100),Z722,Z722⟩,⟨(R (R Z1761 u100 100) u102 102),Z6722,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2744 113),(R Z7287 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4588 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1069,(R (R Z5806 u38 38) u102 102),Z1069,Z1069⟩,⟨Z2154,Z6891,Z2154,Z2154⟩,⟨(R Z3119 u122 122),(R Z7611 u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4930 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1303 26),Z6130,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2367,(R Z7051 u82 82),Z2367,Z2367⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7839 u122 122),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z576,Z5165,Z576,Z576⟩,⟨(R u26 Z1506 26),Z6482,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2549 49),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3618⟩,⟨⟨(R u79 Z749 79),Z5413,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),(R Z6749 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2804 u102 102),Z7432,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3858⟩⟩,⟨⟨⟨Z158,Z4668,Z158,Z158⟩,⟨Z1096,(R Z5869 u120 120),Z1096,Z1096⟩,⟨(R Z2214 u44 44),(R Z6914 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3194,Z7657,Z3194,Z3194⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4989 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u83 Z1381 83),(R Z6190 u82 82),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R Z2395 u102 102),Z7095,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3357⟩,⟨⟨(R u79 Z658 79),(R (R Z5238 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,Z6562,Z1536,Z1536⟩,⟨(R u113 (R u83 Z2635 83) 113),(R Z7224 u82 82),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,Z3666⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5611 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1922 u102 102),Z6790,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2881 u24 24),(R (R Z7498 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4750 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1171,Z5998,Z1171,Z1171⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6955 u24 24) u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R Z3226 u122 122),Z7701,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5029 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1412 32),(R (R Z6295 u24 24) u88 88),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2478 u40 40),Z7128,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3456⟩,⟨⟨Z705,(R (R Z5283 u38 38) u102 102),Z705,Z705⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2696 u100 100) u120 120),(R Z7248 u82 82),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3745⟩,⟨⟨(R u83 Z960 83),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),Z6820,(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨Z2977,(R (R Z7519 u24 24) u88 88),Z2977,Z2977⟩,(R Z4096 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4116 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u83 (R Z966 u81 81) 83),(R (R (R (R Z5758 u38 38) u100 100) u102 102) u120 120),(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨Z2084,(R Z6828 u122 122),Z2084,Z2084⟩,⟨Z3018,(R (R Z7527 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z227 65),Z4777,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1239 26),Z6023,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2303,(R Z6970 u122 122),Z2303,Z2303⟩,⟨(R u63 Z3233 63),Z7730,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z455,(R Z5046 u76 76),Z455,Z455⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6335,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u104 Z2495 104),Z7139,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3465⟩,⟨⟨Z711,Z5308,Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6695,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),(R (R Z7256 u82 82) u122 122),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4444,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,(R (R Z5791 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2133,Z6878,Z2133,Z2133⟩,⟨(R Z3094 u44 44),(R (R (R Z7563 u24 24) u88 88) u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z285,Z4893,Z285,Z285⟩,⟨(R u26 Z1292 26),Z6071,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2347,Z7034,Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R Z7767 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z5150 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1493,(R (R Z6391 u24 24) u88 88),Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R Z7172 u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3572⟩,⟨⟨(R u15 Z731 15),(R (R Z5384 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1774,(R (R Z6734 u24 24) u88 88),Z1774,Z1774⟩,⟨(R Z2774 u38 38),(R (R Z7399 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4601 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1075 u81 81),(R (R Z5813 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2166 108),Z6899,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3151 127),Z7639,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1308 26),Z6139,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2374 u38 38),(R (R Z7082 u24 24) u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R Z591 u44 44),(R Z5187 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 (R u26 Z1512 26) 32),Z6495,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u113 Z2573 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3635⟩,⟨⟨(R u79 Z757 79),(R (R Z5477 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1834,(R Z6754 u82 82),Z1834,Z1834⟩,⟨(R u63 Z2814 63),Z7451,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3866⟩⟩,⟨⟨⟨Z165,Z4696,Z165,Z165⟩,⟨Z1122,Z5958,Z1122,Z1122⟩,⟨(R u108 Z2224 108),Z6936,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3200,(R Z7677 u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z5015 u76 76) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R Z6202 u82 82),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7104,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3392⟩,⟨⟨Z680,(R Z5271 u100 100),Z680,Z680⟩,⟨(R Z1550 u96 96),Z6579,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2655,(R Z7229 u82 82),Z2655,Z2655⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5634,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2002 u40 40),(R (R Z6795 u24 24) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z7503 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z5770 u100 100),Z984,Z984⟩,⟨Z2107,Z6836,Z2107,Z2107⟩,⟨(R u127 Z3045 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4798,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1273,Z6031,Z1273,Z1273⟩,⟨Z2327,(R Z6981 u122 122),Z2327,Z2327⟩,⟨(R u63 Z3241 63),Z7739,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z5064 u38 38) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1452,(R (R Z6351 u24 24) u88 88),Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R Z7144 u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3493⟩,⟨⟨Z715,(R (R Z5343 u38 38) u102 102),Z715,Z715⟩,⟨(R Z1733 u38 38),Z6713,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2727 113),(R Z7266 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4480 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1052,(R (R Z5798 u38 38) u102 102),Z1052,Z1052⟩,⟨Z2141,(R Z6883 u122 122),Z2141,Z2141⟩,⟨(R u108 Z3105 108),Z7567,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u26 Z1296 26),Z6095,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2352,(R Z7042 u82 82),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z7786 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5158 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,Z6414,Z1497,Z1497⟩,⟨(R u49 Z2542 49),(R Z7192 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3591⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5388 u38 38) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1789,Z6738,Z1789,Z1789⟩,⟨(R Z2779 u38 38),(R (R Z7407 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3829⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R (R Z4612 u38 38) u102 102) u120 120),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1083,Z5824,Z1083,Z1083⟩,⟨(R u108 Z2173 108),(R Z6905 u82 82),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3162 127),Z7646,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4951 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1364 u31 31),Z6163,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2380,(R (R Z7086 u24 24) u88 88),Z2380,Z2380⟩,Z3321⟩,⟨⟨(R u15 Z634 15),Z5204,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1516 32),Z6534,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2621 113),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3642⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5490,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1894 u38 38),(R Z6761 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2847 127),Z7486,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4720,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1126 u88 88),Z5970,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u108 Z2269 108),(R Z6945 u122 122),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3213,(R Z7686 u122 122),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1401 32),(R Z6219 u82 82),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7108,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3399⟩,⟨⟨Z690,(R Z5276 u100 100),Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6595,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2667,(R (R Z7237 u82 82) u122 122),Z2667,Z2667⟩,Z3704⟩,⟨⟨Z887,(R Z5671 u100 100),Z887,Z887⟩,⟨(R u104 Z2009 104),(R (R Z6800 u24 24) u88 88),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4280 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z995 u19 19) u24 24),(R Z5778 u100 100),(R (R Z995 u19 19) u24 24),(R (R Z995 u19 19) u24 24)⟩,⟨Z2112,Z6844,Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z261,(R Z4861 u100 100),Z261,Z261⟩,⟨(R (R Z1282 u81 81) u90 90),Z6043,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2331,Z6992,Z2331,Z2331⟩,⟨(R u127 Z3249 127),(R Z7747 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5079 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1478,(R (R Z6363 u24 24) u88 88),Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R Z7151 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨Z719,Z5356,Z719,Z719⟩,⟨Z1758,Z6719,Z1758,Z1758⟩,⟨(R u113 Z2738 113),(R Z7280 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4568 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1059,(R (R Z5802 u38 38) u102 102),Z1059,Z1059⟩,⟨Z2145,Z6888,Z2145,Z2145⟩,⟨Z3115,(R Z7587 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R Z299 u102 102),(R Z4924 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u26 Z1300 26),(R (R Z6115 u24 24) u88 88),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2360,(R Z7047 u82 82),Z2360,Z2360⟩,⟨(R u63 Z3270 63),(R Z7807 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5162 u38 38) u102 102) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1502 32),(R Z6446 u122 122),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2546 49),(R Z7199 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3615⟩,⟨⟨(R u79 Z745 79),(R Z5400 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),Z6744,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2801 u120 120),Z7423,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4636,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1093,(R Z5847 u120 120),Z1093,Z1093⟩,⟨(R Z2187 u122 122),(R Z6909 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3166 127),(R Z7651 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z364,(R (R Z4981 u76 76) u100 100),Z364,Z364⟩,⟨Z1371,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1371,Z1371⟩,⟨Z2387,(R (R Z7092 u24 24) u88 88),Z2387,Z2387⟩,Z3327⟩,⟨⟨(R u79 Z648 79),Z5214,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1520,Z6555,Z1520,Z1520⟩,⟨(R u113 Z2632 113),(R Z7218 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩,⟨⟨(R u15 Z765 15),(R (R Z5589 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),Z6782,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2855 u120 120),(R (R Z7492 u24 24) u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4735 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1154 u19 19) u24 24) u31 31),Z5990,(R (R (R Z1154 u19 19) u24 24) u31 31),(R (R (R Z1154 u19 19) u24 24) u31 31)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6949 u24 24) u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3223,Z7694,Z3223,Z3223⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 (R u26 Z1407 26) 32),(R Z6227 u82 82),(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2454,(R Z7117 u122 122),Z2454,Z2454⟩,Z3436⟩,⟨⟨Z695,(R (R Z5280 u38 38) u102 102),Z695,Z695⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6619,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2688,(R Z7244 u82 82),Z2688,Z2688⟩,Z3722⟩,⟨⟨(R u83 Z951 83),(R (R Z5678 u38 38) u102 102),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨(R u104 Z2065 104),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2956 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4344,Z35,Z35⟩,⟨(R u83 Z1006 83),(R Z5785 u100 100),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z2119,(R Z6855 u122 122),Z2119,Z2119⟩,⟨(R u127 Z3063 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z275,(R (R Z4872 u38 38) u102 102),Z275,Z275⟩,⟨(R Z1287 u81 81),Z6059,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,Z7007,Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R Z7758 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z510 u90 90),Z5120,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1482,(R (R Z6371 u24 24) u88 88),Z1482,Z1482⟩,⟨(R u113 Z2530 113),Z7167,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3536⟩,⟨⟨Z723,(R (R Z5379 u100 100) u120 120),Z723,Z723⟩,⟨(R Z1762 u100 100),Z6728,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z7289 u82 82) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4592 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u81 81),(R (R Z5807 u38 38) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2155,Z6892,Z2155,Z2155⟩,⟨Z3124,(R Z7629 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R Z4933 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1304 26),Z6131,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2369 u38 38),(R (R Z7052 u82 82) u122 122),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7841 u122 122),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z586,Z5174,Z586,Z586⟩,⟨(R u26 Z1507 26),Z6486,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2550 49),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3619⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R (R (R Z6750 u24 24) u82 82) u88 88),Z1817,Z1817⟩,⟨(R (R Z2805 u102 102) u120 120),Z7440,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨Z159,Z4676,Z159,Z159⟩,⟨(R Z1100 u24 24),(R Z5870 u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2217 108),(R Z6915 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3195,Z7658,Z3195,Z3195⟩⟩,⟨⟨Z380,(R Z4990 u76 76),Z380,Z380⟩,⟨(R u83 Z1382 83),(R Z6194 u82 82),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨(R Z2396 u102 102),Z7096,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3359⟩,⟨⟨(R u79 Z659 79),Z5240,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1546,Z6563,Z1546,Z1546⟩,⟨(R u113 (R u83 Z2636 83) 113),(R Z7225 u82 82),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,Z3668⟩,⟨⟨(R u79 Z786 79),(R Z5615 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z6791,Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7499 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4759 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u83 Z1174 83),Z5999,(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z6956 u24 24) u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3227,Z7702,Z3227,Z3227⟩⟩,⟨⟨(R u65 Z447 65),(R Z5038 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1413 32),Z6298,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7131,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3458⟩,⟨⟨Z706,(R (R Z5284 u38 38) u102 102),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6663,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2697 u100 100),(R Z7251 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3746⟩,⟨⟨(R u83 Z961 83),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6823,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u26 Z2978 26),(R (R Z7520 u24 24) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4100 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27705 ok27705)
