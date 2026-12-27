import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s28584 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 8707809040083765051412) (lf 90117)) (node (lf 2214797329) (lf 756683908678221840) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 122604941836296) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 936859779543466058) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3457393) (lf 990883183661121574) (lf 5033517067)) (node (lf 12349415590) (lf 1135026961187029016) (lf 12349415590) (lf 12349415590)) (node (lf 64327135158293) (lf 990868890211549196) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549861) (lf 909808493555515400) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 1597464) (lf 1098976173398753330) (lf 1204243)) (node (lf 16443187379) (lf 981877084186689576) (lf 16443187379) (lf 16443187379)) (node (lf 53332555816989) (lf 122610311200804) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366077) (lf 1098986069003108360) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 981891933633462330) (lf 990906274210873424) (lf 10537361547)) (node (lf 516143) (lf 16644571256) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 945860937054306354) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 9002947933666353479692) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3162443) (lf 107756703318052) (lf 1597579)) (node (lf 10773348921001831055364) (lf 113259361976336) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8191291231262545068174) (lf 107758515421192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991999184976) (lf 122609505992784) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1206980094371930122) (lf 3375485) (lf 891806191687614506) (lf 1206980094371930122)) (node (lf 15772115115) (lf 927847086824210460) (lf 15772115115) (lf 15772115115)) (node (lf 16443416773) (lf 81368088805396) (lf 16443416773) (lf 16443416773)) (node (lf 16712130743) (lf 114354578292744) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 981870486713819164) (lf 945870276460675132) (lf 14161436819)) (node (lf 101717107859607) (lf 105564793995310) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944788) (lf 1004410480183771174) (lf 138553297944788) (lf 138553297944788)) (node (lf 1153060609606975708) (lf 1062964968028782600) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537319477261) (lf 14362894422) (lf 33537319477261) (lf 33537319477261)) (node (lf 1630403) (lf 1135039060378615920) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 111063492804668) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 990873288056274964) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 120952453562404) (lf 13221601413)) (node (lf 127005875314855) (lf 105564390883352) (lf 127005875314855) (lf 127005875314855)) (node (lf 16107839694) (lf 12818645000) (lf 16107839694) (lf 16107839694)) (node (lf 8255332403) (lf 1098999263142838335) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154239495) (lf 113262784528419) (lf 909834881834975280) (lf 3154239495)) (node (lf 91277957943850287122137102) (lf 9150666010240467468316) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430036119) (lf 990873288056496148) (lf 14430036119) (lf 14430036119)) (node (lf 16712130805) (lf 1062942977795899400) (lf 16712130805) (lf 16712130805))) (node (node (lf 14295408773) (lf 981891932425502760) (lf 7748524331441874059332) (lf 14295408773)) (node (lf 16711622839) (lf 12886392886) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450695200) (lf 945860936517435434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 9002677717688710758412) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 1080977173353726030) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 16643981408) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 936856481008582724) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 1062930883168043028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 114356189265956) (lf 13356032135)) (node (lf 31339370061863) (lf 119859653066776) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605092925651) (lf 76972189679628) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582389332) (lf 882782497342062600) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 26939175854093) (lf 107212048171024) (lf 1062964968028782640) (lf 26939175854093)) (node (lf 1369155862660448272) (lf 954868685393788968) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 104576584825608357357895706) (lf 105015708942372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 936849882931986440) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 1116999921649516590) (lf 8117504252211544850506) (lf 13745439023113)) (node (lf 138001260109995) (lf 105565599301690) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 120959097602096) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 9002812825677532119052) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 1117024662070427760) (lf 1319055) (lf 1319055)) (node (lf 7046995977) (lf 1117012562409160794) (lf 7046995977) (lf 7046995977)) (node (lf 1639378441399517284) (lf 909835982755938374) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244337) (lf 882786897804951572) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 9003001981259928535060) (lf 155659)) (node (lf 12953329821) (lf 95667175669776) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465358) (lf 122605478772744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 1004423676739420234) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3178869) (lf 8117504232420335550502) (lf 13624254603)) (node (lf 12349415590) (lf 92369446043676) (lf 12349415590) (lf 12349415590)) (node (lf 64327135043605) (lf 122604942589964) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 81370839941128) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 119859854393368) (lf 936849884542795832) (lf 5570207763)) (node (lf 16376070322) (lf 9150666016837537234984) (lf 16376070322) (lf 16376070322)) (node (lf 68725987057749) (lf 129755190755364) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 108858631045128) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 1135014320964337722) (lf 9003074071839315427408) (lf 14698111123)) (node (lf 1564847) (lf 1135020368680943694) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 122607492726834) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 9002956940865608237068) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3342667) (lf 120952453464100) (lf 1089541)) (node (lf 30239724216359) (lf 131951059927056) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 122608834625544) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 1004423677276291154) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9731940491) (lf 3506557) (lf 8707854088174666743850) (lf 9731940491)) (node (lf 1933482) (lf 1116998271174115356) (lf 1933482) (lf 1933482)) (node (lf 121510330671253) (lf 882786897200971796) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 134148203511816) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 1116999920441557020) (lf 1098992666072973372) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 116559910174766) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763703452) (lf 990896932522786854) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056887) (lf 1098999263142838280) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569869) (lf 16107044899) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 131955220676686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274537) (lf 120959097602108) (lf 7047274537) (lf 7047274537)) (node (lf 3424537) (lf 7748380189865518874644) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 936856480001851428) (lf 1006706695)) (node (lf 127005338427527) (lf 1116985074618007576) (lf 127005338427527) (lf 127005338427527)) (node (lf 131955422773392) (lf 129749620613128) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 129749620686943) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 878287698908119056) (lf 107759119401008) (lf 9731956875)) (node (lf 855780147877691534) (lf 95668786282536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711868629) (lf 81370840555540) (lf 16711868629) (lf 16711868629)) (node (lf 141303956283577) (lf 108856349163528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1677910023) (lf 1116999921246863400) (lf 936856481612562500) (lf 1677910023)) (node (lf 16711688377) (lf 1116998272918945846) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 105015306240048) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 936825693676011532) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489035404) (lf 1080981571400237142) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 963883583311200390) (lf 138555109113976) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726059) (lf 990899682979577924) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 882786895388966932) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 115455700910116) (lf 22541666230281)) (node (lf 57727112241161) (lf 138551351017496) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 76972189777932) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936101522781798484) (lf 945832893064773640) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 44533509398537) (lf 1135014318145765392) (lf 1098999263142838320) (lf 44533509398537)) (node (lf 11289668611578869858322) (lf 1080969474960392232) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139083) (lf 122608700391460) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 108856349261832) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330320810210796666888) (lf 107215270101046) (lf 945866979402203210) (lf 10330320810210796666888)) (node (lf 1126004372998078634) (lf 12483035194) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925283) (lf 6980100144) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 936825693676208140) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269903) (lf 756683904919994384) (lf 1269903) (lf 1269903)) (node (lf 12175328519692063694914) (lf 1135043453861691488) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 945864779774967878) (lf 16980484331) (lf 16980484331)) (node (lf 3195187) (lf 9002902902068126203924) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 91262686642212) (lf 1204357)) (node (lf 319523) (lf 864793392700669968) (lf 319523) (lf 319523)) (node (lf 114912858300559) (lf 14965571592) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 1062960575552520266) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3342709) (lf 990883184466690086) (lf 13624500363)) (node (lf 10994520702000933650442) (lf 864786796436111388) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916693) (lf 122605478903828) (lf 14295916693) (lf 14295916693)) (node (lf 8121147447) (lf 93461307228168) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 138551552344088) (lf 945863679390810172) (lf 10134659219)) (node (lf 31339772796967) (lf 819750796135940142) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441861204) (lf 105014500917286) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067245789) (lf 990902974870536200) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618171440365453450) (lf 1597632) (lf 1098993765584797778) (lf 8043618171440365453450)) (node (lf 140750441922720) (lf 1135023667215827028) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449944167) (lf 1004411580903374904) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 1062926485121990668) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 1098976173398310948) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 9150666003643397701648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62128917192783) (lf 114355585286152) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837136) (lf 1062964973599031378) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537279629) (lf 3408255) (lf 101162049536048) (lf 10537279629)) (node (lf 1433647) (lf 117658213859356) (lf 1433647) (lf 1433647)) (node (lf 65426781003847) (lf 1004411578487455764) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 936839987327189000) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981046450943836164) (lf 878304193193394216) (lf 1098993765584617532) (lf 10182981046450943836164)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1062954526560845862) (lf 778331) (lf 778331)) (node (lf 974943) (lf 666609713080860684) (lf 974943) (lf 974943))) (node (node (lf 86322065875085) (lf 16643981347) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 131955623329876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 129749620613180) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 828743699055116308) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3178845) (lf 1062957271447273508) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 1080959575597105176) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026216531) (lf 860268902083624972) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 134155384815720) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 10939924496) (lf 108858631045168) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 100066832859176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644751572) (lf 1062972117538930708) (lf 16644751572) (lf 16644751572)) (node (lf 2056315) (lf 120952453464072) (lf 2056315) (lf 2056315))) (node (node (lf 5838659591) (lf 105564793585699) (lf 1098986069003403332) (lf 5838659591)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 107758515421232) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 1062926485121433612) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 1080983770423492698) (lf 221199) (lf 221199)) (node (lf 5436399685) (lf 1135020364117311566) (lf 5436399685) (lf 5436399685)) (node (lf 16846250155) (lf 107759119622212) (lf 16846250155) (lf 16846250155)) (node (lf 3227943) (lf 945837291111677972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 1098999263142838308) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 14630469656) (lf 31338833158153) (lf 31338833158153)) (node (lf 8929206032956583854226) (lf 891817738975625228) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 1098955282677071880) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072136) (lf 107214597963800) (lf 8117450195821876772914) (lf 82209907429036952849072136)) (node (lf 12282388627) (lf 116559507521576) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 111063492804644) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 6979813384) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345582600) (lf 981891933365026870) (lf 9003002010946742485066) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 981886979791339578) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 134148203995184) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 7305793435686459179020) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 864776900026007568) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 105014501302310) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484325) (lf 1004423676470984774) (lf 16980484325) (lf 16980484325)) (node (lf 3326259) (lf 9002920916466635718676) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 990883183660941348) (lf 1204359)) (node (lf 1400995) (lf 105562780729360) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 6375735304) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 990906273405468735) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 15944059559941) (lf 3449251) (lf 9002812842170206535722) (lf 15944059559941)) (node (lf 12550791339) (lf 819740900531290140) (lf 12550791339) (lf 12550791339)) (node (lf 117112149942421) (lf 1004396185324437524) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 4026826760) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 990900775847247932) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 8855274920576303972398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766869) (lf 1004403883113906214) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653533) (lf 990906273405468680) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237069845) (lf 136352328081528) (lf 1099008059235991656) (lf 51129237069845)) (node (lf 581699) (lf 131954281152608) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1098983324787834936) (lf 6912794663) (lf 6912794663)) (node (lf 3457297) (lf 882786895388770324) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 101162049536036) (lf 2483200005)) (node (lf 100617059377319) (lf 85768349646872) (lf 100617059377319) (lf 100617059377319)) (node (lf 6510223377) (lf 120952453586952) (lf 6510223377) (lf 6510223377)) (node (lf 7852679251) (lf 120953259155548) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 107212852977692) (lf 6979813424) (lf 3154255887)) (node (lf 61026049810471) (lf 136349911810076) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134471) (lf 936830092729516052) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 882798990016725000) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14295408787) (lf 11274838056) (lf 129749620686908) (lf 14295408787)) (node (lf 66524279021593) (lf 1135002771931267118) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 93464864096298) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 7674512144379207122956) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 963883583041880142) (lf 121506840682645) (lf 121506840682645)) (node (lf 6912925767) (lf 14630518874) (lf 6912925767) (lf 6912925767)) (node (lf 1925227) (lf 1004411581708681284) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 936830091722620948) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 990902974870536228) (lf 11208351879)) (node (lf 26940786663461) (lf 105565598990360) (lf 26940786663461) (lf 26940786663461)) (node (lf 102158438002440724053245970) (lf 76972189581324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2007157) (lf 747674506507681800) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 114356189265968) (lf 13892968591)) (node (lf 62125695639569) (lf 9150404808059149271080) (lf 62125695639569) (lf 62125695639569)) (node (lf 51133398278219) (lf 105014769303588) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 990889780730806280) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 13087653934) (lf 936857581124190278) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1135007169977778230) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 114362027737136) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 76969840869388) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 131954482479200) (lf 778255) (lf 778255)) (node (lf 5436399625) (lf 1135023662652194900) (lf 5436399625) (lf 5436399625)) (node (lf 13429788193594314408036) (lf 1062972120760156228) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244331) (lf 1098959680723976212) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033271307) (lf 3260781) (lf 936839987327270950) (lf 5033271307)) (node (lf 57728186064937) (lf 16912449560) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327672045651) (lf 936825694683004940) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 801722100888010760) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114358941237388) (lf 13087801368) (lf 8117504239017405317170) (lf 114358941237388)) (node (lf 16308920467) (lf 136350717116456) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956382669815962) (lf 115461539381284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 936856480001851400) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959644171) (lf 1135014320695902262) (lf 8117513262709334491216) (lf 3959644171)) (node (lf 173731159187484) (lf 14362869846) (lf 173731159187484) (lf 173731159187484)) (node (lf 7047258149) (lf 1004410480989077554) (lf 7047258149) (lf 7047258149)) (node (lf 3260675) (lf 8117477196528920117260) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 6715371526736136437776) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 14966128703) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584210991) (lf 1062958376529264710) (lf 7584210991) (lf 7584210991)) (node (lf 3522871) (lf 8707800032884510294036) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 9002956945263654748180) (lf 155653)) (node (lf 6509830169) (lf 9150341744470226436112) (lf 6509830169) (lf 6509830169)) (node (lf 61028331806791) (lf 81368088477704) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194343) (lf 945866978798223434) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3482023) (lf 91266444918822) (lf 9597722763)) (node (lf 12349415590) (lf 131948912312344) (lf 12349415590) (lf 12349415590)) (node (lf 64327672045637) (lf 1004423672578670604) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 936830091722391560) (lf 16980549845) (lf 16980549845))) (node (node (lf 1543675923) (lf 113262784528408) (lf 9003074055346641010738) (lf 1543675923)) (node (lf 16443138197) (lf 1080956277062631464) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605909) (lf 12818645028) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329235005) (lf 909835981346619400) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 107214866743354) (lf 8707854109065387671632) (lf 12550643867)) (node (lf 1581247) (lf 16913006716) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 1004423675128807474) (lf 7852564517) (lf 7852564517)) (node (lf 3408135) (lf 8117513225325939146764) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1335443) (lf 3244363) (lf 111055640854564) (lf 1335443)) (node (lf 10773348921001831055364) (lf 117657408552976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125297806) (lf 122608700391432) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 1062963868517261392) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1206980094170578948) (lf 3391869) (lf 8117504234619358806058) (lf 1206980094170578948)) (node (lf 8633913991695749628042) (lf 954868684588482588) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295802005) (lf 105013293056020) (lf 14295802005) (lf 14295802005)) (node (lf 16577880279) (lf 120952453365768) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 981891931620196380) (lf 990906273405468732) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1080969475363045422) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510666338460) (lf 1004413778718703654) (lf 121510666338460) (lf 121510666338460)) (node (lf 1153060609606910172) (lf 1098993765584617480) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537050976269) (lf 14631329882) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 1135043458425127032) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 114362027737148) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 1062930883167944724) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 6979813412) (lf 13221666949)) (node (lf 127004935774343) (lf 11274616856) (lf 127004935774343) (lf 127004935774343)) (node (lf 14027440272) (lf 6980100104) (lf 14027440272) (lf 14027440272)) (node (lf 7718199347) (lf 1098999268176199772) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 117660831105059) (lf 936856480001851440) (lf 5301723143)) (node (lf 91277957943849737030778894) (lf 6715398561528040243240) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116164807) (lf 990873288258060308) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 101158828245000) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 954848892909928580) (lf 107213658783784) (lf 891820485338775620) (lf 954848892909928580)) (node (lf 106115288719529) (lf 954868686333313078) (lf 106115288719529) (lf 106115288719529)) (node (lf 106390194929471084095471648) (lf 990896932791222314) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056431) (lf 747674506507878412) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084564) (lf 1117005970372755534) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007486173319) (lf 16912449632) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040960235) (lf 945863686705791044) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 1098959680723877908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 891803995751956615) (lf 3490145) (lf 1062963868517138468) (lf 891803995751956615)) (node (lf 26940786663433) (lf 12885688344) (lf 26940786663433) (lf 26940786663433)) (node (lf 118211795902611) (lf 860285394758287372) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681444) (lf 891789696731021320) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44531361898509) (lf 1080953530431176720) (lf 1098993765584617520) (lf 44531361898509)) (node (lf 1466419) (lf 963875884648546344) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 12818284580) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 990893079265738760) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759301653) (lf 878304194132918326) (lf 936859780147445834) (lf 31337759301653)) (node (lf 138001260109979) (lf 1080969476168351802) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 120952655151152) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 7231952416195958210572) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 1135039060579942512) (lf 1564833) (lf 1564833)) (node (lf 7047094281) (lf 1135026961187078234) (lf 7047094281) (lf 7047094281)) (node (lf 1639378441600868452) (lf 1004413780866187334) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309873) (lf 9002893894868871446548) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 1062930883168501780) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 9150368766067990708240) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929432590) (lf 4228153352) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 111063493050442) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3228021) (lf 936839988938145830) (lf 13624270987)) (node (lf 1507497) (lf 8855193845887406506012) (lf 1507497) (lf 1507497)) (node (lf 14832804051) (lf 1062954524816015372) (lf 14832804051) (lf 14832804051)) (node (lf 8121147507) (lf 1062930883167813640) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570224147) (lf 13087014936) (lf 990893080071340088) (lf 5570224147)) (node (lf 16376021140) (lf 6863008546213539004462) (lf 16376021140) (lf 16376021140)) (node (lf 53332555767837) (lf 129749620613156) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 1062958370958917640) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 1572899) (lf 990907373722501202) (lf 12550627467)) (node (lf 106115624272032) (lf 116561118232660) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443547845) (lf 1099000916571226162) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 990868890815528972) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3359055) (lf 6979715108) (lf 872488965)) (node (lf 30239724199943) (lf 136349106503696) (lf 30239724199943) (lf 30239724199943)) (node (lf 6510223439) (lf 111063492804616) (lf 6510223439) (lf 6510223439)) (node (lf 1153054011731837136) (lf 115461539561554) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10537246859) (lf 3539325) (lf 1098976173398310960) (lf 10537246859)) (node (lf 15839084684) (lf 1135012669683630108) (lf 15839084684) (lf 15839084684)) (node (lf 134704470204565) (lf 1004410478975811604) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 91262686642184) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980732527781374738436) (lf 1135014318951071772) (lf 990907372917112892) (lf 83418980732527781374738436)) (node (lf 9076653869361651925142) (lf 11677728814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553297895580) (lf 1004423674323501094) (lf 138553297895580) (lf 138553297895580)) (node (lf 1056863) (lf 129749620686856) (lf 1056863) (lf 1056863))) (node (node (lf 85837127537679366701088780) (lf 16107462768) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125358554259650) (lf 138552290541646) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642341) (lf 12818645052) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490073) (lf 8117315071340380995604) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 945863679390810148) (lf 2617319431)) (node (lf 127005875298439) (lf 819750793317302296) (lf 127005875298439) (lf 127005875298439)) (node (lf 16107839632) (lf 134153237331976) (lf 16107839632) (lf 16107839632)) (node (lf 16443662515) (lf 129757338239080) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 878294295977984016) (lf 1062957271447273520) (lf 9731956871)) (node (lf 1071961176664260774) (lf 783718700582027304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16644751572) (lf 122605479460884) (lf 16644751572) (lf 16644751572)) (node (lf 16712114361) (lf 111055640854536) (lf 16712114361) (lf 16712114361))) (node (node (lf 3691192343) (lf 1135014319756378152) (lf 8117513256112264724548) (lf 3691192343)) (node (lf 16711622825) (lf 1135012671428460598) (lf 16711622825) (lf 16711622825)) (node (lf 942181) (lf 105015708942384) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 945832893064970252) (lf 2023647) (lf 2023647))) (node (node (lf 270359) (lf 1135024766928781398) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 954876377143345230) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 990899676537126980) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 891794094777925652) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677860873) (lf 3228003) (lf 1098993765584617508) (lf 1677860873)) (node (lf 31339370061861) (lf 13825064984) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206034056162730178) (lf 882810539720867852) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724936103172250566740) (lf 990868890009567240) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 82208726765350394861289480) (lf 107212852920344) (lf 129749620686896) (lf 82208726765350394861289480)) (node (lf 11289920813158002606098) (lf 1116998271979421736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733373595) (lf 108864469516324) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 114354578489352) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 13087719478) (lf 9002956974950468698186) (lf 10330428900450345598996)) (node (lf 1126004372998078618) (lf 131953878499386) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 129755190755376) (lf 1990851) (lf 1990851)) (node (lf 17249018049) (lf 945832893065166860) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564827) (lf 105562780139536) (lf 1564827) (lf 1564827)) (node (lf 12175256455500754599946) (lf 9298276037806919712880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091621) (lf 1004418178912763974) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227955) (lf 7748542319452104507412) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 828753594659684388) (lf 1335429)) (node (lf 352291) (lf 102264245534736) (lf 352291) (lf 352291)) (node (lf 131405666967751) (lf 122606686879752) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855513644349823500462) (lf 1062960569982378058) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 8707854085975643488294) (lf 7453250302387237781643)) (node (lf 10994736881380318601250) (lf 95667980976156) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121510330785989) (lf 860278798225293332) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986896951) (lf 3221520392) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403094675) (lf 878294296783290396) (lf 990899676335603772) (lf 10403094675)) (node (lf 30239992635415) (lf 864793394713935918) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839366271999406669852) (lf 860285396503117862) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 111057654333448) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 116561118134339) (lf 1062970465587101788) (lf 1286173)) (node (lf 1153027620231119008) (lf 1117010368217940054) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986815079) (lf 945860937456959544) (lf 7986815079) (lf 7986815079)) (node (lf 3162383) (lf 1098955282677825548) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 101159096746020) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 105563585478680) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 53331750412305) (lf 115461539381256) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541456) (lf 1062964968028889170) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 10537246853) (lf 3441023) (lf 107756703416368) (lf 10537246853)) (node (lf 26941189349415) (lf 119857237147676) (lf 26941189349415) (lf 26941189349415)) (node (lf 47834326425623) (lf 909832138022010900) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122665) (lf 990883183660941320) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981046451145187332) (lf 105564391890984) (lf 120953259130940) (lf 10182981046451145187332)) (node (lf 31339772715033) (lf 9150512897748741242926) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 1098983323579875366) (lf 778327) (lf 778327)) (node (lf 909375) (lf 666609713886167052) (lf 909375) (lf 909375))) (node (node (lf 121506572230805) (lf 16643981379) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 138552693194836) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584161833) (lf 134153237332028) (lf 7584161833) (lf 7584161833)) (node (lf 3490077) (lf 81367887380500) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3244381) (lf 1098986069003108388) (lf 4764917767)) (node (lf 8486322021408760414342) (lf 105565330522136) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033618214931) (lf 666609717040283660) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 1099008064269221996) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 9664225296) (lf 945866977925742640) (lf 13892706443)) (node (lf 26941189333009) (lf 7896026211044618059816) (lf 26941189333009) (lf 26941189333009)) (node (lf 2031830) (lf 1099000914557960212) (lf 2031830) (lf 2031830)) (node (lf 8389615731) (lf 6979715080) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 105564793757742) (lf 9003074065242245660740) (lf 5838921751)) (node (lf 33539064487979) (lf 138550679928886) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 108858027065392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 1098955282677268492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778267) (lf 1117012567442522202) (lf 778267) (lf 778267)) (node (lf 7047012421) (lf 8043744303011894837332) (lf 7047012421) (lf 7047012421)) (node (lf 15772246187) (lf 122608700686404) (lf 15772246187) (lf 15772246187)) (node (lf 3309863) (lf 990873288056471572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3211625) (lf 129749620686884) (lf 1138699)) (node (lf 57728185999397) (lf 786456) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206034056095482002) (lf 891789698409218060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 81366276538376) (lf 16980549875) (lf 16980549875))) (node (node (lf 114908697059469) (lf 107214866432024) (lf 9002893911361545863218) (lf 114908697059469)) (node (lf 16308953267) (lf 119858042454056) (lf 16308953267) (lf 16308953267)) (node (lf 8191345281055680184474) (lf 111057050353700) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 129749620326408) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 107214598307894) (lf 1062960569982451786) (lf 1269787)) (node (lf 173726931304476) (lf 1080966172667281466) (lf 173726931304476) (lf 173726931304476)) (node (lf 7315726437) (lf 860288695843356722) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 7674728317161321299980) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 85771570872336) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 12818571312) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135039063399416036) (lf 108864469794886) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 7748569341049868779540) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 91266444738596) (lf 1597575)) (node (lf 1466531) (lf 1080969473349779472) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 105015306240008) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722499121) (lf 990906273606893648) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 7305793452179133595690) (lf 9887580933094851559428)) (node (lf 11745452171) (lf 9150404801462079504412) (lf 11745452171) (lf 11745452171)) (node (lf 14832804037) (lf 105013292957716) (lf 14832804037) (lf 14832804037)) (node (lf 16712130803) (lf 107756703219720) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 13087506460) (lf 108858631045180) (lf 14161207443)) (node (lf 101717107957927) (lf 9150422825756193669166) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733455517) (lf 105014501015590) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 114356189265928) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537051025421) (lf 136352529645688) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 136352327729248) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 107764957872188) (lf 16040911047) (lf 16040911047)) (node (lf 3522833) (lf 909808493555646484) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 107756703416356) (lf 4630683653)) (node (lf 96218610196615) (lf 1134992876326060056) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965201) (lf 120959097602056) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 122610311299164) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 107213658325027) (lf 129749620326448) (lf 5301739535)) (node (lf 61026049777679) (lf 138548935098396) (lf 61026049777679) (lf 61026049777679)) (node (lf 16577650899) (lf 1004417076045676564) (lf 16577650899) (lf 16577650899)) (node (lf 13872496543863466164280) (lf 891806189405683720) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10537312389) (lf 13087604776) (lf 134148204068924) (lf 10537312389)) (node (lf 11511308765289750265880) (lf 9150666020136072118318) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1827023) (lf 105014769451050) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 8117234002149041668108) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 113260637192270) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687883271) (lf 131956025983066) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742795) (lf 909834889686761540) (lf 7315742795) (lf 7315742795)) (node (lf 3473695) (lf 945837291111579668) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 1062960569982205988) (lf 13355835527)) (node (lf 31338833174565) (lf 12482723864) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020455122562727954) (lf 860278797688422412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867123) (lf 76969035268104) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 1098992666072973360) (lf 7600842263877932630150)) (node (lf 1369121227842846736) (lf 864793394311282728) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 50033349713947) (lf 12818186276) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255266907) (lf 1098976173398310920) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642887) (lf 963877534318641198) (lf 9002947965552190685254) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 12886425658) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 114355585286192) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 945832893065068556) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 136352529055840) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7047012361) (lf 981902372954128470) (lf 7047012361) (lf 7047012361)) (node (lf 13429788193594314408036) (lf 1098986074036666436) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260715) (lf 7305793440084505690132) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2885804043) (lf 3342701) (lf 91266444820518) (lf 2885804043)) (node (lf 57727649128457) (lf 981901273039798296) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132995624981) (lf 945832893937762316) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980582645) (lf 81367887151112) (lf 16980582645) (lf 16980582645))) (node (node (lf 936836693155233932) (lf 286744) (lf 9002947954557074407474) (lf 936836693155233932)) (node (lf 133602945163411) (lf 138549740404776) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 115455096930340) (lf 1810525) (lf 1810525)) (node (lf 70926889558125) (lf 945863679390810120) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107127819) (lf 13087752250) (lf 945870277937086544) (lf 6107127819)) (node (lf 1564735) (lf 14631305306) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1004411580500721714) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 909804097522712588) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 6862945479326081286160) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 12818645087) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960495) (lf 1062958370959122502) (lf 7449960495) (lf 7449960495)) (node (lf 3277113) (lf 9002947938064399990804) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 990873288862040084) (lf 90119)) (node (lf 6509830161) (lf 9297915697060171284496) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556295) (lf 105013292728328) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 1004418179181199434) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3506545) (lf 7748515307749944885286) (lf 10403029131)) (node (lf 1384614) (lf 138546787385368) (lf 1384614) (lf 1384614)) (node (lf 51132995510293) (lf 105012756545548) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547861) (lf 945837291111350280) (lf 16443547861) (lf 16443547861))) (node (node (lf 1812111379) (lf 117658683621400) (lf 7674728341350577111096) (lf 1812111379)) (node (lf 16443187349) (lf 1116985074618466344) (lf 16443187349) (lf 16443187349)) (node (lf 51133398294557) (lf 6980100132) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 936857579513495560) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 1080971125435793466) (lf 9003002014245277368400) (lf 14698127515)) (node (lf 1564859) (lf 113262583349326) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 105015306682418) (lf 6778560549) (lf 6778560549)) (node (lf 3457287) (lf 945832894541742092) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1597587) (lf 3260747) (lf 114354578391076) (lf 1597587)) (node (lf 1315106069256880132) (lf 119856431841296) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125265038) (lf 108864469516296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991730552880) (lf 990907379560972370) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1206980094371930116) (lf 3416479) (lf 936842187961401386) (lf 1206980094371930116)) (node (lf 15906201741) (lf 105563586035740) (lf 15906201741) (lf 15906201741)) (node (lf 16443416725) (lf 122605479100436) (lf 16443416725) (lf 16443416725)) (node (lf 16577880247) (lf 6979616776) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 107212853477404) (lf 114356189265980) (lf 1220629)) (node (lf 135801968418983) (lf 1116998272382074926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135028616763703452) (lf 945860936248999974) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139548161054703836) (lf 120953259130888) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51129237020685) (lf 1335392) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 119860592590926) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 115461539381308) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3326229) (lf 1098959680723779604) (lf 3326229) (lf 3326229)))) (node (node (node (lf 107762072780933) (lf 3539287) (lf 129749620326436) (lf 107762072780933)) (node (lf 100617059360903) (lf 92365419511832) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955422773392) (lf 14966128648) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577896691) (lf 1099000919389798492) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 136352529055779) (lf 945863679390810160) (lf 5301985295)) (node (lf 96218744414351) (lf 6862972514117985091624) (lf 96218744414351) (lf 96218744414351)) (node (lf 118211661586583) (lf 1004423673115541524) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130745) (lf 4026925064) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237015) (lf 1080956280485314600) (lf 9002902928456405270596) (lf 1237015)) (node (lf 136901614297257) (lf 105565330866230) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450596896) (lf 105014769811498) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056415) (lf 76969840771084) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084556) (lf 1135020368882270286) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023044231) (lf 136355548954736) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 945863680263340100) (lf 16846266603) (lf 16846266603)) (node (lf 3227941) (lf 8117369114535909539860) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 1098992666072973348) (lf 13745036271623)) (node (lf 57727649128487) (lf 131954281152536) (lf 57727649128487) (lf 57727649128487)) (node (lf 133604958691475) (lf 801717705861644300) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936103172250681428) (lf 909804095508938760) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 26939175837705) (lf 1080971122617221136) (lf 120953259130928) (lf 26939175837705)) (node (lf 32439284424723) (lf 981890283158061096) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 107764957872164) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 101162049536008) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 105565330522147) (lf 9002947967751213940810) (lf 18143619751945)) (node (lf 138001260044443) (lf 1116998273187381306) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 122610311200816) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 828739304229896204) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 1826977) (lf 1826977)) (node (lf 1477237857751449608) (lf 1117024657037197408) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 139104396091627) (lf 936857580520210502) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326257) (lf 7748524305053594992660) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1098959680724336660) (lf 1106053)) (node (lf 105563922071696) (lf 864791193677381648) (lf 105563922071696) (lf 105563922071696)) (node (lf 114912858300615) (lf 12818087944) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 111057654505546) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3277173) (lf 9002947947960004640806) (lf 11476885643)) (node (lf 1400875) (lf 9150341751067296202780) (lf 1400875) (lf 1400875)) (node (lf 14295916741) (lf 1062926485121916940) (lf 14295916741) (lf 14295916741)) (node (lf 8121147495) (lf 1098959680723648520) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570256915) (lf 131954482479128) (lf 891820483057057852) (lf 5570256915)) (node (lf 16376070292) (lf 864791195690647598) (lf 16376070292) (lf 16376070292)) (node (lf 68725987057693) (lf 134153237332004) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 1098987168514752520) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 1573027) (lf 8707854110164899299410) (lf 14698111115)) (node (lf 140750441922744) (lf 1080980471687282772) (lf 140750441922744) (lf 140750441922744)) (node (lf 134156258156740) (lf 882810542673657912) (lf 134156258156740) (lf 134156258156740)) (node (lf 3260685) (lf 8707854071681992327180) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 129749620228132) (lf 1409359877)) (node (lf 56628540203047) (lf 138548129792016) (lf 56628540203047) (lf 56628540203047)) (node (lf 7583965263) (lf 111057050353672) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541484) (lf 115455701016658) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720901) (lf 3359103) (lf 101159096746032) (lf 86321394720901)) (node (lf 15839084684) (lf 113260167282716) (lf 15839084684) (lf 15839084684)) (node (lf 9003002017000365523092) (lf 891817739512496148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 828753594659684360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046451145187346) (lf 878297596123529256) (lf 115455700910140) (lf 10182981046451145187346)) (node (lf 9076653869361651826838) (lf 131953073193006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 105014501376038) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 134148204068872) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 16107044931) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 116561454579844) (lf 119860995244116) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121032805) (lf 14966128700) (lf 8121032805) (lf 8121032805)) (node (lf 3375389) (lf 9002758786880050085908) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 990899676335603748) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 105564793585688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 134148203995144) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 134153237332072) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 1098986069003108400) (lf 11745239183)) (node (lf 1071961176664260750) (lf 9150368779262130241576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1753300) (lf 1062954525352886292) (lf 1753300) (lf 1753300)) (node (lf 17249018041) (lf 114354578391048) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 878301994572759086) (lf 945863680867319876) (lf 5838675991)) (node (lf 136902151184553) (lf 12214599734) (lf 136902151184553) (lf 136902151184553)) (node (lf 876647) (lf 12818284592) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 990868890009763852) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 119857706958938) (lf 778273) (lf 778273)) (node (lf 1035945575395639430) (lf 963883576398102606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1004423676336767044) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 909808493555843092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2751602697) (lf 3260771) (lf 120953259130916) (lf 2751602697)) (node (lf 26940786647049) (lf 14227767320) (lf 26940786647049) (lf 26940786647049)) (node (lf 8043744303020015894674) (lf 882782499154460684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028083) (lf 76972793364488) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907356971112272592904) (lf 107213658325016) (lf 134148204068912) (lf 82209907356971112272592904)) (node (lf 11289920815357025861650) (lf 1135012670488936488) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003407855819) (lf 108858027065380) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250171) (lf 115454224334856) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428896601853558792) (lf 927848737836482614) (lf 990902975675990090) (lf 10330428896601853558792)) (node (lf 1126004372998013082) (lf 136351925076026) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990819) (lf 129749620613168) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 76972793757708) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 9663873040) (lf 1826971) (lf 1826971)) (node (lf 12175328513094792527882) (lf 105012756471820) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 990900782491205702) (lf 16175177957) (lf 16175177957)) (node (lf 3277107) (lf 8117477200926966628372) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 91263491948580) (lf 1597573)) (node (lf 417827) (lf 12886081552) (lf 417827) (lf 417827)) (node (lf 114912858267791) (lf 105014769303560) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 1099000918181838922) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3375481) (lf 9003001991155533185062) (lf 1155085)) (node (lf 10994736874783047434250) (lf 864791194482688028) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 134705007206611) (lf 1004393986301149204) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986798679) (lf 97859890610184) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 107759119401020) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 102266258800686) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 105181121531399715726983196) (lf 1004400584578973734) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224719085) (lf 1098989367538040840) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15944730714125) (lf 13087801440) (lf 1098999263142936668) (lf 15944730714125)) (node (lf 1597507) (lf 1135024766727454806) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 105015709335608) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 9003074034455920082956) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 936849882931986468) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 10469212184) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843434513) (lf 115455096930312) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663525072) (lf 1098993770618060882) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 702640716170477700) (lf 3473791) (lf 114354578489392) (lf 702640716170477700)) (node (lf 26941189349391) (lf 10469769244) (lf 26941189349391) (lf 26941189349391)) (node (lf 12618104422856248672278) (lf 909808494965243924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 91266444738568) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 107215269986344) (lf 1062970465587003452) (lf 10537312403)) (node (lf 66524279136297) (lf 1080959575597514798) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 1099000915765919782) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 666609714691473420) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230797) (lf 16644595832) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 119861129461846) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 891820491177246788) (lf 8121032745) (lf 8121032745)) (node (lf 3522845) (lf 882786895388868628) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 108858631045156) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 12214255640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222141603906) (lf 1004384090159480844) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16309182643) (lf 666609712007053320) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 13087408144) (lf 1098989367538040880) (lf 11745222791)) (node (lf 62125695688745) (lf 819747497601056808) (lf 62125695688745) (lf 62125695688745)) (node (lf 2031828) (lf 105014500835364) (lf 2031828) (lf 2031828)) (node (lf 8389615723) (lf 129749620228104) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 107215270035502) (lf 8117477228414757322822) (lf 12282159251)) (node (lf 32439015923739) (lf 981884780768084022) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 111063492804656) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 8117315066942334484492) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 1135026965952036954) (lf 188431) (lf 188431)) (node (lf 4765294601) (lf 963886874932985940) (lf 4765294601) (lf 4765294601)) (node (lf 1941613) (lf 1062957277017636932) (lf 1941613) (lf 1941613)) (node (lf 3424553) (lf 81370840268820) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006739467) (lf 3178861) (lf 134148204068900) (lf 1006739467)) (node (lf 57727112224777) (lf 16107044888) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 909832137485139980) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 765693303332175880) (lf 16443662549) (lf 16443662549))) (node (node (lf 114909770817677) (lf 12885188632) (lf 9002902918560800620594) (lf 114909770817677)) (node (lf 12550824083) (lf 11275075624) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 122609103093796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 134148203708424) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 1080971125167358006) (lf 1098989367538286666) (lf 3959660571)) (node (lf 173731159187514) (lf 13825998926) (lf 173731159187514) (lf 173731159187514)) (node (lf 7852597349) (lf 882810542271004722) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 882782499758440460) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 702640713149677584) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 107764958093380) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 108858631249990) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 8117504222524730900500) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1062940778772611108) (lf 1204363)) (node (lf 1315073083908046852) (lf 1116998270368808976) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131405532684431) (lf 105015708942344) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084153393) (lf 1004423677142073424) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 8117450191423830261802) (lf 9887580933094851559428)) (node (lf 15772016811) (lf 864793393505976348) (lf 15772016811) (lf 15772016811)) (node (lf 16443482325) (lf 81370236190740) (lf 16443482325) (lf 16443482325)) (node (lf 16712130791) (lf 108856349065224) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 990902974870536252) (lf 12013756563)) (node (lf 101717107957911) (lf 12886327342) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 882810541465698342) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 1098992666072973320) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18143888187405) (lf 138551351017539) (lf 18143888187405) (lf 18143888187405)) (node (lf 680003) (lf 138551351017568) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 107758515421244) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 936830091722522644) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 111055640952868) (lf 4630814725)) (node (lf 127005338443943) (lf 783718697226534936) (lf 127005338443943) (lf 127005338443943)) (node (lf 62128917192721) (lf 120952655151112) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896979) (lf 1062970471157170268) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154239499) (lf 107214061027363) (lf 134148203708464) (lf 3154239499)) (node (lf 91277957943850287122169894) (lf 1080949679992864796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134423) (lf 945837291984273428) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259417144) (lf 990885382684229640) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 117108525670533) (lf 927848736896958504) (lf 1099008059235991612) (lf 117108525670533)) (node (lf 12953526455) (lf 864793395250806838) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695248) (lf 882810541734133802) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105567) (lf 666609717644263436) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 113262784675918) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 138553095848026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742763) (lf 909834883244310596) (lf 7315742763) (lf 7315742763)) (node (lf 3490079) (lf 990873288056373268) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 945870276460675108) (lf 11208417415)) (node (lf 22542605918217) (lf 1572888) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222074355730) (lf 860280996711710732) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867109) (lf 828739301008310280) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1187857) (lf 981891930814890000) (lf 990907372917112880) (lf 1187857)) (node (lf 1369155862660497448) (lf 102265856147496) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 104575551798932480008470554) (lf 6375735332) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 101159096745992) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 107214061436974) (lf 990900776652734534) (lf 14429905047)) (node (lf 94905178124557991190806554) (lf 927847088837476410) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876131) (lf 115461539381296) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 990868890009862156) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 138549404860512) (lf 1319067) (lf 1319067)) (node (lf 7047094341) (lf 1135024762163822678) (lf 7047094341) (lf 7047094341)) (node (lf 1639371844329750628) (lf 1099000917779185732) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309867) (lf 7748515297854340235284) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033287691) (lf 3285391) (lf 9002812839971183280166) (lf 5033287691)) (node (lf 57728185999369) (lf 1135023662652096536) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135158341) (lf 990868890009985036) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114405) (lf 882786895388639240) (lf 16712114405) (lf 16712114405))) (node (node (lf 114359947894926) (lf 1335320) (lf 9002956961756329164850) (lf 114359947894926)) (node (lf 8929061901273685835922) (lf 7822347321140702724136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555817045) (lf 120959097602084) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889492541) (lf 990899676335603720) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6107389979) (lf 927848738104918074) (lf 8707809073069113884752) (lf 6107389979)) (node (lf 516155) (lf 1572960) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 909832140035276850) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 8117504218126684389388) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 864783497095872528) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 105012755791880) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449927727) (lf 1098987173548294214) (lf 7449927727) (lf 7449927727)) (node (lf 3359035) (lf 8117513229723985657876) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3277117) (lf 8707854076080038838292) (lf 155655)) (node (lf 10805813393) (lf 864786795630805008) (lf 10805813393) (lf 10805813393)) (node (lf 43435743043599) (lf 81370235961352) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 990902975072010314) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3539313) (lf 9002893904764476096550) (lf 11476770955)) (node (lf 12349415590) (lf 864783497901178908) (lf 12349415590) (lf 12349415590)) (node (lf 64327672045589) (lf 76972794044428) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 990873288056143880) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3422724115) (lf 117660831105048) (lf 882806689014251576) (lf 3422724115)) (node (lf 12349489300) (lf 1134999473396383784) (lf 12349489300) (lf 12349489300)) (node (lf 68725718605853) (lf 14966128676) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 990900775847247880) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 1116999922454822970) (lf 1098992666073170000) (lf 12550627475)) (node (lf 1564855) (lf 1117005970171428942) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 97863514972210) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 8707809035685718540300) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3293515) (lf 115454224236580) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9664462864) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 108858027065352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 990907373118521426) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86321394720907) (lf 3441021) (lf 9002947950159027896362) (lf 86321394720907)) (node (lf 1392780) (lf 1080969474155085852) (lf 1392780) (lf 1392780)) (node (lf 134705007206597) (lf 882810540257738772) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 129749620129800) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496403) (lf 1080971123422527516) (lf 1062963868517138492) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 1135012670891589678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553297944732) (lf 1004418176765280294) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609204256988) (lf 1062970465587003400) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51131384569877) (lf 1597536) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 13825212494) (lf 1613893) (lf 1613893)) (node (lf 8121032807) (lf 120952453587004) (lf 8121032807) (lf 8121032807)) (node (lf 3375385) (lf 7231871355800711905300) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3359067) (lf 891820483057057828) (lf 1105927)) (node (lf 127005875364007) (lf 1080956277062172696) (lf 127005875364007) (lf 127005875364007)) (node (lf 131955422773392) (lf 129755190755336) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846332147) (lf 129755190755432) (lf 16846332147) (lf 16846332147))) (node (node (lf 81605370723237347941498886) (lf 107212047581200) (lf 990899676335603760) (lf 81605370723237347941498886)) (node (lf 131403384971431) (lf 864786797241417768) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798001593970114710) (lf 105013293416468) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 107756703318024) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677910035) (lf 1080971124227833896) (lf 8117477227315245695044) (lf 1677910035)) (node (lf 12953526441) (lf 1080969475899916342) (lf 12953526441) (lf 12953526441)) (node (lf 843877) (lf 1098983323848310826) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 909804095509135372) (lf 2056383) (lf 2056383))) (node (node (lf 990878240020267148) (lf 117660831187030) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575865442498) (lf 138554572243056) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726091) (lf 1004418178778546244) (lf 15906726091) (lf 15906726091)) (node (lf 3260709) (lf 9002812830075578630164) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1677795335) (lf 3539297) (lf 990907372917112868) (lf 1677795335)) (node (lf 57728185999399) (lf 136352327729176) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 105012756185100) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087124272316500) (lf 936825693675814920) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 44531361882121) (lf 1116999919636250640) (lf 1062970465587003440) (lf 44531361882121)) (node (lf 63225878470707) (lf 105564391342120) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 107758515421220) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 107756703416328) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 105565330628662) (lf 8117513259410799607882) (lf 31337759285257)) (node (lf 855786745484361882) (lf 1135012671696896058) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925315) (lf 12818645040) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 882782497342455820) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 702640708586242064) (lf 1269911) (lf 1269911)) (node (lf 58829979607051) (lf 1135039055815114848) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175177963) (lf 945864786217418822) (lf 16175177963) (lf 16175177963)) (node (lf 3162419) (lf 891794097059708948) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 9003074038853966594068) (lf 1138821)) (node (lf 303139) (lf 100065222246416) (lf 303139) (lf 303139)) (node (lf 131405666967755) (lf 6375637000) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911023) (lf 122609103339594) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3309941) (lf 9002956955159259398182) (lf 13624369291)) (node (lf 58827831894059) (lf 6862972507520915324956) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443416787) (lf 105013292859412) (lf 16443416787) (lf 16443416787)) (node (lf 8121147479) (lf 91262015537160) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 136352529055768) (lf 936856480001851452) (lf 5570453523)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 860280998456541222) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 945866977925742600) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 1572931) (lf 9003002015344788996178) (lf 14698373275)) (node (lf 1153027620231119008) (lf 1117009268706312276) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 882806688410271800) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 9003001976861882023948) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 134148203610148) (lf 2483101701)) (node (lf 56628003266567) (lf 981863890047156240) (lf 56628003266567) (lf 56628003266567)) (node (lf 5436465169) (lf 122609103093768) (lf 5436465169) (lf 5436465169)) (node (lf 132507124990160) (lf 122609640210514) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9731940485) (lf 3383707) (lf 882806686598234160) (lf 9731940485)) (node (lf 1933452) (lf 116558702215196) (lf 1933452) (lf 1933452)) (node (lf 1761367) (lf 891794096455729172) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 91263491948552) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 878301994170105896) (lf 1062964968028782652) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 136351119769646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 91266445205542) (lf 794719) (lf 794719)) (node (lf 974959) (lf 1099008059235991560) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 16107724912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125357547602052) (lf 14227865684) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121098345) (lf 129755190755388) (lf 8121098345) (lf 8121098345)) (node (lf 3391773) (lf 8117333085738890510356) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 107759119400996) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 11677319192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618231379) (lf 134155384815624) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 134148204068959) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 936857579513495600) (lf 13892722831)) (node (lf 1071961176664227982) (lf 864791195287994408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644751572) (lf 1062930883168428052) (lf 16644751572) (lf 16644751572)) (node (lf 1153058410315284664) (lf 115454224236552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691175955) (lf 878304193596047406) (lf 990899677141106756) (lf 3691175955)) (node (lf 1116998273120780456) (lf 131953610063926) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942183) (lf 107764957872176) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 76972793561100) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 119859854442586) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 981897974907617358) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 107764958167108) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 936830091722719252) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2751668233) (lf 3309923) (lf 1062970465587003428) (lf 2751668233)) (node (lf 57727649128485) (lf 14362001432) (lf 57727649128485) (lf 57727649128485)) (node (lf 8929188018558074372242) (lf 1004410478438940684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114419) (lf 1062926485121237000) (lf 16712114419) (lf 16712114419))) (node (node (lf 82209907429036952849072140) (lf 107214061027352) (lf 1099008059235991600) (lf 82209907429036952849072140)) (node (lf 12550856883) (lf 113260972589096) (lf 12550856883) (lf 12550856883)) (node (lf 138003407790235) (lf 122608834625572) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 120952453562376) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 963877534855512118) (lf 8707854105766852788298) (lf 10330428900450345598984)) (node (lf 9224227823600260169882) (lf 9298113878533520130106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 134153237332016) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1157563659344281792) (lf 1098955282677465100) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1237135) (lf 6198808649475800924176) (lf 1237135) (lf 1237135)) (node (lf 12175328519691862294538) (lf 122606687084582) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 990900776048754758) (lf 16980517101) (lf 16980517101)) (node (lf 3309875) (lf 8707773011286746021908) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 936839987327189028) (lf 1138823)) (node (lf 1368227) (lf 954868683783176208) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 12818186248) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 945870277333106768) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559947) (lf 3424633) (lf 1062940778773151782) (lf 15944059559947)) (node (lf 10994736881380117200906) (lf 100066027552796) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121510330785941) (lf 860280997248581652) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 101158828146696) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 936857579513495612) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7822257252446690033710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492372788973043740) (lf 860288695038050342) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 945870276460675080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537051025429) (lf 131954483134576) (lf 9003074078436385194076) (lf 33537051025429)) (node (lf 565315) (lf 119859653115994) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 101162049855544) (lf 7047274535) (lf 7047274535)) (node (lf 3440913) (lf 81367887282196) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 990893079265738788) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 981870486713761816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7584096337) (lf 122609640030216) (lf 7584096337) (lf 7584096337)) (node (lf 1990771) (lf 120959097700444) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 3506559) (lf 120952453562416) (lf 1171471)) (node (lf 25841409253391) (lf 131951865233436) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 1004413777510744084) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515496) (lf 1062940778772611080) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117108525670547) (lf 11275624488) (lf 1098999263142838332) (lf 117108525670547)) (node (lf 66524279136281) (lf 1116988373153349678) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 105014769352746) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 7453151215494289850380) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 16913031292) (lf 88521223348365) (lf 88521223348365)) (node (lf 5839118407) (lf 14362083414) (lf 5839118407) (lf 5839118407)) (node (lf 108807751488355205487820840) (lf 891820484734795844) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 909808493555744788) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79187223900077411688054791) (lf 3342685) (lf 945866977925742628) (lf 79187223900077411688054791)) (node (lf 1384489) (lf 1080963973643681816) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 105012755988492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9224480056519836713138) (lf 76968229961736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 945870276460675120) (lf 13892706439)) (node (lf 62125695688721) (lf 8855256902879259574312) (lf 62125695688721) (lf 62125695688721)) (node (lf 1794139) (lf 122606686879780) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 134148203610120) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 11678277678) (lf 8117504250012521594950) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 1080963973644025910) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 111057050353712) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 747674510937079820) (lf 8658067577) (lf 8658067577))) (node (node (lf 778263) (lf 131952334995552) (lf 778263) (lf 778263)) (node (lf 7047094343) (lf 981901273442500692) (lf 7047094343) (lf 7047094343)) (node (lf 68727060930661) (lf 1062957271447494724) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162411) (lf 1062930883168141332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2885787659) (lf 3244397) (lf 1099008059235991588) (lf 2885787659)) (node (lf 31339370061833) (lf 16643981336) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995625029) (lf 909804096918732812) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 81367081844744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 87970662170764) (lf 12885450776) (lf 9002920932959310135346) (lf 87970662170764)) (node (lf 16308986035) (lf 131952670539816) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029609626) (lf 114355585286180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084797) (lf 891820483057057800) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107144219) (lf 1116999922186387510) (lf 9003074068540780544074) (lf 6107144219)) (node (lf 1423205656064114716) (lf 14228652116) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7047258181) (lf 882803389875388466) (lf 7047258181) (lf 7047258181)) (node (lf 3227907) (lf 891789699013197836) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 9150287701274697891856) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 122608834625599) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 122608834904134) (lf 7584211023) (lf 7584211023)) (node (lf 3506487) (lf 936830093333495828) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 101158828245028) (lf 1335435)) (node (lf 1315106069458231330) (lf 1135012668878323728) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8781650092566125297862) (lf 107764957872136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 114356189388880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1206973497100812292) (lf 3219847) (lf 882798992432857130) (lf 1206973497100812292)) (node (lf 12550758539) (lf 12886179868) (lf 12550758539) (lf 12550758539)) (node (lf 14832803989) (lf 1004400583371014164) (lf 14832803989) (lf 14832803989)) (node (lf 16712130775) (lf 111055640756232) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 963877533110681628) (lf 1098989367538040892) (lf 14161240211)) (node (lf 135802102669491) (lf 954868685796442158) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053717661) (lf 882796792805621798) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606975724) (lf 990907372917112840) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537319477269) (lf 13826023502) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 1117024661869101168) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 108864469516348) (lf 16577781959) (lf 16577781959)) (node (lf 3227925) (lf 945837291111481364) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 114354578489380) (lf 10000375941)) (node (lf 100616656707719) (lf 819747494782369816) (lf 100616656707719) (lf 100616656707719)) (node (lf 132505178595473) (lf 122610311200776) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986896947) (lf 1062970465587028060) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301723147) (lf 107214597963811) (lf 891820483057057840) (lf 5301723147)) (node (lf 91277957943850287122169870) (lf 1116978477548699676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577650887) (lf 1004418175557320724) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710125199416) (lf 93465468026888) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14295474325) (lf 963877533915988008) (lf 7674737355146901635140) (lf 14295474325)) (node (lf 12416639145) (lf 102266795671606) (lf 12416639145) (lf 12416639145)) (node (lf 12986944728738600452128) (lf 909832139498405930) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105535) (lf 8707529812508821061644) (lf 2105535) (lf 2105535))) (node (node (lf 720662262378037388) (lf 1080977171206242382) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127008023109831) (lf 16107044960) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960491) (lf 1004413780731969604) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 81370840170516) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 990906273405468708) (lf 13355901063)) (node (lf 57727112241189) (lf 113262583201816) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 765688908842614796) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 76969840574472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 89619862126608) (lf 115455700910128) (lf 9346855575561)) (node (lf 1369155862660497424) (lf 12886278184) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 104576584825608357357961242) (lf 105015306240036) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 882806686598234120) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 1080971124630487086) (lf 1098987168515031110) (lf 963870385950048390)) (node (lf 102816351084699) (lf 954868686601748538) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 115455096930352) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 1098955282677366796) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 138551552344160) (lf 1319063) (lf 1319063)) (node (lf 5436383241) (lf 1080983764853325914) (lf 5436383241) (lf 5436383241)) (node (lf 1639378441600868458) (lf 909835989198389318) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359023) (lf 8117450179329202356244) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885902347) (lf 3441009) (lf 828753597881057318) (lf 2885902347)) (node (lf 89464347826477860678582280) (lf 119853210615832) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 46734814781461) (lf 990896930777956364) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 891794094777597960) (lf 16712114389) (lf 16712114389))) (node (node (lf 114359947894924) (lf 548888) (lf 9003001997752602951730) (lf 114359947894924)) (node (lf 12416606357) (lf 8855364989270316662824) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057755) (lf 120952655151140) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 107759119400968) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 963877535123947578) (lf 9002956978249003581520) (lf 10537361555)) (node (lf 516151) (lf 16107700336) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 936846585403932722) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 936825695286984716) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 92368640737296) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 76972189384712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 1099000917913403462) (lf 7449731119) (lf 7449731119)) (node (lf 3391803) (lf 945837292588253204) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p28584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe61d183f887ef0e8c1fb44218a76108220fc53b083d109629d842486530e1c194432d870e0cb2197c387065d11ae1d2846a86df0e141b74369870a0da21b3c38506cd094e10b8252849f085c1274255842e0952239c3a508e511b61d2846c849b085c12643cd87420f32263c539098d0c9e1c3832686570e1c19542fd84360bf2151c21905450f2e1d083ca878f0e841e343c987420f221fdc3a307f50ff61d183fc88e30e94238438d87060e321c5c383071513e629b84f889eb14dc27a44f38a6e13ca27bc53709ed46ae1d191aa879f0e841e75259874a4962942c209246d47b61c391ec8763010c1d852838c0e18ca914c10705d648a4098528181fa0164128527f82d649f642f87a991321ea23eac8990fa949ee3fb884390ca210a3fac8990fe9421e303862c9f4f3e9c843527984120e4293bc7a3111d49d62d086ce876716241d943cf80c2168c1e7527384361b9436f82fc81a303540688026a10b158c00d82509ebb3ef485b81a31eb93ea6371851d0e4111be1d2846e9f4f3e9c7d4848921093e9e240847d1f4d49c60ba81aca4df07fc43381ad0f6b202c3da526d8dca0da22a2c52f0a8949ae30186010add49a642f88979132225a933c52f03fe142c2a04a5394a6290419b8ace94a70ce419a8a52a4cb02c40e35263a4c649940d381a91ca9499674381a31cd5498e73d8e5f034a3bba237c65508dd497e92f8a66a4c3060405581bea11f1d942f7871ea10f3eb4847847f210d42068668fc308fe438a237c12108dd3eae4a4890f00d2239a7aacfab1eaa068c840436b870a0daa92fcaeb06662d2292ec11708e1496e29c84cea4b314dc29c846aa4af16842ce8752a4ab0a641b442eb842a0baa929c2d7164949461d2811708dd493e372836a871f1d9c1c7524d874a11ba925c7632436454c2b785c30e3d492605c82c086db0e141b65247870a1b941b65245840e02c407d42cf87120b3a921c38304120e2a920c21300ee0a4291fc2cb247b183c305856ea477084c03b8296a4731d64384477f873617043bf91af8426020414b4efd8afa0ea240ac85910291f7e0848039090247848ec812e8f4721643d147d98672199a3d2c8090f491f4678f8f2908fa3bf23ccc55f0ac21bc2349c5570ab21bc215fc5a3235d053e21e82050ec214bc2fc838101720d4442d8861115e220c3db87df115a1e6444082bf058203bc07886230c4a0a342cb804b00ee00ac2de8573052e1f743ec885911261df443587d10016154c11b814f0d26076c39a81730da20db215fc5f907020b5c05c82bea46f1d9c1c852358a5e1d8421e8542a467082c1c84727816202ac3938059004d48c62bd802f23e148be2bd87010bc148b62bf85bd042601dc112829524571f5c3e0522981fe1e728a9d21b0ec61d4a3f3c081052903fe44e87e681f303fc0f080f8940f0b545035051a0a2160c2bf9152a0a341442bd9052a44f15bc33685f2901f0484239431786fe0c5a3c3c787101d489618d91aea44702241fc5221830a06041fc521f915e1f7a90ec85d0f5f22943d7521b8dc21b7c2b752198416485e06680fca0f3409483c825d1d99094610b8250a42b02241fd51af842e46ba1c9c3830725484e0bb84e0a42317e416a8624884714ec06c8422a41f02241fe520d819a03e2431c86510c5482e36e817d06b148261c286ed0c021d4a1d7c043075d481e06681c9841603da0e3c1c703ba07228fbc55323ee1782902c489020e04c2901c3331681088e2bc8222913f1f0c3c3c89f0f0d480643b87c4a3ff20ec45787a6a3fb09d411051fb8dfe17828fcc26f044147de43a889d10d147d637f84870cd108961078035044947ce2dd85dca3e3083c1124877912621da8f7c7010cd147b6355815d06552086410889d101947ae30a8444a3d3208444e87c0a3cf008400783aea3cb160401d84890751478e2408109026147862c18224a3bf07fc0ed85410f6e22bc42d51dd873a18e4084845aa3b704c48ecc7c70f4321f43d051d78de617a433186370add47560d280a4a3a7053434791d182de473e35e91cd8f56219444d51cb83c2077c16787490659472630382cea38f0dfc0a5869106321af48e1c7f3115e225231ac6e309e9178e1d191c28bbf178c2a485de8c5f18bc39d8634a38b16ec2f051c38ba602441fd519f8dda0da2439c113022207da211c61108450b361c482cc906b14ec30884268e4f06c40db80ab03ee044441a47258e4a1cdc3934835842e02d401381b1036e467a413c53b0845206e42c881a9033227441047738ee620621d8c39f07611f5e44e87d68ef71dec41a47758eea21ca3f6c77b0fd91fa61cf84a307591f3e3e7889f0fd11dfe1f6877f0fb912ae2f08821113a21d21d8c58b09560ec2164c38905911dfe3bf8826a3831d7435c51bf873e0ec23e6c89d0f9946f61cf83aea3771fac8dcc8930fb146de43091b591061e620abc15702b6009a8d9c15902aa009a1c8c383072146c6371818509e946be030825291431ff445788a0a35b077c0f381c4a35706040c283fca3531cf439d83a10746109a8d3c2170036158c12a4221841e08828d2d1a50c36185c85c51a5a176187c89c51a3a34610b621b842d174d468e5df84391451468602c919f80ba07da8cec0410765466e8cd919d005600bc798519da33639cc01a8e54a33700b401980391cad) (ReplayFast.packedGroup 6 0x15129a2c04b046d4cde3089336a68701ac0b7534182de1eae3d587f6a67f143455c533d82aa0c9a947d28b251e1c22599c0bb01722cca948c75b25214cee06882cea6730e941d184f2a66f036416752e583aa03c2416d2e510594cd60f48826a65b0d0c1c987390e764cb23d9c7b3100522ae0ba86d9115606ba909c04b0b2e484a999c2d900d24a32998c29b05994cbe1be87fd0f060d640a282e3065513de0f484f6a65b08e416781ef06594a7e06c929ea65701041d95329a51e4a2a993c1e901f94c9621480f88c6317bc318530b83fe04a49859266a647063c1b55321907e217a758cf1b1d42097c758531f825206aa98ec84910b94bbe9788299072207740f092eea6371d0c96053199076216c2a253178eda48ca1adc17506b506060bf8181004d4c56113828886b70dc41ad5313829605ba91bc20b246d4c462d9806d252d4c3e0bf813703854c362a2930ba4fa05c2984c7390e821c8a983c79110f54c163518752a607193c3a9530184124bfe3b68390a5fb174415152fb8ee24be63e091f0a5ef0a6496081e9248d4bd60fe92f30d2f0dc434b52f38a1a1d6c2a152f185321cdc39d836d03d24b02452c861110246d442d921f05b202e42fc9211114a09a4078414f85ae053a977d2c125db1d0c1b652eb82ea0d6e36c835aa5d31db4319481f903e2182973c86b25cb20fc25b52e380d603c2970c20500d64b7e2a2927d02dd4b7602083aca5b7089c14247978f521e5a96cc175035e1ebc42e853ea5af1f2c40b52d5a36e1512969c0af01f14b468d9832ca59f031420552cd8dde13e2965c5ed0add4b2605780a9004d4b1e34c8153096d1a5e36c817506fa14343ad81ff0a5e216c42e87fd0f5e21f41ad8359035a06bc3858709239601dc2de863b020e177443a87d701fe1ef414a82eb0d2e17f443452c5807e02d2961c0cd25830a6416648ab8e161ed63da88aaa57f05f427052bd851a0aaa95dc0cd24894a469488542a57316241d552b7830a13da204c5f708114ad62d183cca56705dc28392b18dae1382957d2010bc14a8e9518622a55b063c37784f6a55704a40d652a9819a0b32953c0cd25414a9637184f6a5471514442c86311091e6e3cd80f0a543181c166529f8c220b3294ec5ff05814a6e1469299812a1754155529781e21e6c31252958ef6204a949c6d709bd4a46385928f90fa2172946d1b701e1497e134902aa4ab21f4385524990d2216a91fc78310b5489e1048392a4271df43dc488783b621b23cdc79b110d48163028424911b1b5c44651fb8c0a18ca8fcc75b23eb143494551e188fa3ed28efc8030eb61434431928aa3af181c16551d5900a219a8e5c7090af61c2a0a7c385029d471e2f891d68e4f00fc3934efd8b0e489a503c52f23bd22de1c4923e8a831d7c2a048b580664752459c57b23e922c62c191ee915f15ec8fd48ad866e471a3bfc0810efd22961c0924891470e2492a489d94a6497a44cc2d9140d1f7e10787de91270e5c77e47e78b821f9a446c5312425220e0f191ca90cb00e48f048598b0647c2111c20f0445213601d9204901715e48fc42e9842a0ba210ec20f04390a4e1098292852f084c14b429584260a521f8c39b07e1150e297854286330dfc18c4237842208da119c211046508d610882348463084411842c187020b021f6c39b07d90c561bf831485870e0416142bd87020af210fc20f043d0a46109829085db085417643a9872e0ea222cc39d08b10ef61cc83bc88ab0e7422a445d873a117222bc39d08ad137629884dc89c314c427044098a6a10223c9c80b0f25201640588048ff3202c3fc479b90161e6a0edc86503b51ece43287b29013219442647ab90ca1eaa005c80900151f9640487e48f9720243e5479190121e423f8c8090fe11df642c877c8f1f21643c7483790b220da3c0c8830f0122064418880905f220c417481f9106207a41fc899107d207644c881c90fb22944514849914a21223ffc8a50ffd21a645788688f0722bc3c14847915e211a41dc8af107520ae457882a8ffb22bc3fe47f3915e1fca438c87d1119215643e8854900f21f440347fb90fa1fea429c89310a5208e44988228fc3224c3f0478b91261e2a3dec89d0f79031e44e80c68ee322743b84831913a20c239ac8b50e6921be458873490db22dc39a486b91661cd2434c8ad0e69154e43685528f7f21ac2a947bd90d2154a3ddc8710aa51ee6437855283b71ef40ed47b78f76076a3c9c7bf03b51e163dc81da8f071edc0ed40c78f26031a02bc78300ad1e063c2805680171e04005477d8efa002a3bcc77900151dde3bb800a8ee31dc4005435d86fa0d721abc37d06ad0d661be835886b70df41ad44df8a62137a25ac533096912de29984b6881714d420543eb87360faa1f7c39b07dd0fa61cd83e888b70e7422d528b8a5e150229ec52f0a7914fe297853e87670e7c1d9526d870a49b231ac5370c690e3e1c1838ea33b0e7c8ce524f870a493a92ec3a524b948962d19224a46b081491a51af8b8246ba910c3a32441488e1d19222901f1954407520f8746483a8f2c39723c94a262bf8224a4170df49055215874648521d7c39f075d47261c491c8a50f01048de519f870a467a8d8c51d23611fa602187e885970e2416542d187120b42213c53b084d13c629b84f0875b0e7c1d643ab873e0eaa1ffc3a307fd)) (q (ReplayFast.packedGroup 6 0x343e25c83cc8fef01e43fb4cd58cf61352649c40d0bc5316e0de814297e3138c9074b8f80f2028a4cec58b0755198e31b82ec856b20541d440bd9a36335469685790cc600e48f887c90f1e04941c281e303d60e241c180bd1a260ad462d81bf03462a741a98d0f133a172415180730145267615782b5817a344c66a8d2d0af2198c01c91f10f8a21dc1c28389056a0d4c68782a5010e0a8c6988d110b724eda15ac663017a344c15a8d3319aa34b42bc803923e21f1c40387c101fe4f341c2838305da0dcc32181a71a4a34a424a8b5f0252296205ec2b51a6634b466a838507060c049e48d171a4a09cc5c780bd13392e3e66a8d2d056a34cc1808d1704e6198c09281e303d60e0c62d81bf03460a1c54340bd856a34cc66a8d2d0af2198c01c91f10f921e8c9e680bd026211fc23d8d1d094e34a205ec2b51a66335469685790cc600e48f887c9034e0dc469480bd08fe3474253c58b094d0ad666a8d2d0af2198c01c91f10f8e21c43e487a30f8220c49e6812517e20e141bd838707120e0c32c93c3061a0c2c19882e3279234948f1848108b2068c0cb819f0cd222c462d83711a622cf458982a52692343c15a8d108cc70a1433147f78f921e3c051466399261fdc1828d3327860bfc6898d1b19aa34b42bc838507120e0c5c793a5043e4eec56d87c90f8e0d4c3c788711a1e198c2e482a506e20a8c62d8073006a028a9d2cd2d274a33525c7c38707061abc1a747f7870e0e0c68b87f70d5e0a0c44e4b43870e0e241c18b0d066e29323fbc7f719aa34b468b8273070a0e0c4cec28315b51fde4ce83031a26345c66a8d2d04e615e410f8d1b0f861dd43a8873f07060d4c68782190fee19ec337867d050624d46888b4315d216dc31685e70b1e15ba5a1c6150c324e4c69847f799aa34b468b827307061fda4ceccd51a5a345c139873f0e9a0e0c69986cf0d6a1fde1418aea817b1e8c9e68cd50072083c5f8838506f60e1c1c48383025e04c40fd87f717222d7c58f8b43132619ec0ba814b171e02f49b347f78f46335401c93cd026204bc0fd820f17e20e141bd838707120e0c33f8683174626745b38b4b164e4d9c0ba814b017b1fdc0ed80c1017a1df2253c4a723394f0e31d93c31a254f3608481071a4a4f2468953cb8c7600e48f887c101fe041c17587c710e212043ef86690cce1d5c45653c9870a0e1c9e3c1210caa0bf29e2c5c70be54f0e1c283870c6e18e417e81211a494f0604a92bca77f21dc2ed53bd8f16027a9ddcd311a361d1c39f8383277634ca3ecc63b020e4ef417587ef01fe1e8c44487d9025d4ef61998335025e49dc33353bb8e3e1c0457653b98ae64ede30c85dca76b16f491d478b8f161f129d5d3ab0441476609791d904454ece01c812f23b208829d8c4b924a14ebe321810f08b14eb68f893ab8cce4ea643887c6a74f18ec33353a584de344293dd27b096d4e8e21f9204a7430df436c8868a73f086410b82caa73b1da431653038ca64c0a9cdc6d90e154cc601380d126614e6601c821ca72f162c9435395859a0b3c14e823d0add4e4e2e485f2a7231ce43a4862ca71f1a3c0a684b6913f227c110538d831e1bbc27a528f8eb64a3a9c5c20300d610e498640c98192032c013536b82ea1b641ac52078eb613fc2a14bab83fa216c4308783236a06540764b73840a10e42a24a838d32054c18c47b3841603343d98bab0599200628681ae896b053434784b48f67082c9ba9207246e0334146936926de089c98b87b301624bbc1c8838b0eaa0cf49b58be517ce2af45b98a8310022d5a9b5cbc126d62ad45b48b4d14e620061b892eb26ce1fd4400536b950a4dac58353898ffe21ba9b5c5b126d54e163e587ba96a743441ea90c88f674e140ff819304164dd45a99207051a025491b92ef26ae1ecc53c538785c6196418547b38f66296a9c2c20b26ea2d4c90380b114694e0e8758f2b04da41ca9c0c20b07154df6138902aa6eb0d243b5839296a74dd45a99207051a025405892ef26fa2ae29bfc49102854df699f820316da1ece0ba83710f6522ae1b888aa8f671ecc975537584164dd41c54e979d2e4df481c826d21614df613d8275203d3a5e7618ee504de3a5a9bad37516a61d6c101820b019a4dbc113828d067a4dfc9be820b019a4dbc16392c0a6ff080c9b387f710c615142149218a6fb4df459f8371152d4dee42f8861112e22049bd86bca6fb2a5c3ad850d2516216c3fe92eb167d4dee3978620a6eb02c49034b53a6ea2d4a9bcc54526ef4d9c3fcc7f910cd4dd6105875507212d4e10580cd26de089c5a99373867a0e2a9b8d1b3004e0bc4195536f859e2eae39d839096a74da4066820b07221cec167936f057e4d3c3b592ff246e2f245a98bab08622f1a9b7c20b07221dac91b842916a62f229b6c48f098d2d4e101854510be1fd49b38b52a6d722b45ac536984160d1c1c5535d866e4d729b3c33702961a4418c53658b6a22b29b1c15d098d28ee27f8a3aa6c3080c0b7535f8d1e1ae29aec14b26a5046e08f811b03ed4d6e2d983e4a6b3117c269535794f2143451a5355884e11029a9c75f25bf080c96f53518e6e18ca989c06b26254d3e30880d908494afe36e92be8f671ecc0d7534d817607f421992f3269746dc077534982a61a640ed87f7062d4d1e06a8245059d4b5610292d501e148fe297814d247e) (ReplayFast.packedGroup 6 0x18e41cb80bd0422222443887d71062116422d84af09ae154c9078cf11c561f9a2a9c0bd042216e42af8553079a16646754261a79233e423e86390aca35cc66c8e4d1a1209845a18669111220c422d84d7241e33c404085c123dd2d0e9e48cf908fa15946b98cd905f215ac05e8cdb0566338c3818cfd168602046789349070a0e241c18b13163e0dc428d8a90968702f41598397043608441c2838907062c4c1b88a91037a02ac0598c8f004e00ec09880470fcb1dc43ce42619c9a34249e4800927ca323c17f8ce10aca35cc66c8cf908fa18e413086671686336a130c8910fca222401f8d7319b202f43a381eb23de17046788089269213d40de80b501ba336c1308d42a3df1f5c6b98cd9017a38ac14a4e4d8aca35cc66c85bd279233e423e863919c6222e3808669111621dc9174e2b8566336a6c9c2b31a99312e3e6823497fb0ad467285771a050ad661282b48b6f004400e80b4856b2ff42db8cc7056a47bc2db93c9189611fc7154c4b817a00f46254bf382024f9a15ad1ef17fa16dc5f982b4913720548f242b5998e00f49e4889b1b2611fc15a489b807a4f241808bfb1c56393444d822097e702f412c8c9b017a09645f98d6f0602352a5f9c0bd04b200f49e491f11aba2fcc44d51ef8b6e373a7d4c2591a9d226e31c848102120e7405e821106f61f043e487c710621e8c438845908b6478c09786670cd21a3c0a686d70a0e05dc0fd87570d7a474c44d804b1012076c3b8807d09c138c6240863923dd30ce1da842497fb16dc05e830327b215942ac82ff17fa31ac6c6803f04b6087c3e087c50fae1f846b98d3d017a30cc06e8d4f1a870acc16d4c339a9e35cc69e80bd04221cfc15982a90fce38c46dd8615269202242f98fa901692ff617f80bd007a2ff444887cb0442096412d8d4a97fb321417f93d90aca18dc08a8303279200fc6198bfd1ae6393433493cb1a761c0c9ef8d42a79736ac31b86690e064f2c6ca8b43817a0acc5a153cb807e4f7c6b04e3185660b726b9c38507124f0a5fed3c906060454619803d017a2ff4625c25b056930ce01f8475186611d401f847d0906316c7124c339c6a11dc62d8e4297fb0bfc9ec863705c635cc33382ff27920b8c6b9847d1b2516de9e480bd04be16dc01e8bfd06064f6431b82ff04461f1c43883e11866312c9e5847d0ccd301635a866697fb16dc5fe83e118092ff62db803d017a097c11187c9102a479471883e117f938c601e80bd04be088c3e288770f9220549e4838507124fe460a808714a60a8c2dc8e3108fe0ea2718ce31276e357260ac3e118294fe605e825f07c2312c18080bd044e0e241c18283182e0acc56345b7817a097c10f8c1f0f821f3463580bd0b2e097c02582350b6e37545298d3d18830acc6a74a53870a0e242e493c28b6f02f412f85970f861dd43e3887114a631042db4a53817a089c1c3838327f2376c180828714a636329fcd3c91b861ad431c8d8d05fe366c653848111614fde26c83eea7eb087c9f9d2010bb931d662e8df918e94fc630c85b6a7df0b5c52653ed8c9249329f5c4a1237d36663828d329ae736641818d72a7d3159415153e782120e141c393c905fa192c71a53e5820e042466f93c919f14f8e3578666a7c300f415ac221056a1f229efc1bd093e050a9eec2af054e17241514c25984a15e42bb8ce4984b373c2c28d029083157c2f9482f905e21020f8d3db112102f605e81f118494f6e3e5821ea7b30e141c393d7822a0bf29ead1cd02d54f462e39214a79b161c38d8686a797312c35a8c1c9be70e141c38389049a093c00c93d4988318646a74c25984a373c6f98c40a787021c1514df3a7860f546f94db580ee027a612cdb5183e4f0c1e98c249b6b4f0c1ed83e11b6937f62af82549bf30e141c48ddf8ba602441514399805e088a0f8c0bd278607c42b8858b0b120e241c38555049e095c12a83850aae005c151855900320bf41cc800d075a4f2c1ed8ceb1bfa37e424d93cd005e37b41fe86ff1a66377a9e5cd031c9a361424684a31c564f2c66343999896311c6128c41181a305460d85bd07321654107863b0f7a1f0410f4de7801a46f20f8c0bd03e20e1c1c483af250e46f41d5800d005211d4246849b049a31046028bfd181a30cc61d8257044604240d291da995b0b5c58e4a2394462d42638c011237d30ae2af83fa83e307c405e93c3070a1d440f9838707120ebc94391bd0756003400780110052123424d93cd049a095412b855f0ac20a8c1fe82fd27a2109c6158cad03c607ac0e08ded1bce31c426c8ab2995b0edc1ed8ba51c56136471b41f183e20eaa511c337170107c605e93c303e207cc0f1874d091a131c537928700d603dc5114c7198e232b40d28deca7ab158417e53d3821218e422c51eb8b0608828ecc535018a076a6bec10723b134fe20080dd23d532ce41b87c8985732cc6ef8d3f185633c46be8399042601dc0268107279e4e629e8cc8518a231c46318c7517fa315c62e8399042a041c026808104464f3e3be87c8a79b1d1c0f5848d093613d29e1c38707124eee2d1806104a94e9601c816723b14d262e3920e9a6715fc8f89201238934c600b80b49a5b00f42c28d298752205c692c7cb23e1347602184a90759346e3e087c90f8a20643c7887707da027c21a85dc9a2f131c2654d1389721332688c6f30a55))) (q (q (ReplayFast.packedGroup 6 0x1352647c615089517762dd8b1b18fe34fc2ee4c7f80f2027a633c4d518361da43a94c6387c63fea62ec521030a14aa628c5210a5631060c284f89837135434f84cc982b09d41cc4bed87b63fa25a1c6ff0a212c6e03c85bb07d92c5e71881a3111e1e8c8f14ac58636094a547c5972689222e1f191888fdb083c41c87eb8f9621923e7c8390f871e9409747758d021c7a37ec6ab26c51be62ab8555081a0f2c331c01707f512ae03c85bb09560fb231fc035005e39822a4c29f03160d9a15ac10f05da0ad48f8437b80720d4c08382970fb61f5c3f687c105da152c8f84377a52a0ea2149c259044101fe2a9829300fe161401e84751a510a4e03f855304c231ac6ba80bd194e0ddc08380391b360dec8f885490a9615fc6ea8a531a7a0d4c9cc82ed04521fac8dc829286f7366c6ba8ca7020e00e423a87c90f4604c40d38dc9093a0c2a1bbc0bd1f52041c01c83771bb6366c10e810708ea1f043e480ff0f460bac0988643034e370c24a8dc886ef160c31d822105d60ad607f87c084670ad43e082210a96151c17587cf04650ad63e680ff05690dd600e82a285cf4abc110422b821e08aa15cc585007a47c2115c64308b501fe2a9826100fe366c633803d0b0a08ac3e4881505ce36bc44982e71b5e00f42c28ca304561f1443b847f091236946d98649057234ec6b985b90aae2d0c18342b9994612246d9847f1b4a19241738daf007a161411587c510ee1f043eb80bd042216f42f086f3060e1b2c3438557057236846c987e685d3476443642e7807a161411587c114a634ec3e687d7017a08446d5825f0b2e353415987e7046a368402a80890b8e367c1fd840d07ba368a15cc47f090a36945f88da8845702f411082591a9901fe2a9826103c607ac15c8c6b18c631440df803d0b0a041c8f887c10f8e1f143e580ff100e21dc183830b05ce0bb431b807f19161b2c2c393cd0d0e31fc37981a706ed01fe07f810705da18dc2a882e90fae0e5c5f680bd04220e141c4807f18ba31d48e285dd0de61b2c34385570546321403985af0ee208ac58d42e7820e0e5c1c3838907060d4c62e837515220b9c54a437586a631d462e8107072e0e1c1c48383034e0dc463f91c519161c6c5a58b2705cf0b9c116c0bd04220e141c4822d04561eec3b885b9067701cc15142b98aa6098444582b886270c4419d42b9994e00e46ba8bf5017a0c1c1858a8f0cc637542bf91f10f821f1c3e187d701fe1dd403f8d3d1ae6155c2b28d4f0d0e09643578dcf0b2e4fc203fc807020e02f41bd83530b7a0dd417682e905260a5c37e86f90c7e0c4c15c82b700fe21b458b81db03f63052331ca530b0e34f41a98d4f020e02f41c2838904b20acc9cc8ac50f820d2c07f86630d0d2a3e65380bd070a078c0f583890de6306c6ea8a530e3634f46e481c306a6069c6208a8e983700e42bf91f10f8e1f14403887706ea34f46b985b91a9e176c5f9c6191b9d0dd61a9837491170c1c185888b1b0a0f8460d488b807a16148f887c510ee1f0407f87d71a5a2fcc4458c9714a635cc66685b919364edc663488b86a6222c14982910aa2311e00482ec9117222c05e4c1586a6201c1b94bf3807a16148f887c7100e2fcc1a98b1702520dca5f9c03d0b0a47c43e2887717e635cc2dc85570aca2d0c5298e4707c2311a5a1c5e10de62d0a5f9cc151a892d0e365868691170acc64d47ef807a34a22a9c26119ca315c5a18ce319c2337c2a98c8f060a34342c0863b17e61fbc66c8a531ae634242dc888a96df21c443c47ef99c20c146868bf30b0200fc6718747070a1cfc1a987ef0202043c67c8d4326fe06f409f872116dd350e1c283830e0633f424b8b5e8fdf0d4c31d82ed0fde1fac07f8837237222246a14bf3807e11d45f94d438cd21c043818d0919fa46bc678934909ae138c22d8cf88aa7338466f81e303d60494185855303861b2c67547f185da1fc43dd4ceb893a13522a9cce10aa611d462dc6cb09a92c5e1c2838314b1154e0838ce3017a0e141c4855319b20d4c62d864319f2336c1598b17151e12540d38cfc98b7338c083855319b20d4c01d82ed0fe2316a2a9ca531ae634242dc857d0aa5316e6718817017a0e141c48383112634245298cd919b60d4c6a1407b842201ec027800a97fb045c0a14b4399be02f41888b4297e711f42418cf919fa045c62d4b43870e0e0c5a048ab89b2116a44dc167147d0ad6119854f05d509869e482b517fa339462b8cf904c234341818c8f19c62fcc23f889b19b222ac66d80bd070a0e241c182b316262c7c54883710d062c9a455cc8f19c6226c66c81e303d6070c05e83890706336c159849d163d154e01d83850706154a44dc03b070a0e0c5298d731a1216e42a9c3a9102e20443d28877026217840d3837119fa12745af4261856a2ff462b93c919f2339413093d9191e154c66c8a5319c63424718889b111d154e15a93c919f218e45fe8c5719ca11f413093d9191e0e141c382fd020200642a986690cce1d5c01d80bd0e8e07ac1c48383168633ac684934909ae13d422d84fb10721e94098812f03f622ac66d8d4385662c4a675c2b5279233e45fe8c5719ca09849ec8c8f070a0e1c17e81010032154c7188ce2968733e423e86390aa619a43a381eb09f22d0c379803b0f421dec098845b0326141c2938cfc9687204c8f2455388fa) (ReplayFast.packedGroup 6 0xfa2540c48d0a6e14e453ec46d24b229be2ac8c7094db1b2c92d48a78b124a1a447c1e503da14dc0df85228f871624259c49b075512c63e1881687ff14dc29d80910ba60ffa227c6951c95101e3798526880b12cc2588407080a221a095c70d1c5d015e29b8057089e1bcc29381930a4211d429c849f0936122c24e8ccb1ba638bc728803b0b02042431c812b0f46223c404d3e309a5113e227880900ae1d1439e8a790fbb127438f444f9012015c3ee87450e7a14dc2908a7114da113c71792590c921c7a061c5370a760fe41fb800f0aae46fa05fc0bf01861dc2404c80900ae14dc4538a810e3639443f4849f1ba61c3453d847d1c5d229e4048057093e1f743868a6d089e38ba404ca791996015c38d8e511012229c9958dd3091229b2453c4751ca2015c453849b1ba5229e29c8537007616048f2881710261e94438812f0cd20404084863708e638ba404cdad199607940f68c89037e068c51a405794de38ec29b88a700ae20240f281ed060a070a537ca6f1996394471d8537114e015c09f870d1b5a38bc381847914f929be71d8537114e015c0f281ed024a070a530c6af09a528ee29c85370e1528e629c85370a760f1c1e4855f002e0ffa453c7450e7a229c3904a37a4ee19a2454c13f0385202639e880911521d1439048af86560cb41798241848215ba454ce3b115229cc27f8a78915314dc53848099c7614dc40488a700af015c4548a7f0a1a2a02454c5010a0e2a12453c539106f1a0c41b48099c761cf429c81e503da0e4c0e1813f101220de33d84ce901314dc5308a6309fe29a23f5c70b09591f7629c8a6e8f6f1e042a141f58c5a07d40f28589250e03da3cfc761087a48d43c0c8850c491dde1e483c7001a15548de470d8a7214dc38647358c924962386c11708d91c2e1d2880e8d2b14dc29d86418b8e0fda2fec75b0e190eee377818f06d90ee61b88a5882a3190436c82ec821b018495a40c18a5e142432f854124d21ae202bca37147628e2028cce31a7e015c02880431ce6042431c84750052003c0868e9f07fa135c22d88390f4a0302086c0431ce611d401481508183478c0d2879e80a3015c69f8ce30182043402885830c7211d4014800f251234ec3e087c90f8a069440c88310f1e21dc22d84d707fa126c78885dd1a363c62028c029018234fc2c18ce308ea043466c820f0c720e7443287df0f821f243e388310f4621c422d845923c619a43338531029a06740ca81a50eae1b5c347870b114e22a441f8809096e138403c877d00a2076c24d8c3886ab015411a410d818234fc2c180570c72338c23a80430052003c8f887c11062116c26b83fd1d021364086422f9a4a20e2060cd3f19c6010c08485830c7211d401491f10f8e21c433480c10e060432060c043021239ea02bcd3f19c6010c01485b900ae03040848e731d0221643e0881906b2043624d8e868183338c69f80570c7211d40218029001a03047398e81041e160c03c92f90abe16e41ce88310f7a1dc422c84af077633e2060cd3f19c6030411783550fd60d542c180c1045e015c2dc863908ea00a41ce88390f7611640868595077621943e0877100f23c4a086c00d0abe12bc1e6805708ea00a47818d9302190d5602b85b90c723a7c1aa883310461e7c1acc07927ed0d5623a845b09b21e7a117c20f04263a9c2e48e908183015c23a80290182083c11740c18af616e431c839d06aa03043de43558052015c23a87c110ca08be74f81519b261e7a060c02900ae157c31c8475001a0e744188459095e0f34060877107763c0c694810d89363c1a060c07907723c0a02bc5b90c7211d40218029001a0e742e385d306aa0b8c0868e731d4e3a44084857b042601dc58b87dd24760a5406080570f79030643a87b680af0e74418877108b611640a880c1045e0eec90587ff00ad04361aa82e30052010c23a85d30b8e16e431c839d041e160c34a91f1021204343e087c7180e300c7458e750fae1ef443888b1245a48ec33486670bfa1b643ab868d10de1ffc1ac435580860d5434a810f021239e234ac4750b06003401486390b8e174c8f887c710e2199c33487570f8a21dc10785b9073a1f043de88310abe116c22c8531095e1b5c1e68777115e1a5424d8ebc8d2b1a541078077245a1dc41c085fd02a2030411783bb0f021cd23bbcec11e1601dc1dd877086ab0034014804308ea174c2e385b90c72303c7398c0b1d4e3a4474a81090af6084c03b8d9f06aa1f7414a877710ee1ede457879f89363a8a3bbc1090c720e74419879f0f7e1ddc22c91e302a2030411783bb033a1eda3eec55f0b720e743ee91b9106e1df43df8459095e0eec6a14d9f85da46ec9da4d43879a3a7269fc02900863a340848ea919c611d469f8f2f1a8634ea69fcd3f1e2a3aa40218e8d0212338c23a8029001e171c1fe84d71b3e20c422d854b19b23bd26cfcce300863a3408480290f3a11d46a181309a7f010c7468ce308ea00a469f8d9380f204240d284d902621e7440c883107de36162a8845a9a87069469fc49b1e51346e03c85bb1a351e3609887a10f19343668681308f6f1e043db4d3ba3b64a22694c4810c7204240d284d923c6343622d88310f3933e61e68e7e99c7328c1d54ce18346478a66fc6e309e133660d191db23e133362e383fa998f174c1fe4ca3808216241574c978696)) (q (ReplayFast.packedGroup 6 0xbc13a8579274a1efc1e78d7d044205843e080ff10621cd23dfca8104ea11cc9d283010f7d203e91591ae87330e6466b8aac873314e429b83a5101e0f3c51b839908ea1224236925914de22121ccca8104ea0e643e388710c7615e46384a37981607d2442c5390a762ac2427c58b23391cd632182eb08b22a0c34c927a88e7042408384730e9619541e744738a7214dc080810908e61d2a385c5b50ccd169e24086668a8f2c0c2158afe879f14e429d884e82a316542cb85a7162e2a040a8888503e905462ca859702a22ab42d38b17079e164c2c885470a9e14e42968537005a1c2c8fe87c10f921f1c41887a310e21cd451b874a8e6b04242408459025e116c3338669029a1acc36b92e68b53069c381807a82a3169c58b8151094229b22d3c5950b2e16a42d38475091211fc55687350e95169e0a885950b2e169c55686cb1471169e2d4803b0b4e1c2a1e7c5390a762fdc1e78bee8b5316542cb815103ea1c2c60583ff007a1d2c556847d0b4f151c2a785a70b524eaa5dad3a90441213e6bd83cf1a291d2e29c853b1a4e0f3c6f541518e7a14e43a5884f02a12a0629c853b18520f3c60947bf8a7214ec6c883cf1a311c2e29c853b1961132e10982b30fcd0ffe3658539094a132a0fac04700ae31540fa8cd1176a229c65541f5808e315429b853b193e3264669870b07fe015c6488579041e2a040238c5507361efc43b8bb5195621340fa8cc519761bfc30b85d89933011c62a8057176a32fc2c58caa87ff16ec2de8cb707fe326265fcbb5195601049f54c9fa44632da385c5390a6e18e431d8cbf0e16327a67ac1bd0a6e127c2914cd7891e1cd234ac4950e69198637f8660808f011c34a804707fe2fe604a82aa901700d44054047808e2fe424f812a9997206458d4cb18b2e1654652ccd7079e33ba64ac49b111d2fe65fc8046988b14e429d8de707912fe60f281ed012a06fc02b8c0917f20f846554bf98a6e29f624d8522808f015c0238cc5196e29f46558bb587c23022540c5390a76165c2ca8c95079e32c253ec5390a6e14ec5408cbf09b21ddc6588bb5076e2e923bbc5390a761dda51bc48d14f9011e0238885894604aa023ca37110a015c6058047072e15dc01b8bf9188a381470a84770c720ea44068ca50f7a083c67a4ca58a7214ec2cb85951a460f3c6f14c4580ae15dc65283e11889329601b847706b220841d44c45981630da5fcca37110a011c02b8c0b17f20f8461b4bf9910a311470a8a37008e015c2a880370aee11dc5fc4c45946e2214023803700ae15dc23b83a9101a20c439e85390e9608ac6228d8b09a60bfc3674c89886602ec96a4c458aa2221451b804708ee00dc02b857717f333e41d44047808e36fa58bc5390a76165c2ca8ab19a420f3c6dc40479bba302c6e3847900ae1cf43a58a390d9e011c6dc83db1845011e6058dc700f214e429d83cf079234840238211184600ac55882ff1af12ac61cd822b021e1de2556c5390a7634d41e78dfe946f28dc6058e28946f221409580571c8a28dc2518dcd0aea11d468d4a398a72134a51bc037094637321d9c0430765248669583cf1be12216490812a8a0b14dc2828a368c4722143114a378a162ee2490c057094a331465b8079192200d411287c90f1e028c0d48ca4844b15e4112422b89b208aa02bc057109f04ac29c867f09a5030e29b853b244501ee31c8a3723c5015e03d8dd300ae213471d812b091a38bc0fa8e210a6e14ec9118e0f09b2030a426c04109360ecc58b41f58e9e1cf429d844303ea1102061c5370a762e942158bb880af01ec6e980571c1e030c24d8e3b191207940f684a3199607040d285390a762ab45588a39076e37da02bcc89188a00ac03d8dd3089e394402b81e503da14dc1cd8079109a38ec095848d094638bc66581c10c72136408481a51242116c03387798ef61de2426c07b1ba614e424d84cc889f11d4095c539099901ee728807b08ea04aa03dc07b007a341a0a8c6cf09a501ee72885810752204c438807b0c72199c728807b02a2049422683a70d5e496c22784ac9097080c40bc75f25161c3693486bc889f18e42c083a9102621c440b87a50a6e478c203c6690333064c20341519ca201ec31c81990b020ea440988711996113c357866902a2350c71d444f9ca201ec31c81990b020ea440988710cc2054466586f31c7614dc24f852082a3136437f844f1c1d01ee0cc8e510b020ea44098871101a03fc40b805717f214e429685371c5e0e944078d8900f6302c665407b8c761e942c08397109a041c334866703f605dc0a882ed05d6141c26f83710296212c42787f5100a1e4c9b3807b25d5066672885810752204c43888170f4a203407f839700ae2fe429c85371a4a38bc1d2880f1b12085431d870d1c76302c665884d020e199c0fd819905d6367c28686689b3f14e429685370a762f6c5e78153096a02fc41f87848e1b39444098871102e1e942c08d9f0de6122c29c8537074a203c6c4870d0a4a332c0c9884c9b3f394429c8537074a203c6c48d938c7619a26a1c49f24b534fe0a682030eb649fc9454d259a4a3942694c33923a534962c08d1b875218e467cc81310e231c629c8808987316ec419877b1046204c1f780011125302e248870c9807012c3b8412b891211f40958cca962f1d1439e85370e3e1482542c5bb09b2) (ReplayFast.packedGroup 6 0x195a9e6c205086615129e5c14b0d224c4a991c2f726450566195832902b209429dfc1ef01f903ee0f780faa6fb1d7c9be41ad8a1e06b29dbc5670c254ed693e928a8183080c06053b185de0daa9d5c21704360ca2934d2690d7539e60fd928b10be21743d487af1cf205aa9d4c7430e761c7a455c60d11554e9617b836aa49f060c92753a38e861d2423086750cad4e5601f8142a7130e941d084c6a6ff086c1d286550add4cb61a1932d0472220a9bed31523714de61a3838ca6d70bcc195527f840604a493f9266a0ab41541ea904e8e53118426a46bf8432085c6cf46bb8d7e1ca435d426b84d609dc74b4b1f963e2c9a9b1d30d0c5d4bae27c81e7098d30a60a58c28905b080c0a592ea8f6b0314384c153105906b638487b503592c7e592865f163d29ae2158a6aa6534ca49cd482d876e1a64416533189a64cc426a535f84de096475a53598212113a9a8cde705094d2e24684c6a68b1d246f3825500ba131a998c45f0df9406e13d826304da406a6f1caad1bc60a126e1c34b1b854c6628e92b6a6274f5435c530d8c0a110a97cc75f0a894bce198838ca5d749fc29f52e782ba0cba970c4f9091614aa2fec1fb0eae143499485fca5ab052c3d4889702de09ec05052b580d24d72937d26f0a8549ee11c8282a4ef080c1008a00a4b348749454f739cce3dfc1f08f72a47f10dc8a1523b886e3642916c75b0a124a2a915c2ef061520b6416840aa417081c54051ffa3fe05ba903c33f061936461018d90a3fb08e419f8282a39b05348e651dba3b609ec1378ea0a3df052c64f51dba0c209b478d51d9973e29945cc91cf8ebe46e28e6c3b70d1e12da8dcc20326f146de3b08544a363052c0b5519d86321e9a8acc2e306153bde2d78ef6a2931104556504787c20f6c82350499d4241241f09060a28716bc6c8513f807a0ea2310cb9b0c422d127d4c691066e1af26c8c7611b221512796c6850b193c4e08e81f69e1b1d8421b92de9e174d6426a4f098922131a2ccc59907793c1e0c7818708e13c160b791cd0d713c0e0ae832c9def1d744564ec1807a0882625cc4b0f813aa621c875f1d213a569df87c49d2308142a291b701d90d562cc835486331fcc18c4e8f888203e26dac0351b6a1e2c1104775a3d20fba0b8c7430e761dd20b6c171039605b273cc1cf035939d61ad86d9271139ce1e580d50591394671780610c22304a292c4f90a49393625784d29c971354269848b098d391e19c8a649c77126c1d64e318696134a717c06104a138ae74782651d4937de02e8df69c431a448e78d189c2b3c3479683d31e01383e02f84c1079938163af82030a8937fe0a592de9bef0c841294deb89364b726f3c4131bc701841e54dd3891a1bf26e1c73b0e9219f43674db9897a07da40fc81f0a8936be3af870c9b5b07bc07b4da984160e4a36ec6dd24911c363868544814b11d429240a18d221af2000c0a5000202826d1d2690a8936860c1836a8c431d74310487f88261102310c6910c421af444b887e9b3f03341644d9190c2220431047e58fca04c26c5c1dd03d203da6c4c207037d361620792149afb18ec08382ec9af704c400480a29a87081c07b42eb820e0baa562c5590aaa0c6c5628d3b80320bf2393c2170e4d01ee240807a9a6b15fc9fa42b58c860ad2695c0351a75349e9cf93309a4b48f49ca4d2384064c32690c74326a1346e101923e980b15d460245a988f616a2330c57b0cc1336601a8cd881831d5c060480183fe200268cc2012625345621c92e0920f07fc4834885840a2212683c035044133e601c82208e6b11ec39a4ce18066338266bc03707511506297854099a71d7c4564cd18eda0e4a57fc15915fd29b63558a6c909b129c4264a8f84d22a3a31fc03d0c7d33161b8936a997f12449d84cbb83fe4bca432c20f10c932de06793a28fdf14dc8d8474ba14a0acc84544858b0a12143f7427989021d2a135ce9704d609e47524cb180ee16f414a4ca589c60ff2189c25b0625324628d8c90993f1a4418b4c99810e020c1664c9188be3152638c01d002203d40dd80b498ab061427a4c2980de0ccc9b049458b6a16bc4a241c183ce077c0e04c138b360f2a605c05b03ed28865108a27085e2e9a510c439085628825fbcbf7087210dc5144bf7944e10ec5df4aff847e0cb2558c27704fa4df2556cbf7155a2bfc1ed8ab0955b2fdc5568ef907ae3bfa5fbcc0b15fe2fdc5584c0b955a3bda5fbcaff07c644fa5f7c3410696093a558cab122912bfe1ef8afe962f165c11a4aff87c20f548ac4ab187c60f648a14aad955a3c6c1e98f04955b0f741e88f08913f227c0384a83817a097412c8c16950314ec06781f694df085c1d085a3243529b62479362920f14049454905920a241c2b74a3990a620ca51bc5d3012214741fe48ab8c1215ba442c2d7017210f49a5923489d7023c27583fc90371cec3a1871c901307fc0d647e7840a10cc90340bf817602fc3c4809e8f7f1d7c9af474b807201ea175c63b05d512d63af8203263212d239ac109115511ce16c80f0889f00e48ed822086b313646c2835887ff083c432922b0fcd0f3e40d87c887330e6429c853b19490e6609583990e960f3c5568639150200bc13a85790a7211d411087c710e220221e7ca8104ea0f3c0fa844f0e7a079425283ff07260a2c57043cf889e11cc1cc874b1502)))) (q (q (q (ReplayFast.packedGroup 6 0x17b493c82fb13224bac30186010e8615bc6d0859891eb0bec15742c385f60b0c95585ef055d1666153942928210b0e39d93790585102e0b0878285872df417d92ab170216644ca86050c2a0b0c5348a5f1466296447b88f508664bd2161d41517021d7c17d92ab0b32265420582c292a30a34153440ba5561854a0a840b0c0a17d44a88953867e0a2a4a8c3810ebe14bc4a88a9d152a2a8436c869124924f324a8ca1110b625445a48b5d08662e1a4a8c96712ca1a5c59e440b952225444a9942116250b0e29786050c0618042fa874917122d9c5558b27017610cc9e6837d02ea346c42d8b95243e20ac3c1840b028a052c1da8b4b098e0cfc8f68f0326fe089c2f682c2932b181430186010e86500c15782a70bda0864a159159132a2d142b7869126460bdc1b5817314c62e741bf87430bea08040a58b21172e2e149ef853105d150ae5998a5d170e2d02a01c33f28054cbe997885aa853005ca035427893e1352a12c13f038d508e2ac9404a5571cec9bc92aaa8431a5c50852ab8b3232b66568b7ea3eb143c9554a118eae47d24f8c9f106e228425a4c7f30ffa4d9c159835a914322841ad4b0d8ce60c2a506cb0d141910be3a1873b0ce61c843a4932305ee2d2432b42fb885e181430182fb0c4e17b46f142fb85f64d8c217535185160c84142442fa6a21cec17d842f24f2494aa0fc1fb13e150162e185f2a5f3081497c4b3388662dd2217c28b067e10bc30282fb088647645998284885f10bc39d9378885f10bc14551b98b86450e2f8856e885f0bec9f7842f012a0cc47488598970f1d7c96d91b8903f207c013442f85162e1c19f9351016602ac39d93791336266417d8a1d0c0a17d4221842f23b2450ca028284a6a30bec9a853898e864e242f7817124d550760908470961b2c345a3536da6da0aa2a0bc8690dea1adaa01c7430e924f9e17793e706d54ffe5d082d7164d2e1e17d8a2a8b330bec50a405580aa1662599c605042e5014a0b9402961b0b5c5864709840a1d7c21c870c885f2ccc384842f170d4ede1e080629d231d7c03584391a2a0754748525394324edc5cc4a1d943a494c5cf53ef94ca4fbc4f553b785ae2c829b6c0870169007e009801f01694d4669894068c3f187c6694d31801a34c29a2c135037d4ca64d3842b133d4bae10c82a6a57b1d0c3a492ea94d729ac53951d98bda18ba8acc7571739450e0ab93fe9e13147c26a4b9b8a1a4ca25c9c5870be5207e3a8874f02323c4a049c29f01250b0e95e82c287cb207c1f24b6187422e4a552caa516c20dc45ce4b498e36148c24b830a8ce31d0c39d85190c431a0c39042fb8e7648cc26a935105f603e431384291b5a170c2ea85f50e924edc1458285019e104c113940d26da3c24198833f0c4245645a442fba6a22e6c9df82fb0c0a17b41428217280a500a17dd3510e860a945cd932706da4efc2e193b7050a134c26a9143042e18342e185f10e520e841e088ab27d60bec33892c8a28717cc2ac858709aa0a141458749280e0cfc00c806105fa3c241854b9ba6a20a9405480b10b8617543a887430e9e17d4214862701e603d49db860d08260a2c14284d309aa0cc410b8227268a117c1d2811b097a4b240fb823f03220da41718b490c4318845cd4b49969247645a34b49a82a46dc8a1885f14ce1fd45a4831582960c52a0dd1270c3244925c9c3a31726506606784208ce31d0c3a484650ce1505e02e93eaa82b07fc1018a32a8272bfc9b854118b9a0a8aa07ca8108814ff63a1873b27fa0aa40b8871f043219cca03801b1155503610380b101ed502e2cd83c69b5b077c6d6540997422a9c1b88b62a7fb4edc2e682a8a6a31d2426984d527fa02a49a88609019e5024a0593bf0842131c22f83fca81750249a8860d27fa02a405884d509a61d4407a9345097a123c231845f09222a040c882a906be0c2a9a2c6fd268a0a12a04d35109a60f04a03c28505160cfc9f55351a7fa4d449db84410abe155c6f1d2871bc550160308c128e531d2439453fd89aa134c9a8874901f24ff415585cd276e033c209940501ee077c9b684c7091a1632a02c0f90e92033c20980f703be1ca62638729074a22aa9c4c673211d4d469a8938885f7086c2b782fb2591500e9ff84d2a77f077c9df53ff8e92131c39483a524d54d4605480af09a64d44142828b042e500c10b84d306421bf41d293fea807469c0ab93fea6a318bc3019350a803298c0fd8aa4a7134ff407c874909a6500407b81df27124ff4301935127ff135426987490e524db49ff84c6a803135426986030c0a1d240f793f50e524db426383a527ff12342c6926aa7fb086415553b78c2616741424621973216bc3104b938ac64eda384cb93170e1c245a453eb8ea21d0c3a7873b27d54fee2e583faa2bb3c948ae83d5229d4fe629384aca7ef021404181f6a7eb016c1e553f18b6a2ba29f5d25704a94c9e0ee9326a7cf079c1954f099e12134a9b6d36d09a54f965be842b16e94f8e00e81428dbb4dfc185446188c2134a34cc6990db939e6094850f0eb639e207dc1df01f52286450939a8ce319c432b46dd8a5e1b7448352598a0205dc50348018a1a4964400537d868e4df29efc6d90dae2d849918b968e531ca42634da185ee36824b4c6730cad23e647c833712d14f6610d832e9bcf166c6f3532b81f24cac55653d588ce) (ReplayFast.packedGroup 6 0x2a7491e4ae5885a2efa4ccc5111023214c408496583160db243fc87f17323e9243fc47d09123e7a3a5c1a50262002404e454795ca2e1484040fb95de151a065c0cb01f60abc31380f8890b033407b442f9d66405413a825d212103ee3a1873b090a032c3a1873b0e9225a439080fb167a03e46d6887f1c9503ee4b2842f01f60d0483f84410c2224d436e40fb8e861cec4b487210be2170c91b80cb12ca13543a583a10b36394443f920d01f524d62ce824e8e530a641b64613968e0ccc53240fb81f6184a311c7610c451b767158998885f032c21782ae8c3b03e46c58dad281d10be2178b3d0be2032c07c8dad25d621fc3948440885f032c15789650be248dc06587510e9e1d2407c8d8b1b5a4bac1538429088221fc54086110c1a103c0fc82070e5219ec1a0861d085e492c1cf893516a518763a1873b0cf61c842e185d50bea0a8c736800f0dba1464264861c8e531ca426940fb81f61d24306834f065e0bcc10d856e9ec712348df4f2b80de299275bced504ea40b2577caf508622bba75aceb5212e41cc12e8f2a9d6b3ad4753825f1d6d3ad613a8eb49cbb39741f08f629d8742c485783e11d8539b68418ae89cc7398c1e98e6ca14b0f841ea915ea11b4b5c15c4f23890611dc791508396922b9a759ceb31d46097c792507f819603e27abcf4f04ba3d5a83dc20b071d406e2418d2c9cb3396412f8e6c9e873d3c1348f42a02b41b413490189c57406c9af8e2aa02309141a74eab9d560d3a7ccc58120e93ad680e826920e51f6e43887da9d5f0c34755c31b0615096e755827304b63ad2755ceab1dc93ab613a825d20fd3aae12f8eac9b7312445fe4cd58be205c25f7cbef1cfa3a1423e8e8c97df2fbc244847f1e452fbe78084811df52e6623f906a96c300fc24b8bfc93332d8476989991d252d865b0925f20212d8613a825d20f52c8676982731d252b968408481091243124ccc27504be3aaa4cbc87112cf18e43344945928a3bc474c825f1d5d25164a2904304d240524a2c25d04ea420a338d04b1f32120482940cb81961d0c39d848592d21c7a065c5ef0b86259491b87430e76032c21480f301ea11046c28611082617c405780a901624a1c5a989350ce21c84339867b1156266410b8945126609ac80d8305090919c691b89650ce236e23a5c48b0e9519c65c486710e3613ec30889350c1a17542fa8967167a0d045f78331093e1324185821b103e22ac031842f028a187480d86990a7e217c3d4936112ab299416a8a4c8d332e6416a8b208c3b29045748ae715b62b8c5728a87159e364430e837d0d3124d649a899705aa25524b4c68319a9259e24f848b061a1d2e1a784cb8dfa134a065c5c312ca17c41529287019625a455640cb8be24a1c15280a9015e1d0c39d80cb0d061c843389349277e259491b86110c1a405c5b08e5112ce1abc24f830b04363b1c8ea8eb120921d2c2bc821f0f821f1c3eb8871238e429c84684cb22c91d2e82491631fee42948c3874b07fd3b1e7638ecd21b20f848614ec7a17e0f741f18ec6a17f3b4c1ef90c892cf18347288749217e086c4b383c109a542fe1848eff865e0d3a065c5c312ca0a94065932b12d3166c728910e8197259405780a901624c9c06581e1277e1d0c39d861116c242fc2108eff0c1a18442f885c30e362fc48d388ab12ce25a4179824f00c5469e011821b02860c2a85fc60d0be2170c3a1873b082e1b7477fccd50e411b7638d85231dfe13e40a186dc81974efc993875101fa2a040658c1326553bfe38d852309f2045c090830a9d934efc99380fd15024fd2242cea51e4a3bfc2428e8896a72d4c7698ec907a63b1a5a9cb5307b60f8485f510f9b3e184a882c7430e761c7c0b8867324d543464d2843713551ede3b087b6a02f182490794189d63405c758508ba20a3b841f09108a02f422c1348275202d422e830825d21152d9e5b38ef11dce0f747754b6796ce0f8c1f0910e96cf44541ef9124903f086c40f46558caa5072550c57f044115f62be905092cb2594303860115420abc05482a904320a8c9c49403234e0a124b2caa123c21afc4b2860b0c220abc90a80b10e861cec38f867b0d060e841d28b670e45378e340858c9b731d443a78749099a148c6f18db925792d769248b5d21920f448685249a186433c1e990d8a3c32a849fe51d596fe10dc5be51b983fe4b627bbc5011759378e0f384cd0a46139c2634b9d89aa4d2c2694b95866e4f2a5c4d41528011e068db85af0f01266e2d7862491f323e44cd480982ee14044044b878b06069413c49698e861d244b44aa195422e1c30386111d1d2d9e5b384ce970f2a84308860708822a84308860f0be2378a550c5ef15412e168f08fba96bb0f5c1ee90be95432d745504b67a57a148a550c5f10b86501c142805d047e2a842694b5d8e761d241a58b1296970f547bb4b498ec24a8a311c6230a7d1ec641f87b0968b07ec98f4b3d8e761d24589c67b0d9d22be19f93ab115d090619f93ab02ba3c0c9b582409543085c2ce93eb0c260184394446389aa118c2694a9d85320bdc9364a5f812a0a9a4f8c6d702ee141c26f499585320aa24b3c7430e92009c8dc867305f20c2c08b865692cb1d0c39d871f02e219cc91e48f7997647541ad48f5885218ba38ec9f1143d16662e5840f07ed0bee28c871c85871cec16192ab11ea)) (q (ReplayFast.packedGroup 6 0x1a1a1ebc99d07ad004e2c591bf002615ba512c60d077e10921ebc41707a30f441ee83d71b6d27761d185871a1d06260c48026883307a420c84f8916b0cdc710470b8e1614d4298843b174a033c512470b8a622eea120c52f04821bae2988bb887b307bc2634241a8421c2c12086eb0c0a0e941ec943121a2507a375c5330a5e10a4a07841e848328bca10870b07b214bc21494310dd60e841208827116a07a44ee86e309f109063858743188210a4a1089cd0c0a090423a8a7f8a56032c5fb4a2f848211d4266870b14fe10a41ec94210a5e1bac1d0942904825084214870b145e29fc3a18c4108ea344253fc42907b21c2c120942108ea14bc1d284cd0972119c20f94190c0a22ac46f843b13ad28be23a89cd1a2613de20f84210e8613da4e6c4f109e61d0c99a4731831e4b32120c70b0a6a14cc29782410e6227345e68bcb17a2117c28c8cde939b50c42978baf099210a41ec870b0e62090429784d51e162734413841f03d20e8427988b50a3227724e6c7311e161354120870b0a5e1d0c278851917851cc63858ca30a6a14c4299852f08522f6c5e78bd70846132453f8be128661cc45808827058635a2120c70b19460f6429a85310a5e10a4a188c4d179e2f5c2648a7f17c250cc5808731084212e412047318a5e14c429a8bcf03c2033c517843b00d62f7c398833119a22e5a120c52f0a62273429a8bcf139e1cac2108827097e1d0c30488ab0482195c5aa82e31f52470c7174c4da84210a41ec870b286214bc626841f074250a64d288b4989b0f6438594310de6328c62685310e861814a14845f09e23834716849b27ea3744a028c391c91507e23388aa916b107c41384b9077e07a437384f88dd74af420f46e78dce1bac2b7470b99461c2ca158dd08e17328c1ec943b283e328c71c83d9189a14bc3858e2d091a2ebc8df848700863322385c52f283e328c71c83d9189a11e45d793f5094620e4539870b19921e4403588b4a87b160c23c870312cd50ee9438c8687a337d41e88dd0a86701bca195439819e1092a1bc4b9195d50d602191bea8670ce439854318a6614bc5db51d1811e0ff2398c731039a075c39591d0a85f1d2420b84c6a83f507ca0e542b99460f7c621541f989a507c23a942f27ea1dec409849f194650ac8f28cc8a85f138c6518e2ca83f3134651942b09c6507ca14542d819e4912a15cca307b212cc6e840238026008c0a153e3801e4f8aa14c52f175d508629a852f174d507e23e8e2ca83b14c42978bb8a81f12e45db53df8b8a171c2785389982a33fa687c5c70add33ee29a8531010217041f84ca387b20f741f18c210e1746f494383ab17fe0144a0343d9989a4f7c2c483d91c920f8c62443d98e1615641ec8e2d194628e471d8e3887b312341d68011188649341ec84b91be9309e1f4938916851c2e1f183d70aaa1c2ca0383ad001a309c6878c348e1715c465183ad19f638ec3855407891a30d2385c4750c724fd441c88310f96222451c870b0946330a385c0390e1533ee71d848d19fe28e467d54038032050aa00ccbf1c654ff63e592889c9f14d42988e4ea4bb125c92e4b438a6214bc5a153f58a6214cc31c8454a7bf4f7c1ef83dd18854f7e6e883e318411c2e3858222947314c4299863908f24f7c51c8454a7bf14c429786ff08f214429e6c4810fda4ee294ac5310a6611f431c8893252a11521f4c5350a6216ec1f453cb84e633e2727c07907d531367278c4c8a27069428953b98a6214cc0848456a75b0fac9c4c81910a10ece25183b29c9f0f8c727536b8ece0e321f7c5bb07dd0a4e2c28292a6431f2c60a52cba36e4c8425b51a18e0215ec2ed509f8bce4b2a694c20100d234a2663c091198d426e030936aa0ab1a7c3675047a342095275cd09b213e0f6c75c4e9d9d3a411c82a536b8b460f2a74ecea51d360f4c74e535f8b064eb28e9c20100d2474a9a5c0d504a54d1612991c88c9b19443268752a6871a8c3a98651098d412e23c904aa65711f483353238b1246f298fc49325714c660fd81fd13d9191632386450ea54c4609a813b01a14a76062929ca5b317bc31752d78d3a1a6c2b752cf8e3e450e2f49142a5570ed49a752a386960a2a92fc76b0692489a925c20126853c360378f0ca4930d241c651ef8bde421a8f0c761040a10f42a249fd93fa2ba22cfc59f0ea527f656382d713f9471e08682cf0c22502a8d3c47709064642168c21705a144468ba919509b246424cdc75d13353bb6888912d07c23bb28b2c64908d5458e2fc8868a2bf15849fa50c7a18e0f84768515983c207a40588d89268a04ec064510f80860eb2864c51f0e4943163a190bf8e6e18b23c0c75d086e1e02858d1a5216942be3b486328267161423f8109276504b6099800302590976107825d0096429e9e7821ca12f09b46d050918b764ee2841c1a503523eca840c5890be541fe5438aed06e22b6a80ac7610eb62e8234cc69915cd09e62c1827892cb0a7c4b24b61837a2d822bec5d50af93c0e3af91589d670804a0f4e6d8ece4de2728c6a526d538be19b91ee9c5717fc9674da18afe341a6c2c6e91b412ea6371931897331aac7814b858b4638ba2e5c5cb1b09101629a8404817f01d405f47f1842a1fc259ec43b262116762ce8e5095df104c6094ae58e360c32216cadf17020ce452e442b95ca10b42158ba8953b) (ReplayFast.packedGroup 6 0x4e6a8fdc61107420e8c06c8426a3cf079c0ef81c2a3870e841d18605084d107e302841ea1a3061499c483581b220d22f0c2ef0bc1420e2aa8561052105fe0bf8135038540e610481c28ff3080c50887f91c5d404e19e8ba48987130c1664f998e321c4c3a948a186e222827acc3410bc13cce2068ccc9e272c741698a149c8b19342384acb95962c0a714c2ef065d072e21f862e83171a440e540938316024a1f2c5b507c9388628681ff2521387627684ac9597280416b8aca8b87170c2e287529c13052c19b9360947b28f416b89e89be3077c0f7936e908315544204ddb85320a9a6ead23d0ade17241664dcf8b8617249544dc9a66e4fec6e44d9b942a366c56f4dcd83c21cec1664dc98bc60b2a33bc64908e119b633686770add36ee99b85e29b530b645704ca3a34a506a566cacd05ae280a591c7690481286e2b28ca29133226450d8b229b370b645bf4d8d83c20b3a50dc2d31435360e31d82ec9aeb12bc22c4d65a026099481c4d4f855e021c1544d3d832e04140984d138e721d243194d118bde0aa2687c71b172534360a691ff271d340606682ce99c7338c1d64827819e181421f8826903b10dc8db885f103a10dc9ad4ce58b5e4fc266ac6ab25cd329e271865499470a7445b4c838b9e13a41fe4c6b881a426a615ccc7253e0fe2045c08b08220fe237cc6f9081a46f4006800f18560f2a626c63926bd312e41c8458988f138c2384c4584720b3a61fc17506e206ba253c605078210920dfc1c3094e06fa60fc3b10461028e03c81a9014530362418cd697f714e49824bf9a6060bf25fac5590be52a7666a8a9c97e702541574be18b0a335a5efc10919b2152c6864bdb86fe052c3c94bcf817a30341318cda8cbb19742eb870697971a94179832e89c3150c98e84e097770d245d2434d8ed60d341c64bb58ed649225d2c76d07192d562198cba96331ba49d24b0b84164dd2580c76d1b511b6e49a863289bb137c26e86db07d92b1e114936494ff195437e49019322263401348fd920223f40134a258b8e0ff24eec741098d248656f8b1d05aa2dfa44ac5771f311ed601a91f10f16026a2b4c5690aba17ca3a7c5670ab617ca168c21905a11c361c381551e261786350832a864f0bc41934291a4d618b2118c5e104c235d46a782910e1a34f41188dd5070a1d4439f83891b9e18b430c8b1906a6366a2f0c29104622fe2148cce51a9e0a4463585e107120e146ef8dbb046237542dd8bf305c917866a780bd04b23392172c57f27e63682148c2311baa0e241c28ddf1b7616ec04a8d9b19ca01fc6a780bd04b208c46ea857f043e1f1443b8385070617843828dc9037a08ce54f837116b508c66a782310e1a0a946358d4f017a339412c8035043a1f243c7838507121c346ef8dbb00f2027c6a780e5183d08c66a780bd19ca09646cd8227070a0e241c182911a7a377c2e482a51b760a8c635839b00f208cc1188281158d08ce0f183890706329c93081a3152108c663580351a9e02f412c82ff1aea0b9410e82330f82001c3e6823085cb31ac01a8d4f017a096410e87c10f9a03fc172874f060a18ec6ed42e5817a00d4172825d183d1d3e05e82ed000e2c5c6e742919a9e02f46728259070a0e1c1c4828d054e0254130807f1aea0d4c58583111b1a0c146ed85830c76087c3e087d701fe311c148470d817a0acc69e43198bfe1ed20e5c75f0b6a0cd411480a10e1a22540e583188e17420c79981a71eb10fde5578bb30a1a2eba109c3f71a0101de10980770ee10fde29d83f70e16015c1f18c3e8e17110470e43f787ee1d3c6e680410e151d3e4e68c3e87ef30fc3a78e09144a14dc29d83f707f2155c8f3474f93ba39142c18c830e9e09b46b2474f80f20e6c4908035041e08843e087710e9e011a4eec9dd1be20f6c02b49dd93ba28964e68dcc93bb162c62249218a7214ec025804d124127361f080569093160c5da89668e9f04240838d83147638a2385c74f0e7a4c8c31646eb8212120431c845a8c8f16249e2462b98960882296c76d0c59130e5c280d92135107628681ff251d1066424883c87e70e243078752838b081c05881c4848349ac319418da2b249120c4c18d0311004e29a852f174e14bc214824100261ce439b873b083a50743638533176e13544d289a7091e106420d83f3077e1a142b7441d8026090420e86c709a9107633a82408833107c20c882688370f6421240138a5e004c120841b093a2eba20dc52f0dd650c4214841b139a12e427b441ba862130c0f4841b083a1d0425d84f489870fcca188013048214bc2148a250986191c4d283a3048214bc2b78685175d130e009852f175e50c4296842908be13d40f381eb285e1d4c25f842487af191c3248c5487a3063c377836a802750c41eb8429002647ec385401380260f5c20e84c308ea09044ce83d089871d042618418883b033c0f981ef0a5a10a43a9841d07420efc120852f0852269437385870c562fda20ec4c709da107a009c74907ae07bc20e84c7048219241d286090c1a11d400983d0882f0cc41c943d7a83a10a45128475048214b429783d7097212fc20b8827134a267453f8bf51ba219144ee862b1bae185c5df4a7f8a5a0f747168bfb08ee1d4c2748e38882f11d4a0e83d7097210a43a18605082e310453f89cc87af0904214842107ae1092517c55d0ada))) (q (q (ReplayFast.packedGroup 6 0x107627f89a2880b11d42528404882f1074947820311d510163ad83a107460e9420b8fcd1f9632847e88fd30a1a4914475933909e2080c0b981e703d21d043688743098e109c48f84051239105e32c839f082e076c4794905873e23ce7ef8d2d1f41105e3ad83a107460e94398933909e207740f387410e6e131c479837111d624a420b891e91e71d6c4c388f312fe105e347814d04064c4c20b81529203190c17648e987420e8c46ec441089623060678426914b0e04071895c876f0edc7154879937a47ec4ae4409817602e42044805806a3132104c4290411200e012801b0042005447e480183da1d4a115c03d0b0a0ddc11547e78b0a3b023d6c6a106510bb6087835305da46ec8d74795932e21e23a7c5330a621172189c6af062517de107803500f24bea2b5c20f0afe16ec9c291f08ab716149f044db829e10f445244b5805e15fc9f9822088e7032c954440992b247ec4cf42cb8e821c7a156c6830e4908261d083a3083d076e92289d51255054e012801b0042005448040e381c61ecc4c840e393221d3c0718153061e23548fd81db04124c0448e892b124a10cc3ad9291122623ac03483331bfd082618781db11aa47ec15682cb123a24ac4938759081208244894409a3f6247421a892526fa0d3449442cb91aa13ec92f814b04020dfc18791fb0036158c1d083a3074a490c93c89db06620d1c39c87370e76094c6208df1059e131c05b91d30a5e49242a1885b10c220ac3c191b50596251c95a89e085970b2c49e893f1282252420484db09690b2e100806908e50ab646a84fb23f623ac92f8903121a243c2fb924312160d1c47682d90595076e156928503b623aa156c7670036158c1c88e6d03c24d120edc8d509f647ec3b383911cda076a0a9c0e313221d3c46a84fb055a156c3b38153265a47ec19e901303b60e4a2add1fb07420e942ad86fd265a0cf4809856b124e251c4e4925f244e01a40a689e10eaa0ce44ec924925bd15ae8fd856b0f2a24744dc893d24be24ec4e147958ad60824921891284130804104456b8eaa1d64913892a84130b6405d85f71679076e1008209123a244c4928927017601a4924876103b6150a2adc20123f6245c4b689790412497c4bb875724860d1c49780690ab64bfc4ba455b817610d42fb82d90b624a5a156c2ad11e10b2e2d8879e855b038c47587e71321054e942891681c726443a788d509f623740a980e325de47ec1d083a5055a27144c4897913be02ec1be81750dfa404c21989cb13c61d8468d42ada3f60b2c1b882ad12da4cb4809893d138201a416c8ec4855b0b2c0ba837d03fa14d405d82ad12e623a499690130f06250c4ec879500d210d423942ad86e21b640fe84331c4232ec47b85d510ba0a343d782ad012a30fa165d2ef03fa47ec4be8963130602ec9969013086624c44c293331975076e16c928c81c7054c97788d503fa13ec8fd801b0ac60e8c1d2830f06fe052c16580e312fa260c29a80bb086632ec42d878302e605dc4c084f90e6e1d0c9bc839104a63632071c14b06fe07f427d91fb072a05d41b881db118226f43ad8a072516200434b80e101c6185422390b483b705d40a5837f03fa14d405d878303b61eb44018c3f06b602544a842cb83fa27144c489df0a6a02ec0ba843317b6219c91a8e0513c62eec4f2415391aa47ec0a980bb1205054e8fd82cb25de23540fe84fb02a6244447888f30db20dc40ba9013067a0e34485890d0e724cbc91a4153a3f60b2c977815302ea23ca165c5351205054e8fd815310ce240c4888b551215054e1bf830f25de07f42b5801b0ab6159c2b183a1074a20143c9814502a626bc129891111e624141ad84c7051a1d2416549af8ad6156c2b3856307420e9448284c70e724de24d0cf4304ea3d5a46ec9910ece47bc4c888dd0e9d23a61d083a5029605344b986fd138d237697788d509f647ec0fe80250036008400a83a1074a26bc4cf89a712f623f43b084310a6a02ec91a837d02ea346c43389a117b61bf44b548db90da1a4434788cf0dfa236a464c1dd072514f63af853c8fcf08249b9474f93221d3c96687e707420e9426547e7919e23a496688e70fce4a1448d88c911ba23843af92ff03c2231c8e4822726ee241a474c8cf259a239c3f388e111d24c0497f88c903f207844638a112392217c11387f526cd4b361a48ba50fcf47ec1cf83a108922ab23a7c9910e9e4a143f349dba59a276c3b089e0a59b1d743af89d8a3a7250c4ed89d91216271c2d891d28fcf1f9c4a5c34724851f9e98090d123f60e841d2927925de1d5439c876b259a24f44a3894b128224c44a189490a6a02ec2fb87e70dae0df40be820510b6218c43687830d1e0514263893ea59b111c4d782d9136a267c2d8843521b1498675a842f0e0a25121c7c209071d27464a389d113b213fc217474f9322008400a80b50e9d27564ea89dea49310cc21e89c09a53245c37e891e93ab14044ea493b8b6234a248dc3a3074a337a3a7c2af0baa47ec4cf891b0e9e26dc977897b134e1b641b884331c411d3e48d81fd0e9e24ec15791fb133e17542f789af134e0b6421a85f716911d3e924926125de47ec3a782ad136e267c48d897b134e0a3421988f68e9f1d3c948c76d26f1498615785ef135d492615786151cda1d3a922d2450a0e14344e75245924a13fc49151ff86e2) (ReplayFast.packedGroup 6 0x4160658d00802b00544da40e78eca17bc065862c80371d948f740158036393400a86f308ea0e841d284d30dfa039c2148803020a25ac702885f112e1fd43af839f07420e9419b86911f5238bc35c85ad07b60f8431d86692282222441893ae820b006c1d083a509a61bf4073880308524d744b540ed8b6a0cd438440e7802a4b64073839f07422ab2073c0150896032c474401b9c9a00544e3801b01ce0e8400a839f019604148a440e7a62e054a00dc90b07420e9437e8973066e052c07389cf11c2080400d87a71a31006e470801b0a6222943f9878301da327c0be82e3249e260a0a2c6050c5904161d083a3118103be444896681db249445288e102ee006c3c140eba4fa1502073c5191235038e10380b1090903160668c4481770bbc18340658b6610dc9084015802a269a010c5af1169006e05d80b910f1005640189b7002a14343ad81ff2516217443e87af018a00842b383a3074a006c07189a30e6225ec1518c3f253247fa012c37124e1006e0c9839f074a135c00d812527f1006e0bb850d0eb607fc945885d0f5e219c29783951012038c0a98371004a23144b089870036239c05c84db17b627848098976804b14343ad81ff251621743d7880906e2054c07186d710be1ea4012806501ce052c19b816a81cf07fc9458395117e25344b184db12ea2e94198938a80cb1d6c286817703fe4a2c42e87af01c6202436b8153004a06ac04c885b108e223403c837109be21f442f883f0f520e541d083a5061e1bf480980eb029a4e3c228845302d2039c03280e501be281c1c08733117a257c3cf86230efa19742ca85bb0f7103ae1ca88c312fe272426d8162804b1d6c945885f0f52009400d88e5174a404c19891b1119d00963ad928b10c614bc1d083a5003623341c085f911b5006e105875b2516217c3d483a1074a48cc39c838b06620cf40b58d3f028a052c263896e802b009400d8021002a23f44da8203136e1d6c062852f073e0e841d183a501d61e9c3d4883b10be3814945842909f612b409f8173248a1cc499c84f109ee24640f38741123a4e842638403271e247a075c9b7018a0e841d284cb01d60cc419b88f92486245a075c2030eb60e7c1d280ed095a13ec945885f112e03ac704896a81db049409f816b0296245a075c2030eb614bc1ca839f074a1fd407580ed12d6052c3488e2f1f524d9c0b586b9042a041c2ba82690b2e012c092802d23c612b43ce84fb0f9a03fc3de928b162e053c42d85fb274103b631e865b0d7103ae3fa8203073e0e841d280eb02d6052c48b813f1fba0f547f240eb84061d6c2978475072a0e7c1d28125005a12b427d928b10b6219c076810502621e7407f80ef01d605f40bd814f117e019c3b8414f8d2238bc6c186b881df0e541d183a50e62146c48c88b9122e05e4601936681db211c27d802d08ea0e8c1d2929301d61cc428d891902e6245c9d086bd1c5e2f6c9b382bb0b22041c0248269046a04c43d187d281d70e7c1d083a512e23ea41ed83e1228103164db80e3080a03b424e83a3074a03ac27881db02a60e941d184f108ea1d6c32c852f030603bc39c876d018a243c48488eb11de243436b890706e20e042fc885b10d21a3c348820911e103163b683a5074613c43ad852f04064a2c42d814f06e2065c4da82032516217c44b876d0e7203143df86bb0d721a4410485af12e908261d083a50dfa0cf49f3897e82c70e841d2894d0dfa256a062c73906620cdc0b180c5129e4f9c4a640c58e720e0450380b7018a46a44be93e712d9053e49489151246249c0b983810dae458a077c65903060e941d184f10eb603bc101928b10be225c0a7892902e64de435c83391225053e1d283a309e219640c180ef0eb6065c9199379029e0824465892d01720e045034209829e080c945885f0f5208244b088cd067201a40b742098702080c945885f112e19640a78a07016e02e406288e711b20ce435d91c30b6223920a7c125004200540b080b524c503be3ad890911d623bc48381ff03464de4919886111da231c8da80ee81d71d6c32c86d10e6e053c99c81db082e03ac48488eb11de241c0ff81a310c2054c8da9379246623b446380ef85a64d3444280b901de240c104890c81d7196436884170e6e1d6c29782032516216c42e886110fa46d438385d505d2068c0a9840912c24de491989491f56239c16980b901d510263ad865904064a2c42e887d0e0e175442f889708124bcc35c44098d1e1a449bc908524c20e841d2893f0dfa24ba174c7430da224a448a838102e621a42fc81530a5a249a0b9c3a1074a1a3c3488d28829f1d0c36887410eb614bc1d083a3074a05cc0f381e9098e109c0a7850d11d624a448a891f123a080c1c0814d0d1e0ba20a7c1dd0e6e1b4432c841702a6006c2b18393067a0d1c12a923325fe10bc4a488ed1196244c49682031422053c1b88930829f22ec1ca83a3074a1cc40a789d085d317fc1744183873e0e8c1d284170da21b5c36984f113a6248c48485fd024e444c88e912b1872116a076c405093a434420e80250036008400a88fd024a0e841d180ed085210240f48182881310a41d083a3038607840c1c421265103b609280ed2072054a076c75b04064a2c43091b510b604940e3809524ca14bc0b9818312f623541be8409081603b2202c475093a101409f90d1120a)) (q (ReplayFast.packedGroup 6 0x193602393428c8b011c9fb4563808e193229dc0470c8914e602390468a6f011c6334407808e4c0a08dc04702350f9e02392568733011c393426b808e1fc2109c047241107de023887283eb011c3a941e5808e07da0ccc331156209ac59041518aa20fb2095d20123e5030e9de822480af068c3da4047808e030c67480570eee33bc1ed8c108187011c4e68c10808f05444e680c303ca084c0cc804703ea31bc254812a83330544017820f0186079410985370a7604941f38641080e31bc6df839b00f206642458dc70212015c1cc85628333030c0cc440783ca325410943e783ca084c29b819908ea127424d848b18de37646ee90511b8e4a2434e81090f8e34ac4388406833304944474151818607941098199024a054464a8c2282a306640618c0102a242345f041998186011c60040c383ca084c29b884d018630446118585007a238c6048151025612742458c4f186e04241f387c90f8e1e8c438819902610f9e06181e50426213461182b9182105460f28213091211fc6278695186d030e0618057073205440f28213109a14e4471874503ea23941078579182a0f843e087c90f9620c4266839b03ca084c23a849d091637746e3869d0212116c3dd83e70ef923961f08ce891c7079467a82128187030c0f28213109a30bc4e68dbe833306644b3488f83ca223c10948a98936338a1acc81910620d623a2c745007600c46044745995600b4611473d84da12d2310c03526bd14162c18d9289fb087c3e387c510e221dc3348551245d12c62d785b3151907b68f2803b0961079627e84fb03ca07b428288a911c514163a2873d0c4113f628284fd09f607940f688e5038513fe5bd84ff1705140e57d84ff15e513f629b84fd17722f0c2818bae91cb13ec3a2873d027e1c8433d925a89fb239428484fd177923965d984ff1759238e29b88e191be2f0c5dc85071569237e46f8abb09fe2aca46fc5010a1a2ef2282c5370a0a237c2858f7691bf2acc27e8aae8733012c02683988d3b18e431d8dc7147635e2282cab50a0a2eba34dc69d0d361d2444c939c91b713a470e48d9a3b20902318c7650c610ee61dc8a32883b202445d4393867a10749f3832b0e6e0e4a337c67d0cde15ba46bc10908fe116246ac3bb05f9017e02f8c0a91a3063c37793b0919f035c01348cd816602ac0ab48cb970a108c84d41f18b0609cc0f88c049193042422d48c78dc61c7a462c7490e761b3a3cdc20f214d167e100806b0f36266a2cdc59b0b3d0cee3e68b170ee20ac419d446588ca192c0914015802a2c8a461c0151ba919b600a866c917f00548a148bd802a420a45dc015267522e600a8a1a916f005496746e7802a1b9a148c0150521062600a8188848300541204181802a060245ac01522b122be00a92d69157005498848a5802a4b4244cc015213d207e00a881e912b0054882488d802a22ba442c015282521e600a88aa90d3005469340c9802a0322433c0151a4920ee00a93709013005491e4803802a4b22400c01524d51fce00a88b68e4f005439347f1802a454a3e9c0151df91efe00a921a8f7300548d94157802a055a013c015004d15be00a856e8bbf1bfc2ef47ad8436085c1a087ac8f4f041c31d87f08b2b07ac400443183fe1652115c477045503b634880ec85f71b8c17d4293807a0a4a12dc43104b517861a085e08f3f2a0c5e744a781ae129a3cec60718891e0e01a88588e97160460647338b0a2252385c57927951c26250899c864f05541934707802632e2369c0131ab51b460098dc08d8f004c61846bf8026387a35dc0131c351ae60098d7e8cbb004c67b465b802631e2312c0131c45188e0098e008bff004c70b45fd80263792068c01505620b4406845fb80661d2a199c33325a916b60ff926e8b2b1d6c5cd4569a02e50e221ac1fb23e910c61388eac804707ec508401f803e008c9428435086224ca2b3ce0509970cdc205885e803f007c06e898d0996234226fc9ab09be008a2b1d3cf18290976017825c804726342b1821b06120c1c01184a5145d158e1a385628727077c1c94563886224da168c957042e08646cf82d08047497c01144338b621892011c21b06920c1c184867f004510c610b86dc85a310c44ab82d10866111a218c43112ae085c10c939f05921cec0f08435072224ca21ac217050910ce10b821923ad10c64ab82170432475c4ab82d10d7e10d42b1843111c610cc4df4563842e3ac221ac9570d7e085c4eb88df05b241e4218c95705a210d421888de886b255c168843d086a26ea218c43111ad13de4d08e591cad0b4606c861105a1137e10c8d108997086491b93170ad20aa2229c21b043249b2228c1ff142110860fd91df198910763a0873911920daa20bc015153902863af80a0831b00540c6440b8d22052c3d487f5112e05ac71786b9024a4e1a204c4b90219101636086c70ea5100e04492c4874b189c314864487471a742d243a18e163d721cfcf69224606947e7401f803e4baa1cac89913f90cd627c84f30dc614aa174c1a317bd08d60ae86ab1c9508565c68da9142d054e0a98ee707b644520a9c3d507a63bc200ac015176a054a104c769210d081e2ea82ae83b71da43674183a0aa13320bdc763162505e63a1872082e70f8485041638d420cb2060c6910181053e3a0872081830cdc06040218eba008200ac01509a9) (ReplayFast.packedGroup 6 0x12449c8897088cb14fc4e182ed069624aa230c43f0bc602c430a895b11be1d1c6b986db0b7238f461d84b519f90dee31782ed93c2270c15292a70bda179c05780a9003e14fc17686270c52134c1428157044e4eec05e864d128e22643a08243098e118c40142ed93860a9499382ed1a420db2176d3bf12624c9c98b89c30162278415292a7003e14fc45384d509a611849e888df08ca4f948b0912321460bb482f8ff50b820204413837b060243e2176c49105fe26e446c863722f20bb487c49b98e7225c64b184c6904f25c418544659a421b6a230c4d309aa17b44138cb70c0a0f044dc9349097e200c44c86e702720be4232846093870abc07c86290c4e10fc4f085ed0bce14fc00f82a709aa134c4b68dad050a251c84d87410c9a131c44c8f0b091e12443cc83610615237e27d89c311bd279600f887293b7276c7774963a7760a12495c4d3015e02a4058862f03964e44495828501ea085c84d8157098e3c2c4b1446188c2195a4f1c20314b927861a5853f81ce14fa3d5cb5b153e0dc45c1453f8a7e4c5c1a7453f803e4c5c29f46dba5c2149a29fc8730db610a4198853f26ae1eac5c1453f90e6505436d84290a7d277e0ab84b900c5276e89983db223122d645a83f68f572b7c03787aa916b14242858aba8a7f14fc42f87a915be2d046148a5c90e722d4a0647ab8eb614346ff8a968db7007c3b4818d01f221cc99392830c5e348436d82a50dba4c5c1b6907f16cd0f9e9b387ab1c1105661718cc4802b089c05e82170ed21b6c3178d211a2600541f386cf0c9605624a3c94703e924ee17c893a88630dc421849d9834e113a4ebc25b1aca407a4eac649024502b605380ad004d274e248830a93a3124437e49cf89ca1482492c01f124a0c32391c7430e45273609a813b004d23e625184a11d5d1bc671486f08d57134c3558b9c818700d406146018c02180c47c49cb817a0f9a2b5c39b0ad5249609d8924939312bc53049c7831213ca4e2d0411dde09d489949c39e1613ca1b1c363023a0bf24e0c8db269126fe1c387b9004e079408e832e937b06248e849bb9dc6442c13a903693730efc65b40158ed2344c00a85870d9d06660cc8e96936f1a9c2d249b595f2290c568935d15e926be178881c9357007c336871e913f00bc44f49a7a1160f7e4d383e307be441a4d3cedf07ba3b9211ac23509a5268e3dc834e934315542b08686933f0ce4554499d86821eb445ec769117a4e4431686cf0c0219ba4cdc58b2379265e00b824c93230d8449b4989918e14aa1b2c38702ba1aac0f2836503e9261e1f08ed4930b42e476283e12165260e0ae86ab1c5126061188c1707c2359a4bfc5770ae6432a4bec0c91a8525ee52e8b81271e2de24bcca5d0d871b0c51149778f323c2c26341ed891207b24bac75d0d7925063af875717cd187610583830c3915f62c085850afa41da1b7c36f0dd22502099c16702652526163828084270e140fa8213129125ce09c802692e34f1c256496f8eca18b24b6c1e303e603da4b5c7770499258e231896192b619140c8495f87ce14e24aec49b0a51256e07a80f303c9256635281f4929b253473183e11695255e295852709161cc24a8c6a1068205ea4a7ca8911ee2b72228c4510666217a4a6cf711eea0f6c73045c58b8a2526374856e928f2fec353856e8307060c26a446188c214da4a1c20313d5231633688c492831bb42b7493f8dce4f5249ec11b24991b0e19b8b408797166c1e546a98d523f8474483d51fcd1aa635483e107a639fa354ce7d07b63f6a352c6a90d4a15ba168c76305620b4436183f30cd924ee23181228d931b0c36481f48c3f187c8e749378d8a1b340fa490d9eda24347b34933803e1efc48e493183c607cc07e492f81fa07cc764492d9732134a495c73f0ea218b21e2c3c509a505ce75c892b02e63aea495c3d307aa3afa478c8af0d9d054e0a988f1221924a684d8aac924f39747b24925826a0322491c91d0e8205ea44ac08f1999101e00f8765112a18b2192c227017a101c192891f8b8615ba19ac3350a45247633d82538ec61c7a0c0c25303021ee40f2491b9d4e418c1f19072923307a448bc1e1038524563a087370d9d244e82489131d360f8c827491387ba0f7c7524911837606d40f2490f8a76101c18548f1a2360f8477445eb8bd61d941d2870f11e124361f08e5e921709bc1368ef092131c5429d4907805a16a2482d04307c23a62481c33f277523f618d93ba91f319bc46248f387ce0952478c3e70add23be17a802691db1bfc38290bc91d723ac7a885731e9d23ae2bc857f1f2123a60d288d791ae1f22473c157098d23960c484f491c71b9c27848d780661e8c3c78d7a82bf04640af488f8b0633e2442c6ff10910fbe40c883107de002422b4795806a31fa3bac5bb0ee91e3616a8b26800300cc3c680008bbf15ec37f87950bbd21ce317884d914e03e240ec15502451fc6101806f10390f963af820500da0f921c9c2ef07251ed62c2913e8eef017402c81e48c1307a491091ab0c1210923a9c63911ad1d1601981a523c5130e2ce84c31709173e19f888487f30fec1fc85cf09e9063e163941080bf063c1b6836b0bc64dfc3984047808e017a2cdc0470b350e9602383a4880b011c20245c3808e170a393c0471c891c360238f988d3b011c5fc43f3808e0fca34ac0470e19))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24048a3450f9512143c57d4c7fa096414a63cd14d08f24542637d07126564132633d195229e11f48c546519e463bec23c8f0086d30eec32a836906ce19447834c4f8b6248420c2c18509e531362d88970988b37cc6224c47801a500a622c24f12d60d8c4ce48d9890611dc835474d8e821d243a689468823171c20888d8987741047cb81a51e8930e629383bb0f5530de138827d20d9180600f8601215d30c670a90a5228a0f6c8a848bd803e22f2617c6e709f1308e96c85ef0eca051600a814508851ade3af8da30ebe1ada571cd4f258928069e386ef0ca9198e9638ae2878f0f1c1e4855f0cc50a0600f82810ed2308c2f685e711e21da400a801f0c0219bc33f8a010c65308e1408c118ed20054502d3630c5928061d18443077e13324ebc38301cd26d685e90bb0dfe42da496c027099a249e0ad8c1087bf0054452428185022e941ef892d11390f7e617828913ae3b0c1ef84d3173228044938a0501ca26d2502c28913ae00544ff4a018bde005404a8ba5184627e45028a0313d228043ab89fb8406159a4f7ca0113de281421889fa9577024455d4c2f802a2e94144862f1d86110c99b88a4984729045758e9115cd304606b93b6981b2bd457d8a8908622b72605c49f0a55279e10281ff13cd259624f849d061923be4b288ef06d130261068645016930162bf93f323e1300e30389d498030a841b64bfb86124f5c1864bf9826a0e625fac06109692f9e00683cc8bbf11e42ef407b8e0201ea534ce950441036e06d81f687730ee45344191803206425efce5b00a23b3a5edc04b0c552f3e00a8442977b1a5c3294191802e06443bb4bbb82320bf2335d1ed057d19960fb93948a9719ac2a5866492e705044b94b9ba2123b8413a9034969317e45a44b91893a14aa5afc69d28460bf2554caa916ca0dc45d14aa395462e441b88b5e96032e6c1e645d18ba22c0259dd2730e4121fe5128b3b278919c643f86709767160c8cc4b0d85e62c325cdc7990b352e3638a870f12b12dbe5c9876f0b852d56663842296972d846ae4b3da72e0c3259dc55911a929fe4e9812916ed13ae2e384ea899f29fc267495595260b5455b46db92aa290208cc1190db52c9e3a6873f0d9d2c8e6528565188d2c864b88e04962f1d8c3674a3d947a291a589caf7086e2bd2584c3ad1c760ff424684f488db138c236416d82da080c9da426b803e09aa580c6e5054517362e885cd0d912bce4f68a75087a29ca56dc5f111e11d4e7ea9043227644b488a886519661d4a566c76311e12b0e3b1872092b30e1c4ac4ac1a2463df40d18ff49577372451d45d38ba60a8c1e88cc6956717a43528ab093a7274c5534ab181961c32557c35f153b4fa417e4a9191ee2b6a123c29d048d2a365748e47173d2a2e0048cd895071104530c4271477331c1e88dde94634cdc2204a2fa02a348a511c5c91725286e0659404942301e406144b189622b042da8a8a9417282c5084a1785ae2b0a505ca1705aa0b645054a1796760b4c5184a11959a2c22167c809059d281e37293dc93fb0b4c16c8b2c93c3373c95480cb0be527569a3886893a72a1c16a8a9086d70bbc1b587411c51091e123856e93971a9425a49c38aca2fd2461cce51701114e00f88c287cb10e41f2441788a6105a45dd39f117522e62ab88b890cf007c43347f3803e1fca374c6e908c125063ae89408ca707fc8fc43638ca60d8a4dcc4e30926155c1fe801d0ab211c24cec227139525de2d081f48bef0e6c2fb49718eba4dea4abc0151d1d0ba601c82e890774eac41d494f84522caa485cb811706197c5bb48a59e262b7a34ac0db03c919361a781df25fd192e09f92c483b7193457a411d8c962752073cadf2406297200ac0e7023a1a8400a8695015e02a41a081da8d2b047407380151b5a3d6221fc90b1d3209ec821411d823a02a40578015114a039c21f85e70bda0a94953801f0f721a941978b85196e1a5221fc0e70c5e10fc00a869589a6135466a909b0dfa29b42488eae865b2e0c2868a9e83b70cac9d587b8823b007c15785e701ce36b400a85ed01f210fc352832f2136134c26a86fd14da274a00ac11d002a267407341cb96de176a08ec11d002a072a08ec94f01ce076c054821b015e1ee40588015070e18bc9c8895b065a047484d82ef2662064229fc5e30555076e15780158a7e255c07385e70ed2076c15292a70152086c05787b90bda1a94452832d11e2005432580f501e6226434a824b1005255e07383410a7f076c073821b0bda179c35282f105e6200c44c880104960f142d241db8bda039c10d85e70d4a17bc452894f160214fc0ed864b11321c24177867f13ca13340cc8b9920fe168c0a9453f929e17b4073821b0bce1a942f7838705e60bbc44c880101f218a46d6832d0b4614fa4a7c0e706364c5c452892b8dba2b7a452c95301cd12d69d588a481cf12d4073828a91bf40cc856826d1db9212e348884a91b326f40f246db823a0792326c94f15f518de5398a5b14f223dc51a45c198fe4c1c8f94187830e256a29fc4d3128e1d044bb44b581ce06640738b0115bd11960c3880288c30bdc1b4437b8db6255c97e40e781ce4c5c5be42ed8e4a231c29140e781ce0dec29f89c305da02bc054801f04ae0d2c15484d509a6055c2308465132a0a840c3835f100612d418586750d0a15bc1218284896b) (ReplayFast.packedGroup 6 0x15c10e80f9054a2ab416d8b67016224c49df8445108224bc10584d509a612fc25c8b6f187212b42b3869505fe3bfa222c21d00ae2ab491b80f9054a0b6c49893bf09aa134c25f84b906d60d3c5c2896915620cbc17f84ac86d70a9431f4057843a015c585836b054a110494f89210696015a1b5c057043a0d2c6c582a70b920dac490821d003e21cc02b83f506820d2c00f8429066221043e985f308824cdc15f8ac502a60c2c1dc8aa520fe04940378a2e86d7087402b834106960a9c4b680cb126e1b8c66380cb0882033c21382bf088a248202bc05706d6110410e92330e760a9495480af246e21040588737003e17541a3833d049e1b74269892711de3032208c92709a50dae10e861d00ad064616d93ba80af0644208892100ae064420882c3043a104442082850ace0cfc0a9825500320daa22bd14722da0f4c8aa436b815202c415284290baa0cc448b81c50b8e21fc67440578322104400f8429043a17541988057069e21cc4e9836b02a625340d186a9060a134c26a81c513a2260a1b5c01f10e6362c6d684290baa2e141b586db13a607ec34c81c5119e15144a288c315d625c4574405783221044161821d0ace253415384d508ea172474e815301ba2e4c2208733019e2a0c17f86a91516015a208c01f043a0e240668dcf08220d3c22b82a501ea367c5c9824518fe3aba22bc411043a038c21485d50662362c1fa81c502a6135416d829b1b9e007c2f98b9312ae1ddc99b4411803e08741c480cd1b9e104415280a9015e03d414292a9172608ec40f8d191005104610e8dcf01c60e2400f84290baa0cc46c5876f07ea0714486815309a6135416d84af097e12e423a829b1dda0a146f38061047207d42f98b930d2625cc18584d70ea62d7c080845710721f2c112890520750fd6961829925d90716554940907722a942d78b2083230fd400f8a0b043a0d3c55984eb038a0a9410e84eb0196110426a8411032225f20e2c1531b1625340e289d30352230c8ae44eb8bd2087406585f1003e2e3455989e1088a105c12386df09a90fd650585d305860fd42e982850823087415380f301ea02bc0548227017a007c481844109a6135448b8157032213ac20843f5850a0874152896d003e17a42f889030882134c26a80cf07e9174e2f8821d0712033414289e10ba61352505c21d0f7e282c50f821d078b2e1400f85e90be20d3c35282a7015202bc07a80f3134626fc5e583c5117d287e3df85669417159c5c282a51b5a007c1a78bcb117e255c1df84d28f7f17c410e8389019a1efc152895709aa4cdc2e98a6e93d32ab431fc2db0acf1a5414243c9a7fe287a16dd29f0acd03568e380d501b20f2210ec44b1d8e087431f82db06962ed41ca42db97ee112c5568ec7043a18fc8ed82da9227431c872463fa53e112455685678f7e426c2aa8e72843b112c10e8ec7176a0d2c6cd421d97ee112c76391db155a087416dc695050a0e545058acb067a1d7c51e856724ee27a210ec2b1054a112c489863f17ee3b1c8ed8f73043a1f243e288150fc20b6c26a80e508ea2f8477c425d820e097268cc1f70615098e13182591d4134460ef84c699fb069c0d48f38922f03cc9aa4609884a182448b4cf7a4a628749f789fb14192b5e0f48426942f36ec6ef4a0392e246da4fcc23b004d209e67b8fbc8fd7209c95687ea92c71efc5c243438686258a2b3ca0b13f228f493b8567159527e650b8ad693d3280c3af89e90ace27e267bce8701ca3cea20bc41725ed111699b8105088932ae94f8cc710691dde562877694df0a6c15280f912da0864220933714de0d3c341831b0eed29be2f88441266e184449b86e314de289441a41379b1604dc6c443f592120fd421384ad1e16331a2e9c5f104320a6414d823b058e174c433490995621c643a64777861640444b945d3921225cc36f8719121d1696142834527750fd62f8821905fe050409c849f092219e40bc814f084e195c66383f5004e09242e944eb812a01fc34a8eaf0eee109c27593490776209a0c8c0cb0d0617c407a80f3003e0bfc09c849f0922200c0a7865707861694121824b03220d3a63fc1f710052fe605580b3004d25f62f485f1003e2c343528c7e92071c3c38a867319551fce11380bd17f11a564818b8486431ddc19086948f7f4a7c84d87f322be0b2232bc8bf0f7e195a29cc51f038d04f614283450a7104de09b813d12f933d68ed902521b209d47664cefa052439413a8ed099d30eec2a483fc99cb2e14126893500b2109a66ac4d309220f042634beb8bf221b2467c9410eb61d845f5467981a6233a230c0590849064600f87630cf2089c5c280bd0322267430686e3084e2894007801708220c841264191844e02f42f8801f117e1efc637825108c2146428f8190999b21e44db4cb9884a034c51249d1970a274475741798e7605e265bc1190d392d265bf8b1d16922df236fc6df029e32dc5868826996f124417f86568fd71fac1854cb38e7616920a7c739029d26de1df89b69957267445f41b9829634520d9c1b903660792559c3870be22aca63fc8bf10f21692637c01f0be21efc3904c6783463e2a399c7330b0615e48a848d998de236463f465184ea19423e8c7d118de09d46334ca18ac6494264fceef22260f8489949019e3e3b647778ebd12023c4263cd1a718f13256878909d2296)) (q (ReplayFast.packedGroup 6 0x544268056831b0c2c35682f5068e0d2c19f8015050a159c07c9327031a0a944e18841121209543238d3a831b03e40548285264e086c0c692d3002a0aa43b782f906f61eac1508361133a0bdc2b7858d123e2c24a0c437ba64e0f0416194390bc60dec1b588e10b8a1efa17cc015125e22e217ac0f9050a08ec95d80cd04360d1c12b801510060bd409082f910ce24242c687ab01f200546f592dd08ea21cc497d1a516fd24262c480568e273c748c383db22b51ab6497801500ae1624142801f067e0d2c32889310bd224d4389871912121ab249ac92f050a0d2c1a38931002a015c198814f126a1a544538dad173924d69328285047a31bc3aa8b890baa10a400a8b8116fa2dfc2a285af12e124c600a81f980ae16240fc492f855e03d40798285042e24bc11d880302320c2a497c285055e0cfc07a80f30616205e10b81190552205c02e88028fbb0d2c64b87250fba392a48fc0150855104600a84110881243625e893c91db1c0c47690ee920b439c38090e8911b22347da49039312148a477c57f255e368246ccca32161165614f82a689df270c5fd4123a2ca048a047c40f011e13bc2ca45e58e3617921b5d18106d63c6245fc7170e2216522bec57d20a11f3e3e791dc9177085c03080269173449477583db222d195e32b89ba89df13bc1fe48b781aa32aa45ad3d9137d1f7639c87410fba4c22374d19f0dd122367df83e11ced22161618a828f0f2bbc5a9407180620ea43c380708e671ccc2b742ab80ae0aaa43fc57320e615ec83a45738af215d42b9907690e73f3c7759129207e44848919127005a2212374c6e90add20ee4018dac8c8f007c58c92470c8e21042b7481f84422a845d9481783ca0464046432f902e080450c42a185420aa2190c01f0f720c8419748178fa2298a2d2c5a5102d202698c85a51569201611c93368fa308144a146ad933a1ab23dfc3f909e51ab648786ad123d1e667c58e6b04ea3d323bbccad14291d4e29785330a6a2f323a6c66d115e0fca399c7391965092e125883a8ddf267444c46ed849e24d43cc89768dbf4ba41a746a9916a2df234ece7b1faa09d47cb469397361a4c78d82731d411a4e13e827120c1195e61b8f2504e63a8a06dd3e301b6050a2f2c5e90e322b6a2cfc5e50b3d13f638084fc811b02345574651802a286a167c01f059d01963b08064884b0164212460d8c1a26da323c6ed18010cee108833a89b71d8426d463f8eae505a0c0c2170301102e19b840a8c3b00344ef45eb81ea25822cfc2170bd50c9610d832480bf1bbc02f44fd8af613f221dc43b0b3d174e3b189aa871b0e346e6838a8b8b4ab49e3439f873e2b022e1c8d90fa2194463c45a58406279a29cc23917310e6611380bd0731149e39c874c8a1f417c8c28f7d100a45e21fbc50f07ed12c6352888c88a70a6c4fc439b8b120ebc29c436b87b6455a13cc27921ad097664c82cd123202d20bcc7c300ad02060dc834106ea007c02b858902f21b3436291bd0022114c32394050be621044e1836b0b92170c17e80bd1a6e305c6aa8c9b19b635241cd808104b9114e1a080570b120c2c939841789662b0a0bcc1b906820d2c1ba801f00ae16241ca838908a61d8c20b91bd00220c2c34e87c302f1114e2f98841138622e49a58452895b0afc41a8ce48373015c2c481b903f317cc2e488a7054d06e60dc834f070e149c1ba801f00ae16242f486a503f2229c8de922b1d5e2c3429c800f117e4f74307844b266e1c3451083a1096243620fcc1b91b35071640482f1117506e614281b9067e015c2c491bd001e00344538375003e4eec9f582550abe21040fc81c50eaa112c5fb8cf7078107e611380bd0e261c64386899d121e251c35641b9a3fa0a1411d823d00ae162412b852706ea007c19888a7095a2fdc1068227071211d42ea830b054e172414c82c5058e17cc9bf8cb70de61d5438c919b089616940dc839f230a45e4424905e837307e44fb8abf03722a6a1cfccfd073d07e62e281f913e917168e78a948b4b2e2453b8a650b5e280c5314527a572015a256c057038e0a9c2e490810e261c6425643ffa2c2417c851918507fe3fd2275d0dd1f7a120487444ad844e02f4479899d116e0b1c4874445a7be17ca212c2c504990f160a7865687833b3486783db21b10dd61d9805686d70e142e28936868719e421242db86ea0bf210ec21d1f72435c23f90c284d7052c782421da186156c81241f9957a008454c41c5940e1c820c3c57919b1024e26084d280af015c04986cd16a608740c382a505b648cc2d281c4830f087402b80930d9a48cc4c281871d8e2d4c22080cf1a860a9c3d5834b053207165c2892a830f08746c58dad12da015c04986c51d8e10a45a985d50be248dc22080cf08262a0413581f9003e15842d182cf1691024e02b8ec708522d4c10e85d50662134c2608093054a02c416d801f130a11041e0880306d6061c0e28343170a1b746064187870a061a1b5c2a505b648dc1b583c48127015c5a984d30982111410e833116a63b1c4c2801f09aa04dc275896d09a612e425f84290baa18742208b6f038a033c20683c1095a024c4b944eb89a612e421485d50882149c30e840d0e620712222c21d1b1625b402b8ec708522d4c2ea92370f7e110454081f91691015e10e805701f20a9455682db088a2c2c2d28920888b) (ReplayFast.packedGroup 6 0x15fc53443c587560eb42aa8be681ef285458e8b8116fe03dc52e43c3921a07921dbc811075105ee1db817a877325b40c643b78d82053a088c11112b50e8e01a87f71a0d0d9601a802f1cb50d263b6908682d7196435b41398eb6080c2a2885f0f5204e20adc3b50fe104e60a6924a81ef02e42fc82d7087503ae41783b68193080c075816a81270d2426a849109a60d941058139003e032404981c907221ce4263815b1005024e1b284d50272007c06483a3041603dc3d98b850126007c26a820b07061914208897287470d94105834909aa04e400f80c901f90d961b2803f055d0d9600a804300ad0d8e1c1838711390d0e4f18b7c863f1a7c473431d8462156c2a942fb8d060bea17ec73b0e450b6e00a930c853f11dc3da424d8cbe49a491641c5979e11020b9d3bb08c20952022c029008a0a944f4404580ae00a468985e70696007c14284d3125218140b981c5094e01144de824d0686118c20d424d8696134c14285670b461304434893b113107168ec830505fe0a9c51d8cc7047a4d3c11d8899127e0f320b9c41f0846159a014c029038a229c0b941c580520e141c481c52646003c9ee41c5805205ce0b9898103230e241c188a482e700a40afd2db0179054e2f7805681232cec18540298052161c18283010662007c0af8095054a4e5c02b85ef074a189c2f3889908864a7c3658687093a123c0488347050a159c26985a102e6131c8f38153154a2aa41dc8e910e3902469cb80570bde161c3658687003e22642f3809082e733a456b836682bf00a42c38301003e112c22185ef0c520e9431385e711320a9c3658687091e057c19f8285047a134c9dd8a3b05b5057e221844b003e024624786cb09a6149c1df84c714da1932014c1c50122007c15288a70616015c2f786290c4e179c2f6890f0ade057c19f834b050a06444ce83630886325c26989c105b6109c2458121278e3c2c0f0867903860d4401488e118623a740b98457101e21620afc1c50122229c02b86290c4e243c18582a502be3abc22184ad253e4d24126801911a9057e0e288a700ae17b42f386270c5217bc048830b003e110c14f815f06820c741b2415f812207144538057053e18a4313890f003e179c2f6856f088633340af83a3069d057e1858415081a166c1e18363099a057c3f581e51222083216dc835084e07a40f081ef13ba257a0e2c091089617b42f386270c52007c18f81c5067e0d2c26989470bce243c16d823d11310716048844b0c52189c2f385ed05fa0c7c1e2801f07fa0f442218937068217bc22281c7041a0712222c4ad09d2320c65585950dd907161a0830b054e10940e243fd8c4e18a42d1890f11310f4618f8091089618a431385e70bda0bf475583c5803e0d1c19e834925fe0afc26a84d303c2110c213894711b60d86655899707f90b6e153830b121e0d8416d4365869e0d944ac86a517961bc218fc091063e0a144954365869e134c4ac860d0dcd0c7e14f844a85fb024422593230022189c314801f05fa0c7a028cf1f00a239aa17ec90f05fa1bba1afc35f14850bf6153830b121e3abc1b082fc863f024422582850dba0a7c18f435f80d627fa18fc5ed0966071c99180110c4e18a42f78429054e0c2c487828d063e48ac08c431f869e264417e429f8bda189c314801f0692243c2698443199a2262048c3310baa007c17f8091007e0a9445380570bde18a431385e70bda110c1af831f080602d46dc829f0a9202142798347176a0cf44708365085e27bc4808c9f00d632545248a3f148a0f8434885a4863f00fc09f81350fe602ac496429f888600fc2018c09016a34c46dc81e703de1524279842709822c02124c75f13f5024617f801f0fd2015c2f786270bce17b4153844306be0c7c12b86dd06ca0d241a086c5126e0afc2568a3b198e0244276829f0dce170c1248973099a054c26391ad15450d9626a84d302720504248852706ca0d3c15f8d1125fd0d9660189d086bf127ca138c97099a148429b83410dce13a4256860c863f0c7c1a4834b15bd0c7e22187e900ae0a9c14685ed0bce189c31485ef0852007c26a84d3027e04e40a084910a4e19e418f835f25fe077c26383bf0426076a1afc28d041a0d3c1b28118863f04e40a0867905fe0c7c142429f853e0f44512431f88a6159c53042a18cc62b3a0e2c6cd132232da08ccae7150e2a44576408d855e0d7c0e280f301ea0c7c19e83910152007c185858d0552046440b8803011a2a7402382a116321cca18fc18d015e007c05489a3069e03d4079830b1d5e0c7c20888b4838b06343d9834f055e02bc00f830b0b1a3abc17981c486bf0f14157830b003e03cc07a9287055204642ab93c306be200c4ad815b09a50f160c680150f660d3c7578a3086f700544904375a19a3b5c1f090ec831b0d2c0c642f9930e432a0fbc1f5064623ca0c6c1f7031a00541ba41f783ee0aba121c701109107de0fb818d09aa0a14054803f027222ec2518aac83ef063417c828501e603d40fb82ff003e00fc00a80b11006242402b82a50286017412184a909321ba41e284450bd50be60c682ff050a03cc07a81f7003e00fc0548803055222ec02e823b147603cc00a8917110a1d245ce8b5285eb1cbc6d7418d8d5a03e4356818d05ea0054453805685eb1c9464b8519067e0a149df87dd21361a545aa81908437))) (q (q (ReplayFast.packedGroup 6 0x28e0178fad04d2088c3e4878f18c60f847f18589264612cc007900907b63fa47ec8f3301463fc2192c40d27a100762e384e3194a166400e84710e4e156438c862927890c76302853685674af462084270e820f62130c49b008b0054022405d844e02f4698805900ba24420a1c8af09a50406351893e815b47b41928b98814f26d44768904814b06f43924001814e2d8405e831d0fd208c404a855305261f1c43887c9102a161401e80a7037a098415987470e7e07ac08080ad000236cc15a83531a8e294c6fc8e530e3e13e40528892815b161423e80ad12cd040605e831d0fd208c404a855305261f0407f8da5012a1fa41308d81056638d405381bd0e8e1cfc0f5803f093e050c0808d8306a635045298df90e3e149218ec0a70fd208c4159831d1ade11f45a5431d812a1fa42a982b31ade02543f482611a92029c0de87e9046200f43cf91eb0f8e21c428280ad8de6302a053c0950fd2098411882b30f3e154c01e80a71ade35246b0848323d61f1c43885050e063532053c2b3014e390c04a87e90f3e08c418e847508fa389426684b90875029e1c1838908861fa4118879f012a154c39f82b30e8e1c841e4801f017a0a4c3e48815044e07cc01f831d053e11d42418e35022e2ff426680a70c3a02b21e4d253079214242ad44438ea21cfc319862d002a02f411380290fd20a02159c2b3060a365460e83e1183d0ace1c389d7060a0aca21dcded07a638da159d31501790ab66fe82a28467122c26a421b8a062bd20d5c18d0515050652c833916c904a698d88a2822b18e42d340f794ba031607b80c5067e05041568b7e818b03dc06282b3069d031607b834117022b7c0a088c300de03148ea8f1a81ef08cc5c1843b170204542f78b7f055a086c50a806b0b5e03dc93d842d1dc9045608a8a9f08762e041198b830d062ddc221812903f62d6c0ba8b7d0a16499c42e87af17e606aa221c75d02822dfa08ac43b04662e0c16593a9088a005408a8adf118610b40378ee4822b007c186844306120abc08a82a91a9e2a74401823b1a0111161868ae3055d110e00f830d15fe0c241578115100510ee1198b83124608cc5c1867b003e17c42f48acc855b2d0421d82b317021d740a58979153e07ec1198b8316fa49fc5bb82ad09f6132c2a0443b85662e0410d80211429086e1598b8107ba031410d43dd85160d560cc8ade856708cc5c1801f0cf62df4159891d211e2b0c2f885e9115e17c433d8b170966015a159c233170619ec1598b7914ba05340a08b7f122a0cc41a58f0d15bd0ace1198b830ec619ec26482ed0bde4ae402b8914818b03140a0c23318462e0a062cb7d0ebe10a41198b830566112c0658a5d13f62d040a080c5163905061598a9f16b62df4214844b14ba08cc5c18e0510ba1ebc5bf81750bf216bc91d81410baa1a0c1578b77012a142c5a2414196fa1d7c1198b83003e032c52e89fb16820cfc9038309022a0d540a089d5163a17e46c885d50596353c2e74355a40e0cfc1848115003e4e541578dad0be217a425842b396fe2df43af86af13162a7c5ad898f085208cc5c18adf11860acc32c8a5d085a3814626885f10b617542bd8897108e1c944ba84fb0d1a1a2c8fb85bb257e2dec28c8b7700de4c2a159c6af11862df421486af14ba10b420d42959972190212cd22b069d04ce1388132843f00b4074c27510910006880800121f60f8c76d4001a15603a483e903104b20004881857f043e1f041498cf921e61fa47e3421f843e43dc15990310002440c2bf80e920fa09643eb87cd10620d5487a86f9192610348799099007a16f465882951ec2001400492230c56135c1e3854f095e117425c90fc856703a483e82b3213210ec10fc0012206440422990310002440c2bf80e920fa096410f412b8afe04ac1494001800243cc88083e11db5000645390311ec203a483e825907ba00048798585052636d43e490990f1e2aec222400187ba16243f484b325723f1c87f8475091a069487e8109000110ee55d90f681d342ac22180e91ec20f760728eda81d342ac88080e90c32440c30a88a700ae0c22074d101087643cc07483dd21f503a6880843b21e60f4c87a80610b4603a4881844301ba0f34014828b0cd510ee0749103088642ac76d80e5087503a688080e921ea0f6c76d40e988c203a487b84571db503a622190ab0df243ec0748eda88c340c4855910104de15e487987e70f8a21dc8f983d321ee43d488083dd18d643ea221cedb220240c460a87c90f1e0f8422190f321ee115c88188a70f2a3d8222bd031220242ac60a84538f8a21dc84844459ec240c43ca90f688870f841ed83e321e643d437c90fa8883138c663443b914e3d821fec6d906e238821c7c38f0a3e0ff21c7c183055a0e3a1fec183071f248c26a4191885210aca168bf6830725a400f85f10bd2060c05585ef0736015c059838f13ca112c152828b0322272c566889d134d06464b18aac830717bc1cd8057051617bc4f28bf70736015c225838f0bd217c400f818307fa1d8c566870f0fa61d340c8859b072a0f021fed42509a9060e2f7839b00ae17a428f8d0f0e32060a09bc01f026d0e6e1cd843b055e162c25083fc88770abc86492dc88474ea44b7441ba4d238121cdc39b25711046304921485971ce41654191832235621cdc8a707350ff605991be87a3) (ReplayFast.packedGroup 6 0xa26116823117021a444a98b4084d72e044bc826b168109961168231058608ea12fc015142908ee2f7896e818b2a7c0628b5b237208ce9e0835a84634a8c116c3df124107ce3b28a0483c710341e341c99faa3e5c0f58fd70d3a07cc7e9822d1f9e072479a80a304623f320e4c22d1f9e07cc7e98f971cf600bc34e81eb1fae15fc0f18fc904461f1443b9397013e1bfc8e281c91f9908b61f18e7a83e739ec0f981eb1fae08b434e8f9703d63f5c1188fcd0b7608cc1728f348467078c6f58fc8846339ec0f18fc903931be40e4422d8c323eca0f1c1e31cf507ce1f18fce83d73f540f581f3114e3cd47d98e7b01ca0f8c7e786f91f9a3e5c3ca878b101507ce7e583db1cf507ae7ea8fc907c239ea0f1c3e11fa907261ed8fca837f0a6416682c904761d0c6ed846506d9057e2f78422825b06943d287910f9617ec0968069111d04ae1c08bea820f0a641b381e90251030e19e8ad10492290a05ec2db089501fea1a8559197d00160e48eb3146500060af80010706001405e822703e61212002c38907060dec000c0bd19b6000412f8d668003000435780051a9602f4113838707060a141a74001817a00146a580011ade089c1c186cb050a2baa000ccdb00fe326c01c8001017a160c6b3859704be088c3e38871018635749e48d490c76041c33384871ac24c7c6b5856b08c23552083c07f1936041c2438d610d5e030c1198d5c820f1abc03f8c9b017a336c6b3825f0072088c3e080ff018635749e48d4905d635f431d8107000212343e388710f96165c2c1821107120e0c28286f313262c7c3dd822d051e34da061c0bd19b6359c12f807f193600e411187c90f461f0441880010c72120442488c923c61bcc26b8507032625746b0407f8fd20002002cd670662000405e8227070a078c0f5838304ce00146a4807f01860a0c6a681bf20fe19ec1b140c3800a352403f8c9b279235746b785750d6a045444887cb0e16336a03fc331017a089c18182830a4900160008005076202f418882670662089c1c38d6f164e1ad41418ad8800b02f41888c9b017a099c1988227070e0a2444d8c168003260403f83a30a6e149c1c483850556377c1468001046202f406e81430a8218640028c57025631d2002c0010c320e241c28ddf017a09941188577072e00dc2e08cf10526030c69a87c1000a00242dc833a8a83322c6848a111c210aae1d182ab0a6f1d4439f84bf802a0b1a1d1c0bd044e0e241c18289050225b41ca40018002351403f8c8507120e146ef8e0b1b560e0c3cf8d03184a0e8c0c980f680ff025425f400180020a3452f807e80030a3400082a68a4f0e0c1c487768a4b2c9c1b144bf800201fa202c649197d0cd624e84cd038a104c11b849d0972130425f83bf0a4a0cd467585272416101400f844b0e22148461785872189149e24e874712d23142292c8bf18b9146638887171339142e2c388010809142625c93ec80db01b403789ec8a070054523409b81ca026a277c4ef034e06947b644ef98ce44ca26dc1090f9d12c631d9228894f00cc016803b1cc112860d381a31f1d121645291c91b3511c6381900688cf0b5416c8b3117061ecc51641cb8af6072c334446384d23e740168ea081d703ac8e642c18bf20b02219c75d0865058e1a0816288c326e424991bf001e0044591422f8afe08ba001c00323e111761de854f11650446088939488af4ecc003889e88a7147c28e8654888b1c5c2954443822614ac29184d50ec6231a089c49d17221c5c3888c1b03e9044608981110b6d10ee3f686ea848f005412343efa42e4a02051c57f014504062b68100865f1f4419743dd8bda24220a1c015028504f609e828a87b3081426d424782862782080c5610201086610c824687930d2c49143b9802a0abc0a182a6858f18cc014862c84b3119c26641fd802a28820e4c1fb03fa27aa0a1c25907720fbc12c82c7054a36b46c581c907ba0a6c91b85f107120f242e4821912ae050c38683d9159a13541868cd512e50f662f8805707660eac755848d099218d445b43b9877209620e4c5c92102015c12c83c9053213bc1e4830d05160a9412c80cd0392121414d82990b9242041ec8219110609144b9852b033241fc1fb8c9e87bb0f7412c43efa66e07121eec389079206aa1dcc2a52419096612c83b903324e0456f43b98516096612c85c9121217ca12cc2a5079217241f785f1246e0f741dc8057076646f400782a30dca2b0c12c43dda46e0f721f7c3ef093e126c02b8ae48287149c0a143efa572015c10c85e509a90f660c183c90b9217cc484892528190f2651185870e2a1c3c152896d0b9208643288947106d0c66384805684d300bc01c8e8282372dfc3ac8b8281172fc42718565011611c4638811a846f10340e2409f9d1a40341ec809f1d19028e03c8da10eea16ec1d1850711dd027e7e1900d013e3d041ed8fe9114e403c30c83e301463fec6358ff10b761cf47d2409fa01a00ac07282371fe201e404f878f0f9230547d24237a01a318c1ed86f91fd1028e7d28fad04d2012c2cb802f0af2318c21482230c561f043e68819046e2fb40518f4107c23f8c02086f9075a229c7f88475201e38ec246900920062a1426c831907dd028e7d68bed005e09a411187c510ee1f243c787c11032318c2bc80a3201e0f241ecc3e11fc50f2637c85dd1fe1)) (q (ReplayFast.packedGroup 6 0x6640ed41038186002c064d29f0389030e029800b00460e3400580232432014c9b592ef248600cc146819917ee076a011c0230d5e10b4061805311be2b7a061c0530066002c06181031b36032499383f48207014c019938117ee002c029838d051a4bbc921936b01861a4c0ed40c9801603349c0940d01ed030e02980330016071422580cf253e4e04a06829901ed014e01980c30016366c066940d00461abc1a7805302060c6c09480c882071b7402940c380a600cc00587b3067a030c0818227266e468c2238262820700cc011810305b216c44f68cd3144d040e5148a75177e01a41f340c3969e0b64507405395be00cc011800b0f662fdc0618af4806700cc5d280330eda04dc005403380461abc019834f06a900ce029800b006607149414033861e005456f8b7d0016008c357929f051a0a645ad832f085a308c2da80151706093436c875f142a297421c8b731a2a3a449c5841b11ee216c0e780330ffa12c41ae405395be040c0298022820704ac01140538016014c9788b5a80a71d945c1898f13162df430a810300a62ef454f4103802a2df450a82050eca2e0c5bb85b50499014e0c9876517061b6400a8a15040a263c4c587370eaa002c23a8a5d00d204e45bc8c9116f613fc0be816d07ca10e468a8e9109c2014c081807900661f9209cc2050272343421492ab166504de30384be82571abc21640eb8a86217443e87af10b61ff407b8b5b0db205d41fe88f7198a30fc8e59239086a32c43ed93a681830cb45be409395722db45e489b313624bd2011c00b0046024c57c8bc9018228ac16c8bc51702181c974834925de4c0421485d517822db41fe8ab88183024c00587b31701024e01180930182038c00540c18182024c00a800b01d618440e2842b23b503ae00580cd25822c2c064c0f7087d030604980c115f6002c066940d15122bd4286801515ee1d6495492c1051a2b740ed861b11410306049800b0c22071490c8ade8127024c5da8ade8127032400587690c0e0b1c0cc4023804608ec0118093018203265da8d9a818348dc56f8b7f0cf6002c97b80cd281a48dc07b8199019a503400092a902861d8c49b86e305da236426488b70389008e00586070046024e5e28af905b22e0491b8a2a8047002c30586070c1e1d0c00f88c50cda008c2f8841700ad008e3a1891c8017002c6118092801703040058093002a28b459882d315f5002e005809300464a440498015144e2bd41698b2a8047002c04980150eb60304980901310122ed406480eb025604dc199885f004627cc1698a92826f024c00a8a0f05a62c3a095c093002a293c16989ec81d71d6c5448a4315a2132c01140c9812600545158af905a62cba060c00b2522024e0058093018226b44d48a2913fa2bdc0648bc7176a4de41a3894b178a1d5439c8737101229d45df8ab70046217c34b840b16d64f9c5a740c98182024c51489fd15ee39b400540c18126002c0608a0905b22b240648e6d16610326060809314120b64564800b176a4de41a3894b165e1ce45278b2b07162a4c011843d03be216c12487fd161e0e4c19581591629030604982d705aa27fc06089f311a6002c1a68a2713da28ac9bc8e6d068e1ce4516838b0192008c0ef8a0f10b60cac1c987fd05c6331450940c19296002a049c00b26d204ac04980eb026e0302095c00b025648dc0a68147176a4e049198331067a1d540a88467178d05460a882d516562cbc587850d0b62212a0a8c1fb178a2d3c2288bbe828f002c0959237029a2b2457d893915ee2bd45da938115f20cf40648ad082574da400540c98ca6217c44b85f910c6216c286852f0eba0cdc3fc86910296187c7d493a1238204ac06485970b561b543d340938772002c049936901d702c4060c9551511024e00580eb16164e040a3833d068e053404981511342093c36e8afb15f22b440608af482a3002c9c08347029a0cf4105830b05c6054436e8afb15f22b443fc8af482a30004127896b10820234993414d94ea293c16a8a42828f002c5948bb105aa0d1c57840eba46e002e005877704620d0c5be8b7f163a17e40758b8314ba26345c0822d077202bc05491d5247e16bc12485d51682173c344816b059503ae005877704622e0411680eb16fa0d0c58e8b7f070217e40a38a9f0ca6217c44b885b14ba26342978757247e16bc31f8fa90d120abc6a78b41015e173a0a3c00b13ca1dda075c00b0eee08b41dc88a700ae0a2a062c5d511e9002e00a826516fa297450a8b1d0172097c116806b08723aa49ae80951682002c54f833f12ca5092005c01504ca2df43af8a1516e6217c3d4843914ba01ac2978201163a02e41c0800b16f205345d58168801703ac0058b7b16ea064c00a826516fa1d7c1188a1516e6216c3fe8a5d087201ac9ae8b410c2a137c11682c302ba08ec9988b83065a0efc19f8e5111a22264062400b802a28545be8b1d0172099452e806b1d52026404b875f04622dcc42d884708720e044c7898b04be11d411682c302ee49642808d1b028e05240058829107208ec26e8b8308b2054495940eb802a09945be875f046228545b9885b108e20ac52e843900d64d745a08b1d045a0b0c20080eb1c5607145bc83b50c621bf49988b83089a27c45bd426584622e0212fca5d0462097c10082651702242c5c1875700d60a2413589530459) (ReplayFast.packedGroup 6 0x20e441987cb10a62d0c24d84a319fe219466142639bd238b41ed8c34849b0cdc0e681d70e560154456936707b64d020f2c1e5175d08be11793f4831b05341098043031a097a0f2c5310a6614bc5db845f1771063629a8b1b104a21545a1852f031a060467f418d89362eba0c0c53516364ff4414414d88ea084c021857b003a14d41268181031a07940a68263038a14c4297840f17862ee43f781be829b14d40a68263895636f20f2c213008600dc94a81e5049f00146af40558a6a14cc02a41e58302063423a84cd0972010c0a682130af614d42558c2d07aa37820c6c1e5049d06060f2824f0de611d40e285210302103c274852f09aa306c067876b16f9060623a86f30a56317429081c50a6614bc1318bb70566273c25e8181031a112a131c4750de614ac62e81c5003a104c26684c10972063462890bf089508b670186f907b637a20f2c213090611e424381e51b8a1fa465e41e58086084c37f857b0a6a079413187e9195e1be411642638a6614bca078db683cb098c67386ff006a35446109097079e14d4299804d04da0ef42a681e484c71fa466483db180d08b62558cb4808700741168dd70086093623a8ce2808700741168dd704c637ec37c8e13008622a471f404380f2007410985350a6209341f58ccf104a010c251877b237e4fd42ac940084c7007472483db1891093603c85350a624eb4126422d8426160400e82631bf6099471984b904d6384c1168475099909ae25c840d0ea5099600e82631bf6084c2c0847d045a08dc7094263803a0f4c724414d8a6214bc2718bb881c7127c071814d24ba12ec27280ce84bf00146a8424f800a358a126c5310a5e144a125c65b0c461b442c084890459091e298852f0e96120c4cc423d891a31ea11dc48d0bfd08b6727882119ad0076002801c83c712e40f1401d845a084c6308cdd0b0600d411d8d630f86354415c86d30f821f2440c88151c9e0ea46ab847508fa00746af423ba03635442c492b9075e11d464e823991d22192119c233181e09f4682423384e609c4621423189061224661422d854a084c11180051a7235a44538cdd1aa200f442c87c1103233ec6ab832507a6354a111c0050da5084e0028d7084034aa40be824e82d301ac04c879702d1075600a861282f717940bd416f80d6080442f88610f5246d40b781d5013107f610c834e83ef009c23488e483eb1a04339886683cb15fc17341cf89d6073c7dd8479013d077e111881e83b7419c0d28f9e839f13ac23d848721c5022e142869505150006000808a8227000408941bf8002110a0d9c0010a1506ae0008bba803b000400e418d8002482a0c0c001063905f600081aa82db00040c6416b800219920acc00103ed0236000808c82a3000419040db8002036a0a6c0011941052600081b2827b000409e41478002244209cc0010b9904de000890e825700044ad411b80020f2a088c0010d91040e000859e81fb00040c040f780020e92075c0010c89038e000856281c3000454040cf800207d2064c00103c9030e00083c2808f00040d889cd036e011a060c50d03fe32ec90e8c3e8133080497140978b42092a049c78d15d901a62a38ae080a729740348ade806707f4215402380020442010c0cf01f9006e10181fb1569002e3c085af086e0bd2002c0e3004600140298b80800b0014005802301c62df400d91fd1681006e1248a5c800b0014071800b08524aec50a843916f900160718021000a040c5a040058042038c5a080e3000a005400d8033012e046c011800b100a08e468085f501261ffc5c0837d17062dd45bc86d90a6a1a3c4374093800a002c01182391a021d246cf828d012e038c0498a9f02ea0d5c171833f0651025e00280230016025c11c8d9f1a020cfc4a4409780420014011800b01922cfa019c02101c6008c005803316810086071802114b9014e1a5805280430dfc002801501c6006c08d800b153e2e0c04b80211702089c34893371b3e34045ba828d053217d429a8e7516b5025e0718a9f03f6006c5c18005002a2dfc08d802300160ac435780c316fa03048ea80ea8127001407180230016032407b401b800a038c011800b003611cc0828143044e0f2452e8021861e0054049401b81c6002c0118005020a08e45a0400581c62854071800500362d045bf80e30046014c52e834b00422e0200dc053067e008a002c0e3000a002c00d80c080670cfc29c4005827210a409b812b0c2a002c002801b006500160718615026e04e421480f7000a008c12b800b0562297454f898b131e2d6c50a8b7d05ba0df40ba91b90a5e1d7c94587e30b5a025c07280e10132049c3be8149175504e607181370016181c31986310eaa04e40608b7d000a4a2c54f8b8316b621743d7885b0ffa08cc61f41398016181c31880e3026e175454f8b5b170610c45be41378016181c96081e9026e348439441378046002c4ca86290bce17b4303801f05324b048eb81e9047a15bc109864f06dd04ae011800b0696000400f869b04121da430386cf0a76226411e82828253000449b410380460d1402940e380460d1c14540cd8d0215ba064c0cd003e06fa061c9952586370c123409396fe2d0477b8b8080a70a2c01140339456024c5e040238016030c019802305320322019c0530066002c07192431b35008e081828d018610a4029802326d6)))) (q (q (q (ReplayFast.packedGroup 6 0xf3437584b918f500ee01b801d000208f401b801d000e314c1098531031900c60028c60803b00040c08043000200741098deb25ba1234018803b007a38b47198e27184e08b201ec21327ea20e43e5804d007a4e2471c404d803a342c60a8e48807b084c0008043279a309c6828cf307b61be4676403b806200040218deb000e00741098ccf1992330c61383db196a1be46574031800e301c00092dd0002084c298824b280d001e3f48001808600dc00e82130002001c01e8031007631b46eb8dcb090e11e46548dc519ce01343e09230809b1dcc40c804d07d236f2026c1170806078c1cc8db700aa347a01dc031007a0004021801d0426120c23e8e3f1c4e33fc91887c110320f541f48072806300f4026803100760004026803d006201c400e82131c7e48c403f87c08077084c2c083a91026215400e85310a5e00ec28887031b6101fe1ea883100fe4fd400e8213015200ec0028d6c8153010c00e8e3f1c4e03fc0f18e0680ff00741098def007637ea038c01d042633fc01d8d0a809b001c0008037003a084c298852f18da375c6e586ff184e36f402687c110a214540c98403015232a2026c03718da084c00e8dd70002372c6138dbd0dfe001c298852f00e214540c9840319520134061889080e3084c00e8dd7007a215c3e5814c809b084c41893f51b8a1dcc021801d1bae00046e58c271b7a00f4654804d03c636da026c5350a66013422e403d98420004109803d090630f201ec001187a01c401e8c0e80e30074109803b1891001e0f280070002010c01b801d00e231b46eb8dcb195203cc01f80af01de01fc6e2414da462339a077c2130dfe15ec9fa883101dd02be000800700e2010c01b8c6d195203cc07a8475281a05aa038c043006e084c03880af090611f41188c811c4e00fc079807e815f00c4021821301fe00ec703823707aa37ba01dc581007501c600e8ccf003a010c01b8c8d007e03cc0388e3300ff50346dc40718426007471f8483006216041bb93f4800f0374000801d042614c409281e5005a02bc0b3814d0b0208c41ea84db00fe35b413b81ed000e01c20a6c1e5015e059c06e8213003a375c2bd80011b96121c6a8827708ae339a057c1e5002a000400e80af1bae363c0b68d511ba214bc30c827b160502be0168213024a08c42c0801d0a620ea4406883107aa1bac11d807f842616041d4881310aa010c07f8b431c4e01ce703826b1bdd00ee1db8b428003084c00e803b1bae01fc0008d9d0e02007c021814d195214d429885330a5e02ac059807317a22f8c5ee851b02ae2f640a384810cf211a46e240738a6214bc28e9285172d000601d804300fe05346548213003a375c2bd853100e6308467381bf0a561bcc12387c10f8a20c443b86eb1b8a00046de85bb0bb61854057844a848f00ec109888f04da35420dfc03b008601fc0a68ca90426339c298848b08763712039c03b008601fc0a68ca9042614c4039848b1b8a1bac41c80c38f9602a64328ce680e7010c29586f3007601fc109801d1bae15ec29a8531037e36f42dd80c300e60fc440c8875015208be64785da8187010c2958523007601fc0a68ca9042614bc05a80f501e648dc5c584811b8a139c12c80c2837f010c03f801d0b9606fa01dc07f008600ec0a6c1bd093e008a01dc043048e08dc01d8c0707aa32ba01dc03b042614c4244814d045e0f5461a824b8876303a117c043046e084c298822f087633b2123c2130a62091c1258c2d196a0f542448de1049a380c21d8cf2849b14cc297848b09722f52125c03b0a6614bc07f9295176e12246038cbd07aa50da123c01d189208ee1f08e48845f00741098caf1bd237ec244814d01fe378201dc0310076301a0f2c005183101fe01b8c6d00fe314c01b801d191a00ec109848901fe31dc298814d18f6063621d8c58829b14c4297848b09c62f5a07fc3e91042224a03fc037003a323462c814d18f603fc63b85bb07d2206443a807e829b00f401b801d191a084c23e822e81ff00dc63484970a6214bc2718441194e317c1b48c6506a62dc203fc037003a3234109922f18d1010e01b82130cb6010c07f814d0bfe01fc368848916c21c1a0c0c47525b9053623e8deb0da103fe02180370cb6084c07f86d1029a17fc9fa88390f964b74254870710ca19720a6c043006e196c07f86d10082124c1d640ff8086084c00e86250af614c432e803d01fe17fc1d4880d10320fa431184e309162eb207fc03d045d010e109801d0c4a1aec021807f0da22d0c42a88130f6a197203fc213006e196c02087e90e0e0eb4298865d087608ea021c21308f2120c24385ff0da2098c38340378086084c00e862501fe1aec32e80370e0e121c11c40378dfe091c36880370bfe12640a6807f0bf9053635f83db0d8d03fe0218213003a189401b85ff091619740a686d101fe1c1c08b81810c4611b425c85fd07a61afa0a6c0370bfe11840c0862281ff00dc2ff848b0af602542988533074e4794244824b101a204c2718ca70ee603fc4388bd30d7212e417593a70bfa093453d4037806e1b4451c88a90d7500de01b92948087084c021818d006e4a540a6824e831b06340a6c14d0a5e0792131c499221d063612f818d029a010c10982631c064fd441c88330f96214c5a18e071a3a32d44328cf284c7097c0a6804304261be4671826327ea) (ReplayFast.packedGroup 6 0xde01d80310736054c15781b5037a02cc1548d4f00461c4400f9285007a268c0a38043053a00dc06840438736054c01892850076279400c80230e2e28141ca403d8272174a01dc027050900de08e80cc804f00c41cd8153055e06ec0da80b30552353c01187110e2e00644f2851900ba00dc16281f5004d00de1288159027a0b0a018c39b02a60bf44b780190046279494286730d020c1448c8031059e0a141ca40318736054c0118301249e0c1448c82a905fa25bc00c89e5250a19ec01883951bbe1a549298a1d27de0cfc2138a0d23460922018c6810cf619cc018401980464a140c1838f00320aa451b8cc705fa1b8c1eb81110d020c14180891914762aec018c1f503f900661c78023060a008c33d8183055200dc05580b317520e3c1cd802313ca007c942803b008619cc34086830602493c018834f13460c8c10c86952786157c12880190cee345a018c257067e00f401880d903e900c60c7808b055a00c421340438306101a01dc18313ca07cc4f2844b00460e6c36e8191007500f622391a30077087402a8b5c806f060c157403180b62d4a011c38f02be008c784802313ca4a140dc872480470d2c0114027858a03f2011c38f00460abc2f789e5250a020415780238166057c018830b0076114c0dd851f004e008c4f292850de6064c040839b01560aa42be8de3007a010c12986e503564bf4212803680874a14011802700620c2c01d89e50102147c154839b1bc600f42be80ab08a6007c37981931346051c21286dd006e0e5403440378dba2fdc00f82b1053a4cdc2b784470b1e00dc10a8fa70ce22fbc2318bda807b1584499834e8077009c4f292850e4a17bc0404037a04a3ee413c90da8063060c052402780460c340de8135027e0c249398ac309a9008e00f80230062009c1868083037a27340a780590969009e0188023010607840f489e5003e009c0de813505fe22ac0a7867902a1009e1a080310046020c0f081e9003e0c2c0e182f10a3a147c013805b099d00c601181ef03c207a401f8eaf0386058c7844023803e060c05580b30e4a1ee40a3401d803a008c300401d8d960072011c01d0b0e4a1c00e86cb006200742c38769002a0a941408103174a258c01180370cfe14ac1838199038a08341fb929f13b6311405d907e806f00740188281003e008c07b81b30b0e0a944b18899015602cc33f8307012e280418f84cc804712943f9802280630074365828a803b007445380051d8d007600a801f0bda179c3b4802911e1004e0d28fba800f45c48b393d31fd9000601e80130002001c00e93971b6d007601e800700e237d2003c223006e007401881e5000214d4003803b009a38e46cb8e2d046604cc23b8cc9094a010c706840d18d60a1c57e404383ca365c0998cc9000208ac021404d80e2007201dc01d0076079201bc01d03ca00dc01dc3e11a0900de01880370812096a01bc01d0062079401b83e11b2d00de0008037091e142201bc01d03ca045c09087e70f8e0f843fd8cc91b0e10240398167062634ba00ec03103ca0004299801d000e37446738d8f1b9609d401b8dc5091e12e4284840908de0a1c68f933d1aee0c445694037803a37440f28ce704ea15e40188d8f0076000400e8ca9094a37440f28ce7182a1f044188037009900ee0b3810908f64eca018c1e5000200c4365801d0da237446738007060a372c65480731b8a00ec990883880e7001c0008649091e12e4284826b08d6006408f92a513420f32018c1e500620f8435f403180021b2c003830500e238e4664803100aa38b2018cd0500621dec409829e80e30f840f24055891e12e4268404d8002013418183b11aed01360098001109e32a2021c3031b0d00c623f93b8802714c42978bb90026088c00083350026010c1118001009a1254272852b088a00c406580bc806314bc2998031176d013602a852f0a662edc0098043257a013202ac52f0a6a2e9c00980430446103c026c113000100c625d80ce8027010c2978ab5002600c40028d63034a3272021c013038e088c0008005007a0cd46a9403d800a010c6b44013800201cca0e803d0a6a14bc5d389a500e2004c952804d0c921a0443c404d83d214d42978ba70002192465f8426802714bca0e803d00e24ab45b4804d175e049400086590e5a074c0e6872b1786015403880050a5e14d45d3941d007a049400981cd03ae076495b874314e601fc4608169144d01fe000840500e501c629789a50a6a2e9c026807f0a5601c406b80d3139901c600080730c92013492885350a5e2e9c4d2807f0a5600f40928149098a05742138b4d10f219f4038407f80e614bc4d28535174e0004324871b0e2e038c0b8887880e70134a0e803d024a088c00085350a5e50c45d38baf00e601fc38884f903d20cd495e842680ff049401e941d0a5e01345d780730a6a2e9ca188223000214ac19a82b280e71cc42978b690002196439681d3039a1cac66f81851786015602a8ab4807b14d4297803d174d01c62978bc1000219640e6872b00e100f6111840d007901c65ca8a72807b001401e83a716a501561b881ac809b1294000404387a600f6000870904bd00ae015809a807711ec9dc40378c86043c3a7401d8e120002003c335000314c41098037000200740038c53007631646438bff182a1f0441883db18e60eb41d5800d0aaa)) (q (ReplayFast.packedGroup 6 0x1e2468007000600c494385710946031401186f9006d008e2468007000600c49438571094611d406283b5006e071420080231d3e3e6c483903c806f118c7ce85a9207d00c6002902680071c24251803100060c2a018c70909460c32001c709018a11d424684a30936001c943804f038a104c37c8571008200ec018803700d20724a1e800311223a043e5923080d300e42d4805504ae48944a240378df24a1c2b8809f021200dc8ba8f15223e09d44ec4037800a01a485e4031873a0cc4171820f08ea0ed401b809f1e5245c47209195226e042401c85bb04ea4ecc22791f102ca05840c981970f821f3403a863d009200c43fa8317151e4254030922511fa05b42db88688093012403e879a80eb20c41ce87bd08b2165c257810d212900de1ce820f0c7201d40e48eef223a27148998da7021230542dd821f0f821f1c3de86fb0dea20c443885910b26116401b883f27664e3c08a4075916222443e5923110ca3a1a01dc5d508ea016c8c58ffd231e3c7c8b3912b04ea00e42dd870107a2186401d405b80b6027c8b5913100d300e46cc405b8dfe016c7878e85007234ca02dc6ff005e016c699916880b730543e2887704ea00bc37f82210f8e21c4334854b0aa2016c7e885af00fd016e2d791a0809f013c7f9917f1e2e45e48bd86ff182a09d43e3880700d2069c1bc404fa50e15c404a83b5009e016c04f91871e3a042413a844f034e44a202dc3b5012a4a1c2b8804f04d21bfc02d8e8301d23fda02dccf500a9013e13491811e3246147fa82750442087c31c8109089e1f043e38701276607ec41888710dd6116408a8177271e1ec40d740078936128c2468475018a175438483b52336028c1ce800700b6460482f8f19230a3df47fa8e190ae6305413a820f043e18e408487c1089e1f7c28786fb0dea20c40ca819d02c21ac422c84b7095e211441f810d004e00dc84480df00ea013c05f82bb018d016e02d8f7f1e92399c7c08f3904ea015202dc00521b6409437f8005170e3ee2003c0a30946466c24d848d08ea031438486f9038a100400380dd01fa027c08481a500b6001486a40fd800a11d41da857b0dfe008c8118b871f6d03762ea83b511d603747a380231ea503760028f5f0baa23ac1da80231ef6043c08840238dfe18e42dd84d9150a209440c88710ef6215443a866108b6115428885170bb21a3c08581ff2595001e1ce919b0baa0ed400388eb1cd63e2c79d8f8f18fa1e647a68f79182a087c0848639041e16ec3e087cb0df61bd49d987bb106205842c8859308b212dc4218022800f0e742ea800710fe41b47d08ea320e2416408486390b7601e458d88250ef61164257810d203208449094007800e3ca48b89195163647a460a4007a51218e41da87c10f92206441887a31636001c8b68f111fda087c3ef88c923c618849598419271d028e24d84a3091a031438480a31f063ff48c7917920ce219437c81c50f82459c2008cca81471c2423a848d0946126c07e80c50226028c06e86f920ae3c3c7f588e9182903767f9905d047245fa051c709018a11d424684a3093603f408980dd20ba3c5c13a80a281bb1c2423a848d0946126c07e811300f216ec2ea85732336047483581db0dfe071420083ed105220643c88875013a0374117411d800a028c13a8ece82273d2c7c48e6904ea13f47b5410f821e0152088cf390df23cda087c4f704ea426c733840d1cc9040e82f86f920b1034e069935e818b040c0628bf682074c942148ce30baa18bc08180410936128c246870917ee05f45fb842916264c9c217865700c22e1415f859d244a20744344103a50e15c40818ce3094611d43848005021e40ac7df90ed00aa042437f863912ce1b74444810d106235d2087c00502061c2430b83e30bbe3b5a081cce3091a001486f83e31d9d03fe0028f5a81fb41a47c28fff231608e48c840f78e1246248c18ce308ea1234251917d00aa3fe2077cf211d163cbc02a8f2681cb055441d40e3808202d44538d4e81b3411402a912e81af0724380847081a7272422c40cf800a3ec2061c361095902ee0e08b9c80372a7c06180cf13e6005455b80bb003628d2067cab50186034c05d8331019e2a5c002875f040a10e45b98cd1146a21840f0806b067246d40788a8901721e7454940d38186001455a875f08722dcc0b78a34819f28d4061833702962ad4061875f1a2a006c4f98015156d033619c86911c12052c114919c81872a7c5da8ab88037001455a801b001502ee55b8005156a28d400d8339066e1e045448a970bf24cb454940af82864aa2001c5830c7250f426c8889112220c43e5800308b502a600b8bf4814b007445e409b882a051a04bc01d0ed20512021c061008501fe2bf888f0dfe3a52039cf030d7901c600c852080d3448c8949121207e015601c805480b70d643c48b8e805b3f04870802d00b501767a88f3f1f2a466c02a8f8680b713ec0e78fc121de01548164059a0b63fbc02ac88f0f921e8c3e0883110921bac28391e2809b43740728f828087249c0e2403d803e200201dd02721c2434c0178d32800300044434037800221aa018c0010f09009e0008792804700044364019871e008c01887110e2e147c28e839b02a600644f2801f250a0abc6a780b3037a06d4013803b006e15542af856105220e5416883f3083a268c18086a70245) (ReplayFast.packedGroup 6 0x3c0098001083e181414a862e80272fdc00180f8801f18bc69084f109ea07a4902889480131fa4186400380061fa459e40039bd601044cd8013001e01044cd800300464a1c96e81c50aaa1234013800301e6079c0008041250e1574007818900c6155c4cd816d00121b143668341011e12b2013d38d00824c8c0b6812b09e637dc50b82a88047008c00780411336000c0b68001277e4c9c013848d1ec6155401586dd07de082c3548006805700541fb802b01f60daa015c0e104162b7a013c4f509e61d0c044943907f1008e0588002801f01044cd800302da0004007928701ea00240e2855706824dd4061892a801f000c0008041133605b400785690026008c05888e0804700541b5800701f5004e4538724801f126c0388a7c8013000c020899b0fd24c8c0464007800a33ba001c0031c62009a001c0271bd60004001800726a20d143554007a5ba020c0448087010a005c14280411336123425184f3114e4a1c2aa825505624a8464c844b17ee206c00783fe8007009c1428deb04ae007c020899b000202d40ab8193114e4b7423a848d094613242639287272216842b8855708962fdc00184630e26001c011801300aa016c00440038c5e02d400c8285003e483c1fd934f005605cc16180a700060f02015c23f0dfa13b40fb4027a50e155c2b892dd091a11d44538deb0fd201044cd800101c6479c0139391140a1da45ce402783261c942258bf7004e33d410d8022804f31540c287430821008e82f8ff526b245e2009d0651f3a418c81f807b20b9001e7fc809f1f3a07241218ff2800728b45e3843d178500060038001114e000c48d8013270609bc75b40138e12000c00088a7000e246c3178deb01ee2fdc0be8b12800f004c00092870aba15c496e8475114e37ac02087e9000e000c38486f9005a008c8cb809f227a069c0134023804600ac01a802f1f46069c83740359d16069c793402f8c721c94017803503be21243e080d71062042406940359d6a09d40309193138e2382016c193004e00ac011d04522723bcc13a8022805700ac8058fa31d16035c01780e8805700ac83789071d4d00ae0848039089e16a48c982751e4d009e79790772332027c13a9358804744d406c81c88027001c0018001114e0014870400f81562382004cbf7089645f2000c00109364ae415740018026008c2c491bd001e1fa48cd92b908ea001c001870900020024013802b0b0650f438185a9112221243e587831caa09d479e402b813e128408481310f421f1c9cc802b05d2089426b8a25222100ae73882751f25009e38487e90046004c00180070002002495c847503d604240138f6f22763bd40d2857904ea113a013c47500aa095c4a288f9057d00260e380091876006a004c02d1e6206a400d4001838e16248de800f257211d402880011e9a41047d081a3003500068cd83b5000207ac4e291372266042444788490c72160c3e087c7276620c443886eb08b2045436b938f0d66495441e40018002027c8ca8f8f0212061a000d19b076a160c0008109004e33643d08f8b0f8e3052000c63923363cec802878304ea18840f887c70f8a212435986b1019e201c3f086f300020dcc1a882a70b924e4c15186151f7a209c15882de8003212437b86f31e761e0c3e287e10f8220c43eb8cc10b0606840cd8371056a3f140158009021600d47d78297248216fc158800111fa0adc7aa4035a72618541d0882705c100ae79d85830c72116c22c84d7095e28940868fed1eaa012c2fb40278c720e7408491e319c234f409784ef033e31f43cc8161182a1f04418935f0dd6116426b938f144a21147bc8049004d004e00380130e12008c2c491bd00a2462c01583e322f100ae00380131f061fa47fe8709231e419c01192b908ea16248de8051231630543e4878f04ea15d437c9167009a437403c84570056049c03385f6805b069c00d40138026001c07f4013800e001486f802d000e1fa400280350026006a01ac035000a008c95c84750fd2001c0c98fbb11ae305201ac005000e409a016c005004616248de80070e122f7a011c7e9000e000c011802d1f0e40040d28031838e006a016c023000e000c3848ce308ea128c018810d1d6a466c02e802d20e63e8c7539077203a18e4108804b006a416c37c83e320c500d6084839d00f21de439a402d99c6128c23a80030e12008c0188007021a3ad40778005005900c667184a308ea008c00380030e1212bc01b80311f2239bc13a805c80631c2400180070046338c23a84a3095e00dc8cd8035009e016403c84d90076027c0188109034a06141ac8a710f1201ac04e403b89b201e431c803b08aa20cc41183eb080200cc0e28ff880b345cc8bb827500b1013e38480030046338c23a84a3095e00dc02780359d1600d4797404f8df2338c23a804f11164662027c0051f8200ee31c8109025a312a01bcf511f4641dc01ac1090c72116441c87a50e8900c67ca809f034a006a011c00700061c247c6906f232e4634671863908ea128c80391930212008c257845910721f2c60a8f26804704241ce906f006a083c0869093085e3c9c025888f0f8220c403b87710dd642a403c84d7198e45ba003c4b9091a0f12001c00325ba081a001c7090006001c002902e800f031424d8003000e040c2dd906d091a00c431c84752052186482087010395))) (q (q (ReplayFast.packedGroup 6 0x10426a401d8002082200dc001055d0036019800c803300046084017a3424f6c43d40138c5e00060008031005100360e2802c80030004006909b003900360098001001a2e140188280801b181400080d5266e0efc15f800d0c5217b40564011805a003e0088969002e00440008725001e509c0464017802241ec1aa817d00220ee400982a901e6071406581f505160c040458a3b1181004600883b9002a0714079936902fa4a8c14583050ede00ec308813710ce1a1464b4011802200bc56f4011807a2794214801500321ecc0088ba114ca2a9c65d885f10b61fd43fe801700362d8c14c81071b3e0b8c1778227062a2d1a00dc3fd009623da00bc7b3003e095c00a833103aa2a34350805b01ca3d642f082e3198a2d8a008c5b3002200640e29337044e001401e80150f6640544f28b8908520cb42a1885f0faa005c13f40118032071430892c3007a1ecc4f28b89002210a400d80190f662e0a00cc03d13ca00640078025005e1d842148b89065a150c42f8861112e22040028429170216c4039872f0865009601e89e506624e04196842913ca00f400c800f06624e045c487610022150c43088810092267c19c8b2517460b54012804502810126526805914cd006e5ad801b004a002a022c5f906a21d8421485430f6e216c133921f108e0b0494e82bd03a20a343bf83bb25622dea012ccbb10ba21f43d7850d06e20ff406086d902ea108401292390bae025421a84a70fb10066007802f002a095c01e88cf08522a340248b9f1186011420d80191a45012600a8a64807b00bc5be403b802200040b6830107720aa40458a3b00920b0c5a940199dca1964092803c801f004401492a300762c2c007801901ce1eb4350832702c6015441d401980220014761400f809a0ed4951801500761b7457b8b0b13ca2e2400784290662000436583410032024c4e986990db61d64286854510be2b3c41f882d0542132453f401988521b745c48011002a00641ba8af5202a151442f8aed14822a1c41f87011cf20a842648ae0809b00ec36e92a313ca2c2c00784291b3e0a3414c811880774a8c0088217009a379c08685a3170a130c15f84c1015e0a741a08e51007619bc2c6404d800a00445a9401985f243aa007c0cb00320414007800102520aa46a785d080331d8c065867b12a20064000814324ea080200cc019099204343b182fb0196005448e82af11ba1b8490740198ec619ec39280191205011600a8f2a802300240018010801f007c007403d8002023201dc2191a0100a60028b5280270004145401180020aba007c17b1245000601d8015005200ec1ee800f1a2600f40088045114e0ebc3e180010175004601e84d50076181c0078011002604fc13082a50166013a022caad0116004201ec34b0021004e01d8011008a003c009813b038e098495c4013807600449918044801f004401d800f00020112007c03b002a00a42f78011008a4ae4130848d0026003c470836a8023004402683188023013401e805107ba015c04091bd075e1d9c008833d02f20242028c1f9009b003401e80288083134c0008dd2807b005401dc03100ad005e037800a801b005c0068051003b0004140400d8c5e348401d805d0e76181400b811b001a00f41a7801d054d00f600a93011a620a9a01dc03b002f18bc0188aac801b00ec31782a50bda179c2f7801500ba18143038603007a304ca05800d002e0a8c6c2805f16320bdc0ee93a3009a14a4510804080bb42bc36f403b8c5e014436e85ed003e017401d824080bb15847078bca80a318bc2f68b85057e258c08688cb053608640ae8c2b05e63944028867518b5016e0068017048a12d2023d2e526a500ae09f84cd016206dc0d8801f119a032401f80470922045c26a8c97176a1b34015801d1409011e09f801f015600fc26a8047063d00ae00f80d10cf20e5401540598eba313a02ac00d015101462ac8100809f4aa412e404d988e036a024c015122d01061cf801a804f1d6c5b9400b94ba00bc539804114ea23ec47f89ed00164bbc013400b80822bcc539804914f2296c005801b0c6e0ff4025d29b0181002e53989ed040a010453a800524be29dc92183310015009e0138a4e809329740208005246e2bcc01c404194ba01045da8a76808329cc52e801513da01041a3833d148603b452a4041974a297201dc76d15bd002638480088063162425983b3000600141d08030805711248d1802a8073112c01540378f0e3b1a01ad0211d260f84815402fa70200865da8035006e1d640178021068e0cf43d980390b5e00ec456894f15e900e65828b370b6600e201dcad5162200e603782d51da500de5da802f004248dc105839117d21d541a3833d0f662c1c5ac8ac7167100d60178021246e00545da8be5068e0cf43d9894116062d5c5638b34805f29cc010c02f176a48dc1058331068e0cf43d983b9016200849ab8a770a7a217c4308897110200d42d780a1148601945254035802a140c52b818b14a10086214802114d500be1019237002a2ed4467802f006a0d1c19e83b901624cfc945885f0f522d446148af8806b080c00a8331000a002c1a3833d0f662bdc5a78b2d00de0332017c203176a48dc00a8331000a2f1c0058bc8802710a4009402d800a00ae1e080011d8d009e1ec91e0804701b41af40138066004c24d848d0002) (ReplayFast.packedGroup 4 0x2c796834f000e2e4475586dc800f0034003801989a63c2c998840d077e010200bc17f003d001e4708006801f029400280031d86002c5d2842c8017006c009800b012e1352005c01b0002002c145802b007e012a005c01b0006004c005825700021854002897f001e2d4c17c8985046e127400c83750b76005c01a400f803a4c04007401d800a006c01e8c230016000417c888d122600dc4c28045034e1c145554019a1820f84765400b800a002c769806b0026071400a8020801f0014008801900422df45c0843925f221848da885f107e1d7c10280050016007403580390132322419886c3016e02e45ba8b1d0f3a14e4308800f186625ea00ec00b00422df410280050066007421c8b81085a00e200ec03315be002c0108b7d040a001421c802d17061d6c0138c8910c22dd48da80f101722c7400e8b7d16fe003c0ad934e805b19ec0af802c802b000400a4045800214b2019c053004100b6022800f005900460088032809700449b6401f803e2fe2024c0110c95011e00880bc808b00445fb40238022008a020c01f11c500f60088d30805f004410640218022285200ac6050a5900460178011002a00848ea402f801200ba01dc001273900e67028861236a011a019cbf70071003e007844a80632e1453689d0805f00140078ec6804b)) (q (ReplayFast.packedGroup 2 0x14fa001c013012e002c0078007008e01141a7802f03760034000800309aa3cb400c802b03c2077426982a9198e109c02184b9135e007a003c00f0026025c26984d500164bfc1a7815d01d600340248007002e026c11a40178166002c9878017180600c449340078006004c04b800f0016308c56f800109aa) (q (ReplayFast.packedGroup 1 0x3b2c2dd80030c2a3a4c1b28c04800f0024003840d002500260148009000e181401d8007002a00340058025069d00360038013081a00a2003c0030002) (ReplayFast.packedGroup 0 0x1400880050002002c0118ed5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28584 : (runProg 6 (evenMask 217) (s28584,get4 s28584 0) p28584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h68 h76 h82 h86 h88 h90 h94 h100 h102 h108 h112 h116
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28584 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7161,(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R Z4780 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z5956 u68 68),Z1977,Z1977⟩,⟨(R u127 Z2834 127),Z6603,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3829,(R Z7349 u94 94),(R u1 Z213 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5050 u76 76),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2146,Z6087,Z2146,Z2146⟩,⟨(R u90 Z3009 90),(R Z6740 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z406,(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7631 u116 116),Z406⟩,⟨(R u90 Z1318 90),(R Z5303 u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2352,(R Z6220 u82 82),Z2352,Z2352⟩,⟨Z3195,(R Z6847 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),Z4496,(R Z7827 u116 116),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5723 u32 32) u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6426,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z7021,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R (R Z7205 u82 82) u88 88),(R u65 Z30 65)⟩,⟨(R Z887 u22 22),(R (R Z4868 u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2025,(R Z5991 u68 68),Z2025,Z2025⟩,⟨Z2880,(R Z6644 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3873,(R Z7458 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),(R Z5140 u32 32),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2176 108),(R Z6125 u94 94),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3051 127),(R (R Z6757 u68 68) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4169,(R Z7712 u94 94),(R u65 Z452 65)⟩,⟨Z1375,(R (R Z5460 u32 32) u112 112),Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u112 112),Z6256,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R Z3226 u94 94),(R Z6872 u68 68),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z685,(R (R Z4600 u38 38) u102 102),Z685,Z685⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5751 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6502 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R Z7049 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R (R Z7244 u82 82) u94 94),(R u65 Z68 65)⟩,⟨Z952,(R (R Z4926 u32 32) u76 76),Z952,Z952⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z6018 u68 68) u116 116),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2930 49),Z6697,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3942,(R Z7523 u88 88),(R u15 Z317 15)⟩,⟨Z1154,Z5190,Z1154,Z1154⟩,⟨(R u108 Z2224 108),Z6153,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3100 108),(R Z6791 u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z505 90),Z4236,Z7735,(R u90 Z505 90)⟩,⟨(R u90 Z1424 90),(R (R (R Z5599 u32 32) u38 38) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2477 u44 44),Z6326,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3253 127),Z6900,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,Z4640,Z719,Z719⟩,⟨Z1809,(R (R (R Z5812 u38 38) u102 102) u112 112),Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6543,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,(R Z7093 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R (R Z7275 u82 82) u116 116),(R u65 Z130 65)⟩,⟨Z975,(R (R Z5007 u32 32) u76 76),Z975,Z975⟩,⟨Z2112,(R Z6047 u88 88),Z2112,Z2112⟩,⟨Z2986,(R Z6721 u68 68),Z2986,Z2986⟩⟩,⟨⟨Z356,(R Z4036 u112 112),(R Z7555 u88 88),Z356⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5261 u32 32),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2319,(R Z6186 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z6822 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,Z4364,Z7799,Z567⟩,⟨Z1491,(R (R Z5659 u32 32) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R Z6386 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z6970,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4724,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1834 36),(R Z5864 u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6571,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3547,(R Z7134 u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7169,(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R (R Z4804 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2001,(R Z5960 u68 68),Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z6616,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,Z7379,(R u65 Z227 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z5064 u38 38) u102 102),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2156,(R Z6092 u116 116),Z2156,Z2156⟩,⟨Z3018,(R (R Z6745 u68 68) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),(R Z4104 u76 76),(R Z7670 u116 116),(R u1 Z415 1)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5310,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2360,(R Z6226 u82 82),Z2360,Z2360⟩,⟨Z3200,(R (R Z6853 u68 68) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),Z4512,Z7832,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5731 u32 32),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6440 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3372,Z7026,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R (R Z7211 u82 82) u88 88),Z35⟩,⟨Z922,(R (R Z4873 u38 38) u102 102),Z922,Z922⟩,⟨Z2030,(R Z5996 u68 68),Z2030,Z2030⟩,⟨Z2899,Z6660,Z2899,Z2899⟩⟩,⟨⟨(R u86 Z276 86),Z3878,Z7484,(R u86 Z276 86)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z5146 u32 32),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2180,Z6131,Z2180,Z2180⟩,⟨(R u127 Z3062 127),(R (R Z6763 u68 68) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4184,(R Z7717 u94 94),Z472⟩,⟨Z1389,(R (R Z5474 u38 38) u102 102),Z1389,Z1389⟩,⟨(R Z2399 u102 102),Z6278,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3233 63),(R Z6880 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z691,(R (R Z4609 u38 38) u102 102),Z691,Z691⟩,⟨(R Z1737 u38 38),(R (R Z5793 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u36 Z2657 36),(R Z6518 u94 94),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3434,Z7062,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R Z7250 u82 82),(R u1 Z89 1)⟩,⟨Z962,(R Z4935 u76 76),Z962,Z962⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6023 u68 68),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2946 113),(R Z6703 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3980,(R (R Z7528 u88 88) u116 116),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R (R Z5213 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2271 108),(R Z6159 u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3110,(R (R Z6797 u68 68) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z517 15),Z4248,(R Z7751 u116 116),(R u15 Z517 15)⟩,⟨(R u90 Z1433 90),(R Z5606 u32 32),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2510 49),(R Z6350 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z6910 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4684,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1813 u100 100),(R (R Z5816 u38 38) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2733 113),Z6554,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,(R Z7118 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3765,(R (R Z7280 u82 82) u116 116),Z158⟩,⟨Z980,(R (R Z5011 u32 32) u76 76),Z980,Z980⟩,⟨Z2122,(R Z6059 u94 94),Z2122,Z2122⟩,⟨(R Z2990 u26 26),(R Z6725 u68 68),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z372,Z4048,(R Z7563 u88 88),Z372⟩,⟨(R Z1256 u26 26),(R Z5265 u32 32),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2329,(R Z6196 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R (R Z6830 u68 68) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4428 u32 32),(R Z7805 u116 116),(R Z587 u44 44)⟩,⟨(R Z1495 u94 94),(R (R (R Z5676 u38 38) u102 102) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),(R Z6985 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4734 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1892 u38 38),(R Z5871 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2788 86),Z6579,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3555,Z7144,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R Z7174 u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4838 u32 32),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2007,(R (R Z5964 u68 68) u82 82),Z2007,Z2007⟩,⟨(R u127 Z2852 127),Z6622,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R Z7392 u116 116),(R u65 Z239 65)⟩,⟨(R Z1044 u22 22),(R Z5091 u32 32),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2166 108),(R Z6104 u82 82),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3025 63),(R (R Z6749 u68 68) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4120 u76 76),(R Z7691 u94 94),(R u65 Z434 65)⟩,⟨Z1343,(R Z5439 u112 112),Z1343,Z1343⟩,⟨(R Z2369 u38 38),(R Z6238 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3209,(R Z6859 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z669,(R (R (R Z4520 u32 32) u38 38) u102 102),(R Z7841 u116 116),Z669⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5737 u32 32),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2595 49),Z6460,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R Z7034 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7226 u82 82),(R u1 Z39 1)⟩,⟨Z938,Z4901,Z938,Z938⟩,⟨Z2038,(R Z6003 u68 68),Z2038,Z2038⟩,⟨(R Z2909 u88 88),Z6666,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u86 Z287 86),Z3882,(R (R Z7509 u88 88) u116 116),(R u86 Z287 86)⟩,⟨Z1129,(R (R Z5159 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2203,Z6136,Z2203,Z2203⟩,⟨Z3073,(R Z6772 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R Z484 u26 26),Z4208,(R Z7722 u94 94),(R Z484 u26 26)⟩,⟨Z1394,(R (R Z5480 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6286,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3242 63),(R Z6884 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z702,(R (R Z4613 u38 38) u102 102),Z702,Z702⟩,⟨(R Z1762 u100 100),(R (R Z5799 u38 38) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2665,(R Z6527 u94 94),Z2665,Z2665⟩,⟨Z3454,(R Z7083 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3742,(R Z7255 u82 82),(R u1 Z101 1)⟩,⟨Z966,(R Z4963 u76 76),Z966,Z966⟩,⟨Z2095,Z6030,Z2095,Z2095⟩,⟨(R u113 Z2955 113),(R Z6708 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4014 u38 38) u102 102),(R (R Z7536 u88 88) u116 116),(R u79 Z340 79)⟩,⟨Z1181,(R (R Z5238 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6164,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3124,(R (R Z6802 u68 68) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z530 15),(R Z4325 u32 32),(R Z7767 u116 116),(R u15 Z530 15)⟩,⟨Z1447,(R (R Z5623 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z6363 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z6915 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4700,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1819 36),(R Z5834 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2744 113),(R Z6559 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3501,(R Z7122 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z162,Z3774,(R Z7289 u82 82),Z162⟩,⟨Z984,(R (R (R Z5024 u38 38) u76 76) u102 102),Z984,Z984⟩,⟨Z2134,Z6066,Z2134,Z2134⟩,⟨Z2997,(R Z6730 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z378,(R Z4072 u76 76),Z7593,Z378⟩,⟨(R u90 Z1264 90),(R (R Z5278 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2342,(R Z6202 u82 82),Z2342,Z2342⟩,⟨Z3175,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z591 u44 44),Z4452,Z7814,(R Z591 u44 44)⟩,⟨Z1510,(R Z5698 u112 112),Z1510,Z1510⟩,⟨Z2541,(R Z6399 u88 88),Z2541,Z2541⟩,⟨Z3317,Z6992,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),(R Z4757 u32 32),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,Z5891,Z1897,Z1897⟩,⟨(R u86 Z2797 86),Z6588,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3561,Z7151,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7184 u82 82),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4855 u32 32) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R (R Z5975 u68 68) u88 88),Z2016,Z2016⟩,⟨Z2872,Z6637,Z2872,Z2872⟩⟩,⟨⟨Z258,Z3861,Z7422,Z258⟩,⟨(R u86 Z1051 86),(R Z5123 u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2171,Z6112,Z2171,Z2171⟩,⟨(R u63 Z3037 63),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4144,(R Z7701 u94 94),(R u65 Z446 65)⟩,⟨Z1366,Z5451,Z1366,Z1366⟩,⟨Z2380,Z6248,Z2380,Z2380⟩,⟨Z3217,(R Z6865 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z678,(R Z4546 u32 32),(R Z7852 u116 116),Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5747 u32 32) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6490,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3395,(R Z7043 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R (R Z7235 u82 82) u116 116),(R u1 Z43 1)⟩,⟨Z948,(R (R Z4917 u76 76) u112 112),Z948,Z948⟩,⟨(R u36 Z2048 36),(R Z6013 u68 68),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u49 Z2920 49),(R Z6691 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3902,(R (R (R Z7519 u88 88) u94 94) u116 116),(R u15 Z308 15)⟩,⟨Z1142,(R (R Z5163 u38 38) u102 102),Z1142,Z1142⟩,⟨(R u108 Z2217 108),Z6143,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3094 u44 44),(R Z6783 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4219 u38 38) u102 102),(R (R Z7730 u94 94) u116 116),(R u90 Z495 90)⟩,⟨Z1414,(R Z5505 u112 112),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6295 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z6894,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,Z4628,Z710,Z710⟩,⟨(R u36 Z1773 36),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2700,Z6536,Z2700,Z2700⟩,⟨Z3463,(R Z7088 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7268 u82 82),(R u65 Z126 65)⟩,⟨Z971,(R (R Z4991 u32 32) u76 76),Z971,Z971⟩,⟨Z2107,(R Z6035 u82 82),Z2107,Z2107⟩,⟨Z2965,(R Z6715 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4020,(R (R Z7549 u88 88) u116 116),(R u79 Z346 79)⟩,⟨Z1201,Z5245,Z1201,Z1201⟩,⟨Z2300,(R Z6174 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6814 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4336 u38 38) u102 102),(R Z7779 u116 116),(R u79 Z555 79)⟩,⟨Z1470,(R Z5649 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2527 113),(R Z6374 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z6948 u88 88) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4712 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u36 Z1825 36),(R Z5849 u112 112),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2774 u38 38),Z6564,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3521,(R Z7127 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3814,(R Z7313 u88 88),(R u1 Z201 1)⟩,⟨Z988,(R (R (R Z5028 u38 38) u76 76) u102 102),Z988,Z988⟩,⟨Z2142,Z6075,Z2142,Z2142⟩,⟨Z3003,(R Z6735 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4080 u32 32) u76 76),Z7614,(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1271 90),(R (R Z5283 u38 38) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2347,(R Z6210 u82 82),Z2347,Z2347⟩,⟨Z3186,(R Z6841 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z632 15),Z4468,Z7819,(R u15 Z632 15)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z5719 u32 32) u38 38) u102 102),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2545 49),Z6412,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3323,Z7012,Z3323,Z3323⟩⟩,⟨⟨Z758,Z4771,Z758,Z758⟩,⟨(R Z1919 u102 102),(R Z5942 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2815 63),Z6594,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3579,Z7156,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z7162,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),Z4782,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1983,(R Z5957 u68 68),Z1983,Z1983⟩,⟨(R u127 Z2837 127),Z6607,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R (R Z7350 u94 94) u116 116),(R u65 Z221 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5051 u76 76) u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2153,Z6088,Z2153,Z2153⟩,⟨(R u90 Z3010 90),(R Z6741 u68 68),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4092 u76 76),Z7632,(R u1 Z408 1)⟩,⟨(R u90 Z1324 90),(R Z5307 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2354,(R (R Z6222 u82 82) u116 116),Z2354,Z2354⟩,⟨Z3196,(R Z6848 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R Z4500 u112 112),Z7828,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5724 u32 32) u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6436,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3342,Z7023,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R (R Z7207 u82 82) u88 88),(R u65 Z31 65)⟩,⟨(R Z888 u26 26),(R (R Z4870 u38 38) u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2027,(R Z5992 u68 68),Z2027,Z2027⟩,⟨Z2883,Z6647,Z2883,Z2883⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3874,Z7470,(R (R Z272 u22 22) u38 38)⟩,⟨Z1075,(R Z5141 u32 32),Z1075,Z1075⟩,⟨(R u108 Z2177 108),(R Z6126 u94 94),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3056 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4172,(R Z7714 u94 94),Z455⟩,⟨Z1376,(R Z5461 u32 32),Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u112 112),Z6264,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R Z3227 u94 94),(R Z6873 u68 68),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z688,(R (R Z4604 u38 38) u102 102),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5752 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6506 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R Z7051 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u65 Z70 65)⟩,⟨Z953,(R (R (R Z4928 u38 38) u76 76) u102 102),Z953,Z953⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z6019 u68 68) u116 116),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u49 Z2932 49),Z6698,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3950,(R Z7524 u88 88),(R u15 Z318 15)⟩,⟨Z1155,Z5209,Z1155,Z1155⟩,⟨Z2229,Z6155,Z2229,Z2229⟩,⟨Z3101,(R (R Z6794 u68 68) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R Z507 u76 76),(R Z4240 u112 112),(R Z7738 u116 116),(R Z507 u76 76)⟩,⟨Z1425,(R Z5601 u32 32),Z1425,Z1425⟩,⟨Z2478,Z6334,Z2478,Z2478⟩,⟨(R u127 Z3254 127),(R Z6901 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4644,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1810,(R (R (R Z5813 u38 38) u102 102) u112 112),Z1810,Z1810⟩,⟨(R u113 Z2727 113),Z6546,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3489,(R Z7094 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3762,(R Z7276 u82 82),(R Z139 u68 68)⟩,⟨Z976,(R (R (R Z5008 u32 32) u76 76) u112 112),Z976,Z976⟩,⟨Z2113,Z6050,Z2113,Z2113⟩,⟨(R Z2987 u26 26),(R Z6722 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z357,Z4038,(R Z7556 u88 88),Z357⟩,⟨Z1235,(R Z5262 u32 32),Z1235,Z1235⟩,⟨Z2326,(R (R Z6190 u82 82) u94 94),Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6825 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z568,Z4424,(R Z7800 u116 116),Z568⟩,⟨Z1492,(R Z5660 u32 32),Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R Z6387 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z6972,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4728,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1837 36),(R Z5865 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6572,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3550,Z7136,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7170 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z4811,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2002,(R (R Z5961 u68 68) u82 82),Z2002,Z2002⟩,⟨(R u127 Z2847 127),(R Z6618 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3845,(R Z7380 u116 116),(R u65 Z233 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z5070,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2163 108),Z6094,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3019 63),(R Z6746 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4108 u76 76) u112 112),(R Z7682 u116 116),(R u1 Z421 1)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5431,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2361,(R Z6227 u82 82),Z2361,Z2361⟩,⟨Z3201,(R Z6854 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4517 u32 32) u38 38) u102 102),(R Z7837 u116 116),(R u79 Z658 79)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5734 u32 32) u112 112),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2575 113),Z6448,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,(R Z7031 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R (R (R Z7212 u82 82) u88 88) u116 116),(R u1 Z36 1)⟩,⟨Z934,(R (R Z4874 u38 38) u102 102),Z934,Z934⟩,⟨(R u36 Z2035 36),(R Z5998 u68 68),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2906 u116 116),(R Z6662 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u86 Z281 86),Z3879,(R Z7500 u88 88),(R u86 Z281 86)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5147 u32 32),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2182,Z6132,Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R (R Z6765 u68 68) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z481,Z4188,(R Z7719 u94 94),Z481⟩,⟨Z1390,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1390,Z1390⟩,⟨(R (R Z2400 u102 102) u112 112),Z6280,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3235 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z693,(R (R Z4610 u38 38) u102 102),Z693,Z693⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5795 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2658,(R (R Z6522 u94 94) u116 116),Z2658,Z2658⟩,⟨Z3437,Z7064,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R Z7251 u82 82),(R u1 Z91 1)⟩,⟨Z963,(R Z4953 u76 76),Z963,Z963⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6026 u68 68),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2947 113),(R Z6704 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3984,(R Z7529 u88 88),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z5218 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z6160 u116 116),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u108 Z3113 108),(R (R Z6798 u68 68) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4252,Z7755,(R u15 Z518 15)⟩,⟨(R u90 Z1435 90),(R Z5607 u32 32),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2511 49),(R Z6354 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z6911 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4692,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),(R Z5819 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),Z6555,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,(R Z7119 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3769,(R Z7282 u82 82),(R u36 Z159 36)⟩,⟨Z981,(R (R (R Z5021 u38 38) u76 76) u102 102),Z981,Z981⟩,⟨Z2130,Z6062,Z2130,Z2130⟩,⟨(R Z2991 u26 26),(R Z6727 u68 68),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z374,(R Z4052 u76 76),(R (R Z7564 u88 88) u116 116),Z374⟩,⟨(R Z1259 u26 26),(R Z5266 u32 32),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2330,(R Z6198 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R (R Z6832 u68 68) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4436 u38 38) u102 102),Z7807,(R Z588 u44 44)⟩,⟨(R Z1496 u94 94),(R (R Z5677 u38 38) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6394 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3297 127),(R Z6986 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4740 u32 32) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1893 u38 38),Z5872,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2790,Z6580,Z2790,Z2790⟩,⟨Z3557,Z7146,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R Z7176 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4840 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2009,(R Z5968 u68 68),Z2009,Z2009⟩,⟨Z2855,Z6623,Z2855,Z2855⟩⟩,⟨⟨Z244,Z3854,Z7393,Z244⟩,⟨(R Z1045 u22 22),(R (R Z5093 u38 38) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2167,Z6106,Z2167,Z2167⟩,⟨(R u63 Z3031 63),(R (R (R Z6750 u68 68) u82 82) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4124,(R Z7693 u94 94),(R u65 Z437 65)⟩,⟨Z1355,(R Z5443 u32 32),Z1355,Z1355⟩,⟨(R Z2370 u38 38),Z6242,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3211,(R (R Z6860 u68 68) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z671,(R Z4527 u32 32),(R Z7849 u116 116),Z671⟩,⟨(R Z1657 u88 88),(R Z5741 u32 32),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2596 49),Z6470,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3382,(R Z7035 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R (R Z7227 u82 82) u94 94),(R u1 Z40 1)⟩,⟨Z939,(R (R Z4910 u32 32) u76 76),Z939,Z939⟩,⟨Z2039,(R Z6006 u68 68),Z2039,Z2039⟩,⟨(R (R Z2910 u88 88) u116 116),Z6667,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u86 Z290 86),Z3883,(R (R Z7512 u88 88) u94 94),(R u86 Z290 86)⟩,⟨Z1130,(R (R Z5160 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2204,Z6138,Z2204,Z2204⟩,⟨Z3082,(R Z6775 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R Z485 u26 26),(R Z4210 u32 32),(R (R Z7727 u94 94) u116 116),(R Z485 u26 26)⟩,⟨Z1402,Z5486,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6290,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3245 63),(R Z6887 u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z704,(R (R Z4615 u38 38) u102 102),Z704,Z704⟩,⟨(R Z1763 u102 102),(R (R Z5801 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u36 Z2666 36),(R Z6530 u94 94),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3456,(R (R Z7084 u88 88) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,(R Z7256 u82 82),(R u1 Z103 1)⟩,⟨Z967,(R (R Z4980 u32 32) u76 76),Z967,Z967⟩,⟨Z2096,Z6031,Z2096,Z2096⟩,⟨(R u113 Z2956 113),Z6710,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4015 u38 38) u102 102),(R Z7540 u88 88),(R u79 Z341 79)⟩,⟨Z1188,Z5241,Z1188,Z1188⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),Z6168,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3125 63),(R (R (R Z6803 u68 68) u88 88) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4327 u32 32),Z7768,(R u15 Z531 15)⟩,⟨Z1452,(R (R Z5624 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R Z6367 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z6916 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4704,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1821 36),Z5838,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2745 113),(R Z6560 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3505,(R Z7124 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z194,Z3794,(R (R Z7290 u82 82) u116 116),Z194⟩,⟨Z985,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z985,Z985⟩,⟨Z2135,Z6067,Z2135,Z2135⟩,⟨(R u90 Z2998 90),(R (R Z6731 u68 68) u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z383,(R Z4076 u76 76),Z7596,Z383⟩,⟨(R u90 Z1265 90),(R (R Z5280 u38 38) u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2343,(R Z6203 u82 82),Z2343,Z2343⟩,⟨Z3177,(R (R Z6837 u68 68) u94 94),Z3177,Z3177⟩⟩,⟨⟨Z618,(R Z4456 u112 112),(R Z7815 u116 116),Z618⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z5702 u112 112),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2542 49),Z6402,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3318,Z6994,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4759 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R Z5899 u88 88),Z1911,Z1911⟩,⟨(R Z2800 u102 102),(R Z6590 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3572,Z7152,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R (R Z7185 u82 82) u116 116),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4856 u32 32),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,(R Z5978 u68 68),Z2019,Z2019⟩,⟨Z2875,Z6639,Z2875,Z2875⟩⟩,⟨⟨(R Z268 u22 22),Z3863,Z7444,(R Z268 u22 22)⟩,⟨(R u86 Z1052 86),Z5125,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2173 108),(R Z6114 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3045 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4156 u38 38) u102 102),(R (R Z7702 u94 94) u116 116),(R u65 Z447 65)⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨Z2381,(R Z6250 u94 94),Z2381,Z2381⟩,⟨Z3220,(R (R Z6866 u68 68) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z679,(R Z4548 u32 32),Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5748 u32 32) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6494 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3399,(R Z7045 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R (R Z7238 u82 82) u94 94),(R u1 Z44 1)⟩,⟨Z949,(R Z4920 u76 76),Z949,Z949⟩,⟨(R u36 Z2049 36),(R Z6014 u68 68),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2921 49),(R Z6692 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3906,(R (R Z7520 u88 88) u94 94),(R u15 Z309 15)⟩,⟨Z1148,(R (R Z5164 u38 38) u102 102),Z1148,Z1148⟩,⟨(R u108 Z2218 108),Z6144,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3095 u44 44),(R Z6784 u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4220 u38 38) u102 102),(R (R Z7731 u94 94) u116 116),(R u90 Z502 90)⟩,⟨(R Z1418 u26 26),Z5506,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6306 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z6897,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,(R Z4634 u112 112),Z712,Z712⟩,⟨Z1785,(R (R Z5808 u38 38) u102 102),Z1785,Z1785⟩,⟨(R u49 Z2706 49),Z6538,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3464,(R Z7089 u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R Z7270 u82 82),(R u65 Z127 65)⟩,⟨Z972,(R (R (R Z4993 u38 38) u76 76) u102 102),Z972,Z972⟩,⟨Z2108,Z6038,Z2108,Z2108⟩,⟨Z2966,(R (R Z6717 u68 68) u88 88),Z2966,Z2966⟩⟩,⟨⟨Z349,Z4028,(R Z7551 u88 88),Z349⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5247 u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2313,(R (R Z6178 u82 82) u88 88),Z2313,Z2313⟩,⟨(R u63 Z3138 63),(R Z6817 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4348,Z7781,(R u79 Z556 79)⟩,⟨Z1471,(R (R (R Z5654 u32 32) u38 38) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R Z6375 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z6953 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4716 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1828 36),(R Z5853 u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2775 u22 22),Z6566,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3522,Z7128,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3817,(R (R Z7317 u88 88) u116 116),(R u1 Z206 1)⟩,⟨Z989,(R Z5037 u76 76),Z989,Z989⟩,⟨Z2143,Z6079,Z2143,Z2143⟩,⟨(R u90 Z3004 90),(R (R Z6737 u68 68) u94 94),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4085 u38 38) u76 76) u102 102),Z7617,(R Z403 u88 88)⟩,⟨Z1277,(R (R Z5284 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2348,(R Z6211 u82 82),Z2348,Z2348⟩,⟨Z3188,(R Z6842 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4480 u38 38) u102 102),(R Z7820 u116 116),(R u15 Z633 15)⟩,⟨Z1553,(R (R (R Z5720 u32 32) u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2546 49),Z6416,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,(R Z7013 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),Z4772,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R Z5943 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2821 63),Z6595,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3585,Z7157,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z7167 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4783,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1989,(R Z5958 u68 68),Z1989,Z1989⟩,⟨(R u127 Z2840 127),Z6608,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3831,Z7356,(R u65 Z225 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z5053 u76 76) u112 112),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2154,(R Z6090 u116 116),Z2154,Z2154⟩,⟨(R u90 Z3011 90),(R Z6742 u68 68),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4098 u76 76),Z7645,(R u1 Z411 1)⟩,⟨(R u90 Z1330 90),(R Z5308 u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2355,(R (R Z6223 u82 82) u116 116),Z2355,Z2355⟩,⟨Z3197,(R Z6849 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z4504,Z7829,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5728 u32 32) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6438 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3345,(R Z7024 u116 116),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R (R Z7208 u82 82) u88 88),(R u65 Z32 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4871 u38 38) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2028,(R Z5994 u68 68),Z2028,Z2028⟩,⟨Z2884,Z6658,Z2884,Z2884⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3875,(R Z7471 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1112 86),(R (R Z5144 u32 32) u112 112),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 Z2178 108),(R Z6128 u94 94),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3057 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R Z4176 u112 112),(R (R Z7715 u94 94) u116 116),Z459⟩,⟨Z1382,(R Z5462 u32 32),Z1382,Z1382⟩,⟨(R Z2397 u112 112),Z6270,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R Z3228 u94 94),(R (R Z6878 u68 68) u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z689,(R (R (R Z4606 u38 38) u102 102) u112 112),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5791 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),(R Z6510 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3420,(R Z7052 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3724,(R (R Z7246 u82 82) u94 94),(R (R Z87 u68 68) u82 82)⟩,⟨Z960,(R (R Z4933 u76 76) u112 112),Z960,Z960⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z6020 u68 68) u116 116),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),Z6700,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3966,(R Z7525 u88 88),(R u15 Z320 15)⟩,⟨Z1167,Z5210,Z1167,Z1167⟩,⟨Z2230,Z6156,Z2230,Z2230⟩,⟨(R u108 Z3107 108),(R (R (R Z6795 u68 68) u88 88) u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z512,Z4242,Z7740,Z512⟩,⟨Z1429,(R (R Z5604 u32 32) u112 112),Z1429,Z1429⟩,⟨(R Z2479 u44 44),(R Z6338 u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4648,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1811,(R (R Z5814 u38 38) u102 102),Z1811,Z1811⟩,⟨(R u113 Z2731 113),Z6547,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3491,Z7103,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z146,Z3763,(R Z7277 u82 82),Z146⟩,⟨Z977,(R (R Z5009 u32 32) u76 76),Z977,Z977⟩,⟨Z2119,Z6051,Z2119,Z2119⟩,⟨(R Z2988 u26 26),(R Z6723 u68 68),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z365,Z4040,(R (R Z7561 u88 88) u116 116),Z365⟩,⟨Z1247,(R Z5263 u32 32),Z1247,Z1247⟩,⟨Z2327,(R Z6194 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,(R Z4425 u32 32),Z7802,Z576⟩,⟨Z1493,(R Z5661 u32 32),Z1493,Z1493⟩,⟨(R u113 Z2534 113),(R Z6388 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z6979 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4732,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z5869 u112 112),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2781,Z6575,Z2781,Z2781⟩,⟨Z3551,Z7139,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7171 u116 116),(R u65 Z19 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4827 u32 32),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2004,(R (R Z5962 u68 68) u82 82),Z2004,Z2004⟩,⟨(R u127 Z2849 127),(R Z6619 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,Z7382,(R u65 Z237 65)⟩,⟨Z1023,Z5071,Z1023,Z1023⟩,⟨(R u108 Z2164 108),Z6095,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3023 63),(R Z6747 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4112 u76 76),(R Z7688 u94 94),(R u1 Z424 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5432 u32 32),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2364,(R Z6230 u82 82),Z2364,Z2364⟩,⟨Z3203,(R Z6855 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4518 u32 32) u38 38) u102 102),Z7838,(R u79 Z659 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5735 u32 32),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6454,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3376,Z7032,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R (R Z7213 u82 82) u88 88),(R u1 Z37 1)⟩,⟨Z935,(R (R Z4875 u38 38) u102 102),Z935,Z935⟩,⟨(R u36 Z2036 36),(R Z5999 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6663 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z284,Z3880,(R (R Z7501 u88 88) u94 94),Z284⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R Z5157 u38 38) u102 102),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨Z3068,(R Z6767 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R Z482 u26 26),Z4196,(R (R Z7720 u94 94) u116 116),(R Z482 u26 26)⟩,⟨Z1392,(R (R Z5478 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2401,(R Z6282 u116 116),Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,(R (R Z4611 u38 38) u102 102),Z694,Z694⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5797 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u36 Z2661 36),(R (R Z6524 u94 94) u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3451,Z7067,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7253 u82 82),(R u1 Z92 1)⟩,⟨Z964,(R (R Z4955 u32 32) u76 76),Z964,Z964⟩,⟨Z2083,(R Z6027 u68 68),Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6706 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3992,(R Z7530 u88 88),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),Z5220,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),Z6162,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,⟨(R u108 Z3116 108),(R (R Z6799 u68 68) u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4320,(R Z7756 u116 116),(R u15 Z519 15)⟩,⟨Z1438,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1438,Z1438⟩,⟨(R u49 Z2514 49),(R (R Z6358 u88 88) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z6913 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4694 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1815 u100 100),(R Z5824 u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z6556,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,(R Z7120 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3771,(R (R Z7287 u82 82) u116 116),(R u36 Z160 36)⟩,⟨Z982,(R (R (R Z5022 u38 38) u76 76) u102 102),Z982,Z982⟩,⟨Z2131,Z6063,Z2131,Z2131⟩,⟨Z2992,(R (R Z6728 u68 68) u116 116),Z2992,Z2992⟩⟩,⟨⟨Z375,(R Z4056 u76 76),(R (R Z7565 u88 88) u116 116),Z375⟩,⟨(R Z1260 u26 26),(R Z5267 u32 32),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2338,(R Z6199 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3165 127),(R (R Z6833 u68 68) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4440,(R Z7812 u116 116),(R Z589 u44 44)⟩,⟨(R Z1497 u94 94),(R (R Z5678 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2538 113),(R Z6395 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R (R Z6989 u94 94) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1894 u38 38),Z5879,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2792 86),Z6586,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3559,Z7148,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R (R Z7177 u82 82) u94 94),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4850 u32 32) u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2010,(R Z5970 u68 68),Z2010,Z2010⟩,⟨Z2859,Z6628,Z2859,Z2859⟩⟩,⟨⟨Z247,Z3858,Z7394,Z247⟩,⟨(R Z1046 u22 22),(R Z5116 u32 32),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2168,Z6108,Z2168,Z2168⟩,⟨(R u63 Z3035 63),(R (R Z6751 u68 68) u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4132,(R (R Z7694 u94 94) u116 116),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z5445 u38 38) u102 102),Z1362,Z1362⟩,⟨Z2371,Z6244,Z2371,Z2371⟩,⟨Z3214,(R Z6862 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z676,(R (R Z4540 u32 32) u112 112),(R Z7850 u116 116),Z676⟩,⟨Z1659,(R Z5742 u32 32),Z1659,Z1659⟩,⟨(R u49 Z2597 49),(R Z6482 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,Z7036,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R Z7231 u82 82),(R u1 Z41 1)⟩,⟨Z940,(R (R (R Z4912 u38 38) u76 76) u102 102),Z940,Z940⟩,⟨Z2040,(R Z6007 u68 68),Z2040,Z2040⟩,⟨(R (R Z2911 u88 88) u116 116),Z6670,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩⟩,⟨⟨(R Z295 u102 102),Z3884,(R (R Z7515 u88 88) u94 94),(R Z295 u102 102)⟩,⟨Z1132,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1132,Z1132⟩,⟨(R Z2212 u44 44),Z6139,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3086,(R (R Z6776 u68 68) u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z491 90),(R Z4212 u32 32),(R Z7728 u94 94),(R u90 Z491 90)⟩,⟨Z1403,(R Z5503 u112 112),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6292,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z6890 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z706,(R (R Z4616 u38 38) u102 102),Z706,Z706⟩,⟨Z1765,(R (R Z5802 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u36 Z2667 36),Z6534,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3458,(R Z7085 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R (R Z7262 u82 82) u116 116),(R u1 Z104 1)⟩,⟨Z969,(R (R (R Z4982 u38 38) u76 76) u102 102),Z969,Z969⟩,⟨Z2104,Z6032,Z2104,Z2104⟩,⟨(R u113 Z2958 113),(R Z6713 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4016 u38 38) u102 102),(R Z7545 u88 88),(R u79 Z343 79)⟩,⟨Z1189,(R Z5243 u112 112),Z1189,Z1189⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R Z6170 u82 82),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,⟨(R u63 Z3126 63),(R (R Z6804 u68 68) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4328 u32 32),Z7772,(R u79 Z550 79)⟩,⟨Z1464,(R Z5643 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2525 113),(R Z6370 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,Z6928,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),Z4708,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1822 36),(R Z5839 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2753,Z6562,Z2753,Z2753⟩,⟨Z3510,(R (R Z7125 u94 94) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3810,(R (R Z7291 u82 82) u116 116),(R u1 Z195 1)⟩,⟨Z986,(R (R (R Z5026 u38 38) u76 76) u102 102),Z986,Z986⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨(R u90 Z3001 90),(R Z6733 u68 68),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z394,(R (R Z4077 u32 32) u76 76),Z7604,Z394⟩,⟨(R u90 Z1267 90),(R (R (R Z5281 u38 38) u102 102) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2344,(R Z6204 u82 82),Z2344,Z2344⟩,⟨Z3182,(R (R Z6838 u68 68) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),Z4460,(R Z7816 u116 116),(R u15 Z621 15)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z5717 u32 32) u38 38) u102 102),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2543 49),Z6410,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,(R Z6998 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),(R Z4764 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,Z5915,Z1912,Z1912⟩,⟨Z2806,(R Z6591 u116 116),Z2806,Z2806⟩,⟨Z3575,Z7154,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R Z7186 u82 82),(R u65 Z28 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4857 u32 32),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2022,(R Z5982 u68 68),Z2022,Z2022⟩,⟨Z2877,Z6640,Z2877,Z2877⟩⟩,⟨⟨(R Z269 u38 38),Z3866,Z7449,(R Z269 u38 38)⟩,⟨(R u86 Z1053 86),(R Z5127 u32 32),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2174 108),(R Z6115 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3049 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R Z7708 u94 94),(R u65 Z449 65)⟩,⟨Z1370,(R (R (R Z5455 u32 32) u38 38) u102 102),Z1370,Z1370⟩,⟨Z2384,Z6254,Z2384,Z2384⟩,⟨Z3224,(R Z6868 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z682,(R Z4551 u32 32),Z682,Z682⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5749 u32 32) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6495 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R Z7046 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R (R Z7240 u82 82) u94 94),(R u1 Z45 1)⟩,⟨Z950,(R Z4922 u76 76),Z950,Z950⟩,⟨Z2050,(R Z6015 u68 68),Z2050,Z2050⟩,⟨(R u49 Z2926 49),Z6694,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3914,(R (R Z7521 u88 88) u94 94),(R u15 Z314 15)⟩,⟨Z1151,(R Z5187 u112 112),Z1151,Z1151⟩,⟨(R u108 Z2219 108),Z6147,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3096 u44 44),(R Z6789 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z503,Z4224,(R Z7732 u94 94),Z503⟩,⟨(R u90 Z1421 90),(R Z5587 u32 32),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2475 u44 44),Z6310,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3251 127),(R Z6898 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,(R Z4636 u112 112),Z715,Z715⟩,⟨Z1791,(R (R Z5810 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u49 Z2707 49),Z6539,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3465,(R Z7091 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7272 u82 82),(R u65 Z128 65)⟩,⟨Z973,(R (R (R (R Z5003 u32 32) u38 38) u76 76) u102 102),Z973,Z973⟩,⟨Z2109,Z6042,Z2109,Z2109⟩,⟨Z2976,(R Z6719 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z353,Z4032,(R Z7553 u88 88),Z353⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z5249 u38 38) u102 102),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2317,(R (R Z6179 u82 82) u88 88),Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R (R Z6818 u68 68) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4356 u112 112),(R Z7791 u116 116),(R u79 Z557 79)⟩,⟨Z1473,(R Z5655 u32 32),Z1473,Z1473⟩,⟨(R u113 Z2529 113),(R Z6378 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z6955 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4718 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1830 36),(R Z5859 u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6568,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3524,Z7131,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3823,Z7331,(R u1 Z207 1)⟩,⟨Z990,(R Z5041 u76 76),Z990,Z990⟩,⟨Z2144,Z6085,Z2144,Z2144⟩,⟨(R u90 Z3006 90),(R Z6738 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R (R Z4086 u38 38) u76 76) u102 102),Z7622,(R (R Z404 u68 68) u88 88)⟩,⟨Z1287,Z5285,Z1287,Z1287⟩,⟨Z2349,(R Z6218 u82 82),Z2349,Z2349⟩,⟨Z3192,(R Z6844 u68 68),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z634 15),Z4484,Z7821,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z5721 u32 32) u38 38) u102 102) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6418,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7018,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R Z4773 u32 32),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R Z5954 u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2824 63),Z6598,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3589,Z7159,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3602,Z7168,(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R Z4802 u32 32),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1990,(R Z5959 u68 68),Z1990,Z1990⟩,⟨(R u127 Z2841 127),Z6615,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3832,Z7361,(R u65 Z226 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z5062 u32 32),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2155,(R Z6091 u116 116),Z2155,Z2155⟩,⟨Z3012,(R Z6744 u68 68),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z414 1),(R Z4100 u76 76),(R Z7649 u116 116),(R u1 Z414 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5309 u112 112),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2358,(R (R Z6224 u82 82) u116 116),Z2358,Z2358⟩,⟨Z3198,(R Z6852 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4508,(R Z7831 u116 116),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5730 u32 32),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6439 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,Z7025,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3668,(R (R Z7209 u82 82) u88 88),(R u65 Z34 65)⟩,⟨Z917,(R (R (R Z4872 u38 38) u102 102) u112 112),Z917,Z917⟩,⟨Z2029,(R Z5995 u68 68),Z2029,Z2029⟩,⟨Z2888,Z6659,Z2888,Z2888⟩⟩,⟨⟨Z275,Z3876,Z7473,Z275⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z5145 u32 32),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2179,Z6130,Z2179,Z2179⟩,⟨(R u127 Z3061 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z460,Z4180,(R Z7716 u94 94),Z460⟩,⟨Z1388,(R Z5463 u32 32),Z1388,Z1388⟩,⟨(R (R Z2398 u102 102) u112 112),Z6272,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R Z3229 u94 94),(R Z6879 u68 68),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z690,(R (R (R Z4608 u38 38) u102 102) u112 112),Z690,Z690⟩,⟨Z1712,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1712,Z1712⟩,⟨(R u36 Z2655 36),(R Z6517 u94 94),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3432,Z7058,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7248 u82 82),Z88⟩,⟨Z961,(R Z4934 u76 76),Z961,Z961⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6022 u68 68),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2943 113),(R Z6702 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z323,(R Z3976 u76 76),(R Z7527 u88 88),Z323⟩,⟨Z1168,(R Z5211 u32 32),Z1168,Z1168⟩,⟨Z2241,(R Z6158 u116 116),Z2241,Z2241⟩,⟨(R u108 Z3109 108),(R (R Z6796 u68 68) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z513 15),Z4244,Z7744,(R u15 Z513 15)⟩,⟨(R u90 Z1431 90),(R Z5605 u32 32),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2509 49),Z6346,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z6909 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4680 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1812 u100 100),(R (R Z5815 u38 38) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2732 113),Z6548,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3493,Z7106,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3764,(R Z7279 u82 82),(R u36 Z150 36)⟩,⟨Z979,(R (R Z5010 u32 32) u76 76),Z979,Z979⟩,⟨Z2121,(R Z6058 u94 94),Z2121,Z2121⟩,⟨(R Z2989 u26 26),(R Z6724 u68 68),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z366,Z4044,(R Z7562 u88 88),Z366⟩,⟨Z1248,(R (R Z5264 u32 32) u112 112),Z1248,Z1248⟩,⟨Z2328,(R Z6195 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R (R Z6829 u68 68) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R Z4427 u32 32),Z7804,Z579⟩,⟨(R Z1494 u94 94),(R Z5662 u32 32),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R Z6982 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4733 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1891,(R Z5870 u112 112),Z1891,Z1891⟩,⟨(R u86 Z2783 86),Z6578,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3553,(R Z7142 u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7172,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4829 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2006,(R (R Z5963 u68 68) u82 82),Z2006,Z2006⟩,⟨(R u127 Z2850 127),(R Z6620 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,Z7387,(R u65 Z238 65)⟩,⟨Z1038,Z5090,Z1038,Z1038⟩,⟨(R u108 Z2165 108),(R Z6102 u82 82),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3024 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4116 u76 76),(R Z7690 u94 94),(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5434 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2367,Z6234,Z2367,Z2367⟩,⟨Z3208,(R Z6857 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4519 u32 32) u38 38) u102 102),Z7839,(R u79 Z660 79)⟩,⟨(R Z1655 u94 94),(R Z5736 u32 32),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2594,Z6455,Z2594,Z2594⟩,⟨Z3378,Z7033,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R (R Z7214 u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z936,(R Z4894 u112 112),Z936,Z936⟩,⟨(R u36 Z2037 36),(R Z6000 u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z6664 u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩⟩,⟨⟨(R u86 Z285 86),Z3881,(R Z7502 u88 88),(R u86 Z285 86)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z5158 u38 38) u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨Z2189,Z6135,Z2189,Z2189⟩,⟨Z3071,(R (R Z6768 u68 68) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R Z483 u26 26),Z4204,(R Z7721 u94 94),(R Z483 u26 26)⟩,⟨Z1393,(R (R Z5479 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6283 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6883 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,(R (R Z4612 u38 38) u102 102),Z695,Z695⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5798 u38 38) u102 102) u112 112),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u36 Z2664 36),(R Z6526 u94 94),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3452,Z7078,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R (R Z7254 u82 82) u116 116),(R u1 Z100 1)⟩,⟨Z965,(R (R (R Z4957 u38 38) u76 76) u102 102),Z965,Z965⟩,⟨Z2084,(R Z6028 u68 68),Z2084,Z2084⟩,⟨(R u113 Z2953 113),(R Z6707 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R Z7532 u88 88),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z5236 u32 32),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6163,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R Z3119 u116 116),(R (R Z6800 u68 68) u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4324,(R Z7763 u116 116),(R u15 Z524 15)⟩,⟨(R Z1445 u76 76),(R (R Z5622 u38 38) u102 102),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u49 Z2515 49),(R Z6362 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4696 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,(R Z5828 u112 112),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R Z6558 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3500,(R Z7121 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3773,(R Z7288 u82 82),(R u36 Z161 36)⟩,⟨Z983,(R (R (R Z5023 u38 38) u76 76) u102 102),Z983,Z983⟩,⟨Z2133,Z6064,Z2133,Z2133⟩,⟨(R u90 Z2995 90),(R Z6729 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z377,(R Z4064 u76 76),(R Z7566 u88 88),Z377⟩,⟨(R u90 Z1262 90),(R (R Z5277 u38 38) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2341,(R Z6200 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3166 127),(R (R Z6835 u68 68) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4448,Z7813,(R Z590 u44 44)⟩,⟨Z1499,Z5692,Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z6398 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3316 u112 112),(R Z6991 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z751 79),Z4751,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1896 u38 38),Z5890,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2794 86),Z6587,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3560,Z7150,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7181 u82 82),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4852 u32 32),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R (R Z5974 u68 68) u88 88),Z2015,Z2015⟩,⟨Z2871,Z6631,Z2871,Z2871⟩⟩,⟨⟨Z249,Z3860,(R Z7395 u116 116),Z249⟩,⟨(R Z1048 u22 22),(R (R Z5118 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2169,Z6110,Z2169,Z2169⟩,⟨(R u63 Z3036 63),(R (R Z6752 u68 68) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R Z7698 u94 94),(R u65 Z441 65)⟩,⟨Z1364,Z5447,Z1364,Z1364⟩,⟨(R Z2373 u38 38),Z6246,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3215,(R Z6863 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z677,(R Z4544 u32 32),Z7851,Z677⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5743 u32 32) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6483 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3394,(R (R Z7042 u82 82) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R Z7234 u82 82),(R u1 Z42 1)⟩,⟨Z941,(R Z4916 u76 76),Z941,Z941⟩,⟨(R u36 Z2047 36),(R Z6008 u68 68),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2912,(R Z6690 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z300,Z3885,(R (R Z7518 u88 88) u94 94),Z300⟩,⟨Z1141,(R (R Z5162 u38 38) u102 102),Z1141,Z1141⟩,⟨(R Z2214 u44 44),Z6140,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3092 u44 44),(R Z6777 u68 68),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z492,(R (R Z4218 u38 38) u102 102),(R Z7729 u94 94),Z492⟩,⟨Z1404,(R Z5504 u112 112),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6294 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6893,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,(R (R Z4620 u38 38) u102 102),Z708,Z708⟩,⟨(R u36 Z1770 36),(R (R (R Z5803 u38 38) u102 102) u112 112),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2669,Z6535,Z2669,Z2669⟩,⟨Z3460,(R Z7087 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z113,Z3749,(R Z7266 u82 82),Z113⟩,⟨Z970,(R Z4988 u76 76),Z970,Z970⟩,⟨Z2105,(R Z6034 u82 82),Z2105,Z2105⟩,⟨Z2961,(R (R Z6714 u68 68) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),Z4018,(R Z7546 u88 88),(R u79 Z344 79)⟩,⟨Z1192,Z5244,Z1192,Z1192⟩,⟨Z2295,(R Z6172 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R (R Z6805 u68 68) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4334 u38 38) u102 102),Z7778,(R u79 Z551 79)⟩,⟨Z1468,(R Z5647 u112 112),Z1468,Z1468⟩,⟨(R u113 Z2526 113),(R Z6371 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z6929 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4710 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1824 36),(R Z5843 u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2764,Z6563,Z2764,Z2764⟩,⟨Z3517,(R Z7126 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3813,(R Z7292 u82 82),(R u1 Z200 1)⟩,⟨Z987,(R (R (R Z5027 u38 38) u76 76) u102 102),Z987,Z987⟩,⟨Z2141,Z6071,Z2141,Z2141⟩,⟨Z3002,(R (R Z6734 u68 68) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4079 u32 32) u76 76),Z7611,(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1268 90),(R (R Z5282 u38 38) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2345,(R Z6207 u82 82),Z2345,Z2345⟩,⟨Z3184,(R Z6839 u68 68),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z622 15),Z4464,Z7817,(R u15 Z622 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5718 u32 32) u38 38) u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2544 49),Z6411,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3321,(R Z7006 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),Z4766,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z5918,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6592 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3578,(R Z7155 u116 116),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R (R Z7203 u82 82) u88 88),(R u65 Z29 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4858 u32 32),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2024,(R Z5990 u68 68),Z2024,Z2024⟩,⟨Z2878,(R Z6643 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3868,(R Z7450 u116 116),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1057 86),(R (R (R Z5139 u32 32) u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2175 108),Z6120,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3050 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4168,(R Z7711 u94 94),(R u65 Z450 65)⟩,⟨Z1371,(R Z5457 u32 32),Z1371,Z1371⟩,⟨Z2393,Z6255,Z2393,Z2393⟩,⟨(R Z3225 u94 94),(R Z6870 u68 68),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z683,(R (R Z4592 u38 38) u102 102),Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5750 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6498 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3415,(R Z7047 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R (R Z7241 u82 82) u94 94),(R u65 Z66 65)⟩,⟨Z951,(R Z4924 u76 76),Z951,Z951⟩,⟨Z2066,(R Z6016 u68 68),Z2066,Z2066⟩,⟨(R u49 Z2927 49),Z6695,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3922,(R Z7522 u88 88),(R u15 Z315 15)⟩,⟨Z1153,(R Z5188 u112 112),Z1153,Z1153⟩,⟨(R u108 Z2223 108),Z6148,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3097 u44 44),(R (R Z6790 u68 68) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u90 Z504 90),Z4232,Z7734,(R u90 Z504 90)⟩,⟨(R u90 Z1422 90),(R (R Z5589 u38 38) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2476 u44 44),Z6318,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3252 127),Z6899,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4638,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1808,(R (R (R Z5811 u38 38) u102 102) u112 112),Z1808,Z1808⟩,⟨(R u49 Z2713 49),Z6540,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,(R (R Z7092 u88 88) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,(R Z7274 u82 82),(R u65 Z129 65)⟩,⟨Z974,(R (R Z5004 u32 32) u76 76),Z974,Z974⟩,⟨Z2110,Z6043,Z2110,Z2110⟩,⟨Z2977,(R (R Z6720 u68 68) u94 94),Z2977,Z2977⟩⟩,⟨⟨Z354,(R Z4034 u112 112),(R (R Z7554 u88 88) u116 116),Z354⟩,⟨(R (R Z1206 u22 22) u32 32),(R (R (R Z5259 u32 32) u38 38) u102 102),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2318,(R Z6182 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z6819 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4360,(R Z7795 u116 116),(R Z562 u76 76)⟩,⟨Z1490,(R Z5656 u32 32),Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z6379 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z6958 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4720 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1831 36),(R Z5863 u112 112),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6570,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3536,Z7133,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3828,(R Z7340 u116 116),(R u1 Z211 1)⟩,⟨Z995,(R (R Z5047 u76 76) u112 112),Z995,Z995⟩,⟨Z2145,Z6086,Z2145,Z2145⟩,⟨(R u90 Z3007 90),(R Z6739 u68 68),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R (R Z4087 u38 38) u76 76) u102 102),Z7629,(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1317 90),Z5289,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2351,(R Z6219 u82 82),Z2351,Z2351⟩,⟨Z3194,(R (R Z6845 u68 68) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z4492,Z7822,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5722 u32 32) u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6423,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,(R Z7019 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4775 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,(R Z5955 u68 68),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6600,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3591,(R Z7160 u116 116),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28584 ok28584)
