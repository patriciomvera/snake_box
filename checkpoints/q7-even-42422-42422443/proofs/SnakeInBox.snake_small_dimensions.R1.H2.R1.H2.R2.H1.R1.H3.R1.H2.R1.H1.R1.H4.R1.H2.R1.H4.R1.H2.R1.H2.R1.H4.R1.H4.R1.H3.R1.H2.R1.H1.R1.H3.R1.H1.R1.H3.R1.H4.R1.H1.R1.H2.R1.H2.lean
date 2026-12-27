import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s26679 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13087752250) (lf 90117) (lf 90117)) (node (lf 15503515783) (lf 6789149491433807593480) (lf 15503515783) (lf 15503515783)) (node (lf 62128917192783) (lf 936839989206581286) (lf 62128917192783) (lf 62128917192783)) (lf 68727329169461)) (node (node (lf 13624369291) (lf 954848888547082268) (lf 13624369291) (lf 13624369291)) (node (lf 16040419495) (lf 8117504215927661133832) (lf 16040419495) (lf 16040419495)) (node (lf 16577650887) (lf 111055641018416) (lf 16577650887) (lf 16577650887)) (lf 68727329366077)) (node (node (lf 10182981059645553156100) (lf 102266124582956) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1515577) (lf 7748479269057321205780) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 846777892263657528) (lf 778331) (lf 778331)) (lf 3391773)) (node (node (lf 121506840682645) (lf 131955623329876) (lf 121506840682645) (lf 121506840682645)) (node (lf 1035945575865442498) (lf 801730900873592868) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121098345) (lf 990906273405468740) (lf 8121098345) (lf 8121098345)) (lf 3391835))) (node (node (node (lf 1597579) (lf 1080977171206242382) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 846751500763267080) (lf 31338833158153) (lf 31338833158153)) (node (lf 132506252353681) (lf 9002812842170206535722) (lf 132506252353681) (lf 132506252353681)) (lf 1135041812513980628)) (node (node (lf 5301739535) (lf 8265123215508996046876) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 7748371182666264117268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 990906273405468720) (lf 121510733439179) (lf 121510733439179)) (lf 9445872513900345000124)) (node (node (lf 14429642899) (lf 9298113870836938735660) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 7674755343157132083220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345474257) (lf 909828287046959160) (lf 141302345474257) (lf 141302345474257)) (lf 3309867)) (node (node (lf 1319055) (lf 8855392031758801862734) (lf 1319055) (lf 1319055)) (node (lf 1477237857751449608) (lf 909817289648930852) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7584194605) (lf 936857581124190278) (lf 7584194605) (lf 7584194605)) (lf 3342701))) (node (node (node (lf 1105927) (lf 1008885487811067920) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 828737102790721544) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929206034056162730178) (lf 936842188229836842) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 66528306077753)) (node (node (lf 10035389090458612408328) (lf 113260972589096) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 33538661834773) (lf 828743699055116308) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 828760194950823986) (lf 53332555816989) (lf 53332555816989)) (lf 2056431)) (node (node (lf 12416458889) (lf 15033172020) (lf 12416458889) (lf 12416458889)) (node (lf 68723570860085) (lf 1098959680724369428) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892515) (lf 103361072889916) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 319523) (lf 122609103339594) (lf 319523) (lf 319523)) (node (lf 7315529797) (lf 936838889694953508) (lf 7315529797) (lf 7315529797)) (node (lf 62129722695761) (lf 945870277937086544) (lf 62129722695761) (lf 62129722695761)) (lf 3449251))) (node (node (node (lf 9731907719) (lf 8265096187314162008080) (lf 9731907719) (lf 9731907719)) (node (lf 33538124898341) (lf 909801896486141960) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308438262509879364) (lf 936849882931986480) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8389615675)) (node (node (lf 10403094675) (lf 9298167911833444024360) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 8117369114535909539860) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890978005) (lf 9002920932959310135346) (lf 123709890978005) (lf 123709890978005)) (lf 17248952545)) (node (node (lf 14698111115) (lf 131953610063926) (lf 14698111115) (lf 14698111115)) (node (lf 138551150198956) (lf 828752495148138532) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852564517) (lf 990895279094595644) (lf 7852564517) (lf 7852564517)) (lf 3457357)) (node (node (lf 125905692565637) (lf 9002677715489687502856) (lf 125905692565637) (lf 125905692565637)) (node (lf 131405666967695) (lf 945847186716229670) (lf 131405666967695) (lf 131405666967695)) (lf 7852679251) (lf 13087408144)))) (node (node (node (node (lf 155659) (lf 14362894422) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 7748380183268449107976) (lf 31338833174565) (lf 31338833174565)) (node (lf 925777) (lf 91266713714726) (lf 925777) (lf 925777)) (lf 112434676543674628493180980)) (node (node (lf 11611119755) (lf 100066027552796) (lf 11611119755) (lf 11611119755)) (node (lf 15973302438) (lf 990866691792273416) (lf 15973302438) (lf 15973302438)) (node (lf 16711868629) (lf 6979878960) (lf 16711868629) (lf 16711868629)) (lf 114852675792889672658288700)) (node (node (lf 10537312389) (lf 117659287601196) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119913) (lf 9002857866071852417044) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 936849882932084792) (lf 1827035) (lf 1827035)) (lf 3178789)) (node (node (lf 14832345237) (lf 131955757547606) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 7674674287159932289060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 990907372917112900) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 756683905725431824) (lf 1409359877) (lf 1409359877)) (node (lf 57728186064937) (lf 936823494652854280) (lf 57728186064937) (lf 57728186064937)) (node (lf 1080987069898670224) (lf 7674692304856976687146) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 7986667575)) (node (node (lf 13892722831) (lf 7600833269868454576168) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 9002749779680795328532) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 990907372917112880) (lf 121510733373595) (lf 121510733373595)) (lf 1056891)) (node (node (lf 10134659209) (lf 9150666019036560490540) (lf 10134659209) (lf 10134659209)) (node (lf 103916399583387) (lf 8117504222524730900500) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 936849884811231288) (lf 942181) (lf 942181)) (lf 3211569)) (node (node (lf 1237135) (lf 9150666047623862812768) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 90166933356580) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 990900776921169990) (lf 7584211023) (lf 7584211023)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 102264245534736) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 8117396129536604045320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 846774590507466800) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 13872496543863466164280)) (node (node (lf 10805715081) (lf 123156577386536) (lf 10805715081) (lf 10805715081)) (node (lf 64324987412501) (lf 909808493555744788) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241869853) (lf 7674692309255023198258) (lf 6241869853) (lf 6241869853)) (lf 2105473)) (node (node (lf 828750302433935496) (lf 1008919572671742004) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33538661785629) (lf 747687702660694052) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990819) (lf 891816087292264508) (lf 1990819) (lf 1990819)) (lf 3178813)) (node (node (lf 1368227) (lf 6051198663690790535176) (lf 1368227) (lf 1368227)) (node (lf 1495254456089575498) (lf 990882084955062308) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 62129454063665) (lf 114356457898064) (lf 62129454063665) (lf 62129454063665)) (lf 3219847))) (node (node (node (lf 92918464454789) (lf 9298239956233342550032) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416805) (lf 74774039003144) (lf 59926672416805) (lf 59926672416805)) (node (lf 134705007206611) (lf 101162317971504) (lf 134705007206611) (lf 134705007206611)) (lf 16980599003)) (node (node (lf 14161207443) (lf 819749693805723692) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 6936804515414115024916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733455517) (lf 9002956961756329164850) (lf 121510733455517) (lf 121510733455517)) (lf 3350935)) (node (node (lf 51131384569877) (lf 116560715481146) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 936838887815643172) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1098981670956892220) (lf 1892455) (lf 1892455)) (lf 3440975)) (node (node (lf 1026915284114751620) (lf 6567779555349635563528) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8191291231262545068174) (lf 801732000385220646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846332147) (lf 13087506460)))) (node (node (node (node (lf 1204357) (lf 16107462768) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 9002758780282980319240) (lf 26940786663433) (lf 26940786663433)) (node (lf 7583965201) (lf 846770192460939306) (lf 7583965201) (lf 7583965201)) (lf 139104933028069)) (node (node (lf 11611119749) (lf 117658213859356) (lf 11611119749) (lf 11611119749)) (node (lf 26941055115281) (lf 1098953083654602760) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711950549) (lf 108858631045168) (lf 16711950549) (lf 16711950549)) (lf 139105067245789)) (node (node (lf 954848892909928580) (lf 136350985551916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136901614297257) (lf 945837291111743508) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695248) (lf 1098979471933341752) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3309861)) (node (node (lf 270359) (lf 138553095848026) (lf 270359) (lf 270359)) (node (lf 7047094343) (lf 846766894463025188) (lf 7047094343) (lf 7047094343)) (node (lf 16040943819) (lf 1098999263142838340) (lf 16040943819) (lf 16040943819)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 8855193839290336739344) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335525) (lf 74774038839304) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033618231379) (lf 891806189405896746) (lf 50033618231379) (lf 50033618231379)) (lf 16577880279)) (node (node (lf 13892706439) (lf 837761893560385576) (lf 13892706439) (lf 13892706439)) (node (lf 1089971177395601554) (lf 7748380189865518874644) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 120953259130928) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007727)) (node (node (lf 1237129) (lf 954863182198259764) (lf 1237129) (lf 1237129)) (node (lf 846779546229620890) (lf 8117513229723985657876) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892581) (lf 101162318364728) (lf 1892581) (lf 1892581)) (lf 3309875)) (node (node (lf 6509830161) (lf 1004413778584485924) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 891802893152731172) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974511) (lf 936859780147445834) (lf 1974511) (lf 1974511)) (lf 3178869))) (node (node (node (lf 13355835527) (lf 119856431841296) (lf 13355835527) (lf 13355835527)) (node (lf 102815948431499) (lf 846751501300236296) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995624981) (lf 990889780730806320) (lf 51132995624981) (lf 51132995624981)) (lf 136905775554745)) (node (node (lf 936836693155233928) (lf 8265069178910537269288) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339638464533) (lf 81370840170516) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555767837) (lf 891810587452407858) (lf 53332555767837) (lf 53332555767837)) (lf 8658034801)) (node (node (lf 6107389979) (lf 1080980466318344244) (lf 6107389979) (lf 6107389979)) (node (lf 11658900734477227950124) (lf 765702099828031524) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7315726437) (lf 909830485801779260) (lf 7315726437) (lf 7315726437)) (lf 3375433)) (node (node (lf 29140078370853) (lf 6789068426640514777096) (lf 29140078370853) (lf 29140078370853)) (node (lf 100948774286038799349235726) (lf 1098968476817358884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 111225898279995991730552880) (lf 9003002015344788996178) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3441021))) (node (node (node (lf 1138699) (lf 7822176177757792567324) (lf 1138699) (lf 1138699)) (node (lf 11068532865974057410602) (lf 8117459179931387346952) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 134705007206549) (lf 909830483788398640) (lf 134705007206549) (lf 134705007206549)) (lf 16846250203)) (node (node (lf 7748434236364146507923) (lf 954857684640104492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8117396136133673811988) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218653) (lf 1098976173398753330) (lf 139103322218653) (lf 139103322218653)) (lf 3457297)) (node (node (lf 10478164998020038606868) (lf 136351925076026) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630403) (lf 90167201628196) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 990900775847247940) (lf 6912794663) (lf 6912794663)) (lf 3293523)) (node (node (lf 10847144904496058220550) (lf 7305649318299359805448) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1712209) (lf 846767996390572070) (lf 1712209) (lf 1712209)) (lf 16577880243) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 16913031292) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 765686710423339016) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192721) (lf 990885382684278826) (lf 62128917192721) (lf 62128917192721)) (lf 9298276040563618513108)) (node (node (lf 94568470151306) (lf 138548935098396) (lf 94568470151306) (lf 94568470151306)) (node (lf 1369155862660481064) (lf 6936714443421567451156) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 136354475983060) (lf 111057654333488) (lf 136354475983060) (lf 136354475983060)) (lf 141304224522429)) (node (node (lf 1237127) (lf 9150512896649229615148) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 1098959680724041748) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 891813888537444408) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3506473)) (node (node (lf 188431) (lf 136355548954736) (lf 188431) (lf 188431)) (node (lf 5436383241) (lf 846766896878944292) (lf 5436383241) (lf 5436383241)) (node (lf 15772246187) (lf 7674755370644922777670) (lf 15772246187) (lf 15772246187)) (lf 3211625))) (node (node (node (lf 11074084997) (lf 8855211853688846254096) (lf 11074084997) (lf 11074084997)) (node (lf 828755251310133384) (lf 801715507442368520) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605361377491) (lf 891806191687614506) (lf 133605361377491) (lf 133605361377491)) (lf 16577650871)) (node (node (lf 26940249612297) (lf 1134999473396023336) (lf 26940249612297) (lf 26940249612297)) (node (lf 31339638579237) (lf 765693303735009300) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 134148204068912) (lf 1810525) (lf 1810525)) (lf 2105591)) (node (node (lf 1319061) (lf 13825065012) (lf 1319061) (lf 1319061)) (node (lf 1126002723126591642) (lf 990873289130475540) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876131) (lf 909830483788464188) (lf 1876131) (lf 1876131)) (lf 3178809)) (node (node (lf 1319057) (lf 6980100164) (lf 1319057) (lf 1319057)) (node (lf 6241738821) (lf 909817291662245924) (lf 6241738821) (lf 6241738821)) (node (lf 1958119) (lf 990902975944425546) (lf 1958119) (lf 1958119)) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 138548129792016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 8117414143935113560072) (lf 1417261) (lf 1417261)) (node (lf 64327672045637) (lf 846777889042399280) (lf 64327672045637) (lf 64327672045637)) (lf 17249018041)) (node (node (lf 3422724115) (lf 9298113868637915480104) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299813) (lf 6936777493816350752788) (lf 64325524299813) (lf 64325524299813)) (node (lf 8389369941) (lf 891810589734125618) (lf 8389369941) (lf 8389369941)) (lf 17249050865)) (node (node (lf 14698127515) (lf 1080987063388209204) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021037) (lf 7674611236765148987428) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852630117) (lf 936852083566051388) (lf 7852630117) (lf 7852630117)) (lf 3162443)) (node (node (lf 88255274414894044026257412) (lf 7453151213295266594824) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131405666967755) (lf 828753594659766310) (lf 131405666967755) (lf 131405666967755)) (node (lf 140753663541456) (lf 1098999263142936668) (lf 140753663541456) (lf 140753663541456)) (lf 3359103))) (node (node (node (lf 1400971) (lf 9297915703657241051164) (lf 1400971) (lf 1400971)) (node (lf 12684992683) (lf 7674755336560062316552) (lf 12684992683) (lf 12684992683)) (node (lf 12618104422856248573974) (lf 103361072824368) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2072701)) (node (node (lf 10182981046450943836164) (lf 1080958476085526572) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685277862) (lf 846758098370002964) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1135030266232520860) (lf 7453331383668640809016) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3227925)) (node (node (lf 121506572230805) (lf 138552290541646) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 801730898189238308) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 936859778536783940) (lf 16577781927) (lf 16577781927)) (lf 3424599)) (node (node (lf 100616656707719) (lf 738665112927502344) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436465169) (lf 91266713419814) (lf 5436465169) (lf 5436465169)) (lf 2007157) (lf 1597492))))) (node (node (node (node (node (lf 155653) (lf 13826023502) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 6936723444023752441864) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412305) (lf 9002956955159259398182) (lf 53331750412305) (lf 53331750412305)) (lf 112434676557187077582389332)) (node (node (lf 13624500363) (lf 1008892084880834588) (lf 13624500363) (lf 13624500363)) (node (lf 16040419471) (lf 936823496263729160) (lf 16040419471) (lf 16040419471)) (node (lf 14430036119) (lf 114354578554928) (lf 14430036119) (lf 14430036119)) (lf 68727329235005)) (node (node (lf 10537312403) (lf 7822257251347178405932) (lf 10537312403) (lf 10537312403)) (node (lf 31339772813353) (lf 8117414150532183326740) (lf 31339772813353) (lf 31339772813353)) (node (lf 778327) (lf 9002857885863061717048) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 12684894365) (lf 136353669906516) (lf 12684894365) (lf 12684894365)) (node (lf 963883583311200390) (lf 9002812838871671652388) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642281) (lf 114356189265988) (lf 66528037642281) (lf 66528037642281)) (lf 3473755))) (node (node (node (lf 1597587) (lf 981902379597906006) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 74771354484744) (lf 57728185999397) (lf 57728185999397)) (node (lf 131956429430990) (lf 6936804527508742930474) (lf 131956429430990) (lf 131956429430990)) (lf 1135043461982748884)) (node (node (lf 9731956875) (lf 9298140883638609985564) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 8117306064141126238228) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 114356189265968) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606779068)) (node (node (lf 12282159239) (lf 9150548925446248644652) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 8117477200926966628372) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248821457) (lf 9002920936257845018680) (lf 17248821457) (lf 17248821457)) (lf 3391789)) (node (node (lf 1269911) (lf 9298140914424935563348) (lf 1269911) (lf 1269911)) (node (lf 1477237857751433224) (lf 936838887815807012) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 8389500973) (lf 936857581392625734) (lf 8389500973) (lf 8389500973)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1080943082922737680) (lf 2617319431) (lf 2617319431)) (node (lf 101166412497032) (lf 7305739390291907379208) (lf 101166412497032) (lf 101166412497032)) (node (lf 8043744303020015894674) (lf 93465736970282) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872528070710259515496)) (node (node (lf 9731956873) (lf 116559507521576) (lf 9731956873) (lf 9731956873)) (node (lf 64325524299827) (lf 846758097833033748) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241869909) (lf 828760195219259442) (lf 6241869909) (lf 6241869909)) (lf 2023663)) (node (node (lf 1319049) (lf 16107044916) (lf 1319049) (lf 1319049)) (node (lf 33539064438813) (lf 747687701318516772) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 103361341325372) (lf 1990891) (lf 1990891)) (lf 3440955)) (node (node (lf 352291) (lf 7248609343) (lf 352291) (lf 352291)) (node (lf 7315628113) (lf 9002947946860493013028) (lf 7315628113) (lf 7315628113)) (node (lf 62129722695729) (lf 990906274210873424) (lf 62129722695729) (lf 62129722695729)) (lf 3473785))) (node (node (node (lf 92918464454791) (lf 8855391997673941401616) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964965) (lf 936823494653018120) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832804051) (lf 945857082320945200) (lf 14832804051) (lf 14832804051)) (lf 8255135803)) (node (node (lf 12013707411) (lf 9150666016837537234984) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 801722104512135188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218715) (lf 8117504239017405317170) (lf 139103322218715) (lf 139103322218715)) (lf 1157563659344281824)) (node (node (lf 14698373275) (lf 136351656640566) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198940) (lf 846766893926055972) (lf 138551150198940) (lf 138551150198940)) (node (lf 6778560549) (lf 990895279363031100) (lf 6778560549) (lf 6778560549)) (lf 3490125)) (node (node (lf 774711505958748292) (lf 6125057697579801018376) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405532717255) (lf 91266444820518) (lf 131405532717255) (lf 131405532717255)) (lf 7852679219) (lf 927831143100301328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14631329882) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 8117315064743311228936) (lf 22542605918217) (lf 22542605918217)) (node (lf 663569) (lf 1098969576328986662) (lf 663569) (lf 663569)) (lf 112434676557187076642734132)) (node (node (lf 10537279621) (lf 102265050841116) (lf 10537279621) (lf 10537279621)) (node (lf 15973302414) (lf 9003001974662858768392) (lf 15973302414) (lf 15973302414)) (node (lf 1761493) (lf 7248314416) (lf 1761493) (lf 1761493)) (lf 114852675792889672121417788)) (node (node (lf 14295474325) (lf 119858310889516) (lf 14295474325) (lf 14295474325)) (node (lf 1405154423445291048) (lf 891794094777991188) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1827031) (lf 990893079265837112) (lf 1827031) (lf 1827031)) (lf 3195173)) (node (node (lf 14832607389) (lf 136353804124246) (lf 14832607389) (lf 14832607389)) (node (lf 5436399685) (lf 828752498369429540) (lf 5436399685) (lf 5436399685)) (node (lf 7315742795) (lf 115455700910148) (lf 7315742795) (lf 7315742795)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 92368640737296) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 945830694041813000) (lf 57727649128457) (lf 57727649128457)) (node (lf 1080987069898670224) (lf 846770195413827626) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130791)) (node (node (lf 1171595) (lf 7822194198753371848744) (lf 1171595) (lf 1171595)) (node (lf 133603213598867) (lf 747678905225494548) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 115455700910128) (lf 120410684874907) (lf 120410684874907)) (lf 1056887)) (node (node (lf 12416376981) (lf 9298239971626505338924) (lf 12416376981) (lf 12416376981)) (node (lf 138001394393259) (lf 936830093333495828) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 9002947957855609290808) (lf 942183) (lf 942183)) (lf 3244337)) (node (node (lf 999887088542466190) (lf 9298240000213807661152) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 120410416439435) (lf 90167201792036) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 108858899759174) (lf 16175194347) (lf 16175194347)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (node (lf 12550774955) (lf 828737105206640648) (lf 12550774955) (lf 12550774955)) (node (lf 1744981) (lf 97861098684464) (lf 1744981) (lf 1744981)) (lf 13872528070710259417144)) (node (node (lf 14026940553) (lf 131952670539816) (lf 14026940553) (lf 14026940553)) (node (lf 33538930286629) (lf 936830091722620948) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605853) (lf 846774593460338738) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 1269787) (lf 1080977167783411764) (lf 1269787) (lf 1269787)) (node (lf 68723570810925) (lf 7674593222366639472676) (lf 68723570810925) (lf 68723570810925)) (node (lf 1597603) (lf 891816087560699964) (lf 1597603) (lf 1597603)) (lf 3277117)) (node (node (lf 1400995) (lf 6124985639985762959368) (lf 1400995) (lf 1400995)) (node (lf 1495254456089575492) (lf 990882085223497764) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 111225898279995991999184976) (lf 1098992666073170000) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3375485))) (node (node (node (lf 11342520453) (lf 756690502795198492) (lf 11342520453) (lf 11342520453)) (node (lf 59927477755949) (lf 1098953083654275080) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443482325) (lf 1098979471933243440) (lf 16443482325) (lf 16443482325)) (lf 16980598971)) (node (node (lf 12013756563) (lf 837764092583641132) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 828743699860488212) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 990889781804892210) (lf 139103053766813) (lf 139103053766813)) (lf 3482023)) (node (node (lf 10478164982626875818004) (lf 119859250413626) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516151) (lf 945846087204601892) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 1098981670956924988) (lf 7047274567) (lf 7047274567)) (lf 3457359)) (node (node (lf 1368103) (lf 6789140484234552836104) (lf 1368103) (lf 1368103)) (node (lf 8781650092566125297806) (lf 9002812839971183280166) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443662547) (lf 774711505823563816)))) (node (node (node (node (lf 1335429) (lf 16107724912) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 765686706665242632) (lf 57727649128487) (lf 57727649128487)) (node (lf 7584096337) (lf 93463052156970) (lf 7584096337) (lf 7584096337)) (lf 139104933028053)) (node (node (lf 774704907479498884) (lf 123155772080156) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 62125695672361) (lf 738671705970737172) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843413) (lf 108858899480624) (lf 1843413) (lf 1843413)) (lf 139105067245757)) (node (node (lf 1237015) (lf 138550008840236) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 990873288056537108) (lf 16711622839) (lf 16711622839)) (node (lf 12986944728738600452128) (lf 7674737348549831868472) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326245)) (node (node (lf 270351) (lf 131956428636256) (lf 270351) (lf 270351)) (node (lf 5436399625) (lf 7453331372673524531236) (lf 5436399625) (lf 5436399625)) (node (lf 16040943787) (lf 7248609348) (lf 16040943787) (lf 16040943787)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 94567664025616) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 1098953083654111240) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020455122562727954) (lf 936842186350690346) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577880247)) (node (node (lf 1695887) (lf 11274715176) (lf 1695887) (lf 1695887)) (node (lf 1089973376418857106) (lf 747678908983590932) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 120953527566384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 974959)) (node (node (lf 1515671) (lf 1008906378532012084) (lf 1515671) (lf 1515671)) (node (lf 1126003273486450858) (lf 945837292588253204) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1925349) (lf 1098979471933636664) (lf 1925349) (lf 1925349)) (lf 3359031)) (node (node (lf 1319069) (lf 122609103093828) (lf 1319069) (lf 1319069)) (node (lf 1053962173196812426) (lf 891802893421166628) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 936859780415881290) (lf 16040943823) (lf 16040943823)) (lf 3277173))) (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (node (lf 129205167038635) (lf 7305757404690416893960) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158341) (lf 97863514603568) (lf 64327135158341) (lf 64327135158341)) (lf 16712130745)) (node (node (lf 1204243) (lf 8855364989270316662824) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 81371108605972) (lf 64325255864357) (lf 64325255864357)) (node (lf 8389402717) (lf 936846584397201458) (lf 8389402717) (lf 8389402717)) (lf 8658034785)) (node (node (lf 10537361555) (lf 1135023662652096564) (lf 10537361555) (lf 10537361555)) (node (lf 95509714816837451367415836) (lf 6936741473815424745508) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852597349) (lf 909830486070214716) (lf 7852597349) (lf 7852597349)) (lf 3424585)) (node (node (lf 88253503491431971867082756) (lf 6936642379230459625480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100949364644900102929465358) (lf 1098968476817391652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279994892218925104) (lf 115455969525842) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3473789))) (node (node (node (lf 5033517067) (lf 8043537106642709839900) (lf 5033517067) (lf 5033517067)) (node (lf 11068532865974057410596) (lf 891787499989942280) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1098999269653364884) (lf 936852081955274800) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846250171)) (node (node (lf 1220629) (lf 963864884029063212) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 828743702276407316) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053717661) (lf 1098976173398786098) (lf 139103053717661) (lf 139103053717661)) (lf 3490065)) (node (node (lf 10478164998020239958036) (lf 138550948364346) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1663171) (lf 1098968476816900132) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 108858631045188) (lf 16040911047) (lf 16040911047)) (lf 3342675)) (node (node (lf 12282306727) (lf 7674584199774221926408) (lf 12282306727) (lf 12282306727)) (node (lf 663631) (lf 846767996659007526) (lf 663631) (lf 663631)) (lf 16846315731) (lf 11544059948)))) (node (node (node (node (lf 1597575) (lf 963883583041880142) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 765686710691774472) (lf 31339370061861) (lf 31339370061861)) (node (lf 132506252353743) (lf 93465468076074) (lf 132506252353743) (lf 132506252353743)) (lf 1135043461982863588)) (node (node (lf 94568470102148) (lf 8043735265026314502172) (lf 94568470102148) (lf 94568470102148)) (node (lf 11216124826914660876304) (lf 738671707312914452) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1794139) (lf 111057922768944) (lf 1794139) (lf 1794139)) (lf 139104664395965)) (node (node (lf 1499287) (lf 8265096202707324796972) (lf 1499287) (lf 1499287)) (node (lf 33539064487979) (lf 7674737328758622568468) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305041) (lf 9002902921859335503928) (lf 15101305041) (lf 15101305041)) (lf 3162411)) (node (node (lf 86441664369572614215221262) (lf 138554572243056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7046995977) (lf 846766897147379748) (lf 7046995977) (lf 7046995977)) (node (lf 1126030764498567338) (lf 8117477228414757322822) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178861))) (node (node (node (lf 1220741) (lf 9664102416) (lf 1220741) (lf 1220741)) (node (lf 101166412513444) (lf 801715507710803976) (lf 101166412513444) (lf 101166412513444)) (node (lf 120410953375891) (lf 891806191956049962) (lf 120410953375891) (lf 120410953375891)) (lf 9150697582724241866934)) (node (node (lf 10035389081661512728584) (lf 100066832859176) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339638579221) (lf 6936741465019331723284) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555817045) (lf 134148204101680) (lf 53332555817045) (lf 53332555817045)) (lf 2105583)) (node (node (lf 12416360585) (lf 14227767348) (lf 12416360585) (lf 12416360585)) (node (lf 1548349) (lf 9003001981259928535060) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 936852081955340348) (lf 1925351) (lf 1925351)) (lf 3211577)) (node (node (lf 1843361) (lf 14966128708) (lf 1843361) (lf 1843361)) (node (lf 7315480645) (lf 909817291930681380) (lf 7315480645) (lf 7315480645)) (node (lf 1958095) (lf 111057923014730) (lf 1958095) (lf 1958095)) (lf 3375481))) (node (node (node (lf 1122313) (lf 7822347307946563190800) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 846751503716155400) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 101159633616944) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315284664)) (node (node (lf 5570207763) (lf 8265123222106065813544) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299797) (lf 801722102096216084) (lf 64325524299797) (lf 64325524299797)) (node (lf 6241820701) (lf 9002902918560800620594) (lf 6241820701) (lf 6241820701)) (lf 17249050849)) (node (node (lf 12550627475) (lf 1135030259721961524) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 765702103586127908) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 936852083834486844) (lf 7315693637) (lf 7315693637)) (lf 3260747)) (node (node (lf 95119098552453) (lf 7674512142180183867400) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912858300559) (lf 846767993437683750) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 134148204101736) (lf 140753663541456) (lf 140753663541456)) (lf 3383707))) (node (node (node (lf 1663115) (lf 774704901304713244) (lf 1663115) (lf 1663115)) (node (lf 12684992677) (lf 8117477194329896861704) (lf 12684992677) (lf 12684992677)) (node (lf 14430134471) (lf 103361341259824) (lf 14430134471) (lf 14430134471)) (lf 68727732084797)) (node (node (lf 10182981059645553156114) (lf 1135001672419278892) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1107986675685277846) (lf 7305757411287486660628) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1135028616763703452) (lf 7674692312553558081592) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3277077)) (node (node (lf 12684861595) (lf 117661971955796) (lf 12684861595) (lf 12684861595)) (node (lf 5839118407) (lf 7305712384087305895972) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 990902974870536260) (lf 15503777959) (lf 15503777959)) (lf 3473751)) (node (node (lf 127005875314855) (lf 9002749773083725561864) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223439) (lf 1098969576328691750) (lf 6510223439) (lf 6510223439)) (lf 68727597867093) (lf 12215148598))))) (node (node (node (node (node (lf 90119) (lf 14228414548) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 747672309497905160) (lf 1384489) (lf 1384489)) (node (lf 62127843434513) (lf 990883184466690086) (lf 62127843434513) (lf 62127843434513)) (lf 112434676557187077582258228)) (node (node (lf 10537279627) (lf 1080949679992504348) (lf 10537279627) (lf 10537279627)) (node (lf 16040386703) (lf 936823496532164616) (lf 16040386703) (lf 16040386703)) (node (lf 135804116164759) (lf 115454224400432) (lf 135804116164759) (lf 135804116164759)) (lf 68726792364093)) (node (node (lf 14295408787) (lf 113261241024556) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136309) (lf 846758100785922068) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 891813885987291192) (lf 778319) (lf 778319)) (lf 3359007)) (node (node (lf 14832378013) (lf 138552693194836) (lf 14832378013) (lf 14832378013)) (node (lf 1035941177349128326) (lf 6936804524210208047140) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161833) (lf 114356457701444) (lf 7584161833) (lf 7584161833)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 85771570872336) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 891787497708060680) (lf 57727112224777) (lf 57727112224777)) (node (lf 123159329751184) (lf 846770192997908522) (lf 123159329751184) (lf 123159329751184)) (lf 8121147479)) (node (node (lf 9731956871) (lf 9298167905236374257692) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 738671709728833556) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439131) (lf 114356457701424) (lf 121510733439131) (lf 121510733439131)) (lf 1139548161054572732)) (node (node (lf 14429642887) (lf 8855446056262632734764) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 909808495569223700) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101206689) (lf 8117504242315940200504) (lf 15101206689) (lf 15101206689)) (lf 3457325)) (node (node (lf 1269903) (lf 8855446078252865290324) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 945846087204765732) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 9002947965552190685254) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408241))) (node (node (node (lf 4765048839) (lf 1134986279256490000) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 7453313342881852227592) (lf 1400875) (lf 1400875)) (node (lf 8929188018558074372242) (lf 1098971775352274986) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113643749955258445950943288)) (node (node (lf 14026940559) (lf 117659019165736) (lf 14026940559) (lf 14026940559)) (node (lf 29140480991253) (lf 81368424251412) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605909) (lf 9002839868166017318962) (lf 68725718605909) (lf 68725718605909)) (lf 1958111)) (node (node (lf 1515681) (lf 16643981364) (lf 1515681) (lf 1515681)) (node (lf 68723570860077) (lf 6789149506826970382372) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 1098981670956597308) (lf 1925315) (lf 1925315)) (lf 3506491)) (node (node (lf 417827) (lf 7248609375) (lf 417827) (lf 417827)) (node (lf 7315628101) (lf 8117513238520078680100) (lf 7315628101) (lf 7315628101)) (node (lf 70926084186161) (lf 990906274479308880) (lf 70926084186161) (lf 70926084186161)) (lf 3506553))) (node (node (node (lf 11342520455) (lf 8855446040869469945872) (lf 11342520455) (lf 11342520455)) (node (lf 59927477723179) (lf 990866690986770440) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416787) (lf 990893079265738800) (lf 16443416787) (lf 16443416787)) (lf 16980599027)) (node (node (lf 14161191059) (lf 9298239969427482083368) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 801722104780570644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 936846586276347954) (lf 123709890977949) (lf 123709890977949)) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 138550679928886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135011022429847708) (lf 90164517273636) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16443547813) (lf 9003002003250161090620) (lf 16443547813) (lf 16443547813)) (lf 3359055)) (node (node (lf 8412490009117514285188) (lf 6272631650169745866760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 113813078204559) (lf 1098969576328527910) (lf 113813078204559) (lf 113813078204559)) (lf 7718199347) (lf 1008895936393117712)))) (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 747672311913824264) (lf 57727112241189) (lf 57727112241189)) (node (lf 7584096337) (lf 1098969576329019430) (lf 7584096337) (lf 7584096337)) (lf 139104933028083)) (node (node (lf 11611021445) (lf 113260167282716) (lf 11611021445) (lf 11611021445)) (node (lf 15973269646) (lf 74774039298056) (lf 15973269646) (lf 15973269646)) (node (lf 1843415) (lf 134148203774000) (lf 1843415) (lf 1843415)) (lf 114852565098911132447113276)) (node (node (lf 14295408773) (lf 123156845821996) (lf 14295408773) (lf 14295408773)) (node (lf 11511308765289750364200) (lf 909808493555908628) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827023) (lf 101162049634360) (lf 1827023) (lf 1827023)) (lf 3227941)) (node (node (lf 8117414157133615939732) (lf 123159932829786) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047012421) (lf 828752498637864996) (lf 7047012421) (lf 7047012421)) (node (lf 7315742763) (lf 1098993765584617540) (lf 7315742763) (lf 7315742763)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 7600815242275805528080) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 990866690986606600) (lf 57728185999369) (lf 57728185999369)) (node (lf 131956429430928) (lf 846770195682263082) (lf 131956429430928) (lf 131956429430928)) (lf 16712130775)) (node (node (lf 13892706443) (lf 7895981175048344272936) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 6936723450620822208532) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407790235) (lf 115455969345584) (lf 138003407790235) (lf 138003407790235)) (lf 1056879)) (node (node (lf 1237141) (lf 9298276000423524368428) (lf 1237141) (lf 1237141)) (node (lf 102816351084699) (lf 936830093601931284) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 990893080339775544) (lf 942187) (lf 942187)) (lf 3162419)) (node (node (lf 2214830097) (lf 9298276037806919712880) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 1098968476817063972) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 1098987168515031110) (lf 16175194343) (lf 16175194343)) (lf 3506545))) (node (node (node (lf 13355786375) (lf 116557896908816) (lf 13355786375) (lf 13355786375)) (node (lf 11611234443) (lf 828737105475076104) (lf 11611234443) (lf 11611234443)) (node (lf 51132995625029) (lf 936846584397054000) (lf 51132995625029) (lf 51132995625029)) (lf 13872528070710125199416)) (node (node (lf 14027071633) (lf 136350717116456) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286613) (lf 945837291111579668) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510321749) (lf 846774593728774194) (lf 6510321749) (lf 6510321749)) (lf 8658067569)) (node (node (lf 3959660571) (lf 981901273039798324) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 747687705076613156) (lf 68723570810909) (lf 68723570810909)) (node (lf 8929278100447367282850) (lf 7674755365147364638780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 1466531) (lf 666607514862911496) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 9003001990056021557284) (lf 1695823) (lf 1695823)) (node (lf 111225344864161882050265136) (lf 1098992666073202768) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3391869))) (node (node (node (lf 11342585993) (lf 6862945485923151052828) (lf 11342585993) (lf 11342585993)) (node (lf 59927477723173) (lf 7453376393276635529224) (lf 59927477723173) (lf 59927477723173)) (node (lf 14832803989) (lf 103358656905264) (lf 14832803989) (lf 14832803989)) (lf 16846315739)) (node (node (lf 14161240211) (lf 11543150636) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 7453313349478921994260) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218709) (lf 9003001997752602951730) (lf 139103322218709) (lf 139103322218709)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 123157785346106) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614467) (lf 990882084149395492) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 909835981346619460) (lf 7047274535) (lf 7047274535)) (lf 3490127)) (node (node (lf 10846928731713944436742) (lf 6936714436824497684488) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8781650092566125265038) (lf 6936804525309719674918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16443662515) (lf 819747502097350696)))) (node (node (node (node (lf 1597573) (lf 16644333688) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 765686708007419912) (lf 31338833174537) (lf 31338833174537)) (node (lf 6510223377) (lf 936842186350526506) (lf 6510223377) (lf 6510223377)) (lf 136905641205973)) (node (node (lf 85771571773572) (lf 131951865233436) (lf 85771571773572) (lf 85771571773572)) (node (lf 62125695672337) (lf 6567779561946705330196) (lf 62125695672337) (lf 62125695672337)) (node (lf 2040021) (lf 936859778536783920) (lf 2040021) (lf 2040021)) (lf 141304224719069)) (node (node (lf 5838921751) (lf 8265069181109560524844) (lf 5838921751) (lf 5838921751)) (node (lf 16711622825) (lf 81370840334356) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695200) (lf 8117459206319666413624) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162407)) (node (node (lf 221207) (lf 136354475212896) (lf 221207) (lf 221207)) (node (lf 7047012361) (lf 7674692301558441803812) (lf 7047012361) (lf 7047012361)) (node (lf 16846250187) (lf 134148204068932) (lf 16846250187) (lf 16846250187)) (lf 3539297))) (node (node (node (lf 1122437) (lf 7600833256674315042832) (lf 1122437) (lf 1122437)) (node (lf 101716168335497) (lf 801715505026449416) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222074355730) (lf 93465468239914) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577781975)) (node (node (lf 1187857) (lf 1008898681950601256) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 747678909252026388) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 1098999263142838320) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138689183988937637950)) (node (node (lf 10805747849) (lf 1135007169977434164) (lf 10805747849) (lf 10805747849)) (node (lf 1126003273486450842) (lf 9002956945263654748180) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1990885) (lf 1098979471933669432) (lf 1990885) (lf 1990885)) (lf 3424567)) (node (node (lf 10805813393) (lf 122609505796164) (lf 10805813393) (lf 10805813393)) (node (lf 5436432453) (lf 9002902910864219226148) (lf 5436432453) (lf 5436432453)) (node (lf 1958123) (lf 945866979402203210) (lf 1958123) (lf 1958123)) (lf 3309941))) (node (node (node (lf 13355901063) (lf 131951059927056) (lf 13355901063) (lf 13355901063)) (node (lf 12550758539) (lf 7453331357280361742344) (lf 12550758539) (lf 12550758539)) (node (lf 46734814781461) (lf 97863783039024) (lf 46734814781461) (lf 46734814781461)) (lf 17249018101)) (node (node (lf 1543675923) (lf 8265096200508301541416) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864341) (lf 1098959680723877908) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321693) (lf 97863514751026) (lf 6510321693) (lf 6510321693)) (lf 8657969249)) (node (node (lf 10537361547) (lf 1008926169741606964) (lf 10537361547) (lf 10537361547)) (node (lf 11658900734476825231388) (lf 765702101170208804) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 7047258181) (lf 9002920938456868274236) (lf 7047258181) (lf 7047258181)) (lf 3457353)) (node (node (lf 88255274378863047984037892) (lf 666607516205088776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929432590) (lf 765703203097755686) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181843694) (lf 1098993765584797778) (lf 17181843694) (lf 17181843694)) (lf 3506557))) (node (node (node (lf 1171595) (lf 8264898035527627112476) (lf 1171595) (lf 1171595)) (node (lf 103915460059301) (lf 891787500258377736) (lf 103915460059301) (lf 103915460059301)) (node (lf 1761367) (lf 945859281344233520) (lf 1761367) (lf 1761367)) (lf 16846119099)) (node (node (lf 46732801187861) (lf 981879282806980652) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 828743702544842772) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520916) (lf 846777889579302968) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3522833)) (node (node (lf 10537361557) (lf 131955220676686) (lf 10537361557) (lf 10537361557)) (node (lf 1728707) (lf 6789203550022498926628) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 108858899480644) (lf 16040911015) (lf 16040911015)) (lf 3375445)) (node (node (lf 11342766215) (lf 8117306057544056471560) (lf 11342766215) (lf 11342766215)) (node (lf 6510223439) (lf 945847186716393510) (lf 6510223439) (lf 6510223439)) (lf 16846315699) (lf 13087637548)))) (node (node (node (node (lf 1204363) (lf 981897981551394894) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 801715503818473480) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573265) (lf 93465736511530) (lf 123709085573265) (lf 123709085573265)) (lf 1135043461982863572)) (node (node (lf 94568470151300) (lf 8265096193911231774748) (lf 94568470151300) (lf 94568470151300)) (node (lf 1466419) (lf 7305649324896429572116) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 1098989367538040880) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606975708)) (node (node (lf 1761431) (lf 8855392013067104190508) (lf 1761431) (lf 1761431)) (node (lf 67624059232307) (lf 891794097059708948) (lf 67624059232307) (lf 67624059232307)) (node (lf 17248821469) (lf 7674755362948341383224) (lf 17248821469) (lf 17248821469)) (lf 3195179)) (node (node (lf 1319067) (lf 138555109113976) (lf 1319067) (lf 1319067)) (node (lf 7047094281) (lf 9002857874867945439268) (lf 7047094281) (lf 7047094281)) (node (lf 8389533805) (lf 909835983359918150) (lf 8389533805) (lf 8389533805)) (lf 3244397))) (node (node (node (lf 1351813) (lf 927820693310439440) (lf 1351813) (lf 1351813)) (node (lf 92919873962120) (lf 9002812823478508863496) (lf 92919873962120) (lf 92919873962120)) (node (lf 133605092909203) (lf 909820590197129258) (lf 133605092909203) (lf 133605092909203)) (lf 2039929)) (node (node (lf 10035389090457605750792) (lf 102265856147496) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864371) (lf 765693307761541140) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510321755) (lf 6936804531906789441586) (lf 6510321755) (lf 6510321755)) (lf 2105567)) (node (node (lf 1220745) (lf 14362001460) (lf 1220745) (lf 1220745)) (node (lf 33539064504365) (lf 81371109064724) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990887) (lf 945859281344299068) (lf 1990887) (lf 1990887)) (lf 3277113)) (node (node (lf 15100813457) (lf 14966161476) (lf 15100813457) (lf 15100813457)) (node (lf 7315628107) (lf 8117504231320823922724) (lf 7315628107) (lf 7315628107)) (node (lf 1974385) (lf 1098989367538286666) (lf 1974385) (lf 1974385)) (lf 3408249))) (node (node (node (lf 2751602697) (lf 8265069165716397735952) (lf 2751602697) (lf 2751602697)) (node (lf 33538393350187) (lf 846751503984590856) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327672045589) (lf 891813885987192880) (lf 64327672045589) (lf 64327672045589)) (lf 2056315)) (node (node (lf 5570453523) (lf 8855419032465845207080) (lf 5570453523) (lf 5570453523)) (node (lf 64324987297813) (lf 7305712375291212873748) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718556701) (lf 909824988243640370) (lf 68725718556701) (lf 68725718556701)) (lf 17249018097)) (node (node (lf 14698111123) (lf 116560447045686) (lf 14698111123) (lf 14698111123)) (node (lf 139100905906333) (lf 765702103854563364) (lf 139100905906333) (lf 139100905906333)) (node (lf 7315693605) (lf 9002947960054632546364) (lf 7315693605) (lf 7315693605)) (lf 3375437)) (node (node (lf 125905692598437) (lf 666607518621007880) (lf 125905692598437) (lf 125905692598437)) (node (lf 131405666967751) (lf 91264028901414) (lf 131405666967751) (lf 131405666967751)) (lf 17181843664) (lf 3441023))) (node (node (node (lf 13624270987) (lf 94568469331996) (lf 13624270987) (lf 13624270987)) (node (lf 103365704237220) (lf 909801898499457032) (lf 103365704237220) (lf 103365704237220)) (node (lf 16577650899) (lf 1098981670956531760) (lf 16577650899) (lf 16577650899)) (lf 70926889558077)) (node (node (lf 10182981059645083369476) (lf 100067101294636) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107986675685179542) (lf 7453331363877431509012) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1135030266232471708) (lf 8117414170323392626744) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3293461)) (node (node (lf 14832345243) (lf 119860995244116) (lf 14832345243) (lf 14832345243)) (node (lf 118211393151111) (lf 7674647265562168016932) (lf 118211393151111) (lf 118211393151111)) (node (lf 1108016365720617126) (lf 111057654333508) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490135)) (node (node (lf 12282290311) (lf 6272640657369000624136) (lf 12282290311) (lf 12282290311)) (node (lf 7583965263) (lf 909818391442309158) (lf 7583965263) (lf 7583965263)) (lf 68727597867061) (lf 13087719478))))) (node (node (node (node (node (lf 155655) (lf 14228676692) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 7453232278088559411208) (lf 26940786663461) (lf 26940786663461)) (node (lf 794705) (lf 990883184735125542) (lf 794705) (lf 794705)) (lf 112434528969722038816768052)) (node (node (lf 11611021451) (lf 1134992876326256668) (lf 11611021451) (lf 11611021451)) (node (lf 11409866894) (lf 9002947931467330224136) (lf 11409866894) (lf 11409866894)) (node (lf 9076798001593970114710) (lf 120952453627952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658419804)) (node (node (lf 117108525670547) (lf 116559775957036) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136297) (lf 846758101054357524) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 909828284765208632) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 12684861589) (lf 123159664394326) (lf 12684861589) (lf 12684861589)) (node (lf 1035945575395639430) (lf 828752495953510436) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032745) (lf 1098992666072973380) (lf 8121032745) (lf 8121032745)) (lf 3318163))) (node (node (node (lf 1089541) (lf 8855139796094808195088) (lf 1089541) (lf 1089541)) (node (lf 31339370061833) (lf 909801896485978120) (lf 31339370061833) (lf 31339370061833)) (node (lf 131955422773392) (lf 7453331375972059414570) (lf 131955422773392) (lf 131955422773392)) (lf 8121147447)) (node (node (lf 1187983) (lf 94569274638376) (lf 1187983) (lf 1187983)) (node (lf 133603213631667) (lf 738671709997269012) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139083) (lf 1098992666072973360) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609204125884)) (node (node (lf 14429905047) (lf 9298167914032467279916) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 909808495837659156) (lf 103916399648923) (lf 103916399648923)) (node (lf 9445746397716005126304) (lf 936849884542795832) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3506477)) (node (node (lf 1826971) (lf 9298167936022699835476) (lf 1826971) (lf 1826971)) (node (lf 6107553867) (lf 990882084149559332) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 990900776652734534) (lf 1957999) (lf 1957999)) (lf 3441009))) (node (node (node (lf 9597689991) (lf 100065222246416) (lf 9597689991) (lf 9597689991)) (node (lf 10994736873683535806474) (lf 7674674271766769500168) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8929206032956583854226) (lf 828760191729549360) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13872528070710259515448)) (node (node (lf 114908697059465) (lf 119858042454056) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412517) (lf 891794094777827348) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369947) (lf 846774591044419634) (lf 8389369947) (lf 8389369947)) (lf 1153058960071049438)) (node (node (lf 1515657) (lf 16912449588) (lf 1515657) (lf 1515657)) (node (lf 68723570860061) (lf 6936723459416915230756) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 7674737350748855124028) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 1351843) (lf 14966161512) (lf 1351843) (lf 1351843)) (node (lf 1495245659191197764) (lf 9002956954059747770404) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 62129722499121) (lf 9003002014245277368400) (lf 62129722499121) (lf 62129722499121)) (lf 3187075))) (node (node (node (lf 9731907717) (lf 9298167898639304491024) (lf 9731907717) (lf 9731907717)) (node (lf 33538393350181) (lf 74773770567688) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916693) (lf 101162049536048) (lf 14295916693) (lf 14295916693)) (lf 16980599019)) (node (node (lf 12013723795) (lf 9298275998224501112872) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 9002812830075578630164) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766869) (lf 9002947954557074407474) (lf 139103053766869) (lf 139103053766869)) (lf 3293443)) (node (node (lf 1286173) (lf 113262180548666) (lf 1286173) (lf 1286173)) (node (lf 138551150084252) (lf 891802890870849572) (lf 138551150084252) (lf 138551150084252)) (node (lf 16376438948) (lf 103361341620284) (lf 16376438948) (lf 16376438948)) (lf 3408207)) (node (node (lf 1026913085091496068) (lf 738665108900970504) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8781650092566125297862) (lf 801732000116785190) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577896691) (lf 1080953530431176720)))) (node (node (node (node (lf 1138821) (lf 15033983072) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 747672312182259720) (lf 31339370061863) (lf 31339370061863)) (node (lf 6510223377) (lf 828755793683021866) (lf 6510223377) (lf 6510223377)) (lf 139104664576213)) (node (node (lf 11611119761) (lf 116558702215196) (lf 11611119761) (lf 11611119761)) (node (lf 130853293572238) (lf 1098953083654569992) (lf 130853293572238) (lf 130853293572238)) (node (lf 2040023) (lf 936857579513495600) (lf 2040023) (lf 2040023)) (lf 114852675792886373586534460)) (node (node (lf 117108525670533) (lf 131952938975276) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639145) (lf 936830091722784788) (lf 12416639145) (lf 12416639145)) (node (lf 1843297) (lf 101162318069816) (lf 1843297) (lf 1843297)) (lf 3260709)) (node (node (lf 270363) (lf 136354072559706) (lf 270363) (lf 270363)) (node (lf 4765294601) (lf 9002839860469435924516) (lf 4765294601) (lf 4765294601)) (node (lf 7181262891) (lf 120953259130948) (lf 7181262891) (lf 7181262891)) (lf 3473761))) (node (node (node (lf 2483200005) (lf 8264898028930557345808) (lf 2483200005) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 74773770403848) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728595) (lf 9002857878166480322602) (lf 1728595) (lf 1728595)) (lf 16712130743)) (node (node (lf 1171591) (lf 8855211866882985787432) (lf 1171591) (lf 1171591)) (node (lf 1089973376620322978) (lf 747678906567671828) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 1098993765584617520) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007735)) (node (node (lf 12416376969) (lf 12214255668) (lf 12416376969) (lf 12416376969)) (node (lf 138001260044443) (lf 9002947938064399990804) (lf 138001260044443) (lf 138001260044443)) (node (lf 106994141370981130044981282) (lf 9003002001051137835064) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227955)) (node (node (lf 6509830173) (lf 1004417075240370184) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 7674737337554715590692) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 8117504252211544850506) (lf 16175194319) (lf 16175194319)) (lf 3539313))) (node (node (node (lf 11208351879) (lf 117657408552976) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 9002839845076273135624) (lf 15772000427) (lf 15772000427)) (node (lf 64327672045651) (lf 945853783786012720) (lf 64327672045651) (lf 64327672045651)) (lf 16712130805)) (node (node (lf 114909770817673) (lf 138549740404776) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325524332597) (lf 990873288056373268) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725987057749) (lf 9002857882564526833714) (lf 68725987057749) (lf 68725987057749)) (lf 8658067553)) (node (node (lf 6107144219) (lf 1008922871206674484) (lf 6107144219) (lf 6107144219)) (node (lf 68723570745373) (lf 747687705345048612) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876069) (lf 8117477222917199183932) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 1351717) (lf 6567707497755597504520) (lf 1351717) (lf 1351717)) (node (lf 61028197556295) (lf 90167202086948) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991998988336) (lf 990907373722501202) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3416479))) (node (node (node (lf 756683911430455428) (lf 92369446043676) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316686594672508964) (lf 7674737322161552801800) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16443416725) (lf 891816085010481200) (lf 16443416725) (lf 16443416725)) (lf 16846315707)) (node (node (lf 14161436819) (lf 927836086473228332) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 7674674278363839266836) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890928797) (lf 97863783481394) (lf 123709890928797) (lf 123709890928797)) (lf 3375377)) (node (node (lf 10478164998020239958042) (lf 131953878499386) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 680003) (lf 90166933192740) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 936857579513495620) (lf 7986798631) (lf 7986798631)) (lf 3162451)) (node (node (lf 10847144912192706764834) (lf 738665110243147784) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8781650092016033906830) (lf 828753597881057318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880275) (lf 11275624488)))) (node (node (node (node (lf 1138823) (lf 16644595832) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 7305676339897124077576) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583965201) (lf 945849385739485226) (lf 7583965201) (lf 7583965201)) (lf 139104664461525)) (node (node (lf 94567664795780) (lf 136349911810076) (lf 94567664795780) (lf 94567664795780)) (node (lf 62125695639569) (lf 6789140490831622602772) (lf 62125695639569) (lf 62125695639569)) (node (lf 2040033) (lf 990902974870536240) (lf 2040033) (lf 2040033)) (lf 141304224719037)) (node (node (lf 1237139) (lf 8855364991469339918380) (lf 1237139) (lf 1237139)) (node (lf 136351858475176) (lf 81371108769812) (lf 136351858475176) (lf 136351858475176)) (node (lf 106390194929471084095471648) (lf 891813888269008952) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3211559)) (node (node (lf 221199) (lf 138553498501216) (lf 221199) (lf 221199)) (node (lf 7047094341) (lf 8117414159328276348964) (lf 7047094341) (lf 7047094341)) (node (lf 16846250155) (lf 134148204101700) (lf 16846250155) (lf 16846250155)) (lf 3162467))) (node (node (node (lf 10000343173) (lf 8264916043329066860560) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 7305712368694143107080) (lf 101716168319113) (lf 101716168319113)) (node (lf 120410819158163) (lf 93465736675370) (lf 120410819158163) (lf 120410819158163)) (lf 16577781943)) (node (node (lf 26939175854089) (lf 1080956277062271016) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538930286643) (lf 9002758786880050085908) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956382669815962) (lf 7248609328) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105595)) (node (node (lf 12416458901) (lf 12482723892) (lf 12416458901) (lf 12416458901)) (node (lf 1126003273486385306) (lf 990873288862040084) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876163) (lf 891816085010546748) (lf 1876163) (lf 1876163)) (lf 3506487)) (node (node (lf 15100813469) (lf 6979878975) (lf 15100813469) (lf 15100813469)) (node (lf 7315529803) (lf 8117477209723059650596) (lf 7315529803) (lf 7315529803)) (node (lf 16040911055) (lf 990902975675990090) (lf 16040911055) (lf 16040911055)) (lf 3342709))) (node (node (node (lf 13356032135) (lf 136349106503696) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 7674692286165279014920) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158293) (lf 1098976173398310960) (lf 64327135158293) (lf 64327135158293)) (lf 16712114361)) (node (node (lf 1812111379) (lf 9150539916047970631720) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 6789203541226405904404) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725987057693) (lf 1098976173398458418) (lf 68725987057693) (lf 68725987057693)) (lf 17249050873)) (node (node (lf 12550643867) (lf 1135026961187029044) (lf 12550643867) (lf 12550643867)) (node (lf 103916399599773) (lf 7305676355290286866468) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258149) (lf 8117504244514963456060) (lf 7047258149) (lf 7047258149)) (lf 3490121)) (node (node (lf 88255274414891845003001860) (lf 7305577260705321746440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912858300615) (lf 801731996492890150) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175186128) (lf 120953527664732) (lf 16175186128) (lf 16175186128)) (lf 3539325))) (node (node (node (lf 1269899) (lf 8855193845887406506012) (lf 1269899) (lf 1269899)) (node (lf 11611234469) (lf 9002902895471056437256) (lf 11611234469) (lf 11611234469)) (node (lf 12618104422856248672278) (lf 990895278289027120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9298289549712696230074)) (node (node (lf 10182836931262867980292) (lf 1008900880973856812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 828762948696850582) (lf 9002839851673342902292) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1008927827197329564) (lf 7305757431078695960632) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3178773)) (node (node (lf 103914386186389) (lf 136353267253326) (lf 103914386186389) (lf 103914386186389)) (node (lf 696389) (lf 6936777502612443775012) (lf 696389) (lf 696389)) (node (lf 16577781959) (lf 1098987168514752580) (lf 16577781959) (lf 16577781959)) (lf 3359063)) (node (node (lf 15503532199) (lf 738665112659066888) (lf 15503532199) (lf 15503532199)) (node (lf 7583965263) (lf 91266444984358) (lf 7583965263) (lf 7583965263)) (lf 16309182643) (lf 1335348)))) (node (node (node (node (lf 1335435) (lf 1008919577168183374) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 828737101985349640) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595473) (lf 801734199408476202) (lf 132505178595473) (lf 132505178595473)) (lf 1117027414004498644)) (node (node (lf 1171471) (lf 9298113862040845713436) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 7674584206371291693076) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 945870276460675120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1153060609606975676)) (node (node (lf 12282159251) (lf 9150539918246993887276) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 9002902902068126203924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 8117477220718175928376) (lf 15101304993) (lf 15101304993)) (lf 3244331)) (node (node (lf 1319063) (lf 8265096221399022469198) (lf 1319063) (lf 1319063)) (node (lf 1477237857751449668) (lf 891802890871013412) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 68727060930605) (lf 909835983628353606) (lf 68727060930605) (lf 68727060930605)) (lf 3260781))) (node (node (node (lf 11074183301) (lf 954842291477315600) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 6936804508817045258248) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 133605361344659) (lf 936842187961401386) (lf 133605361344659) (lf 133605361344659)) (lf 66528440393785)) (node (node (lf 10035389090458612408334) (lf 9297996775047603634216) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 33538661834789) (lf 801722100888240148) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057755) (lf 7674674294856513683506) (lf 68725987057755) (lf 68725987057755)) (lf 2056439)) (node (node (lf 1515669) (lf 14630469684) (lf 1515669) (lf 1515669)) (node (lf 33539064504349) (lf 1098959680724336660) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892547) (lf 990895278289092668) (lf 1892547) (lf 1892547)) (lf 3326265)) (node (node (lf 303139) (lf 1004417079401119814) (lf 303139) (lf 303139)) (node (lf 6241787973) (lf 936838889426518052) (lf 6241787973) (lf 6241787973)) (node (lf 62129856946225) (lf 1098989367538319434) (lf 62129856946225) (lf 62129856946225)) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 8855364976076177129488) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926672416811) (lf 891787497708224520) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327135043605) (lf 909828284765110320) (lf 64327135043605) (lf 64327135043605)) (lf 8389615707)) (node (node (lf 10134659219) (lf 8855446054063609479208) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7674647256766074994708) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 909824988512075826) (lf 8389369885) (lf 8389369885)) (lf 17249018081)) (node (node (lf 12550627467) (lf 123157516910646) (lf 12550627467) (lf 12550627467)) (node (lf 103916332482716) (lf 801730896981262372) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852564549) (lf 9002956967253887303740) (lf 7852564549) (lf 7852564549)) (lf 3391821)) (node (node (lf 125905424130181) (lf 666607518889443336) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912858267791) (lf 936839987327270950) (lf 114912858267791) (lf 114912858267791)) (lf 1990771) (lf 3473791))) (node (node (node (lf 11476885643) (lf 10469408796) (lf 11476885643) (lf 11476885643)) (node (lf 11476983951) (lf 909801898767892488) (lf 11476983951) (lf 11476983951)) (node (lf 14430134423) (lf 108856349327408) (lf 14430134423) (lf 14430134423)) (lf 68727329366109)) (node (node (lf 83418980840616371454885892) (lf 9150404810258172526636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107986125593821334) (lf 7674692292762348781588) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794719) (lf 846777891995222072) (lf 794719) (lf 794719)) (lf 3326229)) (node (node (lf 10805813397) (lf 123159530176596) (lf 10805813397) (lf 10805813397)) (node (lf 127007486173319) (lf 801730900605157412) (lf 127007486173319) (lf 127007486173319)) (node (lf 66527500754985) (lf 111057922768964) (lf 66527500754985) (lf 66527500754985)) (lf 3359067)) (node (node (lf 15503646887) (lf 747672308155727880) (lf 15503646887) (lf 15503646887)) (node (lf 5436465169) (lf 936839988938145830) (lf 5436465169) (lf 5436465169)) (lf 66528305913909) (lf 12483584058))))))
set_option maxRecDepth 524288 in
private def p26679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1442289c4ff0a25385e2848e169d6307247584e83838e3a0a742c1c71d0939d60d88e749d1f163c7474e5d86e6397272fc3731cbd39962fb8e649c8b0dcc7224e2d809a38b271fc3691c7d39461b98e509bff13ac6ff41e7838e079a0f1c1c703c50fbe28683ee895f142425743af86e60eba1d6c373075901a60e6806887d314341f443e78a1a0f9a1f6c50d07d911061ba84408407072410142578396095a156c1cd05590ac60e682b088930dd4224444386ea110a1c3c371070d121e2858486856b073415a42af839a0aba159c1cd05650e261b88388870b0dc41c2438186e20e021c1c37107050ec61b983b087670dcc1d9444786ea111a25bc509096d12ce28484b28963142425844b58a1212d26f6c3731bd9149e28385269dab0dc476d4eaf86263b5274ec3751d5d152e0e58e9c8037152c00d4e698aca39a271dc1cd1c751bde06c82a10dee03fa2bac2030aea0a2a771c53d0c351df63c9877c8e6b1f0439a4ee18b62175255bc1b901a12abe5578ab69dbf1bf43da4edd8d8e0a140d54edb80ae15ec1c44ed9815e02ac0124ed7802a14dc04e4ed58c5e37c608d82fa97eb057c6f84ab185220a4c42a444586ea1112557caaf1562117c5fa4aaf88ae114c5574ed3814e3862768c4571b113b3e22f84571b151c0e3a787029d9b06e40a44ecb8cd60cca5e2cbc5174a2a6c2288ba68a3313fc28c4ec98b5a16ac2a64ec782360bda762c153004913460d784d109fe1b4c28a8ec38c863b063c687bf8f821efa75fc4ff035e134428a4dd19676364422a8dd098071ae435f869c888b17dc222453f8a7e225a5fdc6d90d3d2ade55b8c0308aa2fea6afcb091abe11546a24ea7991a2b5422a8cae888b03bc222453f9d4e244200dc53f0036080a75ec19d0346052275dcea91d7306cc0d1818c9d6f3ab47584eb5856a3ace012825502be0cda758c04b04053abe284850b08813ab62bc85750d8d3aae1258332854307141504ea983660522753c34312e13a963358334978b2f14550844d15452f1622d8455178938f636c8e3c9d470dd422246ed8f0e1bb2750c11b05f93a7e33583369d3b166404182569d3713c42164e998d9617f434441e9838e15940f44e9785123a562dc85b50a993a4e5078a3104262a32748cbdd04323222747c1c300e60922746c1c704f63a0a745c5650c353a2606d802f05ba115c70e8e878df603f237ec7870df93a1601e81e29d0700f40f44e818d3639fe235861c8dff1d3437f46778a7614f433b4e7d8a6614d433b4dfb8af637ea73dc0f502d939e636086bf03fe0bfc0d4828e9cef1b3432f859d098e1a2c2e787cd0f9e1e9273ac4ff0daa106428b46a7811e0224353804f004938d62ac802b1c6939ce38d87088def1cb437b4e719ca61b5c3634e6f837a0792736c073048d39ae126824f07651cb63e3872c9cd3071c01f81e69b2f15842ae8d969ccf2eac2ac8bac9ccb03bc22442e586d60b92731c37100a202cc1c442a9804a380c15482fa9cc300f404e4e5f80f60eba72ec15902aa0eba72dc50b1c0a00940a981aa9cb313fc28b816b1caf1e2c72ac7cf0e01394e33386650a99079605380d0813b071c0f240998132003c04e4e5180f60ec26fdc1c91bf5393e6528e4d87763252725c59507620eb400f866d0a9929e65318a85077629e2724c66909d61a8a723c14f093d0fae28680b307d5391603d83b29c8713ac1ae86a48f231e4c3c84e418076384c0124e3f8cc6054418f4e3d8b561b1a71dc5f701de0ac271cc5e70a9a18ac30f4e378aae075a2ecc5b10bb138d60df8e3385b209b40ec4e3181960252717c21f04b60752716c5370a620e12715c32903551e763dc879c9c53060c06480929c4f0b64712c6810c11388e31c812705f5388609a81290355387e22b80db01fd38762b082dd03b1386e1b785e101b610ca37dc70f0f461bea70cc5b10519385e33484b29c2b01e404945dd86e638522ebc5d70d76177270ac59901060ec2709c0e101be06aa708c72d0f8e1ec21f5c5bb07d5378628685bb07dd1a9e0ba817f011206ac06f8de08d4b1a9435b86a69bc3072404a802502ea05fc6f04def839a37ba707cc87077a3202706c50d07d5382e70081aa8eb31f1c3ac47618f561d8238dc7c70e351e661de8c868e7f04740d546e98dd21cfa372c6e50f311c5e3e487168e5f1c5c3e4871c8e2b1f1c38a471f8e5e1ee438f4467838e07a2072c0e508ce0442704c0c11c0f1e3c378c7ab0de1381609081250049380e091811f0049380608c8117004937fe3348159096537f62d183c89bf7015c10147cb8e821f6c3e54df98f1e1bae37586f1017d01a607182b080c7018c03480248c470934145461d8c4614d430e49639bf2258c18188cc9bf30c1418488ba9bef0cf44b44df58b92171c6984df3878a2a026f7c0e30bda0ac26f6c15502b20eca0eac1bf03a937a66f68def1bd1379e6f38df3056e0b2c5be4df399920ae45ca4def9bde2e7415c8cce9be31adc12883369bdb37b416782b705962e0a6f5cdeb059e0b2c5b94def857a0b4c5bb4de99bd237b66f682c305b22dd26f6cb8f057e33126f5cb6105b231aa6f4cb85197a0b1c68145c19bd2171c2e08c789bd331ec2e48d6690bb101c20583f310b9379e65f8b89057e33ea6f2c6bd1bc7013c6f0c0530355377e01d81109bbb0994135826d16a1) (q (ReplayFast.packedGroup 6 0x2bbc69582dd1711188e0128ed90c45074e01781d29fa71b840de84210a4d3f4630786171d293f3e31286429f9b1ae436185d49f971e443ab82e7031e127a7b9c4bf0cbe1b3c0d78f27069a3dca7bec1b101423df428c4fc981421dec3bb876b0f120f543568fbc9f8f058c33a84b29eeb1b3c7ba40a3814602940124fc582aa054c7e1c06700c2009274fc3591d3d3f0631b82fe9f7f12f41d383f51b5d379635d8de505193ef60d884150a313eee314811503dd3ee639a87429f6f2e6c52e821d18f51f5e26f87d69f6b32441c78c889f6732dc546821d179d3ec61108b6e9f5f38a434747d7868e1f5a7d6cfad0452086c5e74fad96e2088c65b4fab9f563eb45c5821d18cd3eb6115822516c13eae50f8a4b043e27aa720c079039639027d4c07901353e9e01e82429f4b049c24340e981da03a40d54fa38b4216744964fa18b0a0e827cfc4d309aa12f44514f9d89a61354266889e9f37003400b809a9f33055c0d54f9789ca149a7cac157066d3dde2dd80b307d93da608a8f689bd33ddc6f449a9880e10244d44f4386b63d0a77dc6631df53a960ab8ea49f2717b430f4df99bf23c9a7a3c1571e8d3e4612583368f0f16ec71e80b3051a1e1c0fa81f7070e0fba39bc73705c93e3e05781fd05193e36082810d00493e2e01a80929eff3dfc0ae82ac9f13042c0c64f6b8b763daa7c3c28703520bfa7bfce3b1efe0aba7c2c59704ad3e0e0d7840d1e4d3e0632f868a9eff17d42594f7d87a63dee3b5878e85ef0bdc31982b29ef30a7c71f4f7781c60ab27bacedb1ee738a43444f71889211ca7b7ced905193db61ba837309613dae059828c9ed318a41724f1b87d6152c71e47699e361da27b3c15d03553d9635c86bb1ec11f5e0a686610fae05ba7b1c03b01251c0626b87009ebf07cc14482870d863d7a7b0c1f3051a3d7e0d482fc9ebb092c71ec0b31c793c8e0db8f2284a719cc12983369eb700dc70e80249eb338a476d4f57834a0342727ce4f19053d5629985430c3d3d4e3c0878a9df31b6c77c4f518db217627a7c6c11dfd3d3608e84869e9707f47a4c2a500493d1e1258e9e864305341904f4582a605540124321868e0c8237ac58500ba173437a80c09e87055c74f4f4182a6041c0c64f3f8d721afc3514f3d8206063279dc6db0cd61a8a79cc5f10d8d3cde01f84669e6b1b943854f339bda0fba798c66909c61a8a797c24b1dfe069474f4f2d8f1a1d4c1d04ee7868e3b9a795c6f10f1e144a794c7890a253c9e26b86cf05cd3c963608336864319841904f238dc2149a39fc50b0e7d3c863aa878e9e3f042408180249e3b13a424c4f1b8ef211e278cc7910a213c5e143828d0b6a095a78ac14d1e2705bc788ce550f16144a787c1a902913c3633183a7093d3c2e127859a9e13380c17e4f078376149a775c675096d1bae0d78419052a39d4775878f032e1baa782c08d010e009277ecefd090d3c0e1bd8629022a11e2773c14d09ae06bc7734ee58b523b92780c03b01290aae337815b05560ce277fc24b05153bf671d83389de3167436684df029e197c1d3868b1de2127a3ebc68b0e071c0c3eb4efb82a2127a77cc1b709e2149a77bc15909693bd62d483d29de715ec1c34ef18eae1f52775c1af1dd5174e0b18675096917362e986ad0b993bbe053828a9ddb00e40f34eeb9dce39d2774c0a71c8d3b9e3c58e5502dd3b9605083d29d6f01ec04d4e5782de395c1734eb58b520dec1ea4e89826206aa736c37b074139ae70e806e9cb31e443d64e4b814e092c723c5b1051538f62dd828a9c6f1d941ea4e33944628cc22f89cc9c5f09ec7424e298f461e2a713c21916dd387602380490355382620c8e091ce91ebe05f85cf0deb1bd43d747df8072078a3eec45315891f6e70a80930fb302ac14347958b620a223a3c7470f291f3e07785f705651f36006801902211f260e68eb48d4f00ec3534575839215d23e3c1c91d6d1f060d78e588f73072476c45158da614523d9c5611c4d1eae3338e3c8f2706fc744458f8b1e39b23c3c3731cd514062808e468f0b00bc70e474f837e38da28bc0351c510ea61b98e4a86d7155c71741d3837e074a124c1c30491091e0e1824685d30db41d442e789fe145a0f7c36b05cd07060e081ee83e307040f841ed838207b2171c36b05d10a8e1b582e283af06fc0eb41d9837e07620e2c1c5054510d61b78434893f140424f43d38a0a0f4a3a3c74f0e8d1bd63a786f483371e4c0cd47638f261d8a3b6c7930ed91d5e3c987848de71e4c379474d8f261d5a389c74d0e25002e3c3800a8ee31e1c3b847a98f561ea23b5c7ab0ed51d563d587548e4b1eac39247798f821de23a9c7c10ea51e8e3e787cc8f031f3c3c0475f8f9e1d7a391c7cf0e451c163ed87048dcf1f6c373477f8fb61dfa3bbc7db0eed1d963ed87648e831f6c3a047338fb61cca3cbc7a30f651d2e3d1874a8e7b1e8c39e472b8f721caa39dc7c90e751ca63e487288a5f1f1c297476f8f8e1dba35ac7df0d691c1e3ee86b48e0b1f6435a452f8f2e14ba0cdc70703351b9e382819a80171b9c0054701835e13fc28b878b0f9e1c040a6816d0f9a198434487890fb61d04164831e8a0706fc2ac8e3286470da4191431f86d20c7a190c369064111de281847688f3140c23c43d18a0a0f421eac50507a910ce1b784329db713fc28a451189fe) (ReplayFast.packedGroup 6 0x430a875c533115e09ac12f8b9116a60eec1e090b3172640f45ca4b4f9d0a2e6c5a791030b9243dc12e8b5d175616ec1da85dd17752d3e5cd821304562d3c1408b5d04ba43aa881ce8517822e6c453825d16ba01e45d59101073627e2880c0cb21ff00d404b503d8d820f6481e83b091cb168c47250fd87b2394287dc8cf069622ca878c39b071a43c452e50f9809a0e1287bcb9b115e084c11590eb169d43d629a86c10502430c19b82eb01d60ac2879c99b0696250a878cd4b1c5b0f7471650ef919e0d3c43750ed807e078a875c53113f2012c820828121862e045ae90e986362402853c0d9214d430e36082810665430617587c6a15b14d429882eb2082006415a502f82a603c2614cc2904d609746204c299ab6097c61446a783921a9a70fc4571c3d40462f2902e9d3b3a748084fe385aa3f8a311cfdd0c453d2e0e68f4a8deb0a5c37a42a98a8e0aa280cc5532031389616d8e24a0af1b2c82b4fc987fe3f227bec4031ef91c061a08700a14303ac8605053898242b2786c02f214137960578de49d6b0544786451587fa3ad227fc4ff0a293f6e09190c29f2f046c8294f478c623f6a793c3591e8d37fe0db8f968f0b06bc793458f8386163a0dfc1bf0f0914262848dfea1cf0e441cb8b9ea1cb0d84871c36702ae0ce2854c457215143867d5821b045227da86fc5390a6e14c401a804d0136025c1c480c90186396a86ec4a10765436e709811085cb189c17250d986ae092c82d50d780f201d41454faf85ce3dec1ea4f838daa16747d78f82a1ab007400880cd030a0252869c1590965434616882d513f5433e02a83829fbf00640908fdea19b15cc1c250c580a206aa432c4070816102443250c383f20bf27d8cfab1adf089c1168fb087a3028420183d094df116422f8b3694bf297c53790c5072a430a537ca5f14de298c1c88a6694bf297c8628d6f2185297e5378a5e9adf43141ce8d6ea187430c6c150c5873243125d7c38d072e2eba6d2cda5071a0e2c6e54da59b5a0e5c6d250cb8ada07c2864d0c9058a0b7467350c9965e0b1c56f4add95ba0b1c1628b1e95bb2b7416e8cdaa18f431c67882dd15c5431e16382c5167d43161cd838f1b41430e1ce83931ae529be8618a83071a29ba861c397071629ca6f1cead1bc6080a860c1a7217f3ce4159450d8a1a02a40d54d4fa17e0f141dd8d4ea17f34fc1de8d389b8f166404184eb07652ca65948bbd05ba371a85ec5b30a9942ee04580851c0142e62cf86cd0b9d42de05084050b520f5285ac08109520eca859c07904ad42c635d86c10d393d9e2848f66a15f12f473a50ad829e42ae0d7816ea15300bc16e8e1ea14f178c15050a58bda40fa851c5ed0c35428616881d69343159411881e690c726844d2840310c5427e119806e9d3f092c74f509d8a6a079a84dc5650462426601e81e6a04b15948124e739ce63a3a84bc35b0d4142560718110a1270bac18b50918df64212847d02703b142360c38f62a0170b54805508b806a01e4718460788ae181a844c8df07f6234a843c2331fc1421601780fca107090c1015081838609742c7507f830e377a83ec2eb055d38260d88e088a5f070c2a8852ea0f70ac419c4e9d88ca3a724dfc56d008608640f849af87360e341cb89bf0a1626ba83cc5ed20ef038c1595039846e3bb276fc56320711c1e3df87069c3f178476f8e1e938f1b1435e85078a0e14342ea842293833b0432549bba0ce27044e383bb137541d613d900ea0e714cc12b450b8a16143482f50718bda0aca837c67909f141b6235869ea0d71ab41734edf9dbe1822834c03f03d1419e284850d1cbd41963268ec10a21418e1ae86a29cb339642e85061852a242274ec5eb1d3939961ba8e64a0bf01341c1505d8d9e1a3a82dc67502c60cda82cc1c9038e08ea779c0571de5415e27f84cf0bf6145482acec10c8d414e18782fca02303a48084045808a07c24f4c9e9058e0b244e449e9939e0b744f447718ee21cc2828c669095d413e2cc83b2a09b146c211504b828a412609981aaa08f13d40ac84fca08b13d427e904382b212da820c2eb040540fe17582b08dff1bfc3b9503d8102020c19b4fa58c723e9281dc017076140e601981d884a309440af8330a05f037415f81c5205e076281bc03b022240d600e809aa067081c0ea5031803a025a817c72d0e113a0632b8e80a0570374815502d8d360d8a815c5e5086540a600481c4a04f1c4437e80f6a04b195c30f46ff8dfe03f2811c5330a86186207fc03101fd408638a81f0a03f005c04b501d8022007404a4e2588ae1784712501b8b3a1eba80cc6410c0d3fbe18d8feea02f17ac751501585a6075a809c46d022140462328ea2a01f1594741500d8a3610a2805c641128940262a1861a9e6b3cd42c45007831609f2802c0cb2007146c21650018c7a187a297c58d0a5d3ffe00b80949ffb09f404d4ffb87ae17727fcc4a11c893fde23d8ff5809a0e1a7f9c5c311953fc63ce85a49fdf000400182490e3e07127f6c41f01a13f8e2f180d91fc60c1c07e8edf0c0d3fae0c5869c9fd317b41574fe78312377a7f2c58112893a1e0178e8703ad3f8e15087310dfa03f27f0c0390e0b15940f3436986d219843824fdf8a7a0e147ed4fdd839607241444fdb887a121a7ecc6dd0ba93ce62fa8f389faf189c14f830505451a2e330868a9fab))) (q (q (ReplayFast.packedGroup 6 0x30be11881df17f130ae1c78daa98533a142b28ddb184b1b0435d8315122230944764c278d821aec612c5ff0bfa241c489869d09e60262611c395073635d25a3cb47121d2ff60538ab6968f2ff45a34bb78d821aec0f98281176e1a740c5835f181a026a5a3c5650d861aec32d8b46983f1b0435d81f305022edc34e818b01260d7c606c01d00ee41ea5dbc2810d821b1435d86c306c20d9c0ab8183176e3b72605c8f1124217f448f4c07803a024a5fecbed168d2fe629b85330d8a2fa405390b300f2026c0c190bb1f312fb618a8e84976f43dc19c4ba7831602625c9c0e90891245e482890b11cb131c397c3a71b7119ee4768601120d04461158e9280c71cbc031867b022209ac5cc825f04d61aec36086c30aca1a7c32d8d6918560a045c9826b0b8e0a542cf88e51ab22164065824082231cbc03189170222243a5d0c9c10a3104465cc85c70d7619ec3608b8b177e1674489869f0d46184430b891111da0adc166830916fe2a9445380e3048601b40358e9b0221277e0f98f96922f1aec36085650d3e0c44487467b8cf615945cc826b122e243a4e2c3d90bb9245e33d8565175214cc2e38bbf21fa0eec5dc467b8d821aec34f89170cf5270e313864a925724ac5d383bd174124ae1dd83c5176d245e135890f04d60c4233dc67b17310a4614888ca91cb167c14988ce8d6b100c48b467d90660a5c453467b9d0a077c33e826b04be3504615867b0782356233ec6c10d761a7c33e890f0d6a1a0448946b58b8e19f474281df1b96277c55a467d9ad23a14188892b11f217f418a89288cf714cc4ef90b28c7f302c1088a8e8623167448940638e5e359c5f683110d761b0434f85370d8a376c69882cf0c7e23b4879894704ba0a541a2834f188620ec49b887f00f20a040da828302ae09040d5833501ce018a31fcd310d861aec32d8ddb13862714360869f0b4e2fe412e8c43050230242dd820f1182233c46688cb0cfa19ec31f86b507ee23925fccd310d861aec32d8ddb138627142d3890f1226244433e867b0c7e17ec35a89070f52124c2dd85cb121a10044824bed8aca2f3a471c6d117d90c463978d6711c60c445e74bed8c4e172c32587bf0f4d2fa6053828686231b0435d869f0a6608dc0ef8ddb062209748798c43052a42cc1418bed128e21641a48be911312fb61a7834b10fe2fa441d43118a6a0c425f4c1b513be0342188c91311da0b6c16185fd167a33bc488831100d1238e36086bb0d3e1cbc6b385370a66238c12e8e8517a62d7485985bb050643cc12e8b5d00f21b043628295052643bc0ab85dd1056233c46083351776022c0da8683074e06ac5e588c71c0a12dc274844491c71cbc6b388e3179d2d3e3c788e58f52172a471c8a711c6302410887df1519238e14090f5188642b4480831b19dd1cbe3978b4f0b8626fc135825f11c615945c28b5304520a0411d90ea91c72d3c39789bf04be09ac2e186c10d761b0c34f865b11ca2e745c28b530c8208a45f488e291cb1b0c35d865b04be09ac2e188e503be2fe45f649ad8b4626b25fcc5370a6626644a18b93060a30bc4b08079216637c47ed8f4897db1b0c35d865b04d6170c6818b93933626642fe894291cb170c47282291195239612f826b0b86308c1408bed042623925a7c72f169e2e4c2b28bab17362e3412e822916ba0a0411d88cb0b920a545e0839b1056032c4fc4b93969e1aec39786c30cb62e4c5cd8b8d17a60974114864116ba23345f4c28104752e4e36186bb0cb61b0434f8b9321e63f941a5858113392e4e36186bb0cb614dc29a86c11ad634043208229119a077c4a282bd05aa333458380e320ee0ac47ed8eb2969f1cbc5a78b8d0452229c48782430b922f047168bb3071a2eaa5a7c6bb0d86159432d890f168f16044884ab591da28ee480834112251f6648788a70b062442397cb470e5e26fc135825f0fb22d4c03c85bb0502177411e8b9322020edc5ca47d98e5e2d1c4df86c1046208dc0ef87d913be2fa403c80970136029c0da80d08fb3097c1358533156a0f0451d87d9077642cc6134ab5a16630924dfc5c3121d1cbe5a3872f137e15945cd825d16ba01e42dd8281047a440486f90e7178126fe3978b470d821aec34f8567046e077c55a89df169e43cc2e489be956b08dc2998ab514762fe412e90b3186e0e6c50d4bf9a1e2350a55ac2370b9243cc5a74a3ba16630a2397cb470e5e28ec5d58ab521ea08f41cb8bc1006a277a55ec079012d2ad63978533121e17245e08abd047a2e6c88090b3003a2d748388ab4957b2e6c29a828116ba41f455ad0e917012a460c4903694772d1c2b3872f8aca08c411b81df2186243c2e48ab50e5e277c4df492d8c0217fc49649df8a6a1b043628be900f2026c04b828302ae033488149bf950a0e6c6c2472f8a6a23b45fc872f15220b0c16d8a3b20ee277a3ecc53307b2152c3ec83b08e5f14d429990b321fa2ff43978c4505860b6c60f907715791cbe840872f137d2ff66df82c305b6337c83b8b2697f3373416182db19ca41dc5964ab58d8214d429986c5180230345fc8ab5207a2ff41dc8c0717d201e404d828302ae0614881c3351f320bb487bc0e705612fa619b8f9502be026a55ac8ed05860b6c5f490771569430e11b8b4f9a860e6c52e4b479d0a2d3c2e190eb0426243c135825f168e0a045a950c1a182) (ReplayFast.packedGroup 6 0x6f410e82070436073c3d3887d0b7624142998917068e24047db80cb21fa16745078a7f05020e9c82d890a9f6f39bc8608bfe922f3564065859d1f6d1e9e36685bb120a029c29b85330d8a169c042808b1cc6394447e859d07ee172c3d387351f76242470281ab02fa056448b50ab80c6229c10f821b0cfa441c48785330d8224342dd86d5120a1004832833b1b9a21f40d78e5109aa0b9c3c58e5502e242ac829814b121612d4884c4e711da03d448350658b76241420086d50d821aec34f86a30bf2184425c90651221441e03188a7121e087c4868f199e32244a860c6c10d8a1aec8604f198b76241420086d50b4e167426985cb1e321eb2882c77f1d6930960de80a70a6e1b0435d80850116398c2788ef90d46032c0c38c24831f358c28d8d5a82e743ac78b417182e2063c0b95103805e07526e6c0a70a6e14c436281b502f6022c5d98dcd0355398e3628e031f3206ac78b815303fa0092617c2c514712ece36086c50d761b0c6178edc8cfb0a4433e890e8e031b3c3804b5b9daa398c1434b57870a02bc143467b9296210c201895883bf211c182883a80c7018c5d9806d0cf6077c5d9806316b62d5a82ac29510992d5e2dd842716ad412614a885696af08ec1409049009616ec2989055070a0e445ab4b5b80da08cc01a8b5b006a2af41434b5585260ff4460406380c619ec5d98e2f006a14dc36282910196030c0648b5517d2307c03c8e0a841f08a41078b4c96ab0a0482a9049072e2d5287ac831105a2ede200882e9767077c0318bb30486159401e82410a6a2eda6facdf51a52170c69350f380ae16ec86650f19182100446450eb80a6080a856d0ad1496084c50050ad845608445f74bb58372437a5d9c67b0522029c2dd80630a6638bc0dc80d10846394428d892a96f723341498998953b2ed454e82c916f52d565aa8baa96af2d5c12f8bb29f5301dc8564ab180f6025a148c29115620a5441541df828e077a5adc0ab012d2d5612f8b54968f058c19c492b92562eec5d583b91795077e5a38fa903be19ec5ad8062a09343ac5e74b5b8d8a16ec0538b5b183e06e4824503d93c6084c4fb4b5b8a620a045ad8e6f20aa40de4ba83fb132530be0299036968f077c33d8fa900c640f429890f1037a30bc2d08b46a1e316ec2118e92a07b43c47494fa983be19ec81e8fa8a1e314c41408b5b999a27964f28b4704be2d6c1ca8b56a1d7097c5ad50c3812e36fe0558dbe93cb27e412f89e493f727a44fd505585022d665e0825f16b13ea67498fa90521217e82a83f310bd41561ff89749f5316ec11e81f5050243345a3825f16b62d641ce89e49c6f17f482a8518988b264c4ba89990362028420186d307aa3dec28c4c1f834a307c1434a7794ee2a3c1c68a6a97db015424183868a3f0c9c15941df83be2fb4031867b188a147a6d4c37b1b51147e14882310b76430c2b285310d821aec61781b706ce147c34e41df97da3a141188e3703be2fa48748fa89c6f38dc2dd842a985f30bc8304e37862a21542d3899913261b4c52f84150b763ef41bc89750f12028471b429185222ac441850618b761b141c48e63002e4182716c5c31b092cb68758b2c9c5716ec2114c2f8b761b1424190cd002e02bc7154bed97da018c33d8e85052a159461786c10d7620ec42b85bb0b0238b442c869d21e213c404c50f190ae212c1fe8581085616846e450ef962a29bc59f50eb8b92171c59e4b2d965a170c59550e9814e16ec0da90df88460342861c42714bd38b62cf85fd1bb5378e36585fd0c8d33be19282fe8cf719ec487479197860af45be467b8f2219ec6774bf997f22442677ce2d0476090c677806d11da16ec0f98de317f2125c4884e2d9d2633bc2dd88a70b0a089c47689f7061238b44888bb1091e22b2856c17b0125418602a8e2b9e2e38ac143503d8b76109a81bc2f10405403632b85669d2740342e38e92a01b2f3c2e48bc08cf7018c3c881470cf53e5e5d8838f175133361ee8057070919ee75985c313ee333433d4f4980ee05ec04d4ccd814e16ec29886c517520e3c5d88381070a015c08e801717d206e46664eb3979e27e41cd8baa8cf716ec75985bb1bc62f3c2e48581178224448068657092242c45e9867b12253c8624683809d67171c2e18427177d2d1e5e78b4713f1378e42e842b1bc63a4e2e18bbe9bc721742158bc099df2e342e18b8a915b24141bd8908915322b44544c279e42146260fc32900fe3c5a456c37b11592d1e1ca8bb2937f1b4c5d04791921e1e445a385c7137e15940318c1f19de3a140ef88ed0d86309c4ef8bf8984f309c6934cef8aca1b0c35d865b1221309e29a80cb176e0902612c6c10d8a1aec0a48ebd1bc6373260fc5650d861aec32d85350cfa24440ef88ed183e309433e8f9717f1309636186bb0cb624446138d32983f307c33e4bf9860a23f23c8c063137e3a140ef8237046215943c88bf9184a2a3a3c8c0631d0a077c1188bf9168e26fc7428cef0b8a171c2dd8833120a02dc05c830f11fa189c3c84dcd835238046dfc079050d1e46180864b0f8a1e443b68519121a123428a906099df33bc7424db986f611e2677c3151221337e3138646937f26fc5a34c29814202ea5a3c063168e30a469885651bb623b415e82d519de2cf407186c10d76061c1b38ddf08da1a72666ce2b1e2d30a66148c459d0a)) (q (ReplayFast.packedGroup 6 0x1b4c2fe85110f1a1e2c3df87a30c8e1abc74c468984d231021eac11507a905b6344870302d93e0630089449883310412d8bc09eb30e9c32f8f499f023f2c3ea43d586f618a41ea4f2b843e081c5064d139a4e344c1c68d089b4b36946ca83911aed2d2e5a58bbf040e2ffa5a5c21f04262d2a78cc22b042208745a64f1189d63bda76dc5af08493b1621285d69d131b4c28c4e6d9e5602ea0b5cf1102d5398e09382fe9c1712dc703c46309f938167ac905c9beb35cc54e83950f4d36fe6df8f169b9b10a44fd4835883220d26d4c1f3047520d6200883495bb08ac10e8adc9ae7431c56ecadd1ae62f424fdd0c917862a7c1648b7c8f4f1e9c4fd4d9d967e0e5c58c48e38b02238a6b9c2c905ba2dfa621c38b175105c620981708ed31b3c2678eda87ab1da41ea4c3f975e2efa4ecc3fd0da216042e589d91cd90e8e1bb83a2986f10342dd83fd122930ae6d28d86975f2ebc5d14bb58b76029c5da4c019752087453349f3980208ac10f89f2984b0ddc6b94c23896a12bc0ae8ea298032efc10e8a8287970ddc26d83ca97e70dec54e4b9f8daa146256ed0c715492a7656e8a9c969f01dc29c853701163b1250dc37701ea2c2c4ea83951629245e2ff86468a3f0e6c1ca8b9e8a2f27cc5d1839b177d05c62c08b4e80c714e40b8851700da14e403181710a3e073c11e826904b60a042988a1b18860e5448b8c3b199a31025d9c32d0355262e2c0898a969f1b545a785189243134c490451f8a72145c0b8806d0a3d29d607581aa8b1f1a143408d2e8a3f243c29c806302e2147c1f8858e8a3f14e428f49e982c6056c223485f94fa0eec533472f94ea308c42f458f839e08f4102872f0a6643f42988ccd0a9e0a044f485c3176600ac0ea87090e36163c61c838f1869163e2c78d9d071e35f25d9ca1914fa163c38d870903aa00cc53349e98a6643f42a789e914eb29d4546838d14d127a601581d50e121c6c5d9858f13d12ece6dd83951b3d1cbe0e7823d040a14cc2a785bb03ea0a04866872f1b922a141ca8da296ab2c8411e4b2d824e0bf2590c14704752a4601981d6941f408438449d98e9a1eb24a5cc43186e0e3461d48c7920a231c4844917873a310a46ec84307fe252a43bc4150da621da463c37b216d217e6158d928f933fc4386472f8b862a0c61f802b03aa1c2438d858f1ca236c228bc5bb084e14dc03181710e5e23743e4826704d2096c03288c70b76217c28b47c984b609a40e785bb084e16ec42f87c891bb1cbc2dd806304b609a41338171039e14dc14a884b07fa237403288c7084e145e01a86c51ab6310403c82830a2e382a46ec5bb10960ff421387c998820a0411e472f921e1cbc03185bb028e109c3e448c7806a01dc7628f8a90ef06c428c85719c0e02ea022c57100891f266fa88ed05a204f4596472f8b76109c28fc17100c6073c28f823c8e53062c858451f8b7607d48668a5e862303ac28f41738e521c2c0ea417180c605c40b98293164105ce33e87c9037a05c405385bb00c6096c13482670a661b044ec817311a6394446388770622032c5078c1f0a3612d439788dc862306f436283111cdd231e05385370d8a245a0b9c67d02e2018c133826904b61f244ec85bb0a66230472883f702e6231c01a80cb013601e462048c790de16ec2998e51118206f405386c101a2283c60f851b096a231c397c4c90e5d283e29881eb0502333450789e998760e5462141738b7623040de80a70a6e14c436086c5010a022c731817302f6062c46781ab096a43ac70288c720c223142638da893b306f405385bb0a661b043628c2d216627644698e511aa60e9c46e8163096a12dc19a81ab09c211fc22249d98b7614cc36088c113b239446a983a7118e058c28d84b493b316ec5aa8d5a8f9305c4031867d0f9227644f48a91164307444a14a0f94360a045074a9180c619f40b887c913b2232c4f4c5bb04ce073c29986c1052643c4464886f0daa06bc72884d505ce1e2c72a905302de231c0a584b50ace17e434d8f83119d276605385bb04b609a41338c2d050201e45f9820713b2026c01a90de93b303346ad90f121111f2633e8171014e018c12d826904ce14dc36281b5010a022c73187c9122f05ec85d81aa8f93022c0da80a70a6e14d429986c10d8a30b48598f9902ae0cd407387c9009243a23d3c1cf13d227841628a3c82e305c44874311806a3d24744417182e21e9c03188a7043a087c10d867d0a6616ec48283fd06223094728887d1766138c48583a71a3a032c52243118cfa018c453821b043a1e9c2dd890507fa0c4469480cb149905c63d38063114e19f4487821d043e086c48685bb0daa241420089d906763c640b9887d035e135417389170f16395482981712212242a0b9c0a70a6e14c436281b5010a022c0bd835b0356398c0b949d9843e086c8328f18922f34940658a488f4f243c8558063114e0874103821f0cfa14cc2dd890507fa1e9c6e6887d122e39444768bb309c613b4485890715220e9c07a89d901962c825d9c1bd0d821aec34e85270c2e032c48384db1511245e43e833b0b7624140de853112260d942ce8ef11216058c5d98c010196283a3d3c8a70b7624148558063043e14cc36086bb0f4e244c34f86a31ca223b430b84e309e2241c548890b10fa03d41d38b248f4f19f403188a7043e42ac2dd890507fa) (ReplayFast.packedGroup 6 0x30aa891c1db00d6090a890c35d1c9138de31383050da638da72bc40f1cad06561728195063d395e0d88e569eeb17ec2678f749c5338a474c511f90b20d3441d511d8f9e3e9288dc825068e212288cc59d0d15445e19f834111313bde2728ef699f333d468083bb19f144561a08970a22700d404a511189be265a4d1c4df0992136c4d1510f85ae2cba886c7bb1bc5442e4a3830512c93a260d88e88997b2ba465e82c5170944262f6846b0c3d441e2168d26a1e31b0435d827b0d3d25be1a0896e8ae315c417349c18da62702874c0ef088d4386271869c83bf077c42b50c98526121a7d7c6cf1f5d23d62ff88f4974306c431386d3082a2e8202cc37d00b14196009801f01293ffe0068ffea0c740741594a9d871a2a72830c33f12e140de36086bb09e2418a79bc23704660bf273dc2fb046a0bfa613cc27074136e6449896d068e265a6d5c61f0d390e262b983889b4f356c2e18d58987730ec25b4da5954e0b245c04da18bda0ac26a6c94312de0cfc44a4d1d8da6264a622c2c715c930ee25a843709f92ed6052805896f70d344ce49e58ae60e02091c0a5024601624ecc2c11989262e4cd8895068e25ba4a5cd0315d20b2465e42a99fb60aa248bc3f31005238e3fc88170bfa206226ec19f09b9231e0ee856691531b54830484b881240da423c0e31bbd20b60628a5e8ef7185c85847779ab634ec1dd8d4c8d570eec68e45a78b220ec21ffc58115120f566d3838f1b1d0e7e03b807503550a4620783f5105905c61cf81710b620a440f7429380a20e120b8c1b9073e07bc03186c10d8a1aec361817100ce01842d880a70c9a417474a8147026206ac03b80250552056c3e38f1682e305c41cf8063091a39842dd85b907020e7c2d881ef16f61aac45788cb12ea26241408da482e3018c1cf83ff0b7a07bc14983d500ce02742dd80a70c9a2dec82e88c1119205c413480cb1d2505c602d81b90b4e05c44ec81af118a21bc7e2873e8d570a4c46088c50b020dec5d882691b550ffe1cf80630b620f54033809d073e07bc5bd88cb1286161c18481d1028e2e2a1eac5b117690e7e35581ef07aa412436189df052a211c31386d10b76212c46385b9091a0ff42c0884f07020dec4548da10ef61ddc249851b0eaa1eec82a8da7073e116432143d5918e16c435586c313be258442a85bb12ea02842d3848d07fe0f544c448c78d8616c40f786ab13be16ec03185a710ba10ac46382952092211c41d830511c609a47418e92918f1b0c2d886ab13be16ec2d38999132625844a1885512ea1b4c3138305188a3ef41bd878d122e4322457c9e504b609a44a546ab80c616c4355806d115e0a040f585b51cde0fc424685b90b760e040dc8e7b03de36e47418c3b0602124c463898b12ee260c4f2837b06ee096c618498b931641944ae498b8da23eec39987bb1e6d231e4bd898b118d30ee4c4897513ca0dec12d8269187543264c0848b13111aae2d880a70d55431e1348c2ca18305d404d50bd85660bfa85dc549088d3d5e0ce8f56a157101c4074e5789aa395a844c017015e3c5a482c9051b9141962c088c69c5716c47154e15807a38525a9c25f16a5418626a87c093833a2431289c0a0bb204c14987f09f0f072c0e481cd1f0d40860e682fe999b15cc6664e7b82360c3c73d4da586f63c642c38a72985736946154db980da36e211cc1c9038e08e247ac7bf0c9123be47783a711e913760d480d082db13740b6464b835e1b545cf878d0f7e192a7bec11d09313cde313864a9cf7052479b82429b733a0c1214c37829a0cfc73d4c258392073417c49199d821922325c5810c95242e2db90bc915b1b2c2fd864683df07bc2d8890e83df22b424b81ee92130d3443e48ad83de124c45649058a36375a456c5b903de16d42dd89051232247c1fe848d0702248c1bb88c706f622b2482c1ef0b6a16ec2c08409120e231e1bb8d931b06146c6c783bd1ca235f2454c1151b7107be0f7890c887307d402c41ef8872029c0f785b10d5716ec45444398b76241441986d51f7a1e243b290b706f2231c2d38f7d00c616e42da86ab0d8604742438439074e242a457ce83047922b62e18d74915306e403690de8d571fcc82e41ef8b62243c2dc85bb03de12341c086ab115a16142498c25120d1aae2dc85bb0b6207bc2468381092e22a448886ab0926309445541ef80c616e42dd88a70b0a24140f789112042123c1c088af20c2345a457c657027e23b47308dad163a0b745d841ef8b76229c482890d0b0a30dc03185b903de0e0448488ad115e418610d8227176229cc01c809c915f189436a8ba10c96064c3e2876d0a2907be453890d0daa161461b90610b6219f40dc80a70d8a047439f88af11fa0c1c31389c317421eec0c881af0e6621f40f78f9902aa07ac78b48af823a16c4031867d0d8622bc7d285f70bd637c40a3813f11da398456ecadd0f4d41862d8867d0c9a16d42dc806320bb1fd42a648af8b6a16e42dd86c321e60e145f482ff002e0a9c12b46ab8b02161c457464d839607245f446498c9a1aac3244b59a1c2089c7d546898d122d62829c4210bad3e0e3678f82a0430dec24789089fe3122c48440638b62018a7e5c1af1049346e68d8a77072a34ca762c5af1d89245e3df89169f6f189c4e1829f17421eec0c8873305c93e0e2698510988317fc2fe88d88e07)))) (q (q (q (ReplayFast.packedGroup 6 0x14cc2a186208ed7233c14b8858893f21fc88b888a83271b3480d4151874e198c0a88eb5093e1e0c0c9876b07a53ede0ae8437096103060da818c817b02f40c980c09ea71b542098fb6893f0b9c7a9849e8f330eec3cc51b583a2279a8d9c2c916e546c62a18e50a2331b3488c4195868206528d7c4a3088146b68748fa4845f160c117518981ba46228d5cd411a760e4469b50bb81da42ec7a251a9839e285466b82c516313e8e2b185571a192d362ad85550abe376a4d6c555169924a67d189ad125123760e588dc94eb047c53a862f05f5469e76485d49e47106c79151a58056017a84fc40d213d38163678e04a21b036c22b84338bc210ca507ca0f03a90656182829f0c4e198488687330e8206528d1c0b316f146860ac81b709ca06328ccc5b90d8d05860b09198a31b00d48c6519f8dba1b6430c519d8dbe1b6c30e4847908e3aba8cdc1630cea0cd28ccc15d00493bae0b18eeaa32f19b4338854ca32b02a41f6519381020eca049c03d0125406616a9018a3230f941495015844640528c7c2590131463603d8024a31701e40124f0d84463c328c4c5e50541461e00c81f9055940ce2b19032a13f1b54173504f8d0215642d24949883210144a450318072012c84f4f978c1a184448540838106413a618c41f014e38645bcc05716f12a6e316865a803f004481840138026007c04b4a1595360b741638ada93e330c461a83951429147e4f8851f1f2d3e160a3813f1be92de62bd838493e327dc4f7838d13e10cae1958f8495372a6c1648b78964f3ce41574b1796722c5c1dc8b26a30b005c05582031c313e062fd8f80a30709e404c45ef8be617bc363417382e60a623e5c7cb1d3117a62f485e70d8d460628d85d8a2ff06b41a7816ea2fb159431046738cd60ce2087ce450ce6166419b4107820e043c76c45cf8b5210142e7517b86263a828bcc62f13bd45de20d85af0dc2176a8b9c6d522e50eae1d583eea2eb1b5c34e51738362106428c4bd983a209ca5a1c43f096d08265ec82090446085c5a15171870227946d5c5770d8d310629985431b55235e62088d6a2df3bcc14685bb13c9055608481031db206ac0aa8f1e9b57199c6d5516d9fba009476c804b0519239e5e38ecf21dd235e4a288d70c02239a8b5c581116d2fbe103821b17dd23760e4828e907b237420b83fd107910e60328438a2d30d044b451678236052258dcb1b1655075e017902703ad45966c784511b15458e6418ca108b62b2a6fbc9071bee24ea82ac90720aa26025e3cbc71b29412648890491331458629e8292a2a7454c6438cb508be2b3a633c45b19092f666338bd916c1457e026806ea2bb321c8adc39b145945666558c8908aa2b428a4cc8719521154567512f8b2a0eb287ec4f30d4942a636086b70ba9396636884131cb1040608d82fe81f7158c22a80db1d0d000e080800301f5172e1d385a90d9a1674263865f0b961eb43ab876d093e065c1e94b1b961e0e3458d4d1390de233c1a388bc8717344c8978d0d0716345a2b0c561215138962ac8e249fbf158c8a44d1d8da23472318c6311fbd3c463348f10965b18e45964f478b2243f2090c1211e8d3a961ad8ea498bb319c62d838d18b908265f1820916dd455e1ee90cc97b308345ec5155876e341a0dec1bd0a4d3c6606585d696972d2c78c5137809a4332260c97f111e13044be4ea78812237a6eac38b072e35221f1c57307c643e2255c081095605925e3cdd508aa2cfa550caa1178e2aa2550c45308be2a823eed1370fba3a9a8a9d15315aa1164562515388ba116c6464f1996d2328c1068bde93ff3c644ff5151943e319c10c8bd899330eec64c4b71946208945b8514f835e21ba8a6cc6718b60e6c50f4dad87360e3c6d6503d8396071c13e4f2b9c023b3278ccf191e5640f25a6c55f17a1283618388fc9403158465d49e3969a28044fb89e3042e27aa500ca01044608245064a019402292a5a6d14d045a08541108b4ca29b45345a2821917154536112820b17dd452e53c83b5078229fa8a4c55b0aaa2f3a713c5570aba158c6c94a01841a28025e3c455178d27fe7138a2f13fe279a713d1491c4e2d0a8a4c22504162f8a8a3ca2f0446279a89bcea708ae117c6425035802240d24ffc225041a27fa63fc5e10c112e965d28a9b08ae2eb21c9cc7f19060e4c5114c7f98fe0e4c1c58a2498ff44dc514439387260e6463f4c15994a098c60a4f13835e3c4a8a1d143228b28a4651839b1905450e8a18397073a288a8a1ca2f073232227dacfb5145e28941c68a229f6b3ed41ca839b18fd3d367a68498a2833424523839b1a4d44fe58a839913b944ee89d913d94b629441cb8a56a27744ec1ce839b1a7544ee6a083991ab143a62fb90e8a27300bc4ea5137871e323a6eecc5b18ba0e3c50f4c939916324c1c78a3098233774608513596de306c1318cb6a2530edc1e08c80992344cc8948c8907163242899cc83191e0e346514ddd9bba30741308b709823304463d826316c544c620491269e2b06bc78a4f7d9efa0522897cd13072e0e44682512d81d2110a895c013003e026a72ccb9f0b023962598cb3108a62c4a151c62705451f763ee8acca2530e441cb8c7e82d706bc0b55127880e264a892c24b02ae0d5c19b4c3b84960d6413e47478a6a0aca190c7850e8e0c82422c15d187520fe422883f0bf6) (ReplayFast.packedGroup 6 0x326c345c2570d0f3bac300c3a71015176619d81510fea35c440180210a8a0dcc1ba85d904ae3bac1ad880b1032197c3009053101e42ac2d184c7074e1b3c7a4460190321fd46b888031026167c0c585db86e623922ecc1510a8e008c77786c1031617640ab907a8bb30544400837306ea3bbc36090431016029c14381eb0d760cec3fe8d7110061fe41b08f790e861d1439a87571fae205c34e8613100e130c75a45058b062512218d1bf23790fe6179820287a7167c34543d18da614421e7cbcd058a33b21e3c3bb1b5d0b9e1b9837520a10a56773878482a30a542d88150852b0a54407815105ce124c21842e7852a203c173815086d30ddc28d8d7885cf1b848c042958fc235c440183f90a8e14dc1b8837306ea06c414a84b90bb2202c7758801078e0f4440c86cf0cc20b9c3c58e550f460da41e783d3102e44743f484e9100e18642fd8687077635da1e9c1510dba35c428784250bb50da614a84b90fc235c440183f903620f4440c86cf05ce1e241ba83730bb2202c7758801014214147d7836907a60dec40443d387a6123c40b43d386e20dd431386250ffa3e9440443d18a1e35c40a884251ea10f1e14a84b90fc206c46b8880307f202841e386ad07a61d9479443c78fc235c440183f9052a12e405081b10c020f1c17385710f121d941c783d08c031d743b087650f1e41ac1e945d98fc206c42878d7110060fe40a88021002a025c04a8601084a176214ac50f1ae2200c21282948c0312f46b888030d921adc17391250f1244144004295804200541b98fbf10163cb404a416d81ea18040b6415190261f843b682950fea35c440185a9080a02843d7880f085206c436a881b02a220642ce84d31f5e36141c7857082a335c440183750a123c9c4058801097a05423d7c7e11006204c2028371084e1ebc40c859d1b9f368c6c2838d1b911ebe01080151df202523b6c7e11ae2200c40984051b9e109c64183770eda201c3688491102d1db66b88803102616a420280a11c9a173c3d6876d1dea0e9c1dc880b0f5e06b43f484e51b8939361b98e4c9b9f1f846b88803102610141b984291c9d362637980bc9ae316ec6b84d7586f63f247814d7186e20dcc05983ee9adb373c22a8b3690471b6440ec6a30d821752218c80708623f4c40dc021002a0252218cf2d1e460dc41b983770862207440d848d10460dec6b683bd1ae9206e1b88d7106f61234411443186ee0dcc1ba84c31b1235ec21883a7091a206a796c1591ed937861ca8d709a3b02cc6f047518be61102331c1b31f31142e37084248647468c1454037806e0c8c8d18e471bf647bc09391a91fba01341b88663009a47d21c2cd2b17860b2c6ae4323806e013476991f4824f3bcc7b5905e806f0c8c285804d024e3dac3a8905f070a43340d281a1014e14c429e82891cd6004401b8d1d04960acc5d9848f091a122c215885d0c3e27ea68ec04d0ea2029c33e41278646049c68e8f2c975b2eb468882d116313cb6779805b06f21234432848f1192476c465882b0362309a68ecef31bf647bc5bc8e3d2346072402683710cc52d165838b9b05ba35aa428c85105b246f2428c85115520b0c54a485185820b6c5c146638372019c39f814700fe478c6f843238a1601341b881c70072457c05381b922de1cfc0b086630ea22de48798dfb239647bc3ef8eed1dfe39f424783228ea33dac866828c8cc701340e383710072457c053916f03721cfc0b08fc50fbe3bb4298856521f23dac71e91cb04ea47a435243238dc61b1a093cb4516f238f41228ef31bf6049c8f791a30392142c02d837906e2051c247848d028637c40d5829d05ea03ac03f8fc323b634740a582970b0621244298f2d1f4206bc3a888250e820564191866310a1347668e899310aa06c420a91eca3ef17bc22351f5806a01ba8f9c48b09f947c620f85d6a3df15dc31c8ff4984f1b542c08c26a3db161c61351eb897a1354266889aa3d3122c27b4bef89b20ddc6c04b45828e083e5f7820f1689479e26984cd11b146a62d79136942b28548d451e5a0e20bfa8f1c0eb0049478633e817122e52ece4a1883b052e22ca17ac2f517651ad641c86b512493f7e7b585a71fbd40262999008a3bf234c20188de9fbf17741444e2d8bd6111a713ce271fbe2eac2a88ba892b31834308854c8b93256420788428b8f171c2e48e2c8b8f360c2e38d92a3bb435c7c551db919a266414b8856a3b33dac2ee51d7852e230a6d3c34d12e517062e08da6a197097c865518b839601341b880352315432e2c690cb23ab001412351d38782474a219c49b0865474e1db8d7c96ff2a941608b7e9693474c5a482131751474e10f820717ed3ee62a18fb8a3a30fe44684b4597de2d141098b8a97df087c5f751cf80f209f2814c31b205209228b9c0a70519145605085151ef645ca2e5c3f70b950c1e183892e9e5b104c7968b9e9f43104c7d051cd8db23b828e5c41d091a3bcc7bb51c983de1752731c6391cc5471e62b82c515a946a68d48bac9ea716047a94fb9849e3a5a14fc341053e3de47dc8f68894f165425383b2a38b0f5c5bc51c3810638f41d751c180fa0f6c1d751bf858e0b6416e8ad8a37b46f416282d7199d46f658482bf15cd46ee0f9828ca373359422f8d3ea2f718bc8bd51b7892a188288ec14d068e05ba37ac4170de9406e88e8e228f07)) (q (ReplayFast.packedGroup 6 0x2eda6d7c6690d3d36ae03b90c09b3f39447754d9b8d861aec32d4d7f8ae636aa4acc34b1d31005600a89589af700547b74d71802a3ee268bc0152175325e00a918c987700548cb4c39802a469a0b0c01502c130de00a916c820f00540834c15802a3d120aac01502a9303e00a8f08977700547cb4baf802a3caa485c01512152e6e00a8fd0970300547e14b5b802a3f12311c0150c45028e00a80a296a7005478f4b4b802a3e325a1c0151c812a7600a8e94952300547a54a7f802a3d6a538c0151e091ee600a87b894cb00547644a43802a3a5a353c0150d4d26c600a8e70935b005472d4917802a38e2472c0151ca5238e00a8e0291bb00547004025802a00922a6c0150a9922b68d98b5e90a3051c01048219c2e0d8a0dac0350369207e1ac8f2e90370cec42848198aae405240bc033206510e60578438902b016c7d842a98a920aa2409c5f3235d20462b189ac901f155c786415d82ba2d0a195c0790655203600a80131db115c60d88570855318cc154480ba1ce2eba400c5eb1d391fee71e8b5a8fe730545b447ed8fda1fcc40047f7815238323f9c7fb207a1fcc19e87f69007071c0e48021028e27fa3ffc6db1e611fee3ff81cd03960cc40ab87ed04b244aa3f7c15903663e223f6d03d0fe51f9e2f28fef2021004e0e481cb17d2004a3f1cec70fd9193655382bb1701004e326880300261f8c214464d8c9a1fbc7ee86c31f0e1fec7ee81c903961e544058811039a1b0414381a506721ffc82c87f706020c547a988148fc707240e587948c9b07240e587950c9919ce339835e8c9b200c326880b101a1f8c3f38403104120360e381c91695202e009880c8fcb053472b47e38026200c40587e30fc9202e00988030832101440f480996fa2e2415d8a9e8fc710043f1480785fe0c5a401c0b30b762372009c1cb03920a1c7ee81a10f2a3dac326801320c9064e208819280271aec21381c70396149c80380129003071c0e58c111002096c8634801838e072c3fecb5317351fe61e28a608feb12041c3468f8b6a0a3a052c015014a018478240a5802a2adc0528f048d1b1a3c354868c8fe31b4c4e147e9802a01b479547e18b76169a3d7c47b1de5157e018855f1fc51e960548fec8c9f193c32a86c68f333bcc8f78ea08edb0d6c0c647618ac615545b7475d85ba06fc01790268c5718ac2be4757892a13d23a2c5af1fb11d0e1a389468e7706bc0d688528e3f12dc258866909f91c064c091d710991ab63568a51072a3502356c38f071a296a350c3951a091a2e50a8a9d1ae50cae13c832a8d0f290c1c68a4a8c030e3c1cd8d168bb7125c21645d984ee090a2e5c6dd0cb5168639d870a8b3f1b043504547873630e22a2c62f05f914de31383051159144e335835917f50fde6598799192d0fd66a78d531a860ee46b143d394ca29c41c68a8886eb13cc2394373871a2b121b8cc0f16c2098c634436980da3b3206ec5e501b9069e0d386c685eb158c54842e78c5e0be206ec0dd04130c6c0e2871f1d1d07460ab8330837b036c0eb41b5831638c20c7c40f036239b20b6c5bd079a10aa0a8ce7303a9008e35f869e8043083c104401b86ee321a00ac7f91ae2200c011880f07f6006c00a87e906ea0dcc0108eeb1016053c40c865f0046203c367834d035e05b44038f73092a238a011c15120a6006c00a837506e60084775880b0fd220641a68d7110063bc44094021803600543f48819069a0d8c010801502a2006c40c87e91ae2200c829881309be16741fb818e8043006c00a880110321fa440790ab0e01005600d87e91ae2200c0a880150db6008440583a70992008c276880706e6245c1b4402386e20dcc0de8d7b1b36032c1c78a7a8043138c17340158042005400d809b101e006c3f484d5035e054401188011ae2200c1fa85130f1639543c4877f1d6a202c17384e7100e30dc3fc4023814e151c0118537002a092c1ac8c3b050e3b2c0f381f30561006e0a8808f1ae2054440180a7004215141b983750fea006c0da881903a216c477491bb20a6095c76b880f21563bac2d1868b09a61b3c405833b1eb107460a881b51032006c3fa8d711006029c29b8021002a0dcc1ba88130b3e07440f98f171dd6202c23385db03161a2a0e8c7f5036a2064409859f1ae2200c1b9837520ba0744775880b074e326a0e8c7f520ba206440986cd0b5220041a283f7217239dc3d2880b0f463cb425c83d2836b054405383731e22202c00d87f51ae2200c0da80210a8a0e9c2d085b11da63ba48dd82570fe23b5c75287f905ea07444d845a19ae2054440183731e22202c1d3801b0fea029c01088130b42180464d835b20ba07cc78b401b82a21fd46b88803004215141b8837306ea17642e58ed31dd2006c12b8eeb10160e9c34388190b461a2c6cf8d7f04660e3c53f468782a2172c01085451dd2095c2a3802305623a922e5c5d90fea35c440188130b961684300c3731e22202c3fa83a71936354c1b9853704ce3a0c5dd45cb9026176440c8d7110061fd42cf837106e60dd4300834510023bac40583a70b96367c1c68d7e8c0305446b88803004215141b983751aa61a1c12b8eef0d82410c30046879ae2200c1b983750d0d1a2e3fa80210a8a0dcc1ba86ad0e862e6c6a9825b0d1630b23a1c37306ea099c1a28bbb0d0e2002356c7f5004215141b983751822) (ReplayFast.packedGroup 6 0x24e12c82351616049c1b387db048207dc4308eef051602ac0494861802605c42da885b802a366a3edc259046a2c2c1188be90fb5100642d840110c13a3601e8b5c96172c2c12c8235163b00f455e4b0b846a049c12c80a716162c741af81b9007a3a7258ec35b1f5e3a32585c2590026049c4d9836693af03a47514365865205ec1b246378c6e2c544ee838f163918de31b839b071a275a31bc9d5072a2c2a319c6370c66153274ec01304aa0ca46b9c8dd035522be0b084b48d13095c2a182b487231b5c00986511d3a005211ac391115e3e840938259006a3ea411a823b1ae6060c24b8f53016609fc215885d0d113ee62ca86c69ae7004c093825923ba018c54e8d9b0c1a0d9a11ac2591f4222bc01a823521850e4612c8171115e3e841c848af847a090c7d08127231e05ec6b988ae9f4301b47d046df8dbe149a661c2c5198522be71e8b79115d09a628f82690e5d3ec62a1863a9f5f14cc8594fa19f42090c12c831502e13e860938eef0486029c009825913663e341af4b5d802609fc12a8b5c9ae709fc75647a7942a1e9c1cd8d72908310344204f9981e220327cbc32906bd3e361948eac9a93194c32c86c68a17175c7708ed30a15049e09382591a923a126eacf6b0849352612c81271d06018c01e90d7012e09640938e8300c6435c299803d0fda45cc77781f5216600940ad8d4791ba10c250cca3f19ea0e3c67b4a17872e33d24f8d1ab1baa35641c68d468a8f27c450c8547142d28661c6838f143134de096813903551ab63568d491a6d3e2e7068f8996f2297a3edc03d0fb53ace298820287f315e41fc4a658db21754031817114ca18346cd471f8e3e13da5d5c6d70d3d27b601e80a71cc214c4299806321ae3bbc04d8257179e014c5c9426b80c63a0a12ec15b0355049e12c812704ba01e45d58eb304d62e4488089ec9d670964093825d00f22eac8808eb2979f080c60a88e303552f0600c8c3697572f040938bab04d62e641cb8b9097572f3c1cb8baa9783049c5ca826b17813dce0d281a103193a1e35f86b70cb5145e28b8e8713de0e745d44e87872e0e644fb47fd830a05f40d5425d824e09743fe4d4b819a3e2a616cf1f153d0e4686b90fe84cf122c779425b85a23a1a093c26904ce359c7c68f891ed6099c1348d6704b630b403c82591ee6359c6ad8391073a21746a58a5d091a049a7c4c26704d2359c7c48f8d9a860e5c1cd8d5b019629727c5c03b168636ac76e4f739ee6350a7c4c26904ce096c616827f1ace01e43f682591a860e341cd8d4b14ba015c77980351f1630547c34d499a920e6c5294f8783661cfa7bccd0305ba2ba2786cf0d1ab92d7646e866284bb09741358b5c8907120c1c149ed97320e6c4f64141828204bc1cf4f75828204bc0d54f738736440452e4f6f882a25025cec2d517393db60988f5b873e025a7acc1431ea704c40d54f518db217527a5cc1503553d2607180249e1f19fc3428c7c915b3c3c4564f458dae3ce6472869c9e630b4416a8b729e5f0b445b44f2d860a257a795cbf911d9074e84881d29e5305842594f25987612ba791c1690d0a221a78fc2d105aa2f0a787c2dd238d1fce34487f29e1b0b7457f4e658f9e174c7324f0985ae0b6456a4f059e0a0b4415c8ade9e0b2bbc1628cbe9e070b2c15c8c489de3057c09ac15b004904a601d8129026a0e7c778809502ea2d6268bc1591a2d393e6489137228538c6727912919360ed464548df83423c3a468c11b035520c68718332886306e405381aa87fb10c47188a9887f70fec20983fd105e465446843fb91be20c41fd919511a53bd612a815f1e4a0a2a778c013073e00ec5a980949dcf20341474edd80a6013c0d54e5d834a39746f685b307d93b6607785f7207d3b5e13b900e864743cc1914b359c2205d40d54b3188e23f9a588cb31089e2cd422c8b10889f11342278b1896632cc459d4ec987620ebc2ca84b2968703345a1450792c622ca02ac50700a935fe2838d7e8c9f141c3274b278a0e2c9a75ac50723ed198e28386629d5b141c8254e9d8a0e466253ac50714e939ae283912c9c43141c85f41558a0e05521cfc507073d17be28385ee8bd3141c2f44e1d8a0e45c2709c5071cd5384628390da9b7f141c7104d6f8a0e3ce25c9c5071f312d0e2838b4281d3141c0744a7f8a0e29fa5acc5071c39271e2838edc8f57141c3d549bd8a0e3ab23e3c5070f8d1a9e28386a69363141c4d849bb8a0e384a363c5070d8d06ae28381aa936b0c046b78b59228d26ce283808b010a237404781b3014e06ac3318c1503ea36fa362c5070bde2e4a283c5070d8926be20c88d08d8b419c4d989bd138e0edc4da46bd8bc60b848538e112031141e4dd86c50d7a141c4d74e9984ee3a12297c5e10a5d3a5e29e861e86f724f41bd89389d2b11ac31047e786361f9a4cfc495062d100e201899e9cef005c0374da5801a407a62eca9d1af531160a38c5c934b369416e8c448807100c20289a49ce7178c2ac86810b1a18243d8871b0e5a40a2738c4d3098e2552736c1cd03920c3c7634e5b85ba2b5a3f1c1cd03921f8a72bcad5157e0b1c5494e539caa45fa21fc66d087e434a02ac05521893936269909e8edb055c3b64e41876616543514e39816645ba718cb9d05922dda70bc0b10049380e0d88f749c03021404588dc8fdf13a43f74bb7880a))) (q (q (ReplayFast.packedGroup 6 0x3f8c38182311da51c0e0678e4b1fc61c0c2eb80c5019e3ab478c827d07e20c547e6823d0502175436481b90f4a08f45bc814b019e177404787ed040a143c5b381f514e2034c0748bc90d5a3d3424f844b0f82147c16b81d28e871d0c49b4c31a22e369a381cc31019e023c19d830102660d8c2eb83f1024e052c0b18f9f1e26226444b870310fd30c618a8fe2979312e47cf8fb71f392c2e6e88b0b1da22c42540ce0b09f1299610e8bc88843134c266898486532a046c0839b1b85033e19480cf08422d9c7598f2a884306e4210832900da416412087a516f230c45328ddc986306e4194806d0842090482c8243007a30c408d916703f20e7c5a989ec986330c47c185d698631084194806d0482123c77986dd16ce47246ee40cf83e63b4a063c0cf018e06aa210cb670602175c1f8842106520c5418791cd18613f2648488ec9f072d9c21083f11863243447e891111da244c3138f831d82378a194c32916ce229a456c0f3115924264848912968717ac07843299e3206e41028fed06523cb45a190ed22cd0ca61028e8506512d0e10281b91dd216c40538e6121ae00f47e443299fda3c645b38fe702360bcc77480a703fa10c455b832918622d0c803c8ed1fdf147c31b82d70d593f267e4809a90bf147c7da872f043e087442f4b7596ea34da7f6c2051e323a144ff4fe7840a3f8e75983169faf0c2448843af81020eba7e9c681150d3f46042808b0049346e1db8a609237248448d4a1994321a0468d4fc98a6214cc8c290eb1726095a75fc6d30bfe246475f49c3938623f27e2c6c10d4534f622f84571a7919ce3398366941b283448847c98f9207627e1cfc7088a2d1a7dfcd7f0f292486266892084bb00d412e80249f7b3bc47ac4faf82c212c27d5cac710fd3ea625e84d510e50d0e1a1887e9c0b134c7024fa191c600940d580eb05fd3e360b091929ea71cfc3ca48db91b6132443a4f2d936a3eaa30cc5e90c31381626f88748c6b135c702457d8c6a15f24b1cc5b18be0ee4632430792c60c1a5b3cb670bad3c7e01d8e1094974504525839d07323432525ca41072e292a777c5310a7a1862761c26d1949165e2cb86c696cf2d9c759c6dd1dc1120e02a84830355380e6a18a5d0736359a6d7cdaf09f9141e5bc8381219e3f02183c507060e25125b3ce0304b23a145b34e9d873628c2746cc791aeb28841cd8c6c97b731e4510821917b52d9e7748fcd018a03340658e0300c609646188e8d11a20ca45b38daa86530ca46ba90b29d1b0c5c6ee89b50a0d380e2eb8c3100da380a703cac305ba31f2701c0631f6936ae63c8a2119270e546374b6780c6324c13689e716ce0e3c5b24c7198f631c41dd8c6c869f0d3c4a34ac786920d2c44c437395a20dcc563437180c60dc26bac7ab06c135ce8888892940315745004c2d985a3c7c1698b2e9a33346415e82d515bd346659782bb19cd33be31982fe98871b4c7618fbc82e317a40b84c3f80fe095a60fc07b07dd2fce26e89ec976301dc69b4891825a27b2446c87f111a2fcc4484b75807636aa4bac3f3081225d219cc66f0671166e35f859a96b7343c526838f1a31097646e825c8193030c064803516b602146b9459b8b3618ca5a3c675168d202e4058c3f18862ec24f6c39f013521862f78ea28f8f25042fe89948f2b01541c342698bd2187c298863a84bf049c1cf8164824f033406281aa8127308c22040638126097c03182691dd216c428591f480c7024c12f82690026049c12c867d1dde2fa435d86c100c61f1c54e89ed028e218212fc79504d2024c12c867d04be2fa23cac2690f2a097e1348e3d16f2097a4f6c361054e20c2285c0170a150e265c78b7505922a5a1b2c055070509ae27e84f908c63baa134c3891dc21b6435c85d7024e096403c8365220209a408d8431230606cc468836104fe33ba134c259024e0e2477086d900f21b8436e85b101260cec4f68e2f211a09a47b5828d13fe233c464826b117623044628d75105509a6093809304d109ae46f8301091609aa4f6c5d70126004c12c8ed3186203344f642699c5e37ec134438984b2024c33e81b9014e004c09380791a8e40d404d8f9b170200f41c48e031f2e23421c4c259012619f40dc80a7024e3dac60f828d0e7e0e241344d47802605ec0458d469c07024c6fd82590cfa004c0dc89ed93da09a26eac2dd1a5d330e5c68cc315e9366e0f18e61001a3aca430c5b910c109ae415826b11992f062e98e071dd5131617986c684d71314461409381263b8413586e116bb175c7748e3d08492c8622d8b1096172c4422f8dd08fb710ec27a426b81264734135450b801a2f02135c26b01261f6c1198f6b0a1521de7968994897f21dc2b884bf131d1f6e135812704b20d9c1b0806b16ba2c82267c54304ad09ae04991cd04d6049c12c836706c2133c7468240899f049c12c83670026024c77089b30dc2175c1188dd4898b06c470186af20ad12ee262898c84d7024c8e68259024e08f413f82431f1a0d8211ac4bb099e26420b8c5ef08e5024e12c823516161f6c049826b0026049c74e824103ee07d40b88f5305161b040318d9b153a21842f690e49ea7237c055801316a505c612c8171051602ac12c803d012d09ae1358eee9d3b096411a8b0b0fb638f41188289050e02bc866825f8a8e097c39747db807208cc144806308cd) (ReplayFast.packedGroup 6 0x3a9e16c8cfa9a5734ac1638b88970b3de45c24e7785a62d8a739c0eb0565395e6f58c58908310444204e4b88d613f270ac2c5198d381e4478985068e25a26c6cd8d070d37764b68341132d376666482c515fd36e616c910e974b3c345ca4aa195422e9240dc2ed064e06aa1fec81b07f92e6658e8b989b1b19dc6bf4d7b81060faa6b8c4071d4d351e1f491950b6642d2694c1ef22e5349e16b8ede9893060c0bd81aa8b371b0c2cd4bd98a623b8a590cac318fa0b24624494992922a4a588ce190cf92c2e5858b1108ba2c822c2c58517b133065798b8b058a330268acac5089a2b325f4c57517d12b565688cb90592314a075c0eb01ce06aa560cad516c22b0416e8c6a99ff25142c3916a99ef16441d94ccd958231ac1648c4696b70b5c1628c488cb71b5c32d4a6fa1de29bc5ad482996c22b041628c468b2316447dc45a7905222dc20c88b48753169c1d44b738cae39fa56acf3115260b4c56a494985b62dca33dc67b12922102625c22904362efa617cf2f159530b63ee84451159309e82f8ff50b6e1fda608ce0716c52f7630889b091a7349c5c448ad915a395a1f9c40907e6234a2c2c5870b0a26625ecc585119529be8778a6f08b637621d4c3a90d8d157e25386c6842f085c6448cb915a2157c62941ff849e07fa5ebce3d0a96347210bc21717ae2f74555855f17c92f2614b885287f70fc41fd4bb79596117465349af98fa2b0c22f8c6c841b0834644490ba1ea477c87a8bb7135d0fb648583ec970333dc67f838d19e92dee7c7862296cf38f421145858b0a16044664b5b9b2a11746c7420d97ba08345b245758096029c2ba41ff83fe15325a1c633181d1fee2bd87fa963b2c7416b82bf15c52c7666582c516092b1e5688b6f058a314a35ec2d50d792abe08d90bc94f70b0c7394a4380c62f620aac1b302a92866031913492132b1c48449a7810a351a2afc45f0abd22767ee8d7a911b018c8e4485f8a6635c2423c0631821205e0098a4284e3018c138426f80c609ba139c06304e50a6e031829a8533018c14c47f9807e36323d0c2771c291dc613b8b1c8e8f02ac77a4703880a3b92336c063102d10e608c843882bb19b40ae417380c605ca355c413184d07be03181ee883f3e744d3889c877f0b5c16c8af6875f0ebc1e086aa875f34841da8d2886d70efc7c142ff958a2d941628c4a835f30b47ea416b806a02540adc00f1ced033e2f68b428083414c02040c79fce265a020c703018e3abc8e680cf14f6175c20f8041019e09f42ee815b0c3a11ac1fa80cf0bae107c020827d0bba1c0c08d80c71f9a0bfc5bc80cb011e211c725885f1a25056e06785d7083e010413e85dd0e06046c0638fcd05fe2de46f8813f0602049c0a580c507e206e4046808f108e392c2d88f8f0c4603a47d2815b1a2636e440d849f128a06bc49e85871381056e09f815b1f0a25020adcbc902b50106381811b0bae032c06780c716ce16f413c827b00821b647e685d51be20bfc6668679027e389c39785471f6a147c31b858d005e16943d0871303b20dac0b581d482b73c4c4464041819e09e413d87030236175c09380cb083e023c0638b67016a3f346f882ff06c607245bc831902b6058c53883af09f2010409f885f0ff105ae10e8c2e82cb40ac3b8918882bf265c26c897e82470bec61288e2818f1c0c06781cd018e175c0468087018a032c06688e306263b3424a8b34818f07344238703019e046c2eb83f1083e3f340b28747054a031c047808d024e09ec53881e702c614c42b28e5f0a26057c1758123070204fc0b548e796f6225a0b5c4f908f6122c768816b1fc60fd20b5caaf11ce1f720afc4f90296046c7668ea101e6015c1fa815f09f234547cf8a1916b5057e0af88c902d621ba0afc15f02d6265c1a6894082d73e7c0b5415f90fe0c2444b40c7818e057c5c04747823602343a381269b1b427483b474781d61d1c0f341658bae1c0c08d80cf1b1a175c20f870302360734067808f011a021c065812701d605943e782b30a7a150c29a8e511e4a37741758ed29bbb404c7664d8d824e0c9c196827c964311445908d8c877f37741df83c31a1d286650c89969da313e44618ed11615349e10f8d269fcf25041a6889291cf084c4734fe3927626141a6888e9f6f17dc4f487ce9e331f1c4cb4c0f984a303a423c06d03721c0c187811b0292033c0478f19092a211a78cc087061e01b40dc811b029239b478c81f914e22d2c24c80e31c453c66187806d048134566858d15071e29226eecd291a120f1469247039bba1c0c0678f1914f6090a50bca1719fd22964d388a509b222726eed1cd1bb9347e1dd8d1e9f0734b468583c11a493ba60ad81269da33e7c46d4ddd9bba392c0674e0b8bda45f26b9cf9f1ae5377638180cf1d663c6453d8f2d117528fe67f8c59045628fa45dc8cd117622f446781951165374685691508e0747343814dc39126250419f896c8e07414c067870314f709dc77449a789b6137c4d347038e0629ec7f1813f1e3247c411e8b790d5a18dc28f82d7128129ee8f88f191fc6033c13d823d16f2072413c82050bae03140478b67016a04fc75683630632058c0ad84f91cbe29c402087f99c4e1cbc28f85470c6e00bc88187090e221c6c3768e8f00be1fe453d4da79e8e0fd23e0c2ad0c620aba381d1cd0e051e9683089448e07)) (q (ReplayFast.packedGroup 6 0x25ce7ff8c96866b19bc19a45dd8bba347a48ac26514f5222e4b98a3a90bf004c42f46cf839a3d2225fc6cf097d218e0e48bce84d31ae4134425f819a097a41bc03b166920d66228fb48fcf01ec7204403857e1f9a200c8630806100235ac6b5106a20dc202891488071064201433d86920cf4445434f9f920d3c7d54973867a0d2c4b9434f869e3f225c4cfa923362f5a5c2cd7b0c150d0e49b834311d92b6603188ec92ab25545fd894e90730c3c8b3440f89d6111a206cad9081a103c41c4ad9906e10444924aa99f1e07f43618c0e952f2e5c1698d64877f0efc56c8a97173a2a6254bc2cf059a2aa21dfcb85077e2e3c16d8a96917f06c441d438597120e1416782d3172921b643688bf067e21e220fcc3b083d2e261c28ea717112c260d88fca95b30b4416582d31611252e56c894a9c231b0c7734c6b807e3842623cc5918d60b0c62348e791ce25121f4ce0d07d216dc1c3505385ba279a2b0c561193d0f3e1e78b3a95570864555504b9bf634725dbcbb7194122162c088848ed71dac4cd504399522b3c22b8cb4a08307d43114e67802240fc29e90409b2f148c371445988ba1162408cd971022399a434c58113c5219e433840d081e21a281ecaf905ba351281dcacb193e115464144b782c212da819c24d2055325e009901d192d3c86286836494fb09ac24f4a6d883a3c82530c2dd0c6d28de1c68a36935729b453e838d14c1216e42d89ab072e0e645474b579c7a2d5a703d16f015e02cc1c142ab902e0aac81549db961e2cac1cd89da9bb345746584c05951208446024b579c0e2de42988b5695bf376416b82bf15bd2b764ff82eb15ba22b2090d07d02420ab2815c80d050d37ae5ef8ca3043228a2664cdeb15fe35741648cc89423084c1158a1093eb08ac10f89f4a0531f3c2394fed8a362c2a7eec48d0f0d27be115821f13dd157e28e855e9fab06dc0c64fa99c7a020c68e4c67a29211446334f9996ca32241128a229f0b0224772c091004938661608b5b16bd2b8615f82d715c1228630f8b0a898347ac45084c09c2f24ec4b4833f111d262e4c58d130ed60a5c88d4e079c7a2de440b9161050d37ae6f58adf05b6339a6f5c2c105862cba6eecfe3093e17cc585445988b22be26e5cb0908b63512618c1f304792a7e14381a503523e62543c9f316d2328c1128a2894d720341454a2d96da32c41128a2c90db0d3443649ab94d60e746ca474385822a7a24fc7431862127a3a1c743093d21b61a0886c90cf219c20889aa91b702b470b485b9b96361c1cd8a868b3f1aec2cf48139f52236a080c101062d129685a885a8303204c7f68fbf094a39aa0bcc18102f206aa6dcd05b1c0d17d62fa8f949b5b2204264894c8ea319a43a84d979022365a6bbc019208134fe52c8d3f0736358261dc4db09b221e2451c4d909b6130c4514bfb897a25325e1d169130927a66ee89408be7416c8748333066217cc4f44b03a3722c0a450c4c309b622825d2ce7112b512ee25d899692ab133426189548b5343a482d87ce895703b425541938b52064a420cbc31749172642085c8978736e45e182db153d2f1e6f588a68b2b16547284b1196a63aa253bc17f1eb51cfe759873e93c72f1c7678b3308a62c52411ca771b5a35dc1ca8d94813b004400e9073013912de61d84b6903b0e0c300473f84823f5439f4795a1522fea39fce190e7e37440c3818902160904411861d11ae34d468883c51a5d1cfe39f8f851c311cfe70c87950e7e1b640c4818710391e561208fd51c321cfc0858109020641fc12090ed13c634b4772473f9c3206cc8b38fdd1c3206cc75e88df0e7e18043ca853100823a0c11f8b112299407e885899ca03324ec4ae8305130534e61e083b71a714056081810902f2404e4068d369fdb06947df4fe788fa1b1a7eec241060d37e60d88df89c333f7470c4339867233f27eacfcd1fa9386646f8e189fbb01047808bb180ea2ec27ebc0751a6d3f5675083069f7316bc85485d50db22a027c2c0131ee13e0e43b89408c871b4c3214ad99f060b5415e8ad89f072c2415d8cce91af235c45946098b4618227bcc1bb22cd18ce3198ea09ee302440448f6f91ba3aa2603c011180d3d8e1cf8f628d430e041c1853b20751a1e447897d09962612300c6a10c021a1a798c6dd1e5f0104762cec50ba93c967b7883a90b70f6c0d545ad8d26193a2d5c0130b5616b442d4d2da1f6229a2c7c58f1a6a1a0c6964f13a33613d2772c0411dc9122663e8c7b0cfe31da092c5911c890166092805882e312240b88f70983f01d460f4f0d83123c0202cc0b100b13bd688f88248b2f165c8594d218d7e303a350cd0d0d422902417c40b080e20ba68fcf9520b644ba56bc2c305b62b5a683cd211a0e0f1468f4d219a1e34b41dc8d209dcb2ac467c4ee38c1e185c2a64d0b812202246074d079a160ef46834edf873e0252527ca4f05ba27422f7c5ef08813b4e2d88b7a867333d41e28d00866b0ce413c8334864322d445c886b064222c273bcb4709f10a4614891d1105d0ebe1d78d0f22aa3422506ca0d114d326e1dc8c9a890b12144eb42fd96f20bf2695c0eb056132fe6958cbe9caf061c3f68e00884b01042124deb9fae23b22bbcdeb1cae39dc63e42fd965a0e04867857705f9182e2dd860a9da3010404c460b81660a3a302c63305f114a630585290c09) (ReplayFast.packedGroup 6 0x33da0e9cbbb0b5903968b38ebd1a5619ca060c669184501fe03f80eb065a1a22051c07f065a133c739409d8d4a0ff41a784cd160624ea010c09d0042028c3f680c88147269c010409d8042023c04e8e850042022c04e808f08ce14c405180a9018a0a4c52f40a3813a071c010808f0116042c0428baf08ce14d4807830f1c02122c33182af18921fbc0518b4f1fa2030423180f08147006422487fd08e5027601080850116042c63481b9091604cc6008021011602743f68133024e3054051899f03fa028c4cf80210266049c0a980c50cc61ff404e808f13fe34a47468d2d06d2479435240a3804202743f689b2813b008409981b9091605ec0938bca80c30b246b440218372008408d839f01460184033806d018603940e3802504ba03ac04e814702972e5c17d409d84ee0272086d0211f41039605181470042122c3cc813d0926032c061806d00ce018408d81b9073e0b7c2258041016a202c648838b00c6086c3f1802501a603ac17d86c307f62c6c78281d2814715d42498105021a010405181c704ee2d9c05240a38aea06e4010811b149611bc236810d011a0394249848b020a03cc0fc839f05be010479687e31696028c05288d107e2108c0a588871a3e27941eb80571d8e3a8435f85f1095e0c444098a96949704fc2bac10d004212540fc811b0372459c24584931802049c020842307e20c040468575187e292a56fccb719323222525c7ed14963bcc5ca4a4b808227fc5be457584f238f21b4c6b90d7e41b479f410d8042046c0dc8369021a27b21b4c1f9004206e408d849322ce0c4c180848b06d23bcc286ce851f6a297c03181ef018a049c1458f97200d0da674289ff1a5201048a183f116f907e6010811b03720e7c18783691cda2d2c0fc82408043143406580c300da019c03080210fda06e456f8575010e237424584950356325c183838a8aeb1434061806700c200843f681b90aea01e412e88dd149515d6286806d0aea34a40658067091632440658eb7184d2b7e0a3850c94972b7c78b4a13942628c2286c50d011a021c01087ed0082122c2498495198e2ebc08280a50846292c1838d1f9c72180268dc24119d73bcc3564ce3996e2a341088c08998f267c525c50d0916021c01087ed011a23740dc8a4b180130fe13b8e3c981b2b445bac39b1399292e249850d091600840208423018a021c3f6808d11ba06e40d58e390f0e10e40b048f99c2a2e42479d1571f691436286812d021a220e0dc89ec905b04fc121450d892600840dc850d007a119c29885350c96237c7668bed1a5613740208b890845208630086370d5a0b341a1464b837204cc01e89ec8a1b1254249848b0a1a192c76684dd00820fc4606464b933e143612184950926122c0108301008208f47798a5f1f6a3fbc1f88063128a23cc47c88f710f623a4314864a8043008409e850c8ce3220c338450d892a124c286827b105a122c0208a4b1e5a2082525c50d04f620b4121450d905a122c01084930a1a43b424a8c3f060e292a286c021020a0434416823901462dd2010c50d105a021c0468c6900da09e42ba827b105a01042458493092a00844104c979fea309c29d85411f1920866b8882098d3004c5d74c3f80820fc47968b7d141a1fae03187df9c0e3ed2286c50d01863d64286806d0fbe030c0338061105a3e5c24a830706e21faa286c36706be19ac4168ecd0a1a30fc26e450d838e00f42338baf0a6a143261fc3f1105a125424584930082090c606cf2d104120b60a381b9091604cc4168c019eae2f2e7908a5e905b20b413c8bca905b30040d481b90186122c0d28f21105930060dc8c01025e019c4f64c0580ee3ab2600c1b91d5a3e5c0688bcb89262e660208b6696ff384475048099e0a2022532cfad18d234c410f8b8c8fd70d7c3f58fbc93cb180428f82d31045240658e8b7f1731182e480833f10f90a3e779828f0c1627924facd67167a0b6c6ed495b8d021cba19ec33d068522de0fe8fc1116d20861838b7c90073f1c41047eb90061faa45bc381176922a64fa8a64910f22d445b88a910d519c644384d512b509862c6826084af3f1c2a582570ce212ba5cac1fd02c23ea25bec8c9229e23144668585138127de54789dd05ba27da286c0791819129628680a91a8e12941f74adf80da3ac42ba84310a7630fa3a1cadf16fa1d0c5ca4b3997962ce41628cea94d3351466382c915f1086610c8cb8943b346c5344a13942628845198915143927be4f78c0094173014115821314152c8e1e283bb16451d863b08b650aae3222625c0631221047e2228ea3023e39ea622c099030a3d6a607c2bf157d2fee0f98f6a96b727348298a32884307bc363415f8842057a4abc4d312ad0d3e484834e924f2b0c5ad8b629243248426c892697c3018c4834a77813200ec53b44a389463f9a258cec909612f3e4ff88c2974b08645f04b9d9cee0d8a4a9c9531749234e5ce8c4b11a52e766518b69044631825cbc6c3051529965328a88971f131c4c64957897a26424a9ce71097a255a45fc8bf128121e6702895310f1094652d821117e104d619882510269220e26984df1105254e26a88e0929f040c35344cd899a253c26c895a899b13342698952966b338c6ab82bf17792a5e54b82cf05962f321f6c07d07d9100e0318df884c309842014a7b8426432a51dcde9077d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3440528f77026204f453a80eb1ece212c5f484f7098209dc0548ca11a4a086c5de4087811a01fc036806703720104053801301a202940438131027a03ac7b391c307d603b413b810d11a629942c291d2821b0fcc05440ed814e03440a58be8815309dc40488b2811b032c02080ed092e108c054807f00ce06e4043808d00423c7c63440ed819603b408d807f004206e48b380c5106d03b6065807f00ce00840768f2d038e06e4043808d018a237441b8bae81db0084036807f021a1234033841d010e02340768c68821b008403381b90082108c24c811d00da10c471e8f6b0b7609e4127824b1bf6412c25286ad0956344c79f8f4c81db1f34183881c814724ec181895c80ff06e40a3813300fe123c600807f092e123c0998041084602a40768e070b76028a076c1b9035502d65688aab1399028e32c865307de352404081f880ff051c5fe806d01da019c0468705010e01fc7fe810d083a04fc246851b0266051c010861d04ba19e43ff8a6d0496097c0698fb5008202d428f8fef014633fc10e837b14e50436010849900da03b4033808d0e0a021c03f8ffd018a04cc0a381b9062e18e40e68fa5021a03a41408b7a839b0fc403680ed00ce0234382807f0042126418b86390c3a010421187ed026604fc09380c50bf2051c18081b906fa0f741eb8a7102c2207c23380eb0982075203fc13f01da01b4033808d0e0a0314020814704b2008405a8e8104f2187412e8679039a29b47da828b1e8e147c03f89ef043e08744d583b91511073613c8b6681db03b4099843081db04fc0a38067004203b47ab827b04ee073428d86a51bba06946d3828a83cb0f1463b41cd80ce051c076827717323d5a090cc1b1972314c6448cb715a2117c48a40ed834a06e407680eb00da019c0e68147037229c40f28021008207fc24c842300b20df471e82eb049604820ffc1cd028e29c4099848d1c0e424c5da40ed80da04fc0a38067004203b42b3808d1eae107424c80131ed638f42dd8279062e07f40ff8b7b02c210f427b832e81db019c03681a501da051c737851b091a004c0468087026604fc70381a5004206e418b88b7004a058407482fe81db051c0dc804121bd01b6053806700da02340438021037203b418a82391e3e1fa2076c06d00ce02340438021037203b40e388dd05363c7c0a4429b80ce03b412bc27704620a1a076c06d00ce008455b808d040a06e405a8243047a04fc09981c9024e095c246851b1de607d4538816101a603ac07682ff0c3a19e4051ce2704b23ed431b851f22061c34395829b00fe09e47f786ad128a028c0eb407f9c4e147c31b91030e121c6c397854700fe16348ea42ff80822c2c6fa894512a236b41ff425780ce01b455b82430266008409f8127047a0724020830107e2023404381b90846095c53881611dd203ac07684f709820bfc2fc8e3d238609e40eacd3f1b86353436a85110f1a1efc19181d512890c8e2c0864885ff2c2c17f827912762d5c6fa425780da07d411e407f9c4e18dc397851f0a8e440c2c6802f0e221c34376879d00be16942e18a89078a299a033c07f0262019c44140e58b421d3a04ed1ad1c4501fe5fe80e51d0a039404e8f2d114e01fc24787ea81cb027411c807f092e06e4121803d01ca00f444840e580821fa403c8b66813b008403f848f060204fc09983150626195c742809d01ca37ec286409d80c6095c4ff8dfb106901fe03f8e85013a06e419180d109ba237c01d89ec8647027403f8f2d0646008445580c5037201043ec84ad03de34a41458d4b06ee459c5068d0c895b01043ec88ab06ee3222191c063004202740dc8f9b0646123420e83831f690c8e7be803b112102760dc809d03c9095e4618c2d1165027603f8e85013903964ff88a6814705a41ff409d827e008403f8133062e02747cd84ad00821f6409384990846241c45386390a1a27fc19183dd07ae11ec0d3915913c61adc6cb869513de12bc2608d6c813b04fc010807f0266095c12e809d14da143204ec02104ae01fc18b8133027e049c06281b901ca028c2f6809c84af3e6c09f802100fe04cc12b84ad891a10741c1850c84af018c18b812701ca3edc17587dd179d039624c81271cc612b42868f9706450276188884680ff01fc121803d03722fcc03f8241013a12347798243007a06e406289ed025a00f404d807903723a0c29a80e50e8e208204ec1b900fe090c01e8021093204744f6407f8c9608f404e848d1de6297c187823d013a123409981b9027e008406281270a46146c81a8257050201fc7cb81a710c209a4197cb0b05ff0ff449d4257818a08f47798fb503de0a2a0eac92b15c20fd204ec13303720e7c187813f040a00840208499014e079421883f1084627b42dd8e3d004e01fc7cb8b8907ae120423d81a71b2e12b417f809d097213dc2338163065e0ff447589411e2a21ea04ece27016a027412b892b0bf213040ea870d0e560a6c266894511ee24ec474887b0c4e160426844cd963a170c59c42ff91da3a3417f8ac71c322dd2256c0631d1a0cf40b184f709823762236cf81125a23ea197cdf70a7e21a46a641a7865e069a233c6950d22069a197c32f0b2d0fee4d28cf317a60b145a043698dfe386a196c1c900ae0092086cbb502190bee13486c685932d342a885591b290a4e18188fc84bb14c474b41f9895a) (ReplayFast.packedGroup 6 0x2245a980550871038e09f80e2820b314c65b8c1b122a32e2071c03b020a038c0e887b91a6e041401d80e304f609dc3fc90990a6a0ac409c811b033a3b7a0e8c1050076038c13b90990a6a2dfc1584139807602247ca894f1a410416094827b1cd209dc0828e87091e0ccc2ee81359c0e1ab2082c12904f639a413b812d02720e7c082813503fa074417c8f0d0d490be624f88b3129e3b1c1838dd083a339a419881d11d96168477a88b30896017450941fd988e0adc1678004826b288462c8c7918fa08b432088cc820b04b409c839f025209ec73485f104ee004c01d91db026a177417c810513760a1c145802503fa029445d41059cd220345d981050e0217fc6b58ff31ad104d609a80af0869177613d8e6904ee00ec2ee902b0512040c052849e8bbb00ec2ee45f1827e00ec094873f0bbb253c1034253866e094c337806889a31ae435f86c309a1176e01080988b1f163c6818cfd0cfe34022d0c19d034a055c63542538662094c153857d8a9a15d60fd863288e300fc83c84710aca42540538f92868b222c4a38679156a0d1449b454f8026022404888dc814f029c08181571a6e042440640a7892e0084053842d0e8a0ffa053c48f014e14fe7038f76814f055c0d980a71eb2055c2418a5e814f0084053848f036606a46d28f5b070600d452f40a7892a123c24b815703660d5c0c680a7088a14fc2ee8eeb1e4e13d229fc0130112024446e80b30cc514ae26c9118886b3d3c75542f9947e08a41138a5a848f17843034207804204e40968ede800b33c40028ce7072e335a022d1ef05f10026010915e800b315c2a78beb0a7e2e0c00287090cda335a002c57519c214fc5c18cf30aba153c5f5820700c61c6c38a876f008a336c7fd83d719ae3084019858d048e00140048e5f141e126c350852b08ea10d423d8ce88aeb33cc1dd8cd68a9f33cc6788cd707760e346708cdb0782471467345498096151e01a806e8a8318bc32d453f8a7e151c6678541198a315c03181ef11da0b3457390ed19e233cc2e1890f1f9a3f647b08bf88a8f33c413b8cd7071a2d5c66d454199e2051c51e839b19ad14fe679827b0042335c1e28ba719d914e637d8002810302047ac452f90de0d344594525942218fa286c6d90cf913c66088f09129113768ad8cb089a31b1c3278f55122d133e4329106899b2b5c4ec8af6898b24dc77d893e8983199c78544af8c5e342a256c71b0e9105e60bc86a48957040c81740238d72008a051c0a3118510c60c486a486ab183461c428f96f21cfa10dd0191a0d074e00f82b28247048c36d8ee0834f0a3c68e41239df210c400981230a4a1b6c278867902ce12ac0d3825922420d7481b8091031a1a8c3f381a5182a0fbc1bf88e50a9e159423f83f512560b5c01781d90e1e1d2c1aa41a789e2074c197843102463be436d8525031a3cfc0d38e3c83a73be4218846f03a607bc1ee8fb483a7124c25586930db61b1c2468ef90a4a10c40bd84ad0026074c237812305f6459c41c821b1f6912b62408fbe895710c436d84f10d4a42c4601835d06b6165c71e44a58d4a1a8c12e856511c911fe58b8b2316260ef4586446f8a4a00d40658f6c88633be411fc021084d048e09186db09e2061c3ff87e682473be4218808902ea00ec24b813f06ba1fb429286db09e240dc35286a31e7e11bc12e85e90cd6239483b8565024604f411f8edd210508fe11f83071a0d037e06f8126887b3a1c34e4431804204b453b44258a6a14c46bb903e884738ec7e38f7e86df0dbc297441d8042176a0e4c1c917b90ffe212842287f30e9c38142fb8c3a1a4c17d43f3984a0be42f6854c878f1634124437d9b0a35e41de8d8086870f141e3433d87820eec6cc432f8d763f12196c0411db5005e00b800f00df008403743038bf624643b442ff8d8e0bbc593429b8a361094826425f80220064037425188f615f211ccedd07f104860908c78843707bc26291e08223044467141ff84a208ac1098a0283f33a7464541d5923a160448f41cd8d6626fa0dcc4c71346226a0a5d03d172104362038409124903b628f8a611045034628d9152819311cc23d8e6481870cf43058342815311fc4eb408b8d063c3c65d408599661a0465a4067981a2b1202cc51b1b5e13da010c0670042030c06487ed02f63d62010cbfd018a019c01081b901da03440628067010a022c0dc8059175e3af42a08f5280b3034405480c500ce021404580210266195c756866318921ff430e815320e2016479f832d100d03460628067004206e407680d100ce02140458c6881a302a4033808f201e03140998c491f6a018c80340a9821a031403381331d5a02a462487fd00ce021406281330cc6023c0a9808b065a04fc0108d2901a10166033815301160214196813f0042023c0208315047a0164741853114d9043603380c5010a022c01081b918d203b672b8836815304cc03380c51d5a054c62487ed1fa22ed40ac87fd0cc604fc0478041015203b408684970626194c32c8423024a412a086c067011e02a407681fd062d03b6010918707fa2b64068d1531bee3a32054c2311d09029e7528f12814b1aec360869e80b3108c24c8059182a345c29c854911422012046c66b0db61a7a043c921123501fe6bf838680db27bc7cc4067811a01fc0368067004206e40208087091e125c05380131c0e)) (q (ReplayFast.packedGroup 6 0x1b44589011047a362c14084691c5a405c07c84a28137335418c81c51d1e179461a8d8b08d238b48cd818b2305023e00180270016157407083bb00860edc6c1801100762c5403881d90e1e1cf401a8a670bda368416f808f1a1a0884185408f81c20eec00180270016010c1db8d83002200ec58a8071006a299c0e7903f17ee082c11e88b280e3157416e82d7058a0b446ca8d4119aa34342f690711b420c4419282ed186a049c13180b6800703841dd83b71b06010c005855d011e3654003800300e22c5401782d7058a0b446a08cd51a1a026c2f68c35016e03340628e73103634aa05bc5ed0316073c80e9071207e0c64106815080e3062406f8b30800703841dd800b076e360c003808f1b2a010c001855d000e01c461a8073019602dc05c8129162902e60e7855d000e01c4065809904fa30d401781d90e121c6c1e38319205902de6448c350aba06240c58b151a8200bc0ec87090e364202038c0cb002601e48458f0d02ce05f40c28b1516b200bc01281d901a6409a003c0631911000e001800b0aba03841dd8a6700560764386879d0e121d640478d95076e360c021851b08d6008404a807102d9000e005855d01c20eec533802b03b2023c02183bd03122c546448a670e221bf40018167043a1c4437689b9136e075c0de800701aa035c23091a50eea02e405b86e68007059c001408f81c20eec1db8d830086002c06e8b1505ba039c533808f037e059c0c58d410a7238d20dfc5db004206fa0e1c00b05ba03841dd83b71b06010c2ae81ec837f03841dd80dd162a002c12c81bf0e1e1e5c02183b71b06039c04782dd0aba070c0f6c51b08c6362c2ac8c7f093641ba0e1c1bf0e120254038870d0f3a1d642ae819b8a3605b62c584fd09ee19e424d85a502da0ba2047c55d0b16112c28d808f09fa13dc33c849b0bb609640df87090e1a1d643ce85a50b7a00842148095079a01c4174408f94ce162c0c2818b1a8209b471a870d0f3a413c2de808f00423b3c2258abd0c1230d42fb820919a9023e047900281cf2c546c180cb002604c40a1829b188a3b7c12c81670ffa1d7406988da81bb010c0c48206813701e40c582790135017e04a91cf0131010e07083bb077a363a005c0e107760ef46c780e107762ea40058b150053008409c400b81c20eec2428d4101e600843b88c3504ca002c68682cd00521594021867900be335406e8d8b0bd611a4310405f8aca17b474a40438aca1dc461a803d038e010c18c831b19aa079c7f490710b36039c80e8f371d51010e74784ad06a100a607083bb076e360c2428d411b2a1a04010800b1a1a0b3428d89470f2a10b2005c00b028e299a005c3010ee230d403981c31a8200f44dc89b706da00a416489a10e0a2fdc102804319124204390871d0dda002c38b805f01aa035c06c81f103da02dc05c819b0ade1cda164c0291a821dc461a82651b2a0b24340820919aa35046ca82db0ee200f40a281331dbe059c70f8d8b08c616a2104c2db01b2178c1044485804218e207cc5210d2a13f2070cd7d23a636c41e28db70cde2c9407081670316354407c8bb904da349c16b87110dfa0ddc00140f982ce00840098d7d007a1dc461e85131b7a11ac3b88c3d090a163428d8d7d0cde2c94018855b053610b42de85af0c8a36d422a80db01f21be43ce85a50cf242a482246458aca11ac2f5919f0ba9144e0c58d5102ce19bc59280310ab6117c16d8681122a387c66e8db5053603bc2fb846311b61912070cd7d078a36dc8e98db1004219bc5928099203a19cc12c851b004203846de845f037e0b743c987111b6a0a6c21686fd08c616bc84284fd01b21b642898e2119b9038628d80211c96038434a86911aa2349c16b87110dfa11ac28d8377053610b484285af01b6193c3638db508fa1262339cbb9007a025403b851b05363ee421640e18d36392a06fc0e101be4072337c1890c9700ec1034645830a02a43fe4609812e311403a80a88ab30b742ac85e108ae44343b9876f0e261ec430481be8c7309ec5d3448584b209945d38d5084d31b0c13441cb83962a720d3c0b3034d0d0e1e08342833f067c24244ab8db618e21d5c117095502b605683aa897f008458444bb8676377220ac415097d08365a4820c846b08d425d463f86763862242c1a9090918e633490e08c670e945e0460b8db23cba303d0a900261b6434e860f18710fb63838644875b0ecc1f683ac8b6f1204703452f8a5e233a111cc5918f2088c5b1455793ba0e5c4ea45558aae2efc2aa8ba28aaf155c2b18d8287cf16dc70681a1034a0f9c2bd87f70476181a2f8c5b71c1a06840d287f7028e17c4303c0351c2517c62db83e70af608ea250cff90942150c8e0844721aa03a217cc2f91b3a2cba17ccb1916820be41e285b5167517761eb829a8b6b146c2d0c021085910e61eb90f885f32cfc17c843913c10be658c8b3f0082168458f803505f22cec1cb8b2f0536050c09883df0ffa3b7a2d0cb19071a2cfa285c07b002600d44b988dd0ff91306285806e8913012c119806e88730e6c58c43338572001217cc3c51681014e3708ee0809f3ffc02780530ff907f60d28ded07d1022e2728f1c810b1224045808483a30f1464d4139827e04f40e8817f02ea04e4742801304823b747eb8b5283a304e404c419d8b6a130209ccbb10026038c780817502fe) (ReplayFast.packedGroup 6 0x1b1a00ac0e5058600848bd801301360c4c317848f1de6125c32d86111d5e17b400a81fb0afa07242d981d388562174899401581ca0b0c010917b01360c4c317865b1d5e004c24b86d703a600540e485b30856393a0e9c021002626f4335907920e2004400e825f1ede301a072c09b06261b5c2d585d481370b24757831920e200440f4907903a60d143e7831301361b7444682fc81370b24757831920e200440f481d3068a41e4047831305be18f41618c5918f22d8c111809b01c90b260e98319068a123c8bd83130c5e172c16482c306490c66053834f06320c74164d17b03a63abc189862f05be008431e85cb0586123c24a813d2062111477983bf04460b22192cc7914423bcc64943199d5e0a9c8db80a7069e159430a8319063a074c7578313091e193c09e844521520b0c17e431d814e0d3c0e9917b091e33aa18cc6150aca074c053834f22f63abc18981ef091e11147798dab027a0bf60478c5916c60b4417e41d386323abc2f6802103a60084053809886330c4c2a0830b86ce029c1b040e5861a00bc07242fd98ea023c636822301f62d8a176c1b3073d0b2662c8c7d18f231bc63a830d0aa61ba43db8395048e288409e808e858700848bc867c856f208c4ad86ac85570b0416182f884cb125c3ab421980c62dbc1368cb68283050488941cd9cb2160420981cc801f003c10c42538f16395488e4209846207740ed8208836f06dc27780891e823b92124c1b31e95086600e9032842f410444e4213835e3fa440442118cd6165a107c3d70d4107fe56f8c89196e000c10283c5196201ec8e184a902b647147da415b806a044206fc3ff03360fba001c00301be2142088c0210286384a082c021028604c470981571dbd039e07382050006008410b915f1069039e0018147041e037e1028003016b008401c801302b6097c03788dd008e050c81587a104ee2e4c8444003820a02d44ff820501ce044400180df08be00f438285248223041407380b513fe08141158211007a1c14292802908be2aca082c0b5020a08ac1088bf6820b02d453382131409039e05a810501ce07fa06fc0b513fe081410980df139504164ff82051c5d039e08280b500c627fc1028003042600f474c909902221c144fe85330b860eec1e285250b1a413c5038a0b0d02039c03d90dd1411000e05a89ff007a0444001821580f63f7a082c0b513fe08141158211007a38bc5f88c0903ce1c1474c85330a6a14945ea891517ce0f045ff8003078a39447228219141502d64ff820504a63a4405a82151c5e3a6401e9099196e2f6c38285330a6a041400183c5078239447228cb11bd608661ed905b1ce64354159421584a60e6c74840b58896094c10a8dd113fe092405a845f08aa086413282aa8493094c1248215845a08545f142ab974a32aa132c5eb2049098e01e870484a727fc01e820513fe28bc51181e70a6628c41e083bb1452289c06e838d1449092609f8dd081bf037c8764219946608645f2400186360afc2ae86850b1a0d4c3a4874b0e361c3c124800103b105fe0bf91d904fe26ec35341ed846210940f3403f827e3b5c01f90751a7500fe6198d0920d20cec01f8cd306360adc0f68936807f39a42f68def08e200fc7ed862f1e7e3a2a01fc5ed20ee39a4834803f0aca071c778825284c30d0c6d983b91b89087659a83f512560afc66983c519c9023e57c8b07011e0f0457f420d804240c2047cb05011e08344e98b07071a2bec2bd84390439023e5568b0715862c141c68afb011e2a6433683bb0e122bf438d871514f60e5c55d8ffb15fd023e5838b0507762bf41c68afb072e023c1eb8afe844300843b8408f958608344e98b05071a2bec01b823715d200841cb90f905fa44dc82f8aff0a6214f4247848d04a2122c2158b010baa023c8cf82f8843b0eec57e420d87362c12105c889125e0d344b2420984960aaa103d19d0a4d07c60a3914283db092c19881a5086907160fa902a8387473c88941bf873637220decca318c2329c8058aca83370cb4216416d867e21220a8c06500d60092093c45f0d7903e60d281590d8903de28d846b05360f7407b84990caa175420e40f788d6146c2ee847b05360f7424080f70e3e0f7c7c340f788ce411a073c79f0f2e1e6c2a985e106de15fc30140e38d221a544de40e188f6405a06fc02101c503761eb8e5081af146c27c40d588c61282066c0db06d1031669e8d5e8173276c89f89db073a155a05bc6ad10460b6c31b409b98b215dc5b18f0305a241e4561408f88a64062038c7970f65010e2ae8260801701f446d83b0800f008400180270016157407083bb00860edc6c1801100762c54038800703b21c343ce808f1b2a162c04d8d41209e16f4801409b81c20eec021818b230630d40398003004e002c2ae83b71b06004401d8b1500e2001c0ec870d0f3a1c3c3cb87090eb2023c6ca851b02da112c0e1408f8042010c00580e10776023c12c826d174e3502047c0e10776002c02183b71b06000c008802700762c5403880350aba162c0ec87090e221c3438d872d0eb21bf43ce808f19aa036404d846b01ee059c05b8c3500e6066a05bc55d03b21c4437e8cd50e1a1e740e79183017202dc6a040b99a82335418e806d191203642fc89b9136e03dc459834704860c3c18a85a5125e0c044a285bf0b8a189c1f640b7839e))) (q (q (ReplayFast.packedGroup 6 0x103e858869d06560a221d9c3b30e5207fa1d9c1e300c607fc1ad8179164e17541d98667081e000c74288ad1165103e0bc81ff06b6078c6cd8063115a008409190b31c7a19ec21487f287673fac0ff41e382f2078c01082b38cfa143444641e383fe0acc0f18e2f1159078e0ff835b0f9e106c0f18179092a241a0f1c2b3076607fc1ad8179089610943e788ad03c639848a980110a6a103a212c1ff0837062c17e43b382f22f1c15981ff06b6241c45384f307660c5c20d82eb0005106e0bc82b315aa47343ec43b3a0523332159c17911d908668b3811b006a31120ffd0fd02f20084742801f03fe086434f850d09e223b210cc6650cd60acc108c3fd11d907fe7428023014a211c0ff86d704222eaa0ffc79500c613c44a288b3128624ec2c18219135d05e60ff8109020620341ae80a502f204643114353827a450a0ffc35306ba029435287950042048c048817d1d5a07fc74c83b301660a24214885d03da33221f6c7951d350ece1ae80891c8602440ff81e70a660ecc01086a50f2a2ecc74d8e3083ff00841ae83530d4a05f47568795024609f46e383ed09e2250c4598e31083a14140ff43ed976602cc432842910810d4e1ae86a50042004c7b881b306a50fa65b48acb0ac2329a1f3ce1311bd0f8608d8248878f319c68a9148830f061c21843bd88b2372a1aac6dd0c22004c1aa43b780ea3012107c481041d038623280e0873b0f7c756439780a2025212dc0d304b50e261bf8096868f0dfc065c0cb002600d446e911300a20d1c1ff4383804204a21bfc07500ee3d621bdc20506d3152400143199776193a14fc095025604dc1cf41a3819625cc285805107b60ffa08fc47b041d02061ed8f5880fb01f40404105800e3722054c021003d01461b4848d023e0a7c3c3836902460dbc02880a9004206cc249848d0a46047c0d1829f08360c641bd8f79012204442a381050096342c76386c321410dee24b84930042051c187861d1fda1c047da43659c8a14ec1b2436981520a7c20d8021036601441b7831902360e7c88088390cfa3ed218cc051053e02a424b848d0a46047c18c43659c8a3ec40924319816634740418e45024a0c647d8429f804202a414f842685532f0c49d429f8a463b820d1ce6b0bde0f842d88426823f02a401081590552047c75680b30345047e054836f2342048c14f851b0a4612342498021023d0aa63608f471ded0a7e2498123092e1874054851b036605641b791a102ce008400982590122022413d8f6f10223d645ac802501a60a7c23f892b1a0e0b44017429f87b63d1c0d1c351084d047e00f83611f863f1c2e989c510c102a61b7848d092e124c09181b30042004c0548131028e068c2728159234237fc5ac86b90d6e00d41cf8547004a12cc7ad843f088a09ec08f861d06d6077c80c837708162fbc50a89468347124c24b81230c3a00840918493092e12341b780510152051c0d98131006a0e7c0d184450886110412f854305520ecc1d781df203230ac2058f811a32251a0d1c0210926125c1b780510152051c0d98131006a3d6c0d1827b18560e2c4f882cf128a24ec32089e28347124c05480210246125c1b78051028e06cc09880351eb609640b3802118560e2c40582d3128a20fc320840b06d22c6c06d8dc08153014452f40558c823cd440c405183661234028851d0246139428d8ef3170a0d941c08e1d02ae19da028c48d0366014402a81a507be0d9202ac48d00a2083c291836f03660154241818d1f7e0cac0d3405580a2148c246812302ae056402a83810cee387202ac36f034606cc0288523091a048c0ab81591b1a01340a484931de6125c02a9023092612340d98e6b06de2c2c054830f03fb000c461405580a2148c246812302ae05646c6837f07ba0dbc0d181b3009a05242498ef3092e004c02a854d0c3235bc67780a9892612340d98e6b06de2c2c1808123053d015602883dd0a46048c0ab81591cfa16dc363405180a20dbc24681b3004202a4098804d1fea417c29d81fd035606341f2803507ce09ec7ad4051860206cc29386bb0d721234779836f092e124c091837b00320154028815702b239ac1c48e0d1bda150c81183828713124c1bd8051091a06cc02a81591cd6055c00c83010a4e1ae4779836f092e048c1c0853d1dde0e0e5578b0b053d0dee2468383070e14ec0fe848d070604cc0d980b3035502a60d985270d6e0dbc24684930292237c75e811917da433c29d853d07d202a42598e4486df05d41b6c1090206404a1b4cb2b1b922efc2ae802f805e423a1a9c03502fa384a1a8c6e10ba90d36009806b00ca09221a3c01307be0134124429f927626144bd897d12d20a7c4ae416d904a05b441d434380421c02196c02508763ca2192c6cd0fad0c7e728847e863b17f469942fda0860bf42278acc858f0e2416382f9058a0012163c2c71cb505360a6831e863316e4145431390fa06b441942fda086114422e8cae85bf01342a342c9928616744a342c385720b44571422385720b4456d41fb85a60be2072c1a92191026e04d865b062a125c010867d085a07c204dc6570c22004c247809b01ca26c4703862a81cb004c308860d1539026e306861100262a740108013002a1b5c308860d0136123c779849703921b1c2d6866b03ee398433e8bd7085621746478de706f5026e157866b153a) (ReplayFast.packedGroup 6 0x2d440ba8b5e82f32b4c63d8c55183a05d6228831b120500be2ae802f157e023c0008ab8805f036c017404396da32a46598c1918ee010c628404f819e013a0aacebb1d723dcc1a6412f8d2e1a4c36340e390ba10a481d40cf801604bc36180e30046033c0bd86930d2e403c0d98147047a04cc4e3412f8366038c0bd80230016403c06786970bd21a4c363812f035600840918f5102aa05d424080b30852297a0bac1b305e105560d980230d2e17a434986c7025e0e7c18783150016008431d857902aa08f2097c315061e04bc08e863b0af208f20aac06b012d038e011800b201e004c071817502aa05e46df824282f305d408181b300ea29fc1214155827e038e0718f731d720d340d9818d02a6008c0ab90711e7e002c8078021024605543d58865085a1d0c56c914482ab06cc0718f73031a055c197800b21660a2a09cc84711da03a6493863f181e2a4a071c4f300460084005801f0366048c067830f062a3d546d08ea52166038c035812f1eb5038e8e68e3d08522d5c52f40cf819e00d47d340cf8016008c80780210016025c1bf82428017004c1ae800b019e038c891823b239e09f40aa88dd04fe1ff2071c0cf01c6055407440e38042004c067835d0122002c8e788dd03661ff40c4817d07cd033e00580230026033c7348fe11ee1033e00580230042004c067908702723dc2067c00b2246008c2b280130482019460a813d02620bb40128277019e205a005c02302f213cc00590250016038c0ed80230bd617b41d5880d04ad038e005804f84c6008a005c0e30016013c0bc835d0312024413e91cf00461a4434a80210026048c46e87fd1e4e47347b5828310ca10a417f87431765038e027823d02f2008c1ae827d0d223c9c8e78013012205f40c28b59004a062434a84f309d63dd40d482830d8e0bfc078847d0bdd013e0bc835d030a024413e91cf00461a4434a84f30042004c071804f049e09fc1408391081e26b436381f304d105e601180e9213605561ae809104fa02241978f510042004c09181b3129e23747b9818d049205640258083085a3e2a083c0291ee503a61ae832f1ea2008c010801302463c9c1448f6b051a3dcc083827702fe41e4214885d1e22098410e89551b0102be495847f05ae0fd2005c35d0016022407480230042004c091809111ba02bc13e856502f205540d2817d065e3d440f3834d085a450a0aac1b30046063427584f31eaa3912057c0af0b2616640aa4177958a2b241dd8ad282ab00847a8812302ed02be009835d036602240488023015e13cc30b860f1e823b8c012820118b902be13b809102aa02ba0bcc0210246182c0bbc42d1c610556009808911ba0554124827f16a905560fa8065047902be01180e904ba09dc3b0802100260d7400580890122237409191cd02aa006405787fd065e30dc7c783171ee1055600988dd0366059c1248025081e02cc0698003052210a45658b6918e60b5c0eb400b81d206cc1ae80230042004c091810b020604247aa800b166202240ba832f11ba3d440d588db085238c2005c1b3001637b40d5808911b903a6011860d0dae004c3088c39083a008c30686d70042004c3088c3906ba39240918865194a320c1e28ca10d2238c418c8e5e814b04f412140238046080c05240238366008c0ff817906ba448c2cf821702a63cf2052c19d04a2008c0ff81790042004c09190b1014a38f4144828b03ea06a40558155162208cc215885d0fe6084c47640a582f207fc0ce81b30a963c4485985330a863a0c05281770916112411d827f01d105de0548446814b00840ff8023033a1a94052854b02ee09441ba8b0b052505de0bb836c833b06cc011801302ae3d0c1ad8255033a06346f28b5285e301ac7ad4293a0aa40644b14251804605e460189de833b19ac84b40a58dae10f2011c293033a0fac011818b09d607fc010812310ba094401e801f0ee22034052828a84a30e1456c8c9518e62da476188ee833b13ac6e38e3d1cbd008e80a817903fe448c0c584f309d6004c7b8808902620d3403291c3004a02cc79381ff02f2004c09180a50046231c0ce8f610cb612643e08631075615340fb82508527062c01083ec83ff04fc010820305260d741ad818b06561f3c0ff8473161641520ffc29306b60cac3e782f10316080c0ff813f0042048c33c816706ea0bf4059842885fb1f3c17e83e901661002195c1ff027e0cac45682930316080c01081230b9210b46508c83078a3292195c2f105260d7410181ff027e0084091806315b202cc35a8dcc85e30a4c0998c4885271a9414981330ff90a4e149814703fe05e413f823c852707fc09f8179004209f47a18847003e0c3c156821083ff07fc101c6d90f2a1ca42ea41ff8042048c2168179046e008452f877116ad061e5e388ed002a0a4c4534179830e05e20f1c2f106e105e60ff81e306561b6436b8e2f02f2161450c417983fe05ec0c1817906b6078c19586b90dae1a6471786d900c60084091867902ce152c8598de50a76150c10187cf1ce609fc059800312160eca101c8ad04060c04178cdf1060d080e20d827f0406312417889628837000c459440f84fe218a1d9c42b07d10cae1d981ff0306062c0bd840f06560a14468432b83c607fc0c583b302f2103c2ea8e850d3a300c031841b06563a1450c809b19fd106e45682eb1581)) (q (ReplayFast.packedGroup 6 0x25844a1830513310596216800a825f23cc8a1412796ca279c1cd8b6e81ff07ec65f40b181620f942f88386812717ac04940fd8212287a07dc021209103ce010810901e60c5482440f395b203ec07980a281f700840708063106606c4487841902120c3c71b88fc81e70084084830f00c60364070830100020c4c20685190f1a1efc47e890f0b021fc2070c063121901fe36b8ef300fe072454d40d98da2243a051c063122501562368c0a808b023c65e82d105762dda018c04d025d002e8a2814718c204f45658c830062328c01c800b189a0114653812709122f7a022cc61027a2b2c00580310aca00e40f390870089002e09e8acb00620154653800b1fc10156641813d1596328c02a803186a6234c6308acb185e00c202acc6108be402c0058021026212548188545014501160228bde8063450c0188b69190632447fb80fb193d00c66518c6116d2320c17a870f0f2e158c018856901b2329c320805508be14a42ce8ca481b32da46419133009a15ec11d806f002203ec0708c9e808b328c6268045194e049c6414045860207ac120823b01e6036462682e1057611ac641838d191e011449840f38aca08cc5ef823718c208142258c8308aa327c2f590011946313417082bb0ada0c3439c8715038103660799163046e3184651823317be313407e856519420b8415d81c702ea03641738931126a1244269893281b32f7c6308c4d05c2036415d90090c3618142ef85eb126a0a8464f873102ca320c37e84cb01fd05d65ef8c61189a0b8415d8175190600c40be8465193e17940b284c90ded05f612e90191eaa13441f9417585ce184c49840fd81e6329c5db86bc8017328c11b8c6101e608cc01c800b01fa06f46538bb705aa125449d40fd994231842b285ed02ea428c30f800102fa00bc63982cd02d222144a2400b846e03cc12780fd0bda159474a86910016193a07ec63d0466328c11b8c61194e154c16a8249193e036c22b82470f6a1bf4641803101f905d60ba82cd20ea31ca0bac1e90bda32840ba917d092241d46508251095e108c4a9425198e63c8c6524175800200bc3098c7302ea05a464f84511101093e0de85652211092623181748473046c87b4227897e1cec449421d8c3a3e0417c4219859e0b3417c421380160a2a101c2ad0bea0ac2100d1e711c2136446a41ff85ae0b6417c41fd804204020fdc2d30665078e5758af503c627441cd8af283c7078c57781fb0776068c57641fb95e22bac1e28af483c72bac1e08af483a7003c7ef4187802614c429d857482130084084867d030e1b74446418780c6061c0d5c1cb1219061e0318913030e018c488883303621da43c68753114e06ac1f881d30452089c1d141d380c620cc0d888a70b0e0c0a0e5c0510131061e5f080631222072c031883300a224340d888a703560fc40c341cb80c62f840e584931219072e0d583f100c60c4c48888a717c2061e2c3818713823fc20d5c5d70cf9067e2098b9e833b067407c8a4e833b27ac86889c88313117c644417f8d221a54363417d9ea21dec30341799c1e322a0bac445165a38ea0b6ced500ae0cb20adc0f915460b545e6413992ae27a206ec59101b901fe35f862d00fd04be02383ee825b217c5a1410b80760a7a084c0010131040e01591388203102c203885281cb121c1ef80e481f30b440fd40e984c20df2071c041019f00d41c4409b86fe444a027c33b009e010c6a6829702d9013e33e824b04f9010e459886f067e22f2017c021000200bc1ac8098805f17b400090628047202c0eb8b1a802b0f741c0400b80262a72000c1b3000213cc085876d0002008c24584f30c2e181c00a800b0042048c7038bd703a5005601180010c2e13cc067800b0042181c33e4001819e002c01082b30016008c0108001002a3d0c00f9070802b010c0d9800b0046008400a8f55216619ac0ab835b031a1a5400f8da111a2086414182ef0d8d005601185ed00161b5c3088015014e072c59340018016008c0098ea5000200bc859853b0a66164c4d88f54805f010c027800b0272000401780230b6204ba017c001008606cc02780cf0016008c09c86970d2605ec04d80e3005e20a204dc301030e026c0f140e391da0dc4017c10902660402000c0011d4a010c00580230042048c35c86c30baa00bc724801f1c5a038c2d08f1a805f03a40c580230bce000402181b3001600841e3819f005e0522074c17b0316008c00080430366033c005810904720c5c73183c70152405a000cea5008606cc02780cf0016008c000810301f2042418b811b01d21a5c349817b02020bcc0fe4101938e0402074c0e9108e23c2084c65106aa026a081c0230bd6002c009854b21663c4429d85330b263d54220862d136103e6021804f019e002c07c80a310520dc447840f98002010c0d980cf1be2388c8b386b90d8603e40ad400180163a946fb80430366013c06780230a120eac0008103014600546f891671eaa1b0c01a90b314d5040e62c8c631052062c478894d18ca0dc424e854b18bd000601186570756002c7528df7008606cc02780cf00460c5c7aa811b216600040d28103047207f2081c1010f7200d4142812f1d1900060b387fd189203a40004043825a042408181b3101a20da017c0351eb500064238043005e2dac63a8cad189e000460b402f908e05e40178a9316c6) (ReplayFast.packedGroup 6 0x847ff401180220074127c0210129091e0108bb2846b29e48a58a1c843b124c49d41ed86b23cea0ebc36f1d51074635486b10ba1072e0fb8f6a83930dbc84a41bd915228b2061c0c30cd60d3a0dcc679043906ae0598eac8333069479941978042072a0cac195146e28e20cac38f073633620c8c85d01d1040608083f682f300d41bf8396820307440bc409789ae065a025c16703ad008e0108a5f06fe00d404b8a5f0046012c0a381908097297c023804b00421dc414340238042297c01a837f012a00040b3812906f6004c012814700a2034c1c581011636008c13d85d71b9e27c416682c88047202c2aa8b1b05a2008a0c8c02114be00d41bf8095008e01243fe804b06f608ec7ac80511cba20bc074418d86de3c020c4c5c300c6243a096cf5f049a04b20c3c9a3037105ae0f6800d1ccd03fe65f80ff0f21057e163824705a6093a081c103129505767ce88a482b306b40de41378eee34e46a983b51a85024e0498001018103f61b781b30319030646784d301822322078c021105d030602880938126005461d887109be2362049c015092621e200ac01501e2232200ac01509b6124c461401581e221d424b88cd01fa21c4261887301e221d425c802110d617fc0b5848d0db63c1c334813720a203040ae809310c2005441141378db600843ff8c411ca204ae8c18e3c81fb03c4249887481e3135443740bf860202ee1b78f70811732e40c48ad080f3008409b812b1ec501160288941008a00840678078808b000403c81470176014407e88c900f201940098f85006a30541b7808911ba022c078899702b2265405f895f10ee06540f1896d05820d5c19a894b1d16011205fce7b1d8e388c8f7820d0932119434540bb80a203f4464807900ca004c7c28035182a0dbc04488dd011603c40ac8f19000a119430e408b80a2265c03c80fd1192004c01a808911ba0d340328f85182a05644ca836f053a03bc05d830f030e0a944b689e9017e057c8c8901b01162fec258415f9f5e12dc0c58e7f03ba0efa05fc661131a2e3c3e58e3e817701e402880fd119200840098035011223741a6809f10a6102c02d8159132a257c43b86271bc61f143dd86f30e6602ec0c882e480f3014407e88c902b226541b781b3002620e44af8627017e01e40af890d012209e413b8f6f00020c044cb8941032a378c4b687bb02ae1ccc0c68e7f07fa0a7411e81eb0545057e000805102be2504028848b130e265c05f8159132a06cc07e88c906de20e44af8627060a378c4cb834b132a0c1412287bb0f7a1ccc3918fbb04de07ac0e7823c82bf014405f8245036603f4464836f107205644a08995132e25fc4af85370f7a1c8c4a0834b0b4609c205fc05102b226540d980fd11920dbc41c895f0c4e02fc0d288df060225040af8f43132e378c3dd87bd0e661e8c0cc890d0356122c4bf81c9132e263411a865f12b106ae028815f1e86265c07e88c906de02fc46f8941036620e40d2830102b226544af86271bc61eec3998199121a1ef43d189871ed20a744188b470cba2e3c4ac41999e8601444af836f03660d5c0c6833120b60a7427a8f69035502fe010805110a6102c0d980fd11920dbc41c8159132a25040af8f4302ae198c4cb81170a9e24341a580bf04060cc20afc05102b226540d980fd11920dbc41c895f128225b40ca819881fb01440ac899501fa0c244a040fd840a057c0848051121a0084429805d01fa051c4a08e85236903f6102837b01f9057e010805110a6102c0af82050042014413285b1012205644ca88530982161c02e8a8284cb057c102805102b22654010885307fe161c02e836900a2056400080130112024446e836f036605241808995062e3c6432487c50e9a0e841bc8fa901663d9c769415f80a200844298993179210440b24159804201444298eb31326105c0ac88c9179205920acc15f06de0c540aa8159000209920acc159014e0dbc0d9805104e60cec4f484eb031909ce0af87ef00a225fc010885308160ddc1398d3a82bf1254028897f03160084429800102be102c1bb8d8104e73acc2d041ab8916261a0ccc001132d02fe0d585a300c61b2c33c836700a206cc1b787c7128202fc34687d10faa1f4c3df86f30e4a02f4521805b119220e47c18cdf12bd02fe33c836700a225043e3836106de018c36584b9171e057c2458fc7130e10bc31280bf0e4e1f14139864708ca03e205fc77d0de611dc0cc8191017d06ae01081aa8527027c2b8429196e208ac10f89f8850b251488a899c85070b6c55f428185562c82030c06119960b6c002406185820182130c2f71d41021e30e8055010e359212ac1b110ad04be02885a0803f00f4020812f003e2af45354075808200f404b807500263b446d28c15157a00040318ab11d6642a412a8ead1a0e062c7ca834519f109561f08f2a825f01046d285d703de1aec762846f025d08660068aa8838b00340e2414180420502081c219099900562b98014806700cc0814187861e061a0e3c1c70949094656e8f2c849f0af416a8a9484930b74699424785f2001415d82c683f7124c24b861c83d307a459b8b15089a2cca0f4d16508b635b2066c4570199065e2018785032e394c3c541e78042476a0dcc8a30372227a0e4d05b168e062c21141c186921baa0dec59d0649026e010809a82fb0b541698aa682eb)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c11f8a5e81170edc127406d9c8e2d9a019c5fd079d00561028b57002a3a0401981410216176c13d86370a3e208c16e88b28067176c13d81410066034c00a820500da0f044f98e3d053500ce0a08fb50066005425c81f10bba146c2da91cd1d6609ac46680cf119100ce2ed827b0066050409340338bb609ec0858141002a3a040198e33044a022a019c141006608940f880d5000e034a06ac5dd1f6900ce50085db04b228c44e68a2316b628cc01983c107761c240058a270ede146c2da80d5239a28ac27c80db0865033e25f84ff119e21bc12988bc813338f411f40158bb609ec08580cf0132005480686591d6600441b190b105be45d429d866902e2391475a8b0b0686040200ac099019e042c0a085db04f60814008856706c60c5c8e6801501a601b41e281bc802b04b436d8d71116600542d08b28825b42c434e82e51c4239e204cc0cf021605042ed827b040a00441ac8099025a0a7c2468fc308862c2c0c381bd11850a7e0ae81bd1186235c5378a8b07363642096c14502660e7c24b848f0ca619647598fc3083a44c467b80e88027004c096426f80260a7a0a8c01302a10086010826e84ab008412a40bf802602fa113c021044d042e010810a809f008402742f780263e120b6c01302d90bd601083128177004c05d41c38042070a0dbc013036d0bce0098f6e85e3004c1d642ef80261342176c0210ed50b9e01084ce85cb004c79c42df80263d12162c021117d0ace0108ede855b008488942a58042219a150c0210b910a4e010898a84db0084792426180263b8a12fc0211de9096e01085a684a3008441e422980422f22106c0211e01081e0098c14840b00848c141df804241520dac0131735068e00988e28337008441d4025802600920ccc02110550656010884883230084426418f804221520c4c02110850596010882482c30084413412b8042213a094c02110a5047e010885681e3008421440c98042216204cc0210132267c08580cf06b2050413d8493019206f41288670819311cc07888b301821e9c19482d3023e0322067c021028202647ff8657019e0d6430e8bd908ca122c2498fc71ae60e1c16940cf8042195c8c180cf0c3a3d540a28e3d0042473472882070255033e010901d20e2033c09483628287147c31b82c5019504ae0108190825300848e6899f0926122c28384290045033e010812a812b330c15282b28103008401a837f012a00340288080816b062402640398042033c05a80210072400c088c02304ee2d5a05ac0b501cf051c02040398042033c010837f016a051c09e803904f6055404a40b5841a02d2035c2df00d6055402fc02100bd038e779823a81bf013489e8a5d01be2964528838d0776294c2ee8a5481bf29441e28a5c8197065466a8cd1072a28d2056c05106cd027e249809d80420206432816480df34d40c48d3280cb062c04d404d80ca01346a040659ace35641e08d40809b359c00383c51ac21774024c1a30d59010604e80410026175c0bc819b1ea2011c854803100d6019400684f902c202b40128081108900c61a385d6801b175c00680e30112032c0378030801b06cc006815716b2151a006c54902f2011c2d782e50082097c0d9836f0002151c0068049009a2d641308199055a14cc80480e71dda057c459409d80d6175c020813102863b7c018c13102f2011c1a6803107b6341a037c04102f2011c2d78c1f22263b143648f511f9a175c1f88129006a0b94009805b097206d40d188dd02a20d3404f806f08d602741df8f3701be2e040f182db0451037e0ef818f10ed02764a08293107501be7a687db0931011e1ff85d680630b940bc80410026016c01a8129019e044402385d707fe066c1a390a91ea20fbc01888af02aa027c13d82050932027480f81df082a3e0a023c03522be01bc136804701bd0446020803504b6457c037854904da011c1ff819b02220a840cc425b8bae0ffc1ed813106990816020819b07fe307c01a8e270896004c0188547004a081423f825b12550b967988179808205e2136c03522be008a038c50304da1c3c296807082d708c40b542e19eca3b8204ec48b01390b4e1e983d507363782167c20d1f110b2627e8d2e825b076c0ee81f302590a6677f824b034a06a45ab8efc84e700843fe8098818b0314047426d84da1a04139429186c6127c04742299a6a34441dd8d2282e70d3c0ab834481b316744ce40d385223eca052c0d91221012e5428fd314ad00fe543814711a500de01d86ce8057175c6c180230592002c6c285c70aa200fc01b806904ee092c13c8ba31a7600ac8c580d3040a04ec5878d4d05ae012a015c2c900d209dc5d18d830016171c01b82051b0a1544531802b02e501a65ab8022806f008c0058037119608ac531403f80160b242e38d0900d209ec69d803f128501a60058d831a1208a42e38ba300d22c3c407870d0e560a62034cba30016360c6848229014a0b4c15c8d8719a617b403485c71b52232a052c0a5048e002a0c6c021031900fe16782cd1b0e00fc58742d986de192a164cd850016360c2eb8188858f1c0c7bd8e74840f109c10342b38c9a2e32152c2d105722b92151c24b168d076653482ab000a0b6c56d403380660762150c5990d1d0a7e5dd89b084e715743e44271800213da137c85d1ca203a2132cdf3150906462148190803b) (ReplayFast.packedGroup 6 0x66c4a080fd127a123c4a2858101e609b416285190f121d94076893901e21c0c1d2810481fb066c4a089430a2a03b449c40fb81f624e44a182c51282061c4a286ab06f203b207dc94101e609b416285190f1e1bc4614819a81e71b4c0c3894481cb3a7c125807701c309f4061c03d049d02d60d980511ef902960528046815b112c0dc40a986de042a00cc0190389029e0c381e6814b05e414740878352039203fc36f05e501be000804b8096051c03a805100de16840158329078a06fc132406f80a244c2025c07500a201bc15080870096091a037c07f16e6051c03a836f014a01bc05140a580fe2dcc03a805106de062c898884080df051c52f914300de09d45ab40a390b602e416d913a810f002c03fc075025d012e03a85b5005604cc0c581b3073e0c5473f814706de002c037804b02222102025c3771cfe251c49d804b09d2122c1c791c31c0e0cf46d1407580aa062c099807500a2011c02a87fd07be175a03cc04d0736037a03ac055239a051c1b78b73056e02dc4a34055804203f48e6815300ea01540488ed280eb3acc18b802101fa054c8e6805100aa02442eb8e2b042d015602a833b02e603f202ac021028e01346ba803180c604240f78031062a01bc0298f5100ea015403f80790bb603f400f8173047a021c24588ed1de63fba03cc03106de01e203fc031027e176c018813300aa01d4018810900de07bc7a8830f16e60424031801f04e602a411e827f0406084203ac021006101be018805500c603cc028887d15b204fc24684931c0e286c0ef4055828e00c601881ef021202ac0fb805503ea01fc7ec84970b42008a02ac03103de3f64031890f061601541a7841d0b810156018830b03de3f6456c8063121e029c028888b0b421702018c0550212072402a806302120b8479591cd069e0d9c0378031170101be03a810880ab018c48780a300aa000417a806e8147028c02a80fb15b20004031890f0212124c36d81df0bfe02ac2c081f3009a3cac0618d33014a1082051c05501f62b640008063121e04241af866b0146124c36d81df084217fc055858103e63cac69980a5891a09a2051c05500c6000417a890f00df038403180a501f601bc760819e80df042403180ab0b0207cc79589c280ab2b64031890f00aa03ec037805112121604026406f80aa028c07d85fd0212018c07080ad06de06cc0aa8e7f077e01bc01c813a815b028c031887d12120bd405a863480ab02b407080a309a6018c48786d506760424055810d03d607cc288878d0f161cd43d181e111fe07a402a848b124618a408a8fbb057a0b8a0f4c33b12521a320f0c6d50a221e343df85fd0b020784357864283c338a41e841c9801a01d603a82428313179c255417b86ee00aa09dc8391e55032e80c81750c6e032c0f482bb1fc903fe1de8b0281630f7c05840c581fe06bc01d81c8815708ec01c8240806f04240c18245049600dc0bd80c5006e04240c1827704f2092c05581e103e204ec0c441f18212060c125886d006e232c13b8279168a170c0264037830604241258037018b0044838403783060914084824b0bae0fc4190852f04ee09e42d887cf0156061c0f0831705d63e3c7b580370536031423988c283c30efc51d803b04321b3a0c1cb5d030506ae54882a703c2084a055c0ab0212093472381839c7a2d5c0c1418985260d8c0a141879d66062475981868313123c703841d1eed061e24b848f1c0e060e0788022828704b40a1417b84b60c820b8c8b1117221ac14a88b482db04ac14b89888287232c02685c31c0504b606f822b009903b62d08f7681d3391472f853b0a663d543c182ef04dd036e2ed8021038503062d09131013300ac034c105073608d2019c2bf15b5008603480510042011c034817b0355008607680690316060c019810904f202440448e3d0042026436f884b01b500fe1148992804300cc07680690212091c13c8e3d000238bc0c5836f00a2212c0788021165200fc060402181da00cc08482791c7a01a402880f100020082019c0690066000407480510dc503a632c8033862a00ca06dc0e90046397c2ca816d1fbd00ce096827900660264034812d0316060c2938069000209e4010c18b201238f4010403380d204b41ab818b030600cc06d8527061e0abc59385430b76008206dc5a100a201a2019c0db00d204b413d82790002062c1b7818307f600cc0288b66806727ec29382a513520f0c01940db80d204b4044827902f6062c71e8251047e231c0748e511d923f7c29d859103e611f406d412d81da01a402880f281db03b4034817b0bae0c040288835073a011a076c06901a7014404e406981a64734102809900d1035620584090311034e0458035002a042c2ed827b040a034c06a80ed047a014c7798a5f0e5e16d41e282d281db0044076823d00a642947798143025903b611e80531de603b40964141847e25d4015412d9c7a094411f802a81b70ea47d88e5081ab034c0458035002a176c13d820506c603545ce823d168e35cc3fd82d281ab0d8c0458035002a176c13d82050022035427c823d207e3b642a18e3d1b3d03561b1832701a6022c01a80150bb609ec102823d0ff63b644018d7305a5034e00a85db061e0d8c06990a91f9a16c414c40d38022081400a848d23e60d8c1878e3d109603c401080e90a86397c1588b46819f)) (q (ReplayFast.packedGroup 6 0x9ec014828b0d761b0487883370522127c026804100b2004a020cd5d201633ea01dc187000200a401c804b0169009e13b8e3d004d004e0228013008209ec352827700522c2c07f85a90be60a1401d801a8027010413d86a5008e004c80c858f1309011e00382771c7a26040ee827b005208c410482570512205c15481a51ee61b0402691b1096a170c3438d62808b09ec352802922a602144c2404184f61a9413b80290072010425d8315091e346a020c27b04ee041c0038e3d050e08fc1674027800e25d200fc0070b69005e00b81f9196d005e0a38080802b03e40be8bd2801b40e429980170761001e0038015006a005c127801500ea003200ac053003e05140998041056600f400380151d6604fc01391cd008e122c09a852f11ce097c2c3805d13ee0112023c15d09fa12641698d3f08f62c2c7f1404180ea007a01dc5ff05560012013d1cd1d66187400f800704c62dcc249848b08ca015401380150269009e297849f018e06f47e38f9e803f3acc00f80270e7e099c3004027804e007c24580310fbd009e2eb873f003e122c24982d91de6011c71588df1f6a307c1f780f31dfe0a2c13c802701223cb48e6800701260b4c6898048803f16c486b818d239a187400f800711be391c74c8ac101c9007e8e6861d003e001c2d890d7021247342eb835107e2009c4da820101e600ec04884fd02b6237c77f8170804f001c2d890d7021200f4043401f8b62435c00f80c3003e03b400385b1239a0d4440a841f11ae0b2200fc0070b62435c084809100fd001e0038027001a01c2003c007008209ec00f4041804e01041214007804e001c121803500bd001e01c803d003e09dc00391cd2152093c03b8053066e057427e849f1a7d009e013803d00ea022a013c075000e4734013805309f9009e2eb8007004e02a401091cd00a6011c0ae82d307ae02bc0724007800e00a44168383000d015e1b982d11069001e0738006804f01d406d4007a39a175c0138057000e00847da8e8d0bba146c03a8a7c800f009c02b8075004e015c01091cd000e07e40338dd91d1a05a4342889880e3090c05d801e80af090c00f80bb0486007c13d803d04ee4734854824f021601dc19b849f18e1009e2d88053239a015c05280bd183e009c16980750042093c01e8fef0ce1009e01086ad0e5e16f422591cd16e6208c05b8075049e009c01e80710a3d02f60528075215247342eb80530b62175402b80a500620f5c05e803d04ce08f205ec021049e01dc5fa849f1c062a046a740a580ae090c1108e3c810f02fc127405780a6011a016c1bb0179001e2eb8057005a0c040378315061e001c8e680211e8e01341a880c704be239c5d0820a80af015c0a3802c80af015c39785d707ae083c02386e101b9015e3978dbb005a364c1dc80210bae375c07b866f13ea006a016c041048203f46988a8d239a364c397802d014a015c2bd83870f5e2fb42eb91770902021c6e991c51b760ee46eb87fd01ee19bc27c8ddb167a126c16a80cc81fb01041208007021a180407e824303b602fc085410da38a175a085c07b049d03f600f85db001a090a04dc01700a20ab203ec0ed01fa316c04d83af1a1a2e1c10f8d0f0b86026c2eb88cb0056008c1f180e300fa1204898855f06d5026e5c38d0d1a1e170c085809b028205e41ff409b9f46018c686821f027a078c881870b0dca0f5c1ed8d050ad6162431e809b026200341a685848217341c2da800d013503f601c80ec81f70b740f140ed81da2932079c07f049d03b60768a4107760f045228a47238a1802076c73f14820f141e08a490b6a291a05ec11b05b2052200dc0451276066c0728943003610141e6823f02f501162498044803703944a1819b0822006c072849701f5011607280fa803724e4072801b127a123407d401b816616ec072801b15b2091c0768eff17f6072c05e401b88ea14fc07285a1008a006c43f40bd926e011443f80e51286066c0ac80bd128e19a436d86c7091a062431d40e580a603cc43f8941239a251c136819b012e23b408585d6817b250c07280bd030e25142c08e3d0106001a00dc49312760ddc00d802a81cb066c43f89430822039456c8187128a16042e687ad0ec60f2c10e40e5928603947ee80bc81cb066c43f81ad0dea22ca022c0450a1e03ca05ec19b127e250c49c83f90eca1e2485789410ece1e043af8e55074e104405e8947024621fc2ed81ad0992053c0b784c50676039205ec59d098e0f22050c07b2385006e07e85a101fa250c0b385db033606b400d894702b224dc0508f5d127102860508192803703f41f8819b021a02f437786f30efe1eb400d410d80b612343ef401b9286061c4a2858107e217340e8801b127e132428083a5000d006e24984e31276136c00d40fd82ce176c02980fc8217168407ece2b02ce004400e8623007a435c10682ad12820fc48e68947052a24dc1258eff04fa06840d48021029103ce1b781b3058a25040cd826d01e601bc28c80fd0f1a016c02e87790292459c4598113023a046408b892f127a18a423c838f05ee00ac2d0801f048503f6037894101e609b4162819b01f6003428c878f0de202f405d803081f70274076c943128203cc13682c50336091c56c851901f61e343c4805b0f7e1d94076837916ae42dc49c8bfb125e061c4a285810fe20c042ec40ed9286) (ReplayFast.packedGroup 6 0x1da01dc2d1011d005600a8b8d01f634d2016c00d03f500ae0af801a801f092c007401980163dda008c9dd14ce117c547400d8022146c01587ff00561b6c01d802d030e124c09181c70032020c0e1800d0201006601586db1e7e0494008848d034e006201dc02d00223f7400c402d8246176a015c021024601ec008801905b21b6c24681bb092e124c0168ebd11be00ac349802f10023efc01d83d900da341a01dc6db091a00b424b849305f500ae16c802d0db6123424b8493095600ac10d802d0db6123424b836480571a743a88b0a8023124c16c801100fe048c1bb8069005602e4205807101ea00ea034c377081200aa008c49700fe1b6c0918f0709c600446ef85db000a0184204808100d2210434f89450cce160472281048103176c00280210d36031449d406980c2102401580e900d101fe091807b837604c41cf82ac802f01ec4ce811f0072005c4ca841900fe225c04b891109ae0a544b8824b1c7a25dc31982c680ff01ec4ce8017132a047c01c841901b2134c03f84e90016371203fc039002e047c03d899d132a0954726878b0f461d7c2698419130602044bb8085074a37f403f8910810b002c1f540818072005c08f807b133a265412a8e4d0f1e1ea43c587a301b21b542e78c4b00ff43644b882850a5501ee00b8995023e00e400d8001112e135403d81631d3e0704488407b80721b5408f89710f4a1f9200bc01712e200e408f8051112e05644ce84e30db6006c3d28493130603d416c808f040a310471e831e802f058c33a807b133a005c0238c4b1f220a8c86c807f096a108c0f981d280ff225c00d84e1130603d4056801120fd005e00b807b89c607b40318910802f00e406c801680ef2a9416a8bd080eb160c18e406384b2065c031804080e70aec16682d116c600bc5af401d87d6007c01186950d3601cc273818700f609743f0817f1c9200743fa407381061a6c0c380731eaa13cc03a818700e63d5427985da80e701cc03b861704e101de039801f0d221a54138860f04c235fc178407580f60382039c4e309da03a2003c00702d901c600380d480db001c0654061800e260202fc00711950166003912680ab001c0ea4053800e107201fc007007d013e00382e68097001c2c24049800e0d0a023c007014d01160039004807b001c0c7403b800e058201cc007133100a60038992804b001c4c44019800e08fa009c0071335003e002827c801b001c0278142800b00140008011000a004c13b803d14d606d48784005800a00f413d800d001e0fc409b810b003200e405d401987e208dc89d400f801e1254009400f801a0014009827b001e0c3c01c848b1a35003e002801304ee00f413d800f046200643f780112055006600780190009003e003800f001a004c13b827b00520094022859d02ea00ea022cd5b0072237c249806c804b001c007800d002600f413d804502ea16746ad87ef04f600f4009800d04ee042c1fa84e11c7a0ffa007c00d002600f413d8025001e407c022ccf9067213a4085400f804a0014009803d04f608c43f7800e804b0014022823100490116006827b203e00ee0508cf8804b0034002827b004a006611b8018804b085480f8cf88033004c13b8e3d0926001c42580f11cbe0262006c007001a0224002801304ee00f413d803b1c7a00640db8025040e27a442580f1008e04e40248045003501264bc8007133603244c883a7058d011e274843709610116003896f09a60d042ce8967032a371416384e9074e25aa01dc00d002609dc13d802920b6055c087803b09de3f5201dc039000e0302006c03d04f6093c3a3849e8017001c2d040058016098c0098277007a09ec0148005008a00342398029007238f414d80a2801b03bc3e78e3b20561ee43a381aa800b001c01d8277001638f4131827b0052091c003800505f207640818061058235ac2e183bb11963554006812c8077002c01d8045800e091a01dc0070016029c2fe82ec801700ec00b801304ee00f413d8029008a2b140bb83c50782002c567404584c600ec00b801304ee09ec0238045191a00f41dd83c1193a002e025800a808b00f401d8045009209ec13b8013008e014c044807b008e015427c851b1c6101560038c13190201cc00b858d0936138482d8e3101e20f34174875b0f2e38943e78c848093001c01d8013008e012401e80130076011c00b83c10016014c04480d680a7001c12784ef0139012e03d84a702163e5427481852382391407587fd0a86068c15a404989c20272023c039002e011c1e284dc808f321c5118c890126000c116816b18b50116003801704f631b41e0800b0b6a079400b403b84c609ec014803b16420a0414180048077001c014827b04ee098c0908013092a33fa013c007013d004e13b803d0052004c0138705000e0004705917d0bd638f401d8a9e804f001c13b803d0022009c71e902b007708cc067402784c6004e0148013008a06ec01391530fba034428e848d030200e41c9402784f600ec0098277007a011c013810b0201009e01e8026808f011413d803b002600f4046810b1c2e31c2022c0130083001c04e403b800e004c0694027821613ec6dc8c708027004c01d8029000e029c1a182470bfe0be407a886f000e225414b8164802700ec01e80130462003e007824e802700e40c380291d7a237c01d802704ee))) (q (q (ReplayFast.packedGroup 5 0x9c30e4007800e049a012c00715410086003851e8033001c28b4017800e3a4a009c007125500460038bc4801f001c549400996c2001e16c8011039e001c0048f2d00be006c00780170026170c04a4017801e00a2008c1cf0012090c003c01b000e008400781cf027e2402003c0210152006c00780070736003c00480df05ae0afc4e7400f8002004400b8019039e00246188fe9001e04fc00d80310049006600882d90032006a012c0091d1a0b5c03340198012073c0ff80790295005e00882d90012006c00b80ed03c60b5c67a839b0099004616c80210022006c2f6802f0012073c1218f2d005a08e40eb803700ce0b448a64011804200440e78019003e006c07c801503c60f146ea4019802200240e7801b033a0e640d740118036073c07c80fb1759002616c81470036002400b81cf03c60b5c50b8b8119f6007c0354009828e0b64004801b039e025401980130b8600440e7801b06ee006401240118036016c111807c80130b6401c802f001200c413c80110c3a124c0c14011807217b418881cf0022014c0114009806a073c01d800901c61234020403b80ae006a01cc01b00b6073c07c801503c601f41e282dd00ca34ba019c01b0053073c41482b905a22afa003c1cf000d00960fe800b1011005e165803a8027073c1618cc08023123c7ac80b120bd001e00382d711f1001e019808e800701a45c5824903c500060c380110002004c00d80170612001c01f8029082e017400181eb045e362438c400780260044003841900b1001e00981b10036000400b8309009627040128297000e3a24245878d11ea0182012c0110081005e00980110002011c4ca8039002e263c02e84bd1c11004e08f804b003600041848011002601bc027401380020c2401e80110252104c1138165039a270475f812b09160122008c001001a004c008805109260174064819102ca125c08f801b005a0c2407a8075027e02b2008c49701360b64025800d00a2124c012861d002100960258013001a06444478985082e2a0c28d84df1511004e24b800d0026124c0308043007a000402e803900961b2c2fd83a30eaa1f0c7e7848d0049010e205803c8033124c030400380060006036863d0332017c025841700e2233c00688c91d121e343c480630f7e1d044538019118a0004437807718860c8c3578301060e388c14e8043009a05341ac88bc80870cec007804280ef006c03685ff1186006424588c48033017c03888cf001a23240cc8515118216ec0598475051a3bcc00c407180e2066402f841700da18f402580930b3a2412038c19900be105c036863d009616740058dc880db061c466406981f2) (ReplayFast.packedGroup 2 0xe00080310081000600082d9000a001c00181470031001e05580070006005c0c3802301c62de43d7848b00c20094008801d0c39000e001823d0042007c8e280128007051c121801b000e0dfc02281510012005401580ef004a11cc03085c300050026016800a800f001c0a3801b001e2b040048073030e)) (q (ReplayFast.packedGroup 1 0xc028800d00020014026801b00060144006800500020b6403184970926023c00380f50011000600083668013000402a4007800221f2002c0011211) (ReplayFast.packedGroup 0 0x36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26679 : (runProg 6 (evenMask 217) (s26679,get4 s26679 0) p26679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h70 h76 h87 h88 h90 h96 h98 h100 h102 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s26679 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4472 u32 32) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z962 87),Z6767,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2038,(R Z7381 u118 118),Z2038,Z2038⟩,Z2984⟩,⟨⟨(R u65 Z238 65),(R Z5108 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u87 Z1168 87),Z6865,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u108 Z2223 108),(R (R Z7523 u88 88) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3195⟩,⟨⟨(R Z485 u12 12),(R (R Z5352 u32 32) u96 96),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1394,Z7122,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7641 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3452⟩,⟨⟨Z710,(R (R Z5735 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1812 u100 100),(R Z7225 u118 118),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u36 Z2664 36),(R Z7750 u98 98),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4638,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R Z6795 u88 88),Z984,Z984⟩,⟨Z2076,Z7422,Z2076,Z2076⟩,(R Z3016 u90 90)⟩,⟨⟨(R u15 Z309 15),Z5183,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,Z7047,Z1259,Z1259⟩,⟨Z2326,(R Z7548 u88 88),Z2326,Z2326⟩,Z3226⟩,⟨⟨(R u79 Z551 79),Z5402,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z7145,Z1471,Z1471⟩,⟨Z2494,(R Z7665 u118 118),Z2494,Z2494⟩,Z3524⟩,⟨⟨(R u79 Z744 79),Z5820,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R Z7249 u98 98),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u38 Z2769 38),(R Z7779 u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3817⟩⟩,⟨⟨⟨Z88,(R Z4822 u90 90),Z88,Z88⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z6819 u98 98),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2130,(R Z7472 u118 118),Z2130,Z2130⟩,Z3086⟩,⟨⟨(R Z379 u6 6),(R (R Z5260 u32 32) u96 96),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1294,(R Z7083 u88 88),Z1294,Z1294⟩,⟨Z2352,(R Z7575 u116 116),Z2352,Z2352⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z608 76),(R (R (R Z5538 u32 32) u90 90) u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1507,(R Z7172 u118 118),Z1507,Z1507⟩,⟨(R u113 Z2533 113),(R (R Z7694 u98 98) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6620 u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1936 38),(R Z7276 u118 118),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2871,(R Z7820 u116 116),Z2871,Z2871⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4885,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1081,(R Z6840 u98 98),Z1081,Z1081⟩,⟨(R Z2157 u44 44),(R Z7505 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z437 65),Z5309,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,Z7103,Z1343,Z1343⟩,⟨Z2375,Z7611,Z2375,Z2375⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5605 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z7203 u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2550 49),(R Z7727 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3675⟩,⟨⟨Z909,Z6747,Z909,Z909⟩,⟨Z2013,(R Z7314 u88 88),Z2013,Z2013⟩,(R u49 Z2920 49),(R (R Z4008 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4532 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,Z6773,Z972,Z972⟩,⟨(R u38 (R u36 Z2042 36) 38),(R (R Z7395 u116 116) u118 118),(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,Z2990⟩,⟨⟨(R u70 Z281 70),(R (R Z5116 u32 32) u96 96),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z6878 u116 116),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u108 Z2271 108),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3200⟩,⟨⟨(R u76 Z496 76),(R (R Z5367 u32 32) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1409,Z7127,Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7645 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3488⟩,⟨⟨(R u70 Z715 70),(R (R Z5740 u32 32) u96 96),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1817,Z7231,Z1817,Z1817⟩,⟨Z2669,(R Z7755 u98 98),Z2669,Z2669⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4770 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z988,(R Z6799 u88 88),Z988,Z988⟩,⟨(R Z2080 u102 102),Z7437,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z335 79),Z5200,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1277,Z7052,Z1277,Z1277⟩,⟨Z2330,(R Z7553 u88 88),Z2330,Z2330⟩,(R u63 Z3232 63)⟩,⟨⟨(R u76 Z593 76),Z5415,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1481,Z7154,Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R Z7671 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3546⟩,⟨⟨(R u79 Z751 79),Z5869,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R (R Z7254 u98 98) u116 116),Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z7792 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4838 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1048,Z6825,Z1048,Z1048⟩,⟨Z2135,(R Z7490 u88 88),Z2135,Z2135⟩,(R Z3095 u44 44)⟩,⟨⟨(R u70 Z390 70),(R (R Z5264 u32 32) u96 96),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1298,(R Z7087 u88 88),Z1298,Z1298⟩,⟨(R u38 Z2357 38),Z7581,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3264⟩,⟨⟨(R u76 Z612 76),(R Z5562 u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1517,(R Z7178 u98 98),Z1517,Z1517⟩,⟨(R u113 Z2538 113),(R Z7702 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3598⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6731,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 (R Z1948 u6 6) 38),(R Z7287 u116 116),(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨Z2878,(R (R Z7830 u116 116) u118 118),Z2878,Z2878⟩,Z3868⟩⟩,⟨⟨⟨Z179,Z4902,Z179,Z179⟩,⟨Z1089,(R (R Z6846 u98 98) u118 118),Z1089,Z1089⟩,⟨Z2168,(R (R Z7510 u88 88) u118 118),Z2168,Z2168⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z447 65),(R Z5327 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1367,Z7107,Z1367,Z1367⟩,⟨Z2381,Z7622,Z2381,Z2381⟩,Z3328⟩,⟨⟨Z690,(R (R Z5656 u32 32) u96 96),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7208 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,(R Z7731 u116 116),Z2594,Z2594⟩,Z3683⟩,⟨⟨(R Z915 u90 90),Z6751,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2025,(R Z7330 u118 118),Z2025,Z2025⟩,(R u113 Z2943 113),(R (R Z4148 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4542 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,Z6778,Z976,Z976⟩,⟨(R u38 Z2046 38),(R Z7400 u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z3002⟩,⟨⟨(R u70 Z290 70),(R (R Z5142 u32 32) u96 96),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1194,(R Z6883 u118 118),Z1194,Z1194⟩,⟨(R u108 Z2280 108),(R (R Z7536 u88 88) u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3209⟩,⟨⟨(R Z510 u90 90),(R (R Z5371 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1429,(R Z7131 u98 98),Z1429,Z1429⟩,⟨(R Z2475 u44 44),(R Z7651 u98 98),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3495⟩,⟨⟨(R u15 Z727 15),(R (R Z5746 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1824 36),(R Z7238 u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2738 113),(R Z7765 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4781,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,(R (R Z6804 u88 88) u118 118),Z998,Z998⟩,⟨Z2084,(R Z7444 u98 98),Z2084,Z2084⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z344 79),(R Z5223 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),Z7062,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,(R (R Z7561 u88 88) u116 116),Z2343,Z2343⟩,(R u63 Z3238 63)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5514 u90 90),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R Z1494 u95 95),Z7159,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2525 113),(R (R Z7685 u116 116) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3560⟩,⟨⟨(R u15 Z767 15),Z6204,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),(R Z7262 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7800 u116 116),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4854 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1057,(R Z6829 u98 98),Z1057,Z1057⟩,⟨Z2143,(R Z7497 u88 88),Z2143,Z2143⟩,Z3101⟩,⟨⟨(R Z404 u88 88),Z5288,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1302,(R (R Z7092 u88 88) u116 116),Z1302,Z1302⟩,⟨Z2361,(R Z7588 u98 98),Z2361,Z2361⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z634 15),(R Z5569 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1522 u32 32),(R Z7188 u88 88),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2542 49),(R Z7709 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3652⟩,⟨⟨Z875,Z6736,Z875,Z875⟩,⟨Z1999,(R Z7291 u116 116),Z1999,Z1999⟩,⟨Z2884,Z7839,Z2884,Z2884⟩,Z3876⟩⟩,⟨⟨⟨Z194,Z5066,Z194,Z194⟩,⟨(R Z1100 u6 6),Z6852,(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨Z2181,(R Z7514 u88 88),Z2181,Z2181⟩,(R u127 Z3164 127)⟩,⟨⟨Z455,(R Z5333 u90 90),Z455,Z455⟩,⟨Z1375,Z7114,Z1375,Z1375⟩,⟨Z2390,(R Z7631 u116 116),Z2390,Z2390⟩,Z3395⟩,⟨⟨(R Z696 u6 6),(R (R Z5661 u32 32) u96 96),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7213 u88 88) u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z7737 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3704⟩,⟨⟨(R Z940 u23 23),Z6755,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2030,(R Z7350 u116 116),Z2030,Z2030⟩,(R u113 Z2953 113),(R (R Z4212 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4552 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R Z6790 u116 116),Z980,Z980⟩,⟨Z2050,(R Z7407 u88 88),Z2050,Z2050⟩,Z3012⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R (R Z5147 u32 32) u96 96),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨(R (R Z1204 u23 23) u32 32),Z7042,(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7543 u88 88) u116 116),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3219⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5395,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,(R Z7136 u98 98),Z1447,Z1447⟩,⟨(R Z2479 u44 44),(R Z7658 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3514⟩,⟨⟨(R u15 Z735 15),(R (R Z5750 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1831 36),(R Z7245 u116 116),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2745 113),Z7769,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4796,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1017 u88 88),(R Z6815 u116 116),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2121,(R Z7458 u116 116),Z2121,Z2121⟩,(R u127 Z3063 127)⟩,⟨⟨Z370,(R Z5234 u90 90),Z370,Z370⟩,⟨Z1290,(R Z7068 u88 88),Z1290,Z1290⟩,⟨Z2348,(R (R Z7565 u88 88) u116 116),Z2348,Z2348⟩,(R u127 Z3249 127)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z1499 u95 95),(R Z7168 u118 118),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2529 113),(R Z7689 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3581⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z6559 u98 98) u116 116),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u38 Z1929 38),(R Z7269 u116 116),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7813 u118 118),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3854⟩⟩,⟨⟨⟨Z139,(R (R Z4858 u32 32) u96 96),Z139,Z139⟩,⟨Z1076,Z6835,Z1076,Z1076⟩,⟨Z2153,(R Z7501 u88 88),Z2153,Z2153⟩,(R u108 Z3116 108)⟩,⟨⟨(R u1 Z414 1),Z5297,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,Z7096,Z1306,Z1306⟩,⟨(R u38 Z2365 38),(R Z7602 u116 116),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z648 79),(R Z5581 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1535,Z7195,Z1535,Z1535⟩,⟨(R u49 Z2546 49),(R Z7715 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3661⟩,⟨⟨Z889,Z6740,Z889,Z889⟩,⟨Z2006,(R Z7308 u88 88),Z2006,Z2006⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7850 u116 116),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3880⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z5072,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1110 70),Z6856,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R Z2214 u44 44),(R (R Z7519 u88 88) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3177⟩,⟨⟨(R Z481 u12 12),(R Z5337 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1389 u95 95),(R Z7118 u98 98),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2398 u102 102),Z7635,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3415⟩,⟨⟨Z704,(R (R Z5731 u32 32) u96 96),Z704,Z704⟩,⟨Z1765,(R Z7217 u98 98),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R Z7741 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3719⟩,⟨⟨Z951,(R Z6762 u118 118),Z951,Z951⟩,⟨(R u38 Z2034 38),(R (R Z7360 u98 98) u118 118),(R u38 Z2034 38),(R u38 Z2034 38)⟩,Z2965,(R (R (R Z4380 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4524 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,Z6768,Z967,Z967⟩,⟨Z2039,Z7387,Z2039,Z2039⟩,Z2986⟩,⟨⟨(R u65 Z239 65),(R Z5111 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1171 87),(R Z6866 u116 116),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u108 Z2224 108),(R (R Z7524 u88 88) u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3196⟩,⟨⟨(R u76 Z486 76),Z5356,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1396,Z7124,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7642,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3458⟩,⟨⟨(R u70 Z711 70),(R (R Z5736 u32 32) u96 96),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R Z1813 u100 100),Z7226,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2665,(R (R Z7751 u98 98) u116 116),Z2665,Z2665⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4676,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R (R Z6796 u88 88) u98 98),Z985,Z985⟩,⟨(R (R Z2077 u100 100) u102 102),Z7423,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R Z3017 u90 90)⟩,⟨⟨(R u79 Z328 79),Z5186,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,Z7049,Z1260,Z1260⟩,⟨Z2327,(R (R Z7549 u88 88) u116 116),Z2327,Z2327⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z555 79),Z5406,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1473,Z7148,Z1473,Z1473⟩,⟨(R u108 Z2497 108),Z7666,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3528⟩,⟨⟨(R u79 Z747 79),Z5846,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z7250 u98 98),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u38 Z2773 38),(R Z7780 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4823 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z6820,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2131,(R (R Z7486 u116 116) u118 118),Z2131,Z2131⟩,(R Z3092 u44 44)⟩,⟨⟨(R u70 Z380 70),(R (R Z5261 u32 32) u96 96),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1295,(R Z7084 u88 88),Z1295,Z1295⟩,⟨(R u38 Z2353 38),(R Z7576 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R (R Z5539 u32 32) u90 90) u96 96),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1508,(R Z7174 u88 88),Z1508,Z1508⟩,⟨(R u113 Z2534 113),(R (R Z7695 u98 98) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6701 u116 116) u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1938 38),Z7277,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2872,(R Z7827 u116 116),Z2872,Z2872⟩,Z3862⟩⟩,⟨⟨⟨Z173,Z4886,Z173,Z173⟩,⟨Z1083,(R Z6841 u98 98),Z1083,Z1083⟩,⟨(R u108 Z2163 108),(R Z7506 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z440 65),Z5310,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1363,(R Z7104 u116 116),Z1363,Z1363⟩,⟨Z2377,Z7614,Z2377,Z2377⟩,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z660 79),(R (R Z5606 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7204 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2551 49),(R Z7728 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3677⟩,⟨⟨(R Z911 u90 90),Z6748,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z2015,(R (R Z7317 u88 88) u116 116),Z2015,Z2015⟩,(R u49 Z2921 49),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4536 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z6775,Z973,Z973⟩,⟨(R u38 (R u36 Z2043 36) 38),(R Z7396 u116 116),(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,Z2991⟩,⟨⟨(R u70 Z284 70),(R (R Z5127 u32 32) u96 96),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z6880,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R (R Z7529 u88 88) u98 98) u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3201⟩,⟨⟨(R u76 Z498 76),(R (R Z5368 u32 32) u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z7128 u98 98),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7648 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3489⟩,⟨⟨(R u70 Z717 70),(R (R Z5741 u32 32) u96 96),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u36 Z1819 36),(R Z7235 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2706 49),(R (R Z7756 u98 98) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4773 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z6800 u88 88),Z989,Z989⟩,⟨(R Z2081 u100 100),(R Z7441 u116 116),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z5201,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1280,(R Z7054 u88 88),Z1280,Z1280⟩,⟨Z2339,(R (R Z7554 u88 88) u116 116),Z2339,Z2339⟩,(R u63 Z3233 63)⟩,⟨⟨(R u76 Z594 76),Z5416,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1482,(R Z7155 u116 116),Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z7672,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3547⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5870,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1912,(R (R Z7255 u98 98) u118 118),Z1912,Z1912⟩,⟨(R u127 Z2834 127),(R (R Z7794 u116 116) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4851 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1051 87),(R Z6826 u116 116),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2136,(R (R Z7491 u88 88) u98 98),Z2136,Z2136⟩,(R Z3096 u44 44)⟩,⟨⟨(R u70 Z392 70),(R (R Z5265 u32 32) u96 96),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1299,(R Z7088 u88 88),Z1299,Z1299⟩,⟨Z2358,(R Z7585 u116 116),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨Z618,(R Z5563 u90 90),Z618,Z618⟩,⟨Z1518,Z7181,Z1518,Z1518⟩,⟨(R u113 Z2539 113),(R Z7703 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3602⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6732,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 (R Z1950 u6 6) 38),(R Z7288 u118 118),(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z2880,(R Z7831 u116 116),Z2880,Z2880⟩,Z3873⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5059 u90 90),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1091,(R Z6847 u98 98),Z1091,Z1091⟩,⟨(R u108 Z2174 108),(R Z7511 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z449 65),(R Z5328 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R Z7108 u98 98),Z1369,Z1369⟩,⟨Z2384,(R Z7628 u118 118),Z2384,Z2384⟩,Z3335⟩,⟨⟨(R Z693 u6 6),(R (R Z5658 u32 32) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7209 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7732 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3684⟩,⟨⟨Z917,Z6752,Z917,Z917⟩,⟨Z2027,Z7331,Z2027,Z2027⟩,(R u113 Z2946 113),Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4544 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z977,(R Z6779 u88 88),Z977,Z977⟩,⟨(R u36 Z2047 36),(R (R Z7401 u88 88) u98 98),(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3003⟩,⟨⟨(R u70 Z294 70),(R (R Z5144 u32 32) u96 96),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1195,(R Z7039 u88 88),Z1195,Z1195⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z7537 u88 88) u118 118),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3210⟩,⟨⟨Z512,(R (R Z5372 u32 32) u96 96),Z512,Z512⟩,⟨(R u76 Z1430 76),(R Z7133 u98 98),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2476 u44 44),Z7653,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3496⟩,⟨⟨(R u15 Z728 15),(R (R Z5747 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1825 36),Z7240,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2739 113),(R (R (R Z7766 u98 98) u116 116) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4788 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,(R Z6805 u88 88),Z999,Z999⟩,⟨Z2108,(R Z7446 u98 98),Z2108,Z2108⟩,(R u127 Z3057 127)⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R Z1286 u90 90),(R Z7065 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,(R (R Z7562 u88 88) u118 118),Z2344,Z2344⟩,(R u63 Z3241 63)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5517 u90 90),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R Z1495 u95 95),(R Z7160 u116 116),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2526 113),(R Z7686 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3572⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6540 u98 98),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1922 u102 102),(R Z7263 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z7801 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4855 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1058,Z6830,Z1058,Z1058⟩,⟨Z2144,(R (R Z7498 u88 88) u116 116),Z2144,Z2144⟩,(R u108 Z3107 108)⟩,⟨⟨Z406,Z5289,Z406,Z406⟩,⟨Z1303,(R (R Z7093 u88 88) u118 118),Z1303,Z1303⟩,⟨(R u38 Z2362 38),(R Z7590 u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z645 79),(R Z5571 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1525,Z7191,Z1525,Z1525⟩,⟨(R u49 Z2543 49),(R Z7710 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3654⟩,⟨⟨Z885,Z6737,Z885,Z885⟩,⟨Z2001,(R Z7292 u118 118),Z2001,Z2001⟩,⟨Z2885,(R (R Z7840 u116 116) u118 118),Z2885,Z2885⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5068,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1102 u6 6),(R Z6853 u116 116),(R Z1102 u6 6),(R Z1102 u6 6)⟩,⟨(R Z2187 u98 98),(R Z7515 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3165 127)⟩,⟨⟨Z459,(R Z5334 u90 90),Z459,Z459⟩,⟨Z1376,(R Z7115 u116 116),Z1376,Z1376⟩,⟨Z2393,(R Z7632 u118 118),Z2393,Z2393⟩,Z3397⟩,⟨⟨(R Z697 u6 6),(R (R Z5662 u32 32) u96 96),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7214 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z7738 u98 98) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3706⟩,⟨⟨(R u87 Z948 87),Z6757,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u38 (R u36 Z2031 36) 38),(R Z7351 u118 118),(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,(R u113 Z2955 113),(R (R Z4270 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4628,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,(R Z6791 u118 118),Z981,Z981⟩,⟨Z2064,(R (R Z7408 u88 88) u116 116),Z2064,Z2064⟩,(R Z3013 u90 90)⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z5173,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1205 u23 23),(R Z7043 u98 98),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2295,(R (R Z7544 u88 88) u118 118),Z2295,Z2295⟩,Z3222⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5399,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,Z7138,Z1452,Z1452⟩,⟨(R u108 Z2491 108),Z7659,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3517⟩,⟨⟨(R u15 Z741 15),(R (R Z5751 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1834 36),(R Z7246 u118 118),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2750 u118 118),Z7772,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3810⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z6816 u118 118),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2122,(R Z7459 u118 118),Z2122,Z2122⟩,Z3068⟩,⟨⟨(R Z375 u6 6),(R (R Z5236 u32 32) u96 96),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1291,Z7071,Z1291,Z1291⟩,⟨Z2349,(R (R Z7566 u88 88) u118 118),Z2349,Z2349⟩,(R u127 Z3250 127)⟩,⟨⟨(R u76 Z605 76),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1500,Z7169,Z1500,Z1500⟩,⟨(R u113 Z2530 113),(R Z7690 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3582⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z6560 u98 98) u116 116),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 Z1930 38),(R Z7270 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R (R Z7815 u116 116) u118 118),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,Z3858⟩⟩,⟨⟨⟨Z141,Z4876,Z141,Z141⟩,⟨Z1077,(R Z6836 u116 116),Z1077,Z1077⟩,⟨Z2154,(R (R Z7502 u88 88) u98 98),Z2154,Z2154⟩,(R Z3119 u116 116)⟩,⟨⟨(R u1 Z415 1),Z5303,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1307,(R Z7097 u98 98),Z1307,Z1307⟩,⟨(R u38 Z2366 38),Z7604,(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z656 79),(R Z5583 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R Z7199 u116 116),Z1536,Z1536⟩,⟨(R u49 Z2547 49),(R Z7716 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3666⟩,⟨⟨Z902,Z6741,Z902,Z902⟩,⟨Z2007,(R Z7309 u88 88),Z2007,Z2007⟩,⟨(R (R Z2910 u88 88) u116 116),(R (R Z7852 u116 116) u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5074 u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1119 70),Z6859,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R u108 Z2217 108),(R (R Z7520 u88 88) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3184⟩,⟨⟨(R Z482 u12 12),(R Z5339 u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1390 u95 95),Z7119,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2399 u102 102),Z7636,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3417⟩,⟨⟨(R u70 Z705 70),(R (R Z5732 u32 32) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u36 Z1770 36),Z7218,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),(R Z7744 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3721⟩,⟨⟨Z952,Z6763,Z952,Z952⟩,⟨(R u36 Z2035 36),(R Z7361 u98 98),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z2977,(R (R Z4426 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4526 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R Z6769 u98 98),Z970,Z970⟩,⟨Z2040,(R Z7392 u116 116),Z2040,Z2040⟩,Z2988⟩,⟨⟨(R u70 Z275 70),(R Z5112 u90 90),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u87 Z1174 87),(R Z6867 u118 118),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2231,(R (R Z7525 u88 88) u98 98),Z2231,Z2231⟩,Z3197⟩,⟨⟨(R u76 Z489 76),(R (R Z5365 u32 32) u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1398,(R Z7125 u116 116),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7643 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3460⟩,⟨⟨(R u70 Z712 70),(R (R Z5737 u32 32) u96 96),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1814 u100 100),Z7227,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2666 36),(R (R Z7752 u98 98) u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4757 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R Z6797 u88 88),Z986,Z986⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7434 u98 98),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z331 79),Z5189,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,(R Z7050 u116 116),Z1273,Z1273⟩,⟨Z2328,(R (R Z7550 u88 88) u118 118),Z2328,Z2328⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z556 79),Z5412,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R Z7149 u116 116),Z1478,Z1478⟩,⟨(R u108 Z2498 108),Z7669,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3531⟩,⟨⟨(R u79 Z748 79),Z5847,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z7251 u98 98),Z1871,Z1871⟩,⟨Z2775,Z7781,Z2775,Z2775⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4825 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,Z6821,Z1023,Z1023⟩,⟨Z2133,(R Z7488 u118 118),Z2133,Z2133⟩,Z3093⟩,⟨⟨(R u70 Z383 70),(R (R Z5262 u32 32) u96 96),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1296,(R (R Z7085 u88 88) u98 98),Z1296,Z1296⟩,⟨Z2354,Z7577,Z2354,Z2354⟩,(R u127 Z3260 127)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1509,Z7176,Z1509,Z1509⟩,⟨(R u113 Z2535 113),(R Z7696 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6703 u116 116) u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1941 38),Z7279,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2874,(R Z7828 u118 118),Z2874,Z2874⟩,Z3863⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4898,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1085,(R Z6844 u98 98),Z1085,Z1085⟩,⟨(R u108 Z2165 108),(R Z7508 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z441 65),Z5311,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R Z7105 u118 118),Z1364,Z1364⟩,⟨Z2378,(R Z7616 u118 118),Z2378,Z2378⟩,Z3320⟩,⟨⟨Z669,(R (R Z5607 u32 32) u96 96),Z669,Z669⟩,⟨(R Z1550 u96 96),(R (R Z7205 u88 88) u98 98),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2576 113),Z7729,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3680⟩,⟨⟨Z913,Z6749,Z913,Z913⟩,⟨Z2016,(R Z7319 u88 88),Z2016,Z2016⟩,(R u49 Z2932 49),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4538 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,(R Z6776 u116 116),Z974,Z974⟩,⟨(R u38 Z2044 38),(R Z7397 u118 118),(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2992⟩,⟨⟨(R u70 Z285 70),(R (R Z5140 u32 32) u96 96),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R Z6881 u116 116) u118 118),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z7530 u88 88) u98 98),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3202⟩,⟨⟨(R u76 Z500 76),(R (R Z5369 u32 32) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1418 u12 12),(R Z7129 u98 98),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7649 u98 98) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3491⟩,⟨⟨Z720,(R (R Z5743 u32 32) u96 96),Z720,Z720⟩,⟨(R u36 Z1821 36),(R Z7236 u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2707 49),(R Z7758 u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R Z6802 u88 88),Z990,Z990⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z7442 u118 118),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 Z3050 127)⟩,⟨⟨(R u79 Z341 79),Z5202,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z7057,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2341,(R (R Z7555 u88 88) u118 118),Z2341,Z2341⟩,(R u63 Z3234 63)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z5417,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1490,(R Z7156 u118 118),Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R Z7683 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3553⟩,⟨⟨(R u15 Z760 15),Z5872,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),(R Z7256 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),(R Z7795 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4852 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1052 87),(R Z6827 u118 118),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2141,(R Z7494 u88 88),Z2141,Z2141⟩,(R Z3097 u44 44)⟩,⟨⟨(R u70 Z394 70),(R (R Z5266 u32 32) u96 96),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1300,(R Z7089 u88 88),Z1300,Z1300⟩,⟨(R u38 Z2359 38),(R Z7586 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z621 15),(R Z5567 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,(R Z7185 u116 116),Z1519,Z1519⟩,⟨(R u113 Z2540 113),Z7705,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6734 u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,Z7289,Z1977,Z1977⟩,⟨Z2882,(R Z7832 u118 118),Z2882,Z2882⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5061,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1094,Z6848,Z1094,Z1094⟩,⟨(R u108 Z2175 108),(R (R Z7512 u88 88) u98 98),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5329 u32 32) u90 90) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z7110,Z1370,Z1370⟩,⟨Z2386,Z7629,Z2386,Z2386⟩,Z3357⟩,⟨⟨Z694,(R (R Z5659 u32 32) u96 96),Z694,Z694⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7211 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z7733 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3686⟩,⟨⟨(R Z938 u23 23),Z6753,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2028,Z7332,Z2028,Z2028⟩,(R u113 Z2947 113),Z4202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4546 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z978,(R Z6783 u98 98),Z978,Z978⟩,⟨(R u36 Z2048 36),(R Z7404 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3005⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R (R Z5145 u32 32) u96 96),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1198,Z7040,Z1198,Z1198⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z7539 u88 88),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3215⟩,⟨⟨(R u15 Z531 15),Z5393,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1440 76),(R (R Z7134 u98 98) u116 116),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2477 u44 44),Z7656,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3498⟩,⟨⟨(R u15 Z731 15),(R (R Z5748 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1828 36),Z7241,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2743 113),(R (R Z7767 u98 98) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4791,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,(R Z6808 u98 98),Z1004,Z1004⟩,⟨Z2109,(R (R Z7450 u98 98) u116 116),Z2109,Z2109⟩,(R u127 Z3061 127)⟩,⟨⟨Z353,(R Z5231 u90 90),Z353,Z353⟩,⟨Z1287,(R Z7066 u118 118),Z1287,Z1287⟩,⟨Z2345,(R Z7563 u88 88),Z2345,Z2345⟩,(R u63 Z3247 63)⟩,⟨⟨(R u76 Z602 76),(R Z5520 u90 90),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1496 u95 95),Z7162,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2527 113),(R Z7687 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3575⟩,⟨⟨(R u79 Z786 79),(R Z6544 u98 98),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1925 38),Z7264,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R Z7805 u116 116),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4856 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u87 Z1063 87),Z6831,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2145,(R (R Z7499 u88 88) u118 118),Z2145,Z2145⟩,(R u108 Z3109 108)⟩,⟨⟨(R u1 Z408 1),Z5294,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R Z7094 u88 88),Z1304,Z1304⟩,⟨(R u38 Z2363 38),(R (R Z7594 u98 98) u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z646 79),(R Z5577 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1526 u32 32),(R Z7192 u98 98),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2544 49),Z7711,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3656⟩,⟨⟨Z887,(R Z6738 u98 98),Z887,Z887⟩,⟨Z2002,(R Z7304 u116 116),Z2002,Z2002⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7841 u116 116),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3878⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z5069,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1107,(R Z6854 u118 118),Z1107,Z1107⟩,⟨Z2189,(R Z7516 u88 88),Z2189,Z2189⟩,(R u127 Z3166 127)⟩,⟨⟨Z478,(R Z5335 u90 90),Z478,Z478⟩,⟨Z1381,(R Z7116 u118 118),Z1381,Z1381⟩,⟨(R Z2395 u102 102),(R Z7633 u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3399⟩,⟨⟨(R u70 Z702 70),(R (R Z5729 u32 32) u96 96),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7215,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z7739 u98 98) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3707⟩,⟨⟨(R u87 Z949 87),Z6760,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u38 Z2032 38),(R Z7356 u98 98),(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u113 Z2956 113),(R (R Z4272 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z6793 u88 88),Z982,Z982⟩,⟨Z2065,(R (R Z7409 u88 88) u118 118),Z2065,Z2065⟩,(R Z3014 u90 90)⟩,⟨⟨(R (R u70 Z299 70) u102 102),Z5174,(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨Z1235,Z7044,Z1235,Z1235⟩,⟨Z2300,(R Z7545 u88 88),Z2300,Z2300⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5400,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1454,(R Z7142 u116 116),Z1454,Z1454⟩,⟨(R u108 Z2492 108),Z7660,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3519⟩,⟨⟨(R u79 Z742 79),(R (R Z5752 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1837 36),Z7247,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u38 Z2767 38),(R Z7773 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3813⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4818 u90 90),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1019 u88 88) u116 116),Z6817,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2125,(R Z7465 u116 116),Z2125,Z2125⟩,Z3071⟩,⟨⟨(R Z376 u6 6),(R (R Z5247 u32 32) u96 96),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1292,(R Z7080 u118 118),Z1292,Z1292⟩,⟨(R u38 Z2350 38),Z7567,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1505,(R (R Z7170 u116 116) u118 118),Z1505,Z1505⟩,⟨(R u113 Z2531 113),(R Z7691 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3585⟩,⟨⟨(R u79 Z793 79),(R (R Z6564 u98 98) u118 118),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1932 38),Z7274,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2859,(R Z7816 u116 116),Z2859,Z2859⟩,Z3859⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4879,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1078,(R Z6837 u118 118),Z1078,Z1078⟩,⟨Z2155,(R Z7503 u88 88),Z2155,Z2155⟩,Z3124⟩,⟨⟨(R u1 Z426 1),Z5304,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1308,Z7098,Z1308,Z1308⟩,⟨Z2367,(R Z7609 u116 116),Z2367,Z2367⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5601 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1546,(R Z7200 u118 118),Z1546,Z1546⟩,⟨(R u49 Z2548 49),Z7717,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3671⟩,⟨⟨Z903,(R Z6745 u116 116),Z903,Z903⟩,⟨Z2009,(R (R Z7310 u88 88) u98 98),Z2009,Z2009⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),Z3883⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5077 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z6860 u116 116),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u108 Z2218 108),(R Z7521 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3190⟩,⟨⟨(R Z483 u12 12),(R (R Z5341 u32 32) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1392 u95 95),Z7120,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2400 u102 102),Z7639,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3418⟩,⟨⟨(R u70 Z706 70),(R (R Z5733 u32 32) u96 96),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1809,Z7220,Z1809,Z1809⟩,⟨(R Z2645 u116 116),(R (R Z7745 u98 98) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3722⟩,⟨⟨(R u87 Z960 87),Z6764,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u36 Z2036 36),(R Z7375 u118 118),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z2978,(R (R Z4428 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4528 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z971,Z6771,Z971,Z971⟩,⟨(R u38 (R u36 Z2041 36) 38),(R Z7393 u118 118),(R u38 (R u36 Z2041 36) 38),(R u38 (R u36 Z2041 36) 38)⟩,Z2989⟩,⟨⟨(R u70 Z276 70),(R Z5114 u90 90),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z6868,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2241,(R (R Z7527 u88 88) u98 98),Z2241,Z2241⟩,Z3198⟩,⟨⟨Z492,(R (R Z5366 u32 32) u96 96),Z492,Z492⟩,⟨Z1403,(R Z7126 u118 118),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7644 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3465⟩,⟨⟨(R u70 Z714 70),(R (R Z5739 u32 32) u96 96),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R Z1815 u100 100),(R Z7228 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2667 36),(R Z7753 u98 98),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3756⟩⟩,⟨⟨⟨Z35,Z4765,Z35,Z35⟩,⟨Z987,(R Z6798 u88 88),Z987,Z987⟩,⟨(R (R Z2079 u100 100) u102 102),Z7436,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z5197 u32 32) u96 96),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1274,(R Z7051 u118 118),Z1274,Z1274⟩,⟨Z2329,(R Z7551 u88 88),Z2329,Z2329⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z557 79),Z5414,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R Z7150 u118 118),Z1479,Z1479⟩,⟨Z2504,(R Z7670 u116 116),Z2504,Z2504⟩,Z3533⟩,⟨⟨(R u79 Z750 79),Z5849,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1873 38),(R Z7253 u98 98),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2806,(R Z7791 u116 116),Z2806,Z2806⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4827 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1046 u23 23),Z6822,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2134,(R Z7489 u88 88),Z2134,Z2134⟩,(R Z3094 u44 44)⟩,⟨⟨Z386,(R (R Z5263 u32 32) u96 96),Z386,Z386⟩,⟨Z1297,(R Z7086 u88 88),Z1297,Z1297⟩,⟨(R u38 Z2356 38),(R Z7578 u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1510,Z7177,Z1510,Z1510⟩,⟨(R u113 Z2537 113),Z7698,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z6704 u116 116) u118 118),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 (R Z1946 u6 6) 38),Z7282,(R u38 (R Z1946 u6 6) 38),(R u38 (R Z1946 u6 6) 38)⟩,⟨Z2875,Z7829,Z2875,Z2875⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4900,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1087,(R (R Z6845 u98 98) u116 116),Z1087,Z1087⟩,⟨(R u108 Z2166 108),(R (R Z7509 u88 88) u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z446 65),Z5312,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,Z7106,Z1366,Z1366⟩,⟨Z2380,Z7617,Z2380,Z2380⟩,Z3325⟩,⟨⟨Z671,(R (R Z5655 u32 32) u96 96),Z671,Z671⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z7206 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R Z7730 u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,Z3682⟩,⟨⟨(R Z914 u90 90),(R Z6750 u88 88),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2024,(R Z7329 u116 116),Z2024,Z2024⟩,(R u113 Z2940 113),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4540 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z975,(R Z6777 u118 118),Z975,Z975⟩,⟨(R u38 Z2045 38),(R Z7399 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2997⟩,⟨⟨(R u70 Z287 70),(R (R Z5141 u32 32) u96 96),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z6882 u116 116),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7532 u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3203⟩,⟨⟨Z503,(R (R Z5370 u32 32) u96 96),Z503,Z503⟩,⟨(R u76 Z1428 76),(R Z7130 u98 98),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2454,(R (R Z7650 u98 98) u118 118),Z2454,Z2454⟩,Z3493⟩,⟨⟨(R u15 Z726 15),(R (R Z5745 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1822 36),Z7237,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2719 49),(R (R Z7763 u98 98) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4780,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z995,(R (R Z6803 u88 88) u116 116),Z995,Z995⟩,⟨Z2083,Z7443,Z2083,Z2083⟩,(R u127 Z3051 127)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z5205,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1283 u90 90),(R Z7058 u98 98),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,(R Z7556 u88 88),Z2342,Z2342⟩,(R u63 Z3237 63)⟩,⟨⟨(R u76 Z599 76),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1493,Z7157,Z1493,Z1493⟩,⟨(R u49 Z2524 49),Z7684,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3557⟩,⟨⟨(R u15 Z762 15),Z6004,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),Z7258,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z7799,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4853 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1053 87),Z6828,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2142,(R Z7495 u88 88),Z2142,Z2142⟩,(R u108 Z3100 108)⟩,⟨⟨Z397,(R (R Z5267 u32 32) u96 96),Z397,Z397⟩,⟨Z1301,(R Z7091 u88 88),Z1301,Z1301⟩,⟨Z2360,Z7587,Z2360,Z2360⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z622 15),(R Z5568 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1520,(R Z7186 u118 118),Z1520,Z1520⟩,⟨Z2541,Z7708,Z2541,Z2541⟩,Z3620⟩,⟨⟨Z864,Z6735,Z864,Z864⟩,⟨Z1989,(R (R Z7290 u116 116) u118 118),Z1989,Z1989⟩,⟨Z2883,(R Z7837 u116 116),Z2883,Z2883⟩,Z3875⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5062 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1097 u6 6),Z6849,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨(R u108 Z2178 108),(R Z7513 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z452 65),(R Z5332 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,Z7111,Z1371,Z1371⟩,⟨Z2387,(R (R Z7630 u116 116) u118 118),Z2387,Z2387⟩,Z3392⟩,⟨⟨(R Z695 u6 6),(R (R Z5660 u32 32) u96 96),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7212 u88 88) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),(R Z7734 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3697⟩,⟨⟨(R Z939 u23 23),(R Z6754 u98 98),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z2029,(R Z7340 u116 116),Z2029,Z2029⟩,(R u113 Z2952 113),(R (R Z4210 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4548 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,Z6784,Z979,Z979⟩,⟨(R u36 Z2049 36),(R Z7405 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3008⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (R Z5146 u32 32) u96 96),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1201,Z7041,Z1201,Z1201⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7542 u88 88),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3216⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5394,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z7135 u98 98) u118 118),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2478,(R Z7657 u116 116),Z2478,Z2478⟩,Z3500⟩,⟨⟨(R u15 Z732 15),(R (R Z5749 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1830 36),Z7244,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2744 113),(R (R Z7768 u98 98) u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1010,Z6809,Z1010,Z1010⟩,⟨Z2116,(R (R Z7451 u98 98) u118 118),Z2116,Z2116⟩,(R u127 Z3062 127)⟩,⟨⟨Z359,(R Z5232 u90 90),Z359,Z359⟩,⟨Z1289,Z7067,Z1289,Z1289⟩,⟨Z2347,(R (R (R Z7564 u88 88) u116 116) u118 118),Z2347,Z2347⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z603 76),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1497 u95 95),(R Z7167 u116 116),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2528 113),(R Z7688 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3578⟩,⟨⟨(R u79 Z788 79),(R (R Z6557 u98 98) u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1927 38),Z7268,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2849 127),(R Z7812 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4857 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1074,Z6832,Z1074,Z1074⟩,⟨Z2146,(R Z7500 u88 88),Z2146,Z2146⟩,(R u108 Z3113 108)⟩,⟨⟨(R u1 Z411 1),Z5296,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1305,Z7095,Z1305,Z1305⟩,⟨Z2364,(R Z7596 u98 98),Z2364,Z2364⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z647 79),(R Z5580 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1534,Z7193,Z1534,Z1534⟩,⟨(R u49 Z2545 49),Z7714,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3658⟩,⟨⟨Z888,Z6739,Z888,Z888⟩,⟨Z2004,(R Z7307 u88 88),Z2004,Z2004⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z7849 u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z3879⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z5070,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1108 70),Z6855,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R Z2212 u44 44),(R Z7518 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3175⟩,⟨⟨(R Z480 u12 12),(R Z5336 u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1388 u95 95),Z7117,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2396 u102 102),Z7634,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3412⟩,⟨⟨Z703,(R (R Z5730 u32 32) u96 96),Z703,Z703⟩,⟨(R u38 (R u36 Z1723 36) 38),Z7216,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u113 Z2634 113),(R Z7740 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3716⟩,⟨⟨(R u87 Z950 87),(R Z6761 u116 116),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u38 Z2033 38),(R (R Z7359 u98 98) u116 116),(R u38 Z2033 38),(R u38 Z2033 38)⟩,(R u113 Z2958 113),(R (R (R Z4378 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4634,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,(R Z6794 u88 88),Z983,Z983⟩,⟨Z2066,(R Z7421 u118 118),Z2066,Z2066⟩,(R Z3015 u90 90)⟩,⟨⟨Z300,Z5177,Z300,Z300⟩,⟨Z1236,Z7046,Z1236,Z1236⟩,⟨Z2319,(R Z7546 u88 88),Z2319,Z2319⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z550 79),Z5401,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z7144,Z1470,Z1470⟩,⟨(R u108 Z2493 108),Z7663,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3521⟩,⟨⟨(R u79 Z743 79),Z5819,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z7248 u98 98),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2768,(R Z7774 u118 118),Z2768,Z2768⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4819 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1020 u116 116),Z6818,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2128,(R Z7471 u116 116),Z2128,Z2128⟩,Z3075⟩,⟨⟨(R Z377 u6 6),Z5257,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1293,(R Z7082 u88 88),Z1293,Z1293⟩,⟨Z2351,Z7571,Z2351,Z2351⟩,(R u127 Z3253 127)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1506,(R Z7171 u116 116),Z1506,Z1506⟩,⟨(R u113 Z2532 113),(R Z7693 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3587⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6576,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1935 38),(R Z7275 u116 116),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2863,(R Z7817 u118 118),Z2863,Z2863⟩,Z3860⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4880,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1080,(R Z6839 u98 98),Z1080,Z1080⟩,⟨Z2156,(R Z7504 u88 88),Z2156,Z2156⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z434 65),Z5307,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z7100,Z1341,Z1341⟩,⟨(R u38 Z2368 38),(R Z7610 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5604 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7202 u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z7722,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3672⟩,⟨⟨Z906,(R Z6746 u118 118),Z906,Z906⟩,⟨Z2010,(R Z7313 u88 88),Z2010,Z2010⟩,Z2912,Z3884⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5104 u32 32) u90 90) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1167 87),(R Z6861 u118 118),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u108 Z2219 108),(R (R Z7522 u88 88) u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3194⟩,⟨⟨Z484,Z5350,Z484,Z484⟩,⟨(R Z1393 u95 95),Z7121,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7640 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3420⟩,⟨⟨(R u70 Z708 70),(R (R Z5734 u32 32) u96 96),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1810,(R Z7224 u116 116),Z1810,Z1810⟩,⟨Z2656,(R (R Z7746 u98 98) u118 118),Z2656,Z2656⟩,Z3733⟩,⟨⟨(R u87 Z961 87),(R Z6765 u88 88),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u36 Z2037 36),(R Z7380 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z2981,(R (R Z4470 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26679 ok26679)
