import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 972880879511109668) (lf 57349)) (node (lf 319523) (lf 138546787516432) (lf 319523) (lf 319523)) (node (lf 5167947789) (lf 1004410478438940684) (lf 5167947789) (lf 5167947789)) (node (lf 16577896691) (lf 107756703219720) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033271307) (lf 963877532842246168) (lf 6936804527508742930474) (lf 5033271307)) (node (lf 102816619585683) (lf 900822190524940316) (lf 102816619585683) (lf 102816619585683)) (node (lf 1531274456747098180) (lf 127558314950692) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 9445854497302006923448) (lf 134155988697096) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1946329093) (lf 113262784528448) (lf 7748515317645549535288) (lf 1946329093)) (node (lf 67624059232307) (lf 981897974504865844) (lf 67624059232307) (lf 67624059232307)) (node (lf 761885) (lf 891817741928415288) (lf 761885) (lf 761885)) (node (lf 8658034801) (lf 891789698207891468) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 918820090991050768) (lf 972885277826285636) (lf 14698373275)) (node (lf 125907840311429) (lf 927853680941187148) (lf 125907840311429) (lf 125907840311429)) (node (lf 1908841) (lf 1062960575552520266) (lf 1908841) (lf 1908841)) (node (lf 3375413) (lf 8707709960891962720276) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335431) (lf 3506557) (lf 111056849027108) (lf 1335431)) (node (lf 12282290311) (lf 981868287690702872) (lf 12282290311) (lf 12282290311)) (node (lf 1062962225558880396) (lf 134155385012236) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 138554908754148) (lf 846774590507466760) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 15944059559941) (lf 89620667564060) (lf 1098989371161919530) (lf 15944059559941)) (node (lf 33538930286613) (lf 927827292662120476) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 1004413778718703654) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 801717702841630732) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659591) (lf 136352864952440) (lf 8560235107285029503032) (lf 5838659591)) (node (lf 9224227824150619963546) (lf 1117002670965456950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 945860937725395004) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 134149814583308) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 102258474123280) (lf 1044946171204436042) (lf 86322065875085)) (node (lf 8486466157489772093634) (lf 981902374027870294) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 1044953873624399960) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 1098993767732101140) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 107212584452112) (lf 6936741474914936373286) (lf 2483200005)) (node (lf 1053944578863022218) (lf 83570400428056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 925775) (lf 1004413777510744084) (lf 925775) (lf 925775)) (node (lf 16577880247) (lf 1062950674377408520) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154255887) (lf 119852807651363) (lf 1098981675117281330) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 113257214492718) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 891817740988891178) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527037) (lf 8560036924712169029644) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 48932092846101) (lf 117658683834454) (lf 8707746011679214305340) (lf 48932092846101)) (node (lf 12685107357) (lf 112163608428608) (lf 12685107357) (lf 12685107357)) (node (lf 1990819) (lf 1004421477313478724) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 134150350995476) (lf 3375385) (lf 3375385))) (node (node (lf 516123) (lf 1116994970222805008) (lf 1099008067020619880) (lf 516123)) (node (lf 58829174317131) (lf 105015708942344) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941613) (lf 134155989672040) (lf 1941613) (lf 1941613)) (node (lf 3342673) (lf 91265639432228) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 113260637044752) (lf 7969876236634862157862) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 9298122867041077215256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605092909203) (lf 105015306240036) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554745) (lf 1062957271447273480) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570256915) (lf 918836589504331834) (lf 1062947375842820146) (lf 5570256915)) (node (lf 66524816023607) (lf 13422297140) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 909832140035276850) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 8707691942095406694412) (lf 2105535) (lf 2105535))) (node (node (lf 972878685320454294) (lf 819738698689216528) (lf 8707836083671761879100) (lf 972878685320454294)) (node (lf 11806492703664705568800) (lf 963882483865796684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 108864469696582) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 1098976175545794580) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 927853678659469328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634004080183119200394) (lf 129755190755336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980484301) (lf 747678904554258440) (lf 16980484301) (lf 16980484301)) (node (lf 3490145) (lf 1044932977064558628) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 134153035546660) (lf 155655)) (node (lf 1400995) (lf 7526974227183351070744) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 1004413776973873164) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 118753161674760) (lf 16577880275) (lf 16577880275))) (node (node (lf 9597722763) (lf 1135014318682636312) (lf 1098979475557122090) (lf 9597722763)) (node (lf 837769598262853778) (lf 109961632284700) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 16376389668) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 6567707499954620760076) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657349) (lf 10939662400) (lf 8707746009480191049784) (lf 86321931657349)) (node (lf 67623924883483) (lf 117655261069364) (lf 67623924883483) (lf 67623924883483)) (node (lf 8389369933) (lf 1004418177973239864) (lf 8389369933) (lf 8389369933)) (node (lf 8657969217) (lf 909804096717406220) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569883) (lf 85769423388688) (lf 1044942872669552708) (lf 51131384569883)) (node (lf 1026930679425286276) (lf 9150548943038434689100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1621357445551800420) (lf 972892981051457618) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3277113) (lf 7969876226739257507860) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3408255) (lf 1062964968028782628) (lf 1597579)) (node (lf 1908903) (lf 900819991233216536) (lf 1908903) (lf 1908903)) (node (lf 131405532717255) (lf 1004393986301149204) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147495) (lf 97862709297160) (lf 8121147495) (lf 8121147495))) (node (node (lf 9887797112474236461066) (lf 10939662382) (lf 6936804531906789441586) (lf 9887797112474236461066)) (node (lf 11363446580124630417428) (lf 1134992876326748188) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9076798002144061472918) (lf 1004421475300212774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727732019261) (lf 891789696731217932) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282175639) (lf 963882483530252364) (lf 8707836081472738623544) (lf 12282175639)) (node (lf 35738222026781) (lf 1116992771199991862) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 122608163717180) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 747678904554389524) (lf 3211529) (lf 3211529))) (node (node (lf 103914386137229) (lf 113254932578320) (lf 1098997070427783250) (lf 103914386137229)) (node (lf 8486466157489704943750) (lf 9298276025712291807322) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255266859) (lf 134154915668056) (lf 8255266859) (lf 8255266859)) (node (lf 3342661) (lf 1098997066267033620) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3489947664) (lf 7969795171841569341478) (lf 13221601413)) (node (lf 12684976269) (lf 963880281621315608) (lf 12684976269) (lf 12684976269)) (node (lf 630801) (lf 105013293318164) (lf 630801) (lf 630801)) (node (lf 9150697582724241866934) (lf 909830483788398600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892706443) (lf 837769597188259894) (lf 8560172053591711318066) (lf 13892706443)) (node (lf 135802102669491) (lf 138546787516462) (lf 135802102669491) (lf 135802102669491)) (node (lf 136903761928345) (lf 122606955757610) (lf 136903761928345) (lf 136903761928345)) (node (lf 1153060609606910140) (lf 7969795157547918180364) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 84628054252200188107194376) (lf 1135024766928781398) (lf 8707755018878469062716) (lf 84628054252200188107194376)) (node (lf 138551150198940) (lf 963882476215304256) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 1044957722250641476) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 7231871355800711905300) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 117653516058640) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 108864469516296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623630630988) (lf 801717702841434120) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490133) (lf 828755793682972708) (lf 3490133) (lf 3490133)))) (node (node (node (lf 891803995751956615) (lf 10939662352) (lf 7969885243834116915238) (lf 891803995751956615)) (node (lf 32439284441139) (lf 1134990677303492632) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970752647314) (lf 122608700391460) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283609) (lf 1062960569982205960) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013707411) (lf 963872585778118714) (lf 1099008063396741170) (lf 12013707411)) (node (lf 66524279119897) (lf 7516717108) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126021967331803290) (lf 1004421476105519154) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056383) (lf 7969840193544191967244) (lf 2056383) (lf 2056383))) (node (node (lf 6107144219) (lf 918817891967762448) (lf 134153035808828) (lf 6107144219)) (node (lf 614467) (lf 981897981886939214) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1062958376529264710) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 7748461254658811691028) (lf 3162411) (lf 3162411))) (node (node (lf 4362346525) (lf 1117004865827602448) (lf 4362346525) (lf 4362346525)) (node (lf 5167996997) (lf 860268902083624972) (lf 5167996997) (lf 5167996997)) (node (lf 7449731119) (lf 882786895388639240) (lf 7449731119) (lf 7449731119)) (node (lf 3195235) (lf 882806686598234148) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 1044942872669356068) (lf 77978150488493595035746308)) (node (lf 1315106069256880132) (lf 918817891967942680) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130305886871749) (lf 1004421473555382284) (lf 130305886871749) (lf 130305886871749)) (node (lf 16309182643) (lf 16374857736) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476787339) (lf 89620667170844) (lf 8560136020396645777450) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 927851484870721564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104419557713788998) (lf 860288695038050342) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8255135803) (lf 7305577262904345001996) (lf 8255135803) (lf 8255135803))) (node (node (lf 83572884127876) (lf 138551552344128) (lf 1098987173078155320) (lf 83572884127876)) (node (lf 103916399648923) (lf 138546787516468) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 1044957721445335096) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 8560235083095773691916) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 102258474074128) (lf 1099005865581412420) (lf 51131384569877)) (node (lf 12027736550504384708614) (lf 1135019264605814860) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915977) (lf 1044950575089516626) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277117) (lf 1098986071150592020) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1062968266563715108) (lf 1089541)) (node (lf 1400875) (lf 9297978751853001097240) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 860288693830090772) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896951) (lf 846777889042399240) (lf 7986896951) (lf 7986896951))) (node (node (lf 112710479093899) (lf 102265520603188) (lf 8560118010396182773810) (lf 112710479093899)) (node (lf 31339772796967) (lf 13422198830) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901719) (lf 1044957720237375526) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227553852) (lf 76971988254732) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12282159239) (lf 1117004868713644108) (lf 134152767373368) (lf 12282159239)) (node (lf 68723570860061) (lf 981886979388473402) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 134153237921852) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 846758097832935444) (lf 3178765) (lf 3178765))) (node (node (lf 846764701413228684) (lf 136347495333904) (lf 1062968266563747928) (lf 846764701413228684)) (node (lf 128107668906181) (lf 122604941836296) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 129755190755420) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 8707908119275567382548) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 102265520603152) (lf 1098979475288686630) (lf 1006706695)) (node (lf 1941693) (lf 918817894384107544) (lf 1941693) (lf 1941693)) (node (lf 1728595) (lf 1062954525352886292) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259417176) (lf 1044938474622779400) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1140973577) (lf 109963377926198) (lf 7969903264829696196658) (lf 1140973577)) (node (lf 9076653869361651925142) (lf 100063074762804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117012018962432152) (lf 1062972119015325738) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007735) (lf 1098976175008923660) (lf 1007735) (lf 1007735))) (node (node (lf 101715631349909) (lf 1135026965952036954) (lf 8560199080687033729084) (lf 101715631349909)) (node (lf 516151) (lf 113257214492736) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 134153573490756) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 6789167512429386874900) (lf 3490079) (lf 3490079))) (node (node (lf 1269911) (lf 138546787123216) (lf 1269911) (lf 1269911)) (node (lf 113813212455051) (lf 115461539381256) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788191944845590604) (lf 891789696731021320) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3490135) (lf 1044928579017981988) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1188959098322862084) (lf 819744752580083736) (lf 1098997067474993190) (lf 1188959098322862084)) (node (lf 63225878454323) (lf 837755296490618908) (lf 63225878454323) (lf 63225878454323)) (node (lf 5973368853) (lf 122609103093796) (lf 5973368853) (lf 5973368853)) (node (lf 136905641107641) (lf 1062964968028782600) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013756563) (lf 102265521045562) (lf 7748479288848530505784) (lf 12013756563)) (node (lf 11511308769138242404376) (lf 113263120072756) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 8389369947) (lf 1044957721042681906) (lf 8389369947) (lf 8389369947)) (node (lf 1958111) (lf 1098981672567144460) (lf 1958111) (lf 1958111))) (node (node (lf 10537361555) (lf 83570400100368) (lf 1098987173883461700) (lf 10537361555)) (node (lf 1663171) (lf 1117010368754810966) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 945866985240674378) (lf 15638257863) (lf 15638257863)) (node (lf 3440943) (lf 8707691946493453205524) (lf 3440943) (lf 3440943))) (node (node (lf 270361) (lf 113257214492688) (lf 270361) (lf 270361)) (node (lf 51132458688581) (lf 860278797688422412) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211053) (lf 1044916484389896200) (lf 7584211053) (lf 7584211053)) (node (lf 3211625) (lf 101161244229668) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 108857825738788) (lf 1335429)) (node (lf 30239724199943) (lf 83567179104280) (lf 30239724199943) (lf 30239724199943)) (node (lf 129756131049668) (lf 1044957718492545036) (lf 129756131049668) (lf 129756131049668)) (node (lf 1135043461982863588) (lf 846770192460890120) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624500363) (lf 927831143905607708) (lf 7748515309948968140842) (lf 13624500363)) (node (lf 33538661834789) (lf 8043699236229295472668) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 1004410480183771174) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 8707529812508821061644) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 117661167542358) (lf 8560199078488010473528) (lf 3691192343)) (node (lf 138001260109995) (lf 100063074844726) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 882810542942093372) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 8707836057283482812428) (lf 3227907) (lf 3227907))) (node (node (lf 85837127663781805736280084) (lf 7516569616) (lf 134153706897478) (lf 85837127663781805736280084)) (node (lf 127008023060679) (lf 981897975981359182) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016101) (lf 134154513014866) (lf 16712016101) (lf 16712016101)) (node (lf 3440961) (lf 1098989369685524500) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 112163272884259) (lf 16375316516) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 918817891968090136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 1004410478975811604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 945857082320945160) (lf 16712130791) (lf 16712130791))) (node (node (lf 13758472325) (lf 4496818228) (lf 7969840214434912895026) (lf 13758472325)) (node (lf 65424633258023) (lf 112155286831150) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882073) (lf 134155385225254) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067245805) (lf 6567788564747913576460) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1253401) (lf 981897981551394894) (lf 7748515319844572790844) (lf 1253401)) (node (lf 68723570810909) (lf 7896125300132025040954) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 1004413780731969604) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 972858889278357524) (lf 3326221) (lf 3326221))) (node (node (lf 270359) (lf 963870381587218448) (lf 1099008065946878040) (lf 270359)) (node (lf 1044953874296258756) (lf 105014500835336) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16846250187) (lf 1062977068226936936) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 846767993437601828) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617368583) (lf 13423108112) (lf 846767995585265702) (lf 2617368583)) (node (lf 25841409253391) (lf 9150512885654113337368) (lf 25841409253391) (lf 25841409253391)) (node (lf 6107586579) (lf 105014500835364) (lf 6107586579) (lf 6107586579)) (node (lf 113643749955258445145505848) (lf 945863679390810120) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422724115) (lf 1116992774085738550) (lf 972875382221635634) (lf 3422724115)) (node (lf 35737953558581) (lf 109963645501492) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696388745191374922) (lf 882810542271004722) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105595) (lf 7748461250260765179916) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635278484) (lf 138551552344176) (lf 8707809062073997606972) (lf 828750302635278484)) (node (lf 11806208975238779568160) (lf 1135026961187029056) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 945864786217418822) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 7969795161945964691476) (lf 3227941) (lf 3227941))) (node (node (lf 1237135) (lf 119860189937680) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 12818546696) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726093) (lf 1044912086343319560) (lf 15906726093) (lf 15906726093)) (node (lf 3318163) (lf 846774590507466788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138699) (lf 918823944382414872) (lf 1099008062591434790) (lf 1138699)) (node (lf 63225878437907) (lf 981870486713958428) (lf 63225878437907) (lf 63225878437907)) (node (lf 6241853509) (lf 122610042732580) (lf 6241853509) (lf 6241853509)) (node (lf 9445854497302812360920) (lf 127550328897544) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1220629) (lf 13423108160) (lf 8707709980683172020280) (lf 1220629)) (node (lf 16711622809) (lf 963882476215304244) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 860290895269298232) (lf 6241869853) (lf 6241869853)) (node (lf 8658067577) (lf 882782498953134092) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 85765396856848) (lf 7969939303522319876164) (lf 12550627475)) (node (lf 11953940561512599404548) (lf 138551887888496) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 111063492952138) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 7453331363877431509012) (lf 3162419) (lf 3162419))) (node (node (lf 10805813401) (lf 1117010363385823248) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688525) (lf 1004400582834143244) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 93461307228168) (lf 1990771) (lf 1990771)) (node (lf 3178861) (lf 882808885621522468) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 103360267517988) (lf 90117)) (node (lf 352291) (lf 6862891440528599253016) (lf 352291) (lf 352291)) (node (lf 7315628109) (lf 891817738975625228) (lf 7315628109) (lf 7315628109)) (node (lf 16846332147) (lf 108856349065224) (lf 16846332147) (lf 16846332147))) (node (node (lf 2885902347) (lf 89620399128600) (lf 7231952432688632627242) (lf 2885902347)) (node (lf 133603213631667) (lf 837755300114546716) (lf 133603213631667) (lf 133603213631667)) (node (lf 1531274456747098132) (lf 129755190755364) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 9445854496202495295672) (lf 134156257165320) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3557007381) (lf 117658683621440) (lf 7969876246530466807864) (lf 3557007381)) (node (lf 33539064422427) (lf 113257214492724) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389369933) (lf 1004411580903374904) (lf 8389369933) (lf 8389369933)) (node (lf 1056889) (lf 8560181039900245147660) (lf 1056889) (lf 1056889))) (node (node (lf 1286173) (lf 927827290380009488) (lf 8560262135479863541828) (lf 1286173)) (node (lf 1026932878649893058) (lf 9150512914241415659596) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642343) (lf 1062972121162809418) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424565) (lf 1098981673104015380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597575) (lf 3539325) (lf 972892974139195428) (lf 1597575)) (node (lf 15503646887) (lf 83570400329752) (lf 15503646887) (lf 15503646887)) (node (lf 129756131000460) (lf 105013292859412) (lf 129756131000460) (lf 129756131000460)) (node (lf 138555110105316) (lf 882803388063301640) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 42333143965709) (lf 1116982328255512604) (lf 1098997067743428650) (lf 42333143965709)) (node (lf 31339638464533) (lf 9150548916650155622428) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 945860936248999974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846119099) (lf 828739301008506892) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 136352865214584) (lf 1098993770148020280) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 7896125297933001785398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843843) (lf 1004418178241675324) (lf 843843) (lf 843843)) (node (lf 3326211) (lf 8707908114877520871436) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 4295393296) (lf 1062960569982353482) (lf 103914386186389)) (node (lf 7896134315035445444742) (lf 9150566962934502342742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 1044957723592818776) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 972858889547218964) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 89620666875920) (lf 1098971778707177510) (lf 4630683653)) (node (lf 1548459) (lf 1116976278525181976) (lf 1548459) (lf 1548459)) (node (lf 647185) (lf 1004418175557320724) (lf 647185) (lf 647185)) (node (lf 16577781975) (lf 134152767078408) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 10939662388) (lf 7305793456577180106802) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 117655261069358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043081) (lf 909832139498405930) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153060609606975724) (lf 1098969577939058700) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 48932092846089) (lf 117660831318102) (lf 1098986073834946620) (lf 48932092846089)) (node (lf 16980091067) (lf 13422690368) (lf 16980091067) (lf 16980091067)) (node (lf 8929278100447367282850) (lf 107764958068804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 6567788569145960087572) (lf 3424537) (lf 3424537))) (node (node (lf 188431) (lf 13422297104) (lf 188431) (lf 188431)) (node (lf 58829979623499) (lf 105015977410568) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727060930667) (lf 134156257845356) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162451) (lf 1044926379994693668) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 117658683621392) (lf 882796792604295206) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 981868289167409176) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 105015708942372) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775456473) (lf 134153572483080) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5570453523) (lf 918841538850160698) (lf 134152364720178) (lf 5570453523)) (node (lf 66524279136281) (lf 112155286831156) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868874) (lf 945860937054306354) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056439) (lf 1098979473543856140) (lf 2056439) (lf 2056439))) (node (node (lf 972878685320454292) (lf 837753097467133968) (lf 1098997068951388220) (lf 972878685320454292)) (node (lf 1597507) (lf 112163608723532) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 122608834805830) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 6936804515414115024916) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 963882476215304208) (lf 1318945) (lf 1318945)) (node (lf 8634058123378647646346) (lf 129757338238984) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1135037413930598604) (lf 801722100888010760) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3514795) (lf 1062947375842476068) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3375481) (lf 945863679390810148) (lf 286727)) (node (lf 1466531) (lf 8043483061248158040088) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 945860934504169484) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 6174310408) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403029131) (lf 89620667072540) (lf 7453331375972059414570) (lf 10403029131)) (node (lf 1089973376620322978) (lf 918820090991345692) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106587207) (lf 860280998456541222) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255332411) (lf 6789068428839538032652) (lf 8255332411) (lf 8255332411))) (node (node (lf 702645114753925252) (lf 13087146048) (lf 1098986073566511160) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 119854284357684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241755165) (lf 105015709237304) (lf 6241755165) (lf 6241755165)) (node (lf 1056833) (lf 8707773006888699510796) (lf 1056833) (lf 1056833))) (node (node (lf 33537319477269) (lf 1116978477548142608) (lf 1062957271447470148) (lf 33537319477269)) (node (lf 1026932878448541828) (lf 981896876469731404) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1621361843598311524) (lf 1004421478253002834) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3359035) (lf 882786896999645204) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3441023) (lf 134154512121892) (lf 1335443)) (node (lf 15637880999) (lf 7600878297068635340824) (lf 15637880999) (lf 15637880999)) (node (lf 113813078204559) (lf 860280997248581652) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 1044932977064558600) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797112474035109892) (lf 138551552344110) (lf 7231952437086679138354) (lf 9887797112474035109892)) (node (lf 11363464594523139899412) (lf 100059182432302) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798001593970114710) (lf 105014501277734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492541) (lf 909804095509135372) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429659287) (lf 981896882039767116) (lf 1098997068682952760) (lf 14429659287)) (node (lf 68723839311931) (lf 9298276005921082507318) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 1044940129527726140) (lf 1892581) (lf 1892581)) (node (lf 3227913) (lf 765693303332306964) (lf 3227913) (lf 3227913))) (node (node (lf 6936696433977169445004) (lf 117653515960336) (lf 134154512203858) (lf 6936696433977169445004)) (node (lf 119310502125765) (lf 1135043453861691504) (lf 119310502125765) (lf 119310502125765)) (node (lf 7181262891) (lf 134155385634904) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 1044916484390486036) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 10939170832) (lf 8707664934791293583398) (lf 13221666949)) (node (lf 15906349227) (lf 109961364242456) (lf 15906349227) (lf 15906349227)) (node (lf 7583932433) (lf 122605479362580) (lf 7583932433) (lf 7583932433)) (node (lf 2039929) (lf 945859281344233480) (lf 2039929) (lf 2039929))) (node (node (lf 13892706439) (lf 878304194132918326) (lf 1098986073163857970) (lf 13892706439)) (node (lf 135801968418983) (lf 837769590141796404) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006221000) (lf 1044940128319766570) (lf 136354006221000) (lf 136354006221000)) (node (lf 1139548161054703804) (lf 801717705660317708) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 101715094462613) (lf 119857707090010) (lf 7748542341442337062972) (lf 101715094462613)) (node (lf 1564735) (lf 112157702848576) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1062957277017636932) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 7969741118750436147220) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 119852807749648) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 122608834625544) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408036) (lf 828739301008310280) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359063) (lf 846770192460890148) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13745036271623) (lf 136350381572112) (lf 8707755006783841157158) (lf 13745036271623)) (node (lf 30240126951443) (lf 109961632137244) (lf 30240126951443) (lf 30240126951443)) (node (lf 8929206034056095482002) (lf 108864469516324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 134153975185416) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161191059) (lf 963877535123947578) (lf 7231970454783723536440) (lf 14161191059)) (node (lf 66524816023577) (lf 136347495432244) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 105015306584114) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 846753701934104588) (lf 2023663) (lf 2023663))) (node (node (lf 3959644179) (lf 927825091356721168) (lf 8707908141265799938108) (lf 3959644179)) (node (lf 680003) (lf 113263120351310) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1062972120894373958) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 7969822183543728963604) (lf 3244331) (lf 3244331))) (node (node (lf 270365) (lf 1135019264605519888) (lf 270365) (lf 270365)) (node (lf 6241755211) (lf 1004384090159480844) (lf 6241755211) (lf 6241755211)) (node (lf 16040943823) (lf 945837291111350280) (lf 16040943823) (lf 16040943823)) (node (lf 3309923) (lf 891813885987192868) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1062957271447273508) (lf 1106053)) (node (lf 10773348927598900822020) (lf 83570400280600) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 105012756447244) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056519836713138) (lf 801731996492808200) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624270987) (lf 107212853215260) (lf 1098981674580410410) (lf 13624270987)) (node (lf 33538930286643) (lf 981894680399265820) (lf 33538930286643) (lf 33538930286643)) (node (lf 12617969311018801217558) (lf 1004403883113906214) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980599027) (lf 7453151215494289850380) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 112163608428579) (lf 7748542339243313807416) (lf 85771907383428)) (node (lf 138001394393267) (lf 109963377115190) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 1062954527768805432) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 1098993767195230220) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 4295344144) (lf 1099008064604700740) (lf 51131384569869)) (node (lf 118211393167559) (lf 8043744299713359953998) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 1044957723190165586) (lf 16712016103) (lf 16712016103)) (node (lf 3350935) (lf 8707754996888236507156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 10939293712) (lf 134154914824228) (lf 872488965)) (node (lf 32438747488267) (lf 837753097870065688) (lf 32438747488267) (lf 32438747488267)) (node (lf 999912930287337614) (lf 860290892853379092) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986798647) (lf 882806686598234120) (lf 7986798647) (lf 7986798647))) (node (node (lf 13758472331) (lf 102259078152244) (lf 8707691962986127622194) (lf 13758472331)) (node (lf 31339772698647) (lf 7516618798) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401625) (lf 1062954526560845862) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025499227422780) (lf 1044912086343516172) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14429642887) (lf 1117004870861127756) (lf 8707908139066776682552) (lf 14429642887)) (node (lf 35738221977629) (lf 102262098100282) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 891820491177246788) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 882786895388770324) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 138546787024912) (lf 134154914857048) (lf 846763051944411276)) (node (lf 1044953874296258756) (lf 105013292728328) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726059) (lf 129757338239068) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 1099005862360186900) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 107214866432016) (lf 7231970444888118886438) (lf 1543577607)) (node (lf 1941645) (lf 9150503878454858579992) (lf 1941645) (lf 1941645)) (node (lf 6107619411) (lf 1062972117538930708) (lf 6107619411) (lf 6107619411)) (node (lf 13872528070710259417144) (lf 1062952873400696840) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1140957193) (lf 109964250497078) (lf 1098989371698790450) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 1116992771199516724) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006106264) (lf 134153237774378) (lf 136354006106264) (lf 136354006106264)) (node (lf 1007727) (lf 6936804511016068513804) (lf 1007727) (lf 1007727))) (node (node (lf 119307817394325) (lf 136350381572208) (lf 7969939299124273365052) (lf 119307817394325)) (node (lf 516143) (lf 1117005965339246656) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 134155385471044) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 6936741465019331723284) (lf 3522847) (lf 3522847))) (node (node (lf 1269903) (lf 112163608428560) (lf 1269903) (lf 1269903)) (node (lf 129207314784459) (lf 122609640030216) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429788193594314358860) (lf 945832893064773640) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3359067) (lf 1062942977795899428) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1188963496369373188) (lf 89620398735384) (lf 1062940778773053478) (lf 1188963496369373188)) (node (lf 63225475784723) (lf 85766202359836) (lf 63225475784723) (lf 63225475784723)) (node (lf 6241804357) (lf 115461539381284) (lf 6241804357) (lf 6241804357)) (node (lf 141303956185305) (lf 134154512121864) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14161240211) (lf 107214866874426) (lf 7969840217733447778360) (lf 14161240211)) (node (lf 12416639129) (lf 117661166649396) (lf 12416639129) (lf 12416639129)) (node (lf 6241869853) (lf 1062972119552196658) (lf 6241869853) (lf 6241869853)) (node (lf 1958079) (lf 7453367388276404027404) (lf 1958079) (lf 1958079))) (node (node (lf 10537361547) (lf 1116976278524854288) (lf 909834883042984004) (lf 10537361547)) (node (lf 1728707) (lf 119860190117978) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1004418179181199434) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 1098979474080727060) (lf 3457327) (lf 3457327))) (node (node (lf 4362346513) (lf 1117005965339246608) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710789) (lf 1004393985764278284) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 1062930883167813640) (lf 70926084186217) (lf 70926084186217)) (node (lf 3228009) (lf 1044936275599491108) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1062958370958917668) (lf 1597573)) (node (lf 56628540203047) (lf 109961363750936) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713499443340) (lf 1062954524816015372) (lf 112713499443340) (lf 112713499443340)) (node (lf 1135043461982863588) (lf 882798990016725000) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 882798991627550762) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 918820093407363100) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415315) (lf 891817740720455718) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 1098959682334261260) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 119860190797914) (lf 8707773031077955321912) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 1116992771199598646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 1004410481660166204) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 1098997065730162700) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280076) (lf 136347495284752) (lf 8707908146763358076998) (lf 85837127663781805736280076)) (node (lf 118210990497927) (lf 9298140911126400680014) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241481) (lf 134155385585746) (lf 15638241481) (lf 15638241481)) (node (lf 3506497) (lf 7969939277134040809492) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 112161125400643) (lf 1062977062656868388) (lf 1409392645)) (node (lf 12550758539) (lf 927825091357048856) (lf 12550758539) (lf 12550758539)) (node (lf 647245) (lf 891817739512496148) (lf 647245) (lf 647245)) (node (lf 16712130775) (lf 972878680487821320) (lf 16712130775) (lf 16712130775))) (node (node (lf 13758603405) (lf 13086752820) (lf 846774592655032370) (lf 13758603405)) (node (lf 65424633258007) (lf 7516717102) (lf 65424633258007) (lf 65424633258007)) (node (lf 991321) (lf 860285396771553322) (lf 991321) (lf 991321)) (node (lf 139105067245757) (lf 6936723446222775697420) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13745439023113) (lf 113260637323342) (lf 7969876248729490063420) (lf 13745439023113)) (node (lf 11658630518499585720348) (lf 918836586081779770) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990891) (lf 945863686705791044) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 81370034765844) (lf 3277077) (lf 3277077))) (node (node (lf 270351) (lf 1116992771199516688) (lf 1062977062656868444) (lf 270351)) (node (lf 127557845983430) (lf 122606686879752) (lf 127557845983430) (lf 127557845983430)) (node (lf 16846250155) (lf 1062977070374420584) (lf 16846250155) (lf 16846250155)) (node (lf 3293515) (lf 882796790993436708) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2617434119) (lf 13423370256) (lf 8560136018197622521894) (lf 2617434119)) (node (lf 61026049810471) (lf 9298086838244058185752) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222074355730) (lf 122606686879780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070709319761976) (lf 972885277557686280) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 5570207763) (lf 1135014320695902262) (lf 8560262125584258891826) (lf 5570207763)) (node (lf 31339772813337) (lf 918836583665713204) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765561280206010400794) (lf 1004410480989077554) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105591) (lf 7969822179145682452492) (lf 2105591) (lf 2105591))) (node (node (lf 972865490711134356) (lf 1135043456478969976) (lf 1098993770416455740) (lf 972865490711134356)) (node (lf 11806492703664705601592) (lf 136347495825472) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 1004418178912763974) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 801722103706828820) (lf 3260709) (lf 3260709))) (node (node (lf 1564823) (lf 13422690320) (lf 1564823) (lf 1564823)) (node (lf 129206509461643) (lf 14966030344) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104127590605) (lf 1062926485121237000) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375457) (lf 882803388063301668) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006739467) (lf 918841536568459288) (lf 6936777505910978658346) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 85769423585308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241853461) (lf 12818546724) (lf 6241853461) (lf 6241853461)) (node (lf 9445854497302812360888) (lf 129749620588552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29139004497941) (lf 13423370304) (lf 1098981675519934520) (lf 29139004497941)) (node (lf 136351858475160) (lf 981896874993221684) (lf 136351858475160) (lf 136351858475160)) (node (lf 68725718605853) (lf 1004406083345154104) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 8560172032700990390284) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 837755296490422288) (lf 945863680062013508) (lf 14698111123)) (node (lf 125907840344261) (lf 1135043458961997944) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 122609103241290) (lf 16577781927) (lf 16577781927)) (node (lf 3195187) (lf 7969840197942238478356) (lf 3195187) (lf 3195187))) (node (node (lf 10805805208) (lf 1135024762163740688) (lf 10805805208) (lf 10805805208)) (node (lf 59928551710733) (lf 860288693293219852) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 97859890610184) (lf 7986896947) (lf 7986896947)) (node (lf 3195245) (lf 891816085010481188) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 1044938474622779428) (lf 548869)) (node (lf 417827) (lf 702645109048705048) (lf 417827) (lf 417827)) (node (lf 6241755149) (lf 1004411577950584844) (lf 6241755149) (lf 6241755149)) (node (lf 16443662547) (lf 111055640756232) (lf 16443662547) (lf 16443662547))) (node (node (lf 5033385995) (lf 107212585173016) (lf 7969822195638356869162) (lf 5033385995)) (node (lf 133602945163411) (lf 9150422815860589019164) (lf 133602945163411) (lf 133602945163411)) (node (lf 1531274456344330260) (lf 129757338239012) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 2056315) (lf 666609713080860684) (lf 2056315) (lf 2056315))) (node (node (lf 83417800140907063963435012) (lf 117660831105088) (lf 882806688208945208) (lf 83417800140907063963435012)) (node (lf 32439015923739) (lf 1135020364117164084) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 909832140437930040) (lf 6241755165) (lf 6241755165)) (node (lf 8658034753) (lf 8707754992490189996044) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 963856087935844368) (lf 8707836088069808390212) (lf 15944730714125)) (node (lf 918844288368394372) (lf 9298086866831360507980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642341) (lf 134153976143946) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359031) (lf 7453367392674450538516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3359103) (lf 115454895603748) (lf 1204363)) (node (lf 1035927981061849222) (lf 1116976278525083672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 122605478903828) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 945853783786012680) (lf 2023543) (lf 2023543))) (node (node (lf 9887580933094851559428) (lf 1135014318951071772) (lf 134151827849258) (lf 9887580933094851559428)) (node (lf 33538661720085) (lf 981870488190664732) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 1004418176765280294) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9298289549712696230074) (lf 846753699786424332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893331) (lf 138551888470140) (lf 972878680756518968) (lf 10268893331)) (node (lf 1548349) (lf 9150512902146787754038) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 972882535489667132) (lf 843811) (lf 843811)) (node (lf 3350935) (lf 1099005861823315980) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 13422198800) (lf 134153975332938) (lf 88521223348365)) (node (lf 8486430125394151096454) (lf 1117010363386036310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1062968272133914712) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 8560262109091584475156) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 107212852920336) (lf 6936777503711955402790) (lf 4630814725)) (node (lf 1400973) (lf 1134990677303099416) (lf 1400973) (lf 1400973)) (node (lf 7583948817) (lf 972882532805312532) (lf 7583948817) (lf 7583948817)) (node (lf 16577781943) (lf 882808885621522440) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239495) (lf 7516741684) (lf 7969876243231931924530) (lf 3154239495)) (node (lf 101717107957927) (lf 119854284357678) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441666201) (lf 972882534281707562) (lf 119311441666201) (lf 119311441666201)) (node (lf 9445872513900345131196) (lf 6936777489418304241676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210772) (lf 1117010366271782998) (lf 891816086486958140) (lf 84628054252200188107210772)) (node (lf 139100906021021) (lf 136352864600128) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 122608700588100) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 6789149498030877360148) (lf 3490073) (lf 3490073))) (node (node (lf 10551816850932691550222) (lf 112155286831120) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 58829174300683) (lf 107764957872136) (lf 58829174300683) (lf 58829174300683)) (node (lf 68727060930661) (lf 666609712007053320) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391829) (lf 1062940778772611108) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355901063) (lf 117660831105040) (lf 8707745999584586399782) (lf 13355901063)) (node (lf 91277957943849737030778894) (lf 9298140881439586730008) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 981902380672499858) (lf 105015977410596) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775325369) (lf 134153706717192) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 8707908135768241799218) (lf 10134659219)) (node (lf 35737953542169) (lf 117653516058676) (lf 35737953542169) (lf 35737953542169)) (node (lf 999919527894007962) (lf 1004418177570586674) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056431) (lf 7231970430594467725324) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 83567178874896) (lf 1044938474623041596) (lf 1269787)) (node (lf 565315) (lf 1117004871196672076) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1044943978019749958) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 7231952420594004721684) (lf 3309863) (lf 3309863))) (node (node (lf 2214830105) (lf 981896874993221648) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 16376127496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 828743699054886920) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 134152364376100) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548871) (lf 3424633) (lf 972885277557686308) (lf 548871)) (node (lf 1315079680977813508) (lf 702645112269930520) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59928551661581) (lf 1004418175020449804) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 127550328438792) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476770955) (lf 878301993364799516) (lf 7969840210036866383914) (lf 11476770955)) (node (lf 1089971177395601554) (lf 85769423683612) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 65426781003847) (lf 860285396503117862) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255266907) (lf 6936642381429482881036) (lf 8255266907) (lf 8255266907))) (node (node (lf 702645114753925252) (lf 136350381572160) (lf 7969885253729721565240) (lf 702645114753925252)) (node (lf 94905178124558541550600218) (lf 1135026961187029044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369885) (lf 122607895281720) (lf 8389369885) (lf 8389369885)) (node (lf 17249050873) (lf 1098989369148653580) (lf 17249050873) (lf 17249050873))) (node (node (lf 33537050976269) (lf 1134992876326060048) (lf 134153572679748) (lf 33537050976269)) (node (lf 1630279) (lf 9298140910026889052236) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098150) (lf 115461539463250) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3391803) (lf 8560172037099036901396) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3473791) (lf 118753430536228) (lf 1597587)) (node (lf 1908921) (lf 819738702581776408) (lf 1908921) (lf 1908921)) (node (lf 131405532717199) (lf 1004396185324437524) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 1062947375842476040) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797112474236461060) (lf 100066497314868) (lf 7305739413381651562546) (lf 9887797112474236461060)) (node (lf 11363464596172608667668) (lf 102258474123310) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1777753) (lf 122606687322150) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 945832893064970252) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 112161125695564) (lf 1044936275599786040) (lf 12282159251)) (node (lf 33539064504349) (lf 109963645550650) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925349) (lf 1044957721713770556) (lf 1925349) (lf 1925349)) (node (lf 3293449) (lf 801722100888141844) (lf 3293449) (lf 3293449))) (node (node (lf 720662262378037388) (lf 119852807651344) (lf 1099005866520936530) (lf 720662262378037388)) (node (lf 128106595147973) (lf 127558314950719) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 127556167467100) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 1062930883168403476) (lf 3211591) (lf 3211591)))) (node (node (node (lf 107762072780933) (lf 4496719888) (lf 1098976176753754150) (lf 107762072780933)) (node (lf 15906201741) (lf 1117002668952191000) (lf 15906201741) (lf 15906201741)) (node (lf 925713) (lf 1044940126843371540) (lf 925713) (lf 925713)) (node (lf 66528440295513) (lf 972880879511109640) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 113259295359110) (lf 100066497396790) (lf 8707755013380910923826) (lf 113259295359110)) (node (lf 7010591510958326464662) (lf 100059853537332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374549144) (lf 1044957720505810986) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153060609204256956) (lf 8560090967907697573900) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 119307280507029) (lf 119859854573658) (lf 7969903270327254335548) (lf 119307280507029)) (node (lf 532543) (lf 1117004865827602496) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1062972120760156228) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 8707610881700160389140) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 7516717072) (lf 1564833) (lf 1564833)) (node (lf 120410416455883) (lf 111063492804616) (lf 120410416455883) (lf 120410416455883)) (node (lf 13429734148749317144652) (lf 846753699786227720) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3408215) (lf 891806189405683748) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9739988966106397196292) (lf 136352529055760) (lf 1098987171870195750) (lf 9739988966106397196292)) (node (lf 63225610018867) (lf 85769423536156) (lf 63225610018867) (lf 63225610018867)) (node (lf 6241853523) (lf 122608834625572) (lf 6241853523) (lf 6241853523)) (node (lf 136905641238745) (lf 972892974139195400) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013723795) (lf 981886984287633466) (lf 7305757431078695960632) (lf 12013723795)) (node (lf 11511056563710617616408) (lf 138546787123252) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 761947) (lf 122607492628530) (lf 761947) (lf 761947)) (node (lf 2023647) (lf 8560136003903971360780) (lf 2023647) (lf 2023647))) (node (node (lf 3959644171) (lf 963853888912556048) (lf 1099005865044541500) (lf 3959644171)) (node (lf 1614019) (lf 1117005970708299854) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 134153707708486) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 828743701471100948) (lf 3309867) (lf 3309867))) (node (node (lf 2214797329) (lf 963883575726948368) (lf 2214797329) (lf 2214797329)) (node (lf 7315497035) (lf 105012755988492) (lf 7315497035) (lf 7315497035)) (node (lf 16040911055) (lf 972858889278226440) (lf 16040911055) (lf 16040911055)) (node (lf 3342691) (lf 945857082320945188) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 134153572483108) (lf 1138821)) (node (lf 10773348927598900822020) (lf 819738698689445912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 122604942491660) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028083) (lf 828753594659684360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476885643) (lf 918823944650850332) (lf 7305793452179133595690) (lf 11476885643)) (node (lf 31339638579237) (lf 109961632677916) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104419557713788950) (lf 860290894061338662) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599019) (lf 666609716838957068) (lf 16980599019) (lf 16980599019))) (node (node (lf 85772108734596) (lf 112163609403468) (lf 7969903268128231079992) (lf 85772108734596)) (node (lf 138001394393243) (lf 918834384642506806) (lf 138001394393243) (lf 138001394393243)) (node (lf 761945) (lf 1062972119954849848) (lf 761945) (lf 761945)) (node (lf 3195139) (lf 972854491500707852) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 13422149648) (lf 1098997069622476870) (lf 85835946946058649289785356)) (node (lf 127007486189767) (lf 963883577471844430) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257865) (lf 1062964973599031378) (lf 15638257865) (lf 15638257865)) (node (lf 3375425) (lf 1098987170662236180) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 89620667195420) (lf 127550328897572) (lf 1409359877)) (node (lf 58827831894059) (lf 9297996766251510611992) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998050958) (lf 1004406080929234964) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 891813885987192840) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537246853) (lf 107214866432052) (lf 1098979476093993010) (lf 10537246853)) (node (lf 65424767508519) (lf 102262098051118) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901719) (lf 1062972118746890278) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672121417788) (lf 1062926485121433612) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429905047) (lf 1135019269370642508) (lf 1099005864776106040) (lf 14429905047)) (node (lf 68723839311925) (lf 109963645943866) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 1004411581708681284) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 891794094777729044) (lf 3244301) (lf 3244301))) (node (node (lf 846764701413179532) (lf 100059853537296) (lf 8707908156658962727000) (lf 846764701413179532)) (node (lf 118760746303684) (lf 12818087944) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943819) (lf 16376127580) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 1099008061383475220) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2617319431) (lf 10939269136) (lf 7453331373773036159014) (lf 2617319431)) (node (lf 15906349197) (lf 7896134288639582126104) (lf 15906349197) (lf 15906349197)) (node (lf 7718232147) (lf 134153237594132) (lf 7718232147) (lf 7718232147)) (node (lf 13872528070710259286072) (lf 134153035546632) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 2214731785) (lf 927848737836482614) (lf 7969939293626715226162) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 1135007169977434164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1004403883919212594) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 7231952416195958210572) (lf 974959) (lf 974959))) (node (node (lf 119309428007061) (lf 136352529055856) (lf 945859282015502396) (lf 119309428007061)) (node (lf 1564859) (lf 1135020364117164096) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 909835989198389318) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 1098971777499217940) (lf 3178789) (lf 3178789))) (node (node (lf 1564827) (lf 113263120072720) (lf 1564827) (lf 1564827)) (node (lf 120410282221707) (lf 118760074313736) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127639757) (lf 972854491231649800) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391835) (lf 134151827439652) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188963496839159814) (lf 107212584779800) (lf 134151559413798) (lf 1188963496839159814)) (node (lf 32439284424723) (lf 109961632186396) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241804309) (lf 122609640030244) (lf 6241804309) (lf 6241804309)) (node (lf 141303956054201) (lf 118753430536200) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161436819) (lf 1116994973108994106) (lf 846777891189915704) (lf 14161436819)) (node (lf 16711622839) (lf 13422690356) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 134153237839922) (lf 6241869901) (lf 6241869901)) (node (lf 9445859000902036996286) (lf 7748515293456293724172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550643867) (lf 1134990677302771728) (lf 8707773037675025088580) (lf 12550643867)) (node (lf 1613893) (lf 1135026966287581274) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 972888583004946506) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 7231970434992514236436) (lf 3506479) (lf 3506479))) (node (node (lf 270353) (lf 1135020364117164048) (lf 270353) (lf 270353)) (node (lf 42336231399437) (lf 860280996711710732) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194665) (lf 134150350864392) (lf 7584194665) (lf 7584194665)) (node (lf 3309929) (lf 1062950674377408548) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 134153706717220) (lf 1138823)) (node (lf 56628003266567) (lf 918817891967991832) (lf 56628003266567) (lf 56628003266567)) (node (lf 1062962225558880396) (lf 1062972117002059788) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 138555110105330) (lf 134151827439624) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1155085) (lf 981874339434151964) (lf 8560172049193664806954) (lf 1155085)) (node (lf 29140480991253) (lf 9298077833243826683932) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 1004411579695415334) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 747674506507878412) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 13423108208) (lf 7969939296925250109496) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 1135007169977516086) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827459) (lf 891817742196850748) (lf 827459) (lf 827459)) (node (lf 3285391) (lf 1044912086343974924) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 138546786975760) (lf 1099005865715630150) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 1117005965339525198) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016073) (lf 118760074346584) (lf 16712016073) (lf 16712016073)) (node (lf 3522881) (lf 945837291782946836) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 10939662403) (lf 134155988697124) (lf 2483134469)) (node (lf 15772115115) (lf 963853888912883736) (lf 15772115115) (lf 15772115115)) (node (lf 7583948877) (lf 1004411578487455764) (lf 7583948877) (lf 7583948877)) (node (lf 16712130743) (lf 101161244229640) (lf 16712130743) (lf 16712130743))) (node (node (lf 918820095354028164) (lf 13423370292) (lf 8560136024794692288562) (lf 918820095354028164)) (node (lf 65424633159703) (lf 13422690350) (lf 65424633159703) (lf 65424633159703)) (node (lf 729113) (lf 860288695306485802) (lf 729113) (lf 729113)) (node (lf 141304224719085) (lf 7231871351402665394188) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759285257) (lf 113262784806990) (lf 882808887232200764) (lf 31337759285257)) (node (lf 11658900736126696767516) (lf 9298077849736501100602) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1925283) (lf 1004418178778546244) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 1044916484390027284) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 102258876825616) (lf 134155988697180) (lf 221207)) (node (lf 127557845983428) (lf 105014769303560) (lf 127557845983428) (lf 127557845983428)) (node (lf 15772246187) (lf 134155988697151) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 891803990382395428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4765048839) (lf 112161125400592) (lf 8707709970787567370278) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 963853890657894424) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 133605361377491) (lf 105014769303588) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775554793) (lf 107758314094600) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422740499) (lf 107214866481210) (lf 1098997068280299570) (lf 3422740499)) (node (lf 66524279136309) (lf 102262098051124) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388745191374874) (lf 891817741525762098) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105583) (lf 828739303424589836) (lf 2105583) (lf 2105583))) (node (node (lf 7969822190145161576596) (lf 702645106632753168) (lf 972880879779774524) (lf 7969822190145161576596)) (node (lf 96718788228421268288241696) (lf 138546787516480) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 972886383981690950) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 8560090972305744085012) (lf 3309861) (lf 3309861))) (node (node (lf 1826967) (lf 136352864600080) (lf 1826967) (lf 1826967)) (node (lf 8634058124478226456770) (lf 127556167467016) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980484325) (lf 134149813927944) (lf 16980484325) (lf 16980484325)) (node (lf 3408225) (lf 972875381952888868) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1812045835) (lf 927848735823216664) (lf 7969795174040592597034) (lf 1812045835)) (node (lf 92487031319405306755432466) (lf 1134992876326256668) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973254165) (lf 14966030372) (lf 5973254165) (lf 5973254165)) (node (lf 9445854497302812229816) (lf 16375316488) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1946361877) (lf 112161125400640) (lf 7305793459875714990136) (lf 1946361877)) (node (lf 1531963) (lf 112157702848564) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 882810542673657912) (lf 761933) (lf 761933)) (node (lf 1056893) (lf 8707745985290935238668) (lf 1056893) (lf 1056893))) (node (node (lf 12550627467) (lf 85766202163216) (lf 8707809066472044118084) (lf 12550627467)) (node (lf 112713432342661) (lf 7896134317226884448332) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 1044946177043005514) (lf 15503777959) (lf 15503777959)) (node (lf 3227955) (lf 846758099980615700) (lf 3227955) (lf 3227955))) (node (node (lf 1335331) (lf 1135026961187029008) (lf 1335331) (lf 1335331)) (node (lf 6241755205) (lf 1004403881369075724) (lf 6241755205) (lf 6241755205)) (node (lf 8255332403) (lf 101158828146696) (lf 8255332403) (lf 8255332403)) (node (lf 3244397) (lf 909830483788398628) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 1062952873400696868) (lf 90119)) (node (lf 1368227) (lf 900805697581842456) (lf 1368227) (lf 1368227)) (node (lf 7315496973) (lf 909832137485139980) (lf 7315496973) (lf 7315496973)) (node (lf 16443662515) (lf 115454224138248) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033517067) (lf 1116982327987077144) (lf 8560118005998136262698) (lf 5033517067)) (node (lf 133603213598867) (lf 9297996768450533867548) (lf 133603213598867) (lf 133603213598867)) (node (lf 1531274456746983444) (lf 16376127524) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 8389615707) (lf 6124985642184786214924) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657363) (lf 119859854393408) (lf 8560172056890246201400) (lf 86321931657363)) (node (lf 67623924949035) (lf 981902372551442484) (lf 67623924949035) (lf 67623924949035)) (node (lf 8389369885) (lf 945860937456959544) (lf 8389369885) (lf 8389369885)) (node (lf 1056881) (lf 1098987170125365260) (lf 1056881) (lf 1056881))) (node (node (lf 33537051025421) (lf 981870486713761808) (lf 1098997069488259140) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 963882477960216652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196226605860044900) (lf 134155385520202) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 7748515297854340235284) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3383707) (lf 1044950569250865188) (lf 1335435)) (node (lf 1515687) (lf 819738699360550936) (lf 1515687) (lf 1515687)) (node (lf 5302214727) (lf 860278798225293332) (lf 5302214727) (lf 5302214727)) (node (lf 8121147507) (lf 972875381952888840) (lf 8121147507) (lf 8121147507))) (node (node (lf 9887797105876965343236) (lf 13086752814) (lf 1099005863836581930) (lf 9887797105876965343236)) (node (lf 11363464596172608782356) (lf 9298140883638609985564) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9076798002144061571222) (lf 972882534013272102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 882782497342259212) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 927853686511222860) (lf 8560262128882793775160) (lf 10268893319)) (node (lf 35738222026805) (lf 9150548930943806783542) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 105015977672764) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 1099008060846604300) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638229) (lf 112155286732816) (lf 8707836095766389784658) (lf 103914654638229)) (node (lf 8486466154191170060422) (lf 1135026961187209306) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1062972122102333528) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 8707836061681529323540) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 10939121680) (lf 7231925408891845099558) (lf 10000375941)) (node (lf 1941675) (lf 918844285347528728) (lf 1941675) (lf 1941675)) (node (lf 925773) (lf 1004421474092253204) (lf 925773) (lf 925773)) (node (lf 16577650871) (lf 891816085010481160) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 138549404860468) (lf 882803389674061874) (lf 5301985295)) (node (lf 101717107957911) (lf 136347495825454) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043033) (lf 105014769713194) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153060609606975676) (lf 7748434228663000907788) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84628054252196339615170568) (lf 1117010368419266646) (lf 8560181066288524214332) (lf 84628054252196339615170568)) (node (lf 16980091037) (lf 138551887888448) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 1044942878508122180) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 6936723450620822208532) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 113254932676624) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 122608700391432) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 76968229961736) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424597) (lf 134151558971428) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13356032135) (lf 119857706909712) (lf 1098986072358551590) (lf 13356032135)) (node (lf 1466419) (lf 1116976278525575192) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 107764957872164) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283625) (lf 972888576092618760) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10403094675) (lf 927848738104918074) (lf 1099005864373452850) (lf 10403094675)) (node (lf 66524816023605) (lf 119852807749684) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126021967331868826) (lf 972882534818578482) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056415) (lf 7748479264659274694668) (lf 2056415) (lf 2056415))) (node (node (lf 3959660571) (lf 109961363521552) (lf 1062952873400959036) (lf 3959660571)) (node (lf 581699) (lf 1135019269706186828) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1044957722384859206) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 7453313349478921994260) (lf 3326247) (lf 3326247))) (node (node (lf 2214830097) (lf 112157702848528) (lf 2214830097) (lf 2214830097)) (node (lf 1679437) (lf 16376389640) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 846758097832804360) (lf 7584210991) (lf 7584210991)) (node (lf 3162467) (lf 846777889042399268) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 107758314094628) (lf 548883)) (node (lf 1315106070263537698) (lf 9297861658262689251352) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 59929625468941) (lf 972882532268441612) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 129749620129800) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624254603) (lf 837759151358033948) (lf 846770194608521258) (lf 13624254603)) (node (lf 1089973376418857106) (lf 1134992876326354972) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 47834326425623) (lf 1004400584578973734) (lf 47834326425623) (lf 47834326425623)) (node (lf 8255266875) (lf 7231790286609372577804) (lf 8255266875) (lf 8255266875))) (node (node (lf 85772108734610) (lf 136352529055808) (lf 8560181064089500958776) (lf 85772108734610)) (node (lf 103916399648939) (lf 136347495825460) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 1044940129259290680) (lf 1827035) (lf 1827035)) (node (lf 17249042680) (lf 945832893736435724) (lf 17249042680) (lf 17249042680))) (node (node (lf 51129237020685) (lf 3490037776) (lf 8707908145663846449220) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 1117004865827897420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098148) (lf 122609640112210) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3244349) (lf 8707745989688981749780) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 1044953867785797668) (lf 7158066364012550996100)) (node (lf 15570763942) (lf 9150404799263056248856) (lf 15570763942) (lf 15570763942)) (node (lf 131405532684431) (lf 860285395295158292) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986896983) (lf 134152364376072) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537246859) (lf 100060054863924) (lf 7748461271151486107698) (lf 10537246859)) (node (lf 1499191) (lf 4295393326) (lf 1499191) (lf 1499191)) (node (lf 729175) (lf 1044940128051331110) (lf 729175) (lf 729175)) (node (lf 14020102025499227553884) (lf 972854491231846412) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642899) (lf 112163273179212) (lf 1062950674377703480) (lf 14429642899)) (node (lf 68723570860085) (lf 918836583665762362) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990885) (lf 1062972120223285308) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 828743699055018004) (lf 3326217) (lf 3326217))) (node (node (lf 846764701413228692) (lf 7516618768) (lf 1099008065544224850) (lf 846764701413228692)) (node (lf 128107668906183) (lf 105012755791880) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846266603) (lf 127558314950748) (lf 16846266603) (lf 16846266603)) (node (lf 3227975) (lf 134150351454228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 100066497314832) (lf 7969822193439333613606) (lf 1105927)) (node (lf 1548429) (lf 7896125281440327368728) (lf 1548429) (lf 1548429)) (node (lf 1513271052682756112) (lf 1044957719029415956) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 66527500640313) (lf 103360267517960) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1140973581) (lf 107214598045750) (lf 1098987172675502130) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 109963377033268) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006220952) (lf 1062954526829281322) (lf 136354006220952) (lf 136354006220952)) (node (lf 1056887) (lf 8707664920497642422284) (lf 1056887) (lf 1056887))) (node (node (lf 119309428007063) (lf 1117012565295038554) (lf 909830484996472892) (lf 119309428007063)) (node (lf 516155) (lf 1135019264605519936) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 134153572483135) (lf 7315693605) (lf 7315693605)) (node (lf 3440927) (lf 1098969578475929620) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 136347495432208) (lf 1826977) (lf 1826977)) (node (lf 129206509478091) (lf 122609103093768) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788193594314408012) (lf 882782497342062600) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3424599) (lf 93464662720548) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 138549404860432) (lf 8707836071577133973542) (lf 9739988966106397196292)) (node (lf 32439150206995) (lf 819740897712701468) (lf 32439150206995) (lf 32439150206995)) (node (lf 5973368901) (lf 111063492804644) (lf 5973368901) (lf 5973368901)) (node (lf 136905641238713) (lf 1044950569250865160) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 981891933633462330) (lf 7453331383668640809016) (lf 14161207443)) (node (lf 11511308765289750364184) (lf 112163608428596) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6241869901) (lf 1044940128856637490) (lf 6241869901) (lf 6241869901)) (node (lf 2023615) (lf 8707709956493916209164) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 981868287690473488) (lf 7969885260326791331908) (lf 6107389979)) (node (lf 1630403) (lf 117661166862422) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 134155385487430) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 8560117993903508357140) (lf 3359023) (lf 3359023))) (node (node (lf 4362346521) (lf 981897974504865808) (lf 4362346521) (lf 4362346521)) (node (lf 5167996941) (lf 122604942032908) (lf 5167996941) (lf 5167996941)) (node (lf 131407344877774) (lf 81370034634760) (lf 131407344877774) (lf 131407344877774)) (node (lf 3178857) (lf 972878680487821348) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 972886377069330468) (lf 1204357)) (node (lf 1368103) (lf 837753097467363352) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 1044940126306500620) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104933028069) (lf 828755793682972680) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 918841536836894748) (lf 7453367404769078444074) (lf 13624369291)) (node (lf 31339638579221) (lf 1135017067730141212) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419557713690646) (lf 882810541465698342) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599003) (lf 8559955859918876213260) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 113263121031246) (lf 909828285973217336) (lf 1237015)) (node (lf 102816351084699) (lf 927841584031465526) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337443753328672) (lf 134153237889080) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3219847) (lf 8560262104693537964044) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 112155286683664) (lf 1062958370959097926) (lf 85837127537679366701088780)) (node (lf 113812943986823) (lf 9150548944137946316878) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904835899593) (lf 1062972121699680338) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408193) (lf 8707773011286746021908) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 10939293760) (lf 129749620588580) (lf 2483101701)) (node (lf 10994736874783047434250) (lf 109961363849240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 882810540257738772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 909828284765110280) (lf 16712130803) (lf 16712130803))) (node (node (lf 112710479093893) (lf 10939269172) (lf 7231970451485188653106) (lf 112710479093893)) (node (lf 30239992635415) (lf 13422297134) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401625) (lf 134153237741606) (lf 5973401625) (lf 5973401625)) (node (lf 14020102025498287898684) (lf 134149814124556) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 7896026202252887867526) (lf 963883583041880142) (lf 1099008063799394360) (lf 7896026202252887867526)) (node (lf 68723839311901) (lf 1135017069743407162) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 909834889686761540) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 945837291111481364) (lf 3293453) (lf 3293453))) (node (node (lf 270363) (lf 109963377033232) (lf 1099005866923589720) (lf 270363)) (node (lf 127556839325892) (lf 14965571592) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040943787) (lf 16376389724) (lf 16040943787) (lf 16040943787)) (node (lf 3195211) (lf 828753594659684388) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4764803079) (lf 13086752784) (lf 7969840207837843128358) (lf 4764803079)) (node (lf 129754989936780) (lf 927825093638864920) (lf 129754989936780) (lf 129754989936780)) (node (lf 7718264915) (lf 134155385077780) (lf 7718264915) (lf 7718264915)) (node (lf 13872496543862660726840) (lf 909834881834975240) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1204243) (lf 100066497790006) (lf 1098993769745367090) (lf 1204243)) (node (lf 1515577) (lf 102258876825652) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 1004406082942500914) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889000144529899582) (lf 7453313345080875483148) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 119309428072601) (lf 138549404860528) (lf 8560235109484052758588) (lf 119309428072601)) (node (lf 1564855) (lf 1117010363385823296) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 1004413780866187334) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 7231925398996240449556) (lf 3195173) (lf 3195173))) (node (node (lf 1826971) (lf 117661166649360) (lf 1826971) (lf 1826971)) (node (lf 129206375243915) (lf 122610042732552) (lf 129206375243915) (lf 129206375243915)) (node (lf 16980484331) (lf 76971988058120) (lf 16980484331) (lf 16980484331)) (node (lf 3490139) (lf 828760191729549348) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188963496839159812) (lf 109964250251288) (lf 1099005863568146470) (lf 1188963496839159812)) (node (lf 63225878470707) (lf 918820090991247388) (lf 63225878470707) (lf 63225878470707)) (node (lf 5570600981) (lf 118760074313764) (lf 5570600981) (lf 5570600981)) (node (lf 136904835801273) (lf 134154914824200) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7748434236364146507923) (lf 1135014320964337722) (lf 8560136028093227171896) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 138551887888436) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369947) (lf 134155385323570) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 7969876222341210996748) (lf 2105473) (lf 2105473))) (node (node (lf 14698127515) (lf 85764994203664) (lf 1098989372906750020) (lf 14698127515)) (node (lf 5167947781) (lf 136352864600176) (lf 5167947781) (lf 5167947781)) (node (lf 16040911015) (lf 1004421477716131914) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 7305757411287486660628) (lf 3522863) (lf 3522863))) (node (node (lf 532513) (lf 117655261069328) (lf 532513) (lf 532513)) (node (lf 59929625469003) (lf 860285394758287372) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161132323242088) (lf 91262015537160) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342697) (lf 134152767078436) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 972888576092618788) (lf 1204359)) (node (lf 10847144912192639614982) (lf 963853888912785432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129756131049612) (lf 134153237528588) (lf 129756131049612) (lf 129756131049612)) (node (lf 136355885498596) (lf 828760191729549320) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 15944059559947) (lf 981891931620196380) (lf 909820589391822890) (lf 15944059559947)) (node (lf 33538930286629) (lf 8043708243428550230044) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 909832139229970470) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 765688905285795852) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659603) (lf 13423370352) (lf 945857082992246840) (lf 5838659603)) (node (lf 9224227824150620029082) (lf 109963377508406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 1004411581171810364) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 1062926485121892364) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 100059182432272) (lf 1098993771355979850) (lf 85837127663781805736230924)) (node (lf 118211393151111) (lf 1135020364117442638) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 122610042765400) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3547567) (lf 8707809040083765051412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 89620398407696) (lf 134156257165348) (lf 4630618117)) (node (lf 15771984011) (lf 981868287690801176) (lf 15771984011) (lf 15771984011)) (node (lf 5302231057) (lf 909832138022010900) (lf 5302231057) (lf 5302231057)) (node (lf 16577880279) (lf 1044936275599491080) (lf 16577880279) (lf 16577880279))) (node (node (lf 1171471) (lf 112163272884276) (lf 8707709977384637136946) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 112157702848558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901657) (lf 882810541734133802) (lf 8120901657) (lf 8120901657)) (node (lf 141304224719037) (lf 747674510131773452) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48929945329673) (lf 1135020368882270286) (lf 8560172059089269456956) (lf 48929945329673)) (node (lf 11658900734477227950108) (lf 927843785336537146) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990851) (lf 972885284470063172) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 1062930883167944724) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 963872580610506768) (lf 134156257165404) (lf 221199)) (node (lf 1663051) (lf 105015306240008) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 134155989409896) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211601) (lf 972868784883023908) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 112163272884240) (lf 1098981674311974950) (lf 11208351879)) (node (lf 11142328850567594852390) (lf 9150548914451132366872) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410953375891) (lf 122606955348004) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554777) (lf 1044942872669356040) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422773267) (lf 109964250529850) (lf 1044932977064902706) (lf 3422773267)) (node (lf 35737953558553) (lf 1135009369000722484) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765696388745191309338) (lf 1004411580500721714) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105567) (lf 8560117989505461846028) (lf 2105567) (lf 2105567))) (node (node (lf 972878684850667668) (lf 83566373568528) (lf 8560262131081817030716) (lf 972878684850667668)) (node (lf 11806492703664705601568) (lf 1135043453861691456) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1099008067021611204) (lf 1004421477447696454) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326245) (lf 8707664924895688933396) (lf 3326245) (lf 3326245))) (node (node (lf 1564815) (lf 138551887888400) (lf 1564815) (lf 1564815)) (node (lf 8043708269824413548682) (lf 127558314950664) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 81366276538376) (lf 15906676941) (lf 15906676941)) (node (lf 3440993) (lf 97862709297188) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885787659) (lf 963859940656201752) (lf 1098976177022189610) (lf 2885787659)) (node (lf 92487031319406406267060242) (lf 837755296893321244) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6241689621) (lf 127556167467044) (lf 6241689621) (lf 6241689621)) (node (lf 9187586568371679461560) (lf 1062977062656868360) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3556974613) (lf 112163272884288) (lf 7453367412465659838520) (lf 3556974613)) (node (lf 33539064487979) (lf 1135019264605519924) (lf 33539064487979) (lf 33539064487979)) (node (lf 1024093) (lf 1004410481391730744) (lf 1024093) (lf 1024093)) (node (lf 8658067521) (lf 1098986070613721100) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 109961631989776) (lf 1098993770953326660) (lf 14698111115)) (node (lf 125907571875973) (lf 8043708269816829296716) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 1044957722653294666) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277107) (lf 8560136008302017871892) (lf 3277107) (lf 3277107))) (node (node (lf 303139) (lf 136347495825424) (lf 303139) (lf 303139)) (node (lf 7315497029) (lf 882810539720867852) (lf 7315497029) (lf 7315497029)) (node (lf 7718199347) (lf 103358119837704) (lf 7718199347) (lf 7718199347)) (node (lf 3309933) (lf 945859281344233508) (lf 3309933) (lf 3309933)))))))
set_option maxRecDepth 524288 in
private def p35008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114c26e52eb8d320c7295cd2b920163ccc23a900ea5d3144426552e786ae04a416652e58fbe2036407880ca5c707ac2808516a5c339446ec818d1be137be9708def0322064c6e24def9bde06346eb52e19bce37340c78e4ea5bf3e448c3847122fd4b767d7918d08ee46aa96dc6db0dc61b0a233c61108cd4b660b980af03554b5e2888643073212a296acc571b3611dc6a952d39f06456c23b914288cf03d423352d18e16145c92d835ea59f05a422984da863f0d5418f52cd838e07440ac52cb839e07740ac52c981d611a2963d2c708e611b480652c7a04611e480552c58a22133a2bdc50f0a22118a2bbc57b0aee1bd213dc20504f54b0e23884771cb54b060fc8158a57f0dcc0758466a57b11dc8aa52bb8d320c7a95cd2b91e6e11cc79d52b988fe11dc81252b786e6119a95ac56500ae162c959c0730feb1fd4396c7d90e594ac68b8842722ed4abe0608262a55b15a42fd82b90a52087c39287ec86430d5419052ab86aa1a6419052a982ea06c2953c5490b153c2e101807f04710fde78583f71df20fcc78f43f79e160fdc1f88efc87ef0fdc785cf0b1e1210247794aeb880a10041f7917295a7169c101807f250a08e49098730944b28bc50aca15144a2b341758ad2944b0b7c1718aea942b28bc5128a1505c22862952c6e30db21a02951c6fb0d654a8609584a6a53f0d54301860706451df61b485ab0efa4a5a94ec3f907ea462a94dc1c703a2056a94cc3550c06181c18e52978406021c11c47a78fb21e9a94ac1c703a2058239ec7d90e791cfe3c9873ea52710242058ddaa52339f423a8e72a51f040c0cc528d8976145a945c5e706a6030413052898dfe0d72366c0bb015e1b3402f802ea50f0d941ff854d06f14a1603f923ea507153c2d3820300fe48dc11b9281a4261d5293fd2650e1a1bd293ec36f0a2614441d4527b828604fc7b24779902a1de293cd0150a9e464a0b1c5430c2a178a0afc15f0392058a93bc0f508d50b061a882c0a4eb1ca43d15259869a4962939c03906f10a1601791f9050a0b42938c08f07bd49be0bb817307bd49b6226844113c149ae3ca876f904e1dba934c7dd0e8f20743a3526782560582932c6950d26150a931c5b50bdd498604783e0a4bf023c1f1525d868e1b2a92dc79b0fc31f8c3f0525983ee0d8292bc69102de0c2a92ac50f06aa1a8c37a525380960e1a928c61101ea0a320dac6010a8618e430f41b38366071c0da52398a5248e42e842138a96084a927c56b00ba0e42926c211249701c4924c7570e53205c394524381d2011c0d481128d07015c09c80728cff1a0c36d867e8e2f109410887570e2e1efc2039242a48f08442e792458ffa1d623e5d2070b911d063e588270e8148a6914912aa487034c2fa844ea483084438dc7590e361cd491fc033080e48f606980a6a477094c76d52398ff220543f3420f83fe083a91bc1ff007a085291ac5a50b9948ce2d385cca4630de42e8922f8f4a1ff640487fca45717d42c452298ab244a49158fef0aba440c02292288e431e9c390922d8eba0842915c75d0e421e9c7f7855d220601141b2854507fe0de2914c54504211ed6323813505a11c4e3da87130eaa0842913c7a50e361ff4912c5f50b99488e3da88150ea9488630786a3051d487e3238135094d1cee3ad88030e7548763da88150e61486e32e86670de9485e02483868ce71d143f18810822b1a5c273410f822a005c087400587da0012331c6630ce61bd22e9c371242d173e2e9851b0b9d48662d283f70ba1485e2de809907c10e261b683b10711483e350831ca40f147c2c451f181ce03940f051cf8aca483c904438586da0e12366c1a1034a02bc0f080e5239d1b2e36586d90d99473e10380bd005e06840d291ce8ecf082c8f84005800a000c90344358a2610d2392c7250ecd480e3b287b18fb21ec23b4d2030ed1485640a87b487170db41c547ab8e261eaa8ffc36d23fd484e40a8768a4230094089520f8f62162c39087f4a41b1eb43db520b82560782904c00500021fc62b2838e8eff1c5c3f8471d8e3a1dfa3d6c7170f59481e2d283c8a40b0db41c447638ec6205c3bd477d87921df43b65203902a1fe2900c8170ec547fe2ae838a8f7703a4089477d8e421eea3b0c8150ec11dae3be88090ed547f60758112a3f704bc099802ea3f304c4096802ea3ef049c092802e96371a5c0bb84e69487143c1e6843486bf0d341af462381d20a3230ec6230a5e1872517ca2f14860ba416e8a26948728bc58d82db148528be17382d905ca28ba8fac4bd0976297e2578a5ea3e747cc2368479220147ce8818473223947c60748607051947be0e481d1036147b68f6910507ea445a8f6c3f9081643fa8f5ca53096e2e228f4c1f9025205828f3c17302ee0f8a8f2d1e52236103487f51e587f60fd488451e38396074c0d851e188e6448a8efd1df1dde102c8b351df881a1024775421183fe08428ecc2070a6e0a0c11251d7a3ae476480482952181475e8eb8293053e3f928eec4531251476e37086d902ea0c7a8ecd0fb23af3fdc14c90b4a3ab11344e951d38892276a8e8c05f239f018c0f051cd85e604a40af51c38092470a8e5c0470225472623784791f39471e8e391c9006600dc74251c9a38e377c01e8dc4a38f00d401d80411b8d47168e28f19081646c28e2c40d08123c528e1c4130715) (ReplayFast.packedGroup 6 0x4ef69de817b05114f1e1268320a78b156430d53c380aa087a9e0c1d905a94ef692893bd05154efe07d81e503314ef630784e6a77702ec1a092a8a7730b34320828ea4af09a492b53b781d20a229dac13509514ece09584a8a67f4cfc28b53b186e60dc427253af8c6a0b021eac3d502fe13a29d5c3cd27554eb60818faea7571b6436e84e903a610d29d4c155021d4e9e0958826a74b099c16853a383a613a29d0c77f0a514e7e053939d8e721ea29cdc58b27331dfc3d153978dd21b229cac4bd25f94e4e1c98436a7231a8411e8320a71f20c428b538d8e861e641b053258d2e4c929c5c39708654e26296853b0c3d4e1e3428320a6ef08ec9bb53858f9e1f7a9c1c23106414e062aa861ea6ff07e40d8537d8faa1f729bdc35f03361d243cd53798efa137a9bbc281005d4dd60b88173005d4dce30292bea6e305d4955536f8aba187a9b6c6db0dc61b229b5c73910014da61208256a6cf18fc37a53658c161bd29b1c58b26c31dfc3ab535f807e02aa9aec5bb04814d6e3508320a6b31c443aa8214a65f0cdc997534186624d029abc55d2409482e288920aa6ab0d7c35a935390061e5a9a8c109020e00ba9a7c7390ea54d3634b8b0f82ee4c924d8c9b1161d1fee3bf87fa936311344d8534b80920e129a4c75f0f514d1e0ec8158a68b47e416953438d4613aa24bc6350246125a9a0c6890a0e1bf499fc7dd10061aca99ec12905a14cee1df841ea673011c05e53378d3a05e414383228e971d2c4115335839607640ad533382520b4a998c55b07054cbe37f835ea65b05dc274532b8afa0e9a994c16909f61a1c26f53278f262082992c3cd09d14c8e9899321a48a174298fc3d101354c761e6931b83021a8c2745319872610ca97ac6eb09514abe384835ea55b1c2c1af529d84a24a361278422900f1e7440347458e8a1e6a944c1690d0e4bb2939c68709b948c60ec81609063200c3ee482f8e3e1d42416c1c50fd920ae1d684a8904f0e4c254481d8dfa141c28b481b81ea184414748178026007c08946cd808e1b32142c3570509058e2ac8162902b0d94918480f8c564bd2404c2012559201601b924c8fe31c0c94647e387f64a723bec0870ef91f661a992ae869b0d3494447d786ca49ca3cfc3670fe1084e0ff8212841b07fc1064361869a0d82130c35304c108e61018238846f080c11b439186ce0e42161c3510585087e100821e84c70d4c131425d86a609721e4c36907910afe1a882be84cb0d4c132425f86a6097a10ac1ff042909fe102827e84fb081413e435d869a0d721adc34d06b50d661a6835886f30d941bc438f86ce0e3a22dc36b08b51d3e3cf874e8f3b1e7c3ce47778f3e1dda0e2c7e303891f263f187c88e931f8c3a447938fc61f5a3a2c7e30e8900463c980108ebf1e4c3af47398f261ce2397c7930e5d1c7e3ec871e8e6f1f6439b4773900a1dca3e3c80f0f8d1e0e40787828f9f203c3e74803903a206a3eac81d0fa91f1640e87c48f1b20743c647e9904e1fa2391c8270e451f4e41387d28f17209c3c54785904e1e123c8c8030f211e2640187888f7320243dc478f90121e3a39ac8090e691efe40b87be8fcf20543f34711902a1c423e1c8150f851b5e41686d6905320c436b482590521b5a3f6c82f0dad1fae41586d68fd3209436b45298fd214a23f3c7e70a511d4e3f685288ea31fac29441c58ea207123a7c75303891d363a781c48e471d340e240118e46004238fc71f00211c6638c80108e2b1c5400847118e22004298bc42307c54c56025838a86170d3c185430d869e0c321e5c36907950f1e1b483c6a39311f48e453058a1e4c1297ec1f725f94bae1aa92ea822b143c08a52a18a224a8295dc35525754b261b992c8a4b31c2c92c52978b564a5a937c37124dd49c61b89270a4ef184493b525f86e2497a989c54f246d48861059220a4af0d3c92b526186e24982927c367249d494e1b69252a42f0db490b43898aae0e22907c355241d10e62898438a3870dc48e1438786da0e1a271c50f09c50e0e1b6838287cb0dc41f243df86e20f7a1eec37107b9188e10586228867144c21944318a2610c221bc513086d0b3e1ab82ce85a70d5c16942d586ae0b52231c37308c50c8e1aa8322863b0d5418e431b86aa0c6a112c20704490a261058288851b082c146446b86e611aa232c37308c90e9e1b783a68957144425544a98a2212a2253c511094d0b361ab82cc85a30d5c168429184160a42145c20b05150a3e105828e8483082412043a986de0ea21d2c36f07490e861b783a087470dbc1d143e186e20f821f1c37107c511a61b984688947144425144a58a221292275c50f09d5139e28784e689cb143c27244e98a1e13a28f3c37123cd4c061b79300a5ff0bdc97f457b86e615ea90fc511243d494610592508f6b0d5c3da5311809647fa987c5550c354c360a287df0e87203c3a1530b89fe4b42984c1a303c11f463f187d08f0f203c3c3530782ea06aa982c17f02294c0e03383b8a603019c2be83a8a5ff0d5c31e812905a14bf63858516a4db111c93652698e1612f428080fd25c649a497b52fb8d2e1b1a233c37308cd4be628092d0a5ef07a4194816703314bd638192ef08a61f4c3ea8827103a1f6c3e6928d25e706e424a52f18e0612ec28092e303d61f940cc874b8f3e1d2a968c1f725a14bbe0b7869125db)) (q (ReplayFast.packedGroup 6 0x1bcc0ef86e1039a0d5c377843723d6494c90b838702b6004c00a80170062089429a85370ae609041f0829128aa330c11386811ab227846ae51eba89a517a6acc489096a47aa4f2ca71289a1bcc0ef8357086e27941c58013002a089429a83e093cb29c4a2681df0de60e0c21b83b115f21224a2986e906aa07541ab838b0026005400b80310096012411285350a6e090414892b728a213ac66189e11ab2034c22989e495f329c457c81db039a2ce61c5804b1647089c0ac4af995f2514c538944d06aa1bcc0ef835707160e0c0098015002e00c402580490762089421b85350a6e0f84120829128a2330c59184c3044e28940ef86f3086e34044f0c0d3084e2782591c0d313c52be6538835715f215cc112801307152be6a2986ef14e251340ed84a91646293c57c8da11aba159402b83910f661d7c1c58c770062012c10980ff18892be65388b2306aa0d5c57c838b0026005c112853705212c8e0ed81cd262a056a57cc35728a61bbc538944d03b612a459183551672293c09f838b009630bc1348af8a8a7514c53854638a9651869b18212a8bf08a41dd545d93f212dc4b9545ba4920842a2cc7ad0e29515e4b082e112c951561aa8241182e2fa46018bf7175e2fb4a28829d00ae0f8410984250eaa1eac3cf5453a89a0d5437981df06ae10dc1c583830026005400b80310096012411285350a6e165412083e1052251441f78cc3987e35546618bcd18de33841b3820300fe015c14e80d9289e5032a28cc1717d2300c5fb8c07175e2fb45fa8367040a0a7406c8057010e084ca27c71f0eb951361ab944b8afa019c11254498b62497a90cc54f042a491490c5447828601caa22c08128871d74a1fc737015550e60698070a843105c1c54cb787fe1742659c6050c3132be1d88cab8aae0e0a653c35506ae328e07a86110521327e2d885e29937155c1d89216992b01241c5438980960e222e5c7fd0b9532461068c97014d323620b83868eef179c12f87771051322e303828a95bf0ca456f4c5980fe02aa613c6a70c412fc617f8bb98b4e3c2a538cc5928423234538829d052a0a646138c91192a32dc5dc82f90cde32bc2a5810f03522fc401e82111916325e39a875899170d540c181a919562fc464b80ab00f201fc0408c8b193e16f41204c9787ce102c9888c96977350846468a71196e0a6464a8bb9006e326c3ae82110a9e50fc6594c9ba8423234538829d184e0a546488cb72882329c3968c9b1946325a64dd421191a29c414e8c27052a32441ab82fb177200dc09c8cb72882076c37981df0dde157430f94390a6e18140398bf1094e013c02b91c3193610d41d4544186ae0554a13c67105f529c6a13822d14e150fe360861ca87b18149c04a71a84e32bc2a58a71192e0114109875d0eae1cb43d3877f192e0d5c1bc943d05f604e45dc844900ed50f61bc8caf0c96111c2c74ca388f232aa538cbb914e232cc6518caf0a96509c1ab803704261d743ab872d0efe50ec32582fb027201cc02b8c9b075612ec653543b8bea163aa1cc0d300ed29c6a1c804b009229c2a1ccbb90ab61ba40ea838b082e10446558bf109d2034c27689ac94e329c41288c9494e3309c5f89421191a0d540e681d5064a06340d58a7105fe091c6454a7394e629c41958a7ca863192c17d4ca3a84e0d5c65182fb286248140258cab184e11ec6538671196d50c62ad9430994732bca13813905f22ee401b82130eba1cf465b855d0c3e4814302804b0092328c6138bf101b604140c78caaa86f159402b8390a86332cc65785f515e9509ea139431192e50d6117941d83b60734a0e83b102c150762ab81db039a5072a18d42703b60734a188158a86715949535431a84e50ac9e58cb70cda155430f8605194611cc655542f89324afaa16c571074d50ae0ed81cd02c1509e6489427045d50a60758110a84f0d5c512859d284b0d5ca11cacf14360b7c570542186aa0d5c1458607196d507e0c18348a83b48140258158a837181496454198ce2056a9ffc4b927fd505e19a834ca82b0d3c34487e8a827504c570832b15b1504e1978335165950463ce882893ab5044226844113a950464ed844316d5503e23084aaa6cb183c9b242bf8c5a09a416e82be8d6b1a2435a540d80820832a05c0732813492410a54078b020edaa02c1810d46139a99fc6fd267d500e1a192aaa80318d409182c2a7ff046c31584948f1b1e3441253fd88822a529fdc4bb14994fe609a84aaa7ef13c450753f5a7ea2dc42608a48a7eb12d425b8a4ca7e718ac32a51a387ee1f8c8b9840d23454fc626091eaa7df03cc07781e0a7db140c28284ef154d47168e29180a7d7046408d8b22a5471a1c27b92a2a7d307bc19a86ff05ca0d724f9c449087627ca9f3c35502ea07829f2c17506412db64ee8b77088a2db29f1c4ff27c312f496849ffa7c227fc2218b9ca7c3113422089f2a7bf05cc98fc0c9263d4ebe09193aea7bb069c8f853dba76e475a9ecc04b02214e6e9cd8378a6e30d149b852ad83ee4ab29e8d3d701764f429ebd3d713fe111c4f453d582ea4aea9e8d3d527a24f5e224844d171d4f564ff844727a227a29e9c2d913754f461a385e104ae1b2c211841f0aba02642de861f04821a7430391db0d914f3e303936ea79b181c30f53cb82aa08ba9e4c1f325161c243b7879506c14a3e0b484f9251d) (q (ReplayFast.packedGroup 6 0x51dc2098c5d086e31bc12485f5084e02ec6328b3f16a20ca45505485a8a60ddca3e843d291551f6a298bed00662ed2a29c37728a651f4a42948b98ce105c6415485a8fa514c57c837707ce29c4a268c7f18d6319c2099484a90f15942c4547da8fa320c1bb83e715f231fc538944d18d6521c62e94898b4e520aa43caf918fe29c4a268c6b06ee0f9c8f5948598de1694a41c5470aca17d42c487fb0b9951f6a3e824718b95206213879ea8ff2ebc02b8c02a8fb514c57c837707ce29c4a268c7f18d6319c5f6841100fe31bc21385ab07921edc3d6879f00ae2ed2a3bc3e70826105c6378c830b4a109c043879f28d748341e4545f802648123b6c76d0e6e3162a29caf918fe15241bb83e714e251341bc87a30efe1ea439787a10f5631ac5da943380ae1594a294d5d808235745d954318c0a4ada90cc6ad2431509617f8cbe86ef29c41148376887b011421e54198c0a150a9cec53b04813686336859e9b2301fc0408cbf23d634da2b9c0390f521e8c397877f00e60b8c95343778ae60ddc6b6cd6d0a9615246334d6d9a8e154463f43778ae60ddc5384d618a6a178a68ec427071d345e07187109a0f15649ce4c3b82364fcc339c673028910f601c8bb486ef517c125944d0dc21bbc21e8c6718fe31ac6438c3b0c96341c09c8d170d0213245778377256a2ed268bcc3b18ce076c0e68cf52831341ea2f843d0496319c6438c3b289a341c67a8671176a308c63b83b9027e286a683d45f087a092ca268c63076e509261dc24b0ab25134633947718c20d541ab8c3b184633d4631861f0c3a14dc29d86c1044a319400e94890482317261dc4770c3e1814639443da8be092ca268c3b1ada50c421e8d071a2e011410a875d0e5a04e46718bdc9a2f0d5c51282fb1a1d341e37086ef044e19ea680c04528fa0852671c05700e510f62b2804517ca015c10a87550eba1d5c3d587a70efe0e3c1bc843d0b1130eea2f824b289a51fc61d945f04965134671847f1ac1338e671946b17b9338e671847f1b593376020813d281530eea2f824b289a520466e94851876338c6268d072882343c68082471995341e0ed86ef09520ee46d08af309164dcc6c84d01a91209446954ce380ae01142ac8357042a1d743ab872d0efe01cca1981390c960bec30f8a250c0a342c2398d06987733740228559049651341aa8c3b042a1d743d38379290e330468082d72882345c67183b929053406a268d012912094468e548986aa0d5c17f8ad715962b6417082df077226c42648a16a90f09348f58c0307ea3552a42d44d17ba2f24a359480a9070bfc56c546ba8d601141b2855903fe1ba40ea8357042a1d543ae87570f561e9c3bf83792866192c30f85370bf214ec30282250fce139c027801d071e0f8c1e08bcca9035134a3fcd332863351c5e2856506ae00dc02b82150eba1d5c396877f00e6162c09c864b144a0bec67e539d8bc636d629d861a849751dc1258c6719b20a6414e82951aa2346461b8cfd0ab21b0468b4bd180fe513a125cbd10496321a690c1392861092e5e8947718c2092c6318cf518460a6c1288c6499eb510463b847918f5092e1aa82970526321c6118c650d820d240c181a9049631ec5f68c5d081600fc1bc939d18b12f4666e8299053a0a545e8855919c6094467a4d1786ae188430e8537044a0be467cc013003e044267accf918665104692846f0c4218146904ce38d8233e46198d27288211e46924bd1808a51346b68dbf1a62315468b856517ca015c5e8837919c64ea46d484791b69338e0d48db50816307a66ed477289a33d466e8cef008a08442ac87570efe50cc325861f0c0a338c2398ceaa8fb1d5c3bf9432a8f7015c09e8072a8f35194108547786aa0d5ca3ac28b051214dca39c01f044951b61aa83571aa2322c66c4cdd86aa0d5c66e8c8b1ad9517ea2f8d4718fe36e4a368bdca8e3044c1a38620a8df0234120546d808a08443ae87a70fae10246d6546180fe029aa2fd45f28c22f145f0804504221d743d3837908122f62a35d44d0aca2f22a34c75d0f4e0de2a30cbb528bf5134a2f8d3318d651846b454678e420de2a30c04528c20842a2fd44d28be319c64183b70bea0ffc5b15465807251863ae87a7250d517e2b28057006e515610887550eba1d5c3d5872d0efe514e3cf8071088a1622a28c75f04214fc601b856500ae0d5c39387550fde01cc109858b02720ba432582fb1a2547ae1aa8d598b7a02641204bd186ae1ea43d1872f0ebe1dfc03982130b1604e4174864b05f6345a2b9ca71289a0d541ab85730a561514296852f0aae15742ad8225009e007400f824105222f946b68dbf19ea321c6e18cd306ce159410280370b4e08443aa87ab0fce0e442ff8489256e36624f0c3ed0b9915ce53889e10ae61bbca2681db095a12a41ab838b0026005c0258225176614dc95b847117a12ce66ac93f1149d2be61148a708ae72784538835717aa2be42b983b1044a004c1c34af994e2076c0e68b3913c229c4a298227289a1b843778bc917ba2f042b28af90c9619ec1c59311176a00c45d9854b0546518257cd44d1792077c379843706aa0d5c517838b176a004c00a8031009208941098baf0a6a1d541f08241242a2f345de8427010227962d583c893c3514c5388af913ca27826aec037006a308a661c01707152786a2681db06aa) (ReplayFast.packedGroup 6 0x4f4176810505de07a4382818d030a0d7c3cc879b101a1e4c32886d10c56189c314845b0fce169426f40e188b23eca03ec36b01c201f438844599bea14b42a2852b1d3611647da8f411f321c5c1f0528182ee13aa920c007247d244e269863b099911667da924108b248543fc89e088b30fec2d2808106d635a41e5842508a611641d28f350aca015c1c8891328b14906040924093c316942fa89e09ad302042d28d689e17159402b838e849715941254e1d8ace4f0a6cac5650b153616290922a861f0a741528e2f1caa0a3c17e830f1b0a38726b4c3fb07912f460ff8031002e0a7415282a31ad2439c8b69135058a0a3c83b830f00aa429c5e882109b0b169c10892811e1535a614e828d21cd349e20683789a17191c9fc478f842a0cfc3c787589a0b00f401b8dce99b308ec0be831a997b038c14c827d197a0852663cd27053233aa601cbf718060a546634c0398261544022824908e6302c3028479181e5104a178bfb18060ac42b5805d042a087c667d2010ead331e5fd9441181e11e46094cb78aa2011410a4c55a89a19520c5c18b18aa32da65ec7790ea932de1278bfe98ab062c1278be908fe304a618c3f318352fd60f4937a8b67154402282108317062c2d98d18942f156431045b3986611fc693418b99ea2be40e681d50b662ffc5fb8be9035601142a88299042a1d543ae875f0e7a062a3a9c3f30b4a17420c5c0d906ca092453782b105722fec618818b05fe1d4c5fa418b86aa2b5c23e80fd0316285a3a9c24904020d5413b8329155e086c10c87530e22168403c8240986303641ab810508fa04e460f9427181d16ce67a8af90b662be466c829904920d541ab8245197e0bfc56582b119fa094c1168d4b28fa351a617c13f00e516ce2d98c2f08fe33aa613c5a7196d161e2fa85868b6709240e681d5053230c4613847708fe11f42d982b1035e29ba2d9c5b30aa201146828cbd042a1d643fe8c548b6716cc6634cbd9b86344c6ca8da5199e18143388cbd1ad131562d283f318a9341666391eb1ad236146ba8d050a5a14ec338861e997b14b430f4c558ba21a9c1228cd3197a3314615c6710c39309e2a88045185647ac2d98d69187e31442d0852d0a760fcc10a87590ffa17446138c5498630a642a8804504920d541ab82ff042a2b2c3aa875d0eb60ac439e87911a1630c41168253189a3144a3ec5f515b9342e17f835506ae2b2c1248aad05720adc158825904320d9410080d908fe1c440418d0b08fa0d5456b834b0316285c0f780fd067e1bfca3bc361038a1e6a0c5c13905f204144d8818b28dd51363ce881299eb319c67a8c2308fe31ea67acaf918ce51346318cf5190d51be382865528d3204c3ce8360a8ab329c234544d97da31841278c6505260924158835506ae2b2c17f824518b936d62968db494df0d541ab8acb159a0ca453754498a6e14bc2cf524586aa0d5c6454d9980aa04f40364d6986aa51ba6aacd1d0491330602a807295f30d541ab93b715f2330268ec217045d33061aa835719163152653c017004a02f257ccaf9194e0d541ab828b0c0e11dc6cc4af984ce51b220ac415289116ce1aa85b328dd29c62b387570efe48aa38dc4d707951c4e3aa875d0eae1eac396877f28650dde92285cc8497015c68e42498492092c2a5871314e208443ab877f249a1c6c1bb8cc10826105c57c8be094e31c6c1bb8cc10826105c38982490496152c1f38a71289a35a46aa85f50b4a4fc62e68d65a8a22002660ccc10e260924125854b04221d5c3bf8d65249b15949154d6584921c4c125854b14e208443ae87370e5a3304a268bc9180648fc069800700e1330666087130492092c2a58a71289a306c6b48d6517c148363ae872d2871330638d837714e2091c66084110e260924125854b07ce513412882110eaa1d743d58737241a300ca3f9481180d4836a308c5901a62f640c98bc299831c4c124824b0a9629c4a268bf519822ef46b2c0571a67034c9264b3f80e21fd42c44af9849609242a58a71289a35a49f88d810aca015c21387ab071d1c6e389871b178a092c538944d1a661594124854b00ae515238dc7130492092c2a582110492092c2a5837707ce51a2389c249008a00f401b8baf178a0ddc20b8249006e00f4022824b06ee29c4a268bc5175e2f245f08413000a2f32125caf914e209241bb8bdd006e1c6ca3b87131b72105c125471395f22f7438d94770e26351c90687a90ebe514c124471395f22cfc38d947714e251346b28bdd049200dc1bb83e7082635f4213947d1996021c38983c8a8fb091438d47138e260922a3bc24915f20ddc6b6854f082e36e238dcaf917ba305c38d8db928ee146ca3e547795f21c6c6dc824917ba00dc1bb8a7128ee091c66585ab1afa1044125c24b1a8e08549a4920ca8fb2be4538944d1aca015c1bb83e70a3235b42088d7d084e0204a35838ea8ef2be438d8db9182e09245ee803704222be4538944d1aca0ddc1f387550eba48543d3920d1a8e10446be842701020f22906c249006e0ddc1f383788e372be460b8bdd241a35f4040871b0492153ca29c0370421483657c8249182e153c5ee803723d6332c108807f0e3531be39b923e967f169c2d28ccb23d635f2124c24928f900162138005241a4822124d48528a6000457c837714e251341aa86f303be31fc635843d18ce)))) (q (q (ReplayFast.packedGroup 6 0x367c0ee8511039e12f425784bb17b6034c4b689f905f205823ded3f90f7a14546c547bd89ae11b43de80d317ad1ef604e85010f7928266b98d7708da35ea3d6c09d2622107c50487ad1af528262ae804b240a0eac9fc87ad1b1e2f6c0428d628f5b13b404e81cf26220f9c0eb85010f7a28240d887ac94131b04287851313db13fc2218b9a8f7b073c0eb850f130e06c427f86c113f91ede9fc809d039e075c6258c41035a310c26b87b718a6151c2d286ab0f7a1d7c6128985807a08423dbc3f90f5a064c1288c348f5b143c54c84ff0bc22a9a3a6c54b246d1496303848d81d20a3a068c651101a1faa008c0110f6e368a008c0111b5d0216069842701a100462928d491b821d34627931107ce004409c8511099a0eac6b380851a5a15749fc8d930dce1b7c3d6813b238636ec3648d7f0d5a109c24647ad9b822f7c0428d2d27f2364c28881cf03ae143c60c81b101a6064c4c28453130d02166e085251a9215749fc8d9306d6004409c87ad189e012c9028111021e035c07481a919e230641028bdf00661edc6d183ab1ace034c02b80710e4e1c44040807f01091ede6d78dc127f211b46c947ad80221d346d1813f17bd1d366e08011027214442678bdf0ce204f468845259b824fe45108d92810b02146bf448f80ba15ac1c7448d8a1e144c5cd8b8509ae104c6bf413b8092156ca1040d58f7235a2068c5110a1e144c4f6845313dd0216a4c8ccc802352040088d490a9a4d546bf83f30b4a27dca428c4f27fa364c2298bdf00721f5c3d087a9242a1cbc1e5800700e500466e0947f26aa35fc1b48a0913ee2eb4289813b1b462f7c6408c4f2596036c01a82d70ce24ba41d58d67091e1234213805719621ef43db872f0f5a01bc1c780d501a214944ff80110cae0214406874c996304ec6d18a0919024b2c33892e926aa35fc1d58d67084e52041f685a5078e135c6d74c818aba2f7ca408a09009605549028d1109920eac9e68d6719e232042a78037052a5024671413b8aba28244fb81dd0a22073c28984ad0916359c9808cb117be056c0b0805500964c44a50927d003e044c09d80330176306209dd48100e61cac39a8183017604ec60c54a19412527e29b82f90c3d526e53b84f315f55206a408dc11b5e36eca4d8c1908ea11cc6278d49293b105c988549b9b7637046d7949b1a924fe42398d92a93736bc2ac93551afe143c28993f91b26135c23a8c4f009648142368da307562f7c6b380d3084e27baa47c55b26294d56288850f26aa364c289948f07ca0094232548fa6aa364c29d857aa6ab144c287948f183249c42099354a92b0c8c1a4548fa932523c04e8c8104ae523c6dd9495081e36baa4ac03d291e36ec2a79499199a01fca4a818308b602aaa4ad48f1b76153ca4c8ccd0b4e52543988739242620045dc85d105fa524aa4cc50f0a26525e04c85bd07c9525601e946101a62f7aa49c6a706915246303828ea91f48b420893559a9228862398dae87bb143c28983df07ba0054296838a9413282427f8dae941336bc2878a0909da2992504cc811412313c6d78a21053a33c450584751b25282e288850f26a928260878347039e075c6968a211412282c0d8804719020a64678948d81d20442505c10f14131b9c36f86c91a5a36bc0e781d70a1e313c0d78191141613bc2f08a089acb3594279850714c928866d7850f09da2882a45c6070c4127de288851313ed521623b94819b8251fe9fc8d92a8fb1cd43955477814e1cd438c478d8d221e3492b49f793ee2e86220844d13d927de2888513172a110c4fb4b938a22143c2898ba108822e4aa2ec70906b54d4e9a986b2a8b3516c03b446b81d611aa610d45918422faaa2cd3fd181a11cc60a53fd8a22143c9fb4c2188ee308460693f98c0a15ea9fbc0eb08c94dee33884cea6ab0dcc93b4bf397e63012995c5110a2604e45d88ce300e6301402a8bf3a6022fca916c50f0a2648962d883dc8d6f1bf435b4f0d8d4606041904f07866e0cc45194e6b8dfe1a1c9aa4e6580ce4caa6dec4ff1b0b1fc4972865495234ff45484d65a7ee282a5e8c2f305a51f0e9cc85888e374764146471789825172355c08107f21c6a293c2fd1771137e2b883a488b71cdc91643819aca11621bfc69709c50cee2a58210861f16c41f041858b7a0f8a070c547249a4d84108407b8092012c0188017002a004c29585450a5a14bc2ae855b07020dfc2ab80e108ea11c403d81851d0638446ee830f26261d643fe833b0a4e1166203922486774c4c3ab877f0eb21ff43aa87c301b6278473583e309aa116c24483a7249a39920c2c013002a00c4070847508e201ec0c28f270a8a3adc29682110eae1dfc2958d8504221d543d5875d0e5a1d5c3bf94331e0e0e9c24487590ffa1f0c06d845b09aa0f8c4f08f0c830b004c00a803101c211d4238807b030a40fc176c4070bea2d8a0c2c013002a00c4070854504221d74396873701a601dc038800701fa01ae03580a48277101c06980ac80f7036c297852d0a8a14ac1b591c1207a3c947408bd100f501f604083fb014d01ee989875b0f221d7439e875503fe036c018836b030a41dc02a807d0e2201fc03d90a71b7a00c400a824105fa090c8b6818d0676041419f81ef027604f43559476830b004c989875b0f121d7439e87550f8607fc06d803106d608941578227226a) (ReplayFast.packedGroup 6 0x4fe46ad8bdf88ea28225ebc5670ac21444287851326020e8493e83ab003e2e2c23b846519492f2e0ee86ed05a2159c2b285190ac20fc41e08139177600dc10a875d0e5a2f2c64e8073009e08925e5d27d009e01ca5ddc5110a262f2c9808bba878315942c080f907e214445eb92c5099a192c1e08c5b17be011401b8b8b07562f2a5efc519042a1d5c3bf943a97af160436f85110dda19ec2674bad8a22144c681930119252e8e288851317e52e6e01b805515e7516c03947bd81d21056023811087e314442898b9a84ab1c8403c93fd04aa31d45f7949d18d211cc63e42558e420f041f8841504aa1b9c0eb8d2905322e8c676441580f230521f8c3c10e4201e428783f1184a10545d68af30f792eb612a93fd0dce075c691829919ca2e8e9e3852496d34ff45808d09052a0a7c67292431a452c063388bde95e7135c1f88b0108e62bca580c3f10782143c2898b0116d211045b94b018e4201e46128047160219c4264810f022206a4074877b8ef60a5414f8cd696031c84288851317be1e7e1db9301045d1dee67d829919a90fc61e0872127fa156403c801100964c44208949d240a3024606877b07562ec4602803700ae109c1f892c50f3e4cac578c72f0f650fc633884c917fa044414a80e917f10f0639093fd0ab201e400883c107e22c046008c0d182a012c9888411240a302426b8af1084e2e8c6024b018c9652745c5854b0b161fdc3af8215006e2f1a579c46d1a812bc6287851316010fc61e0864b00f200442878c21082a01142a582150eba1d5c3d3877f06f2162c5d683f114110f06008854b0e424ff403c850f078201146108215082a1d743d3837915e211cc38ec3e91af50f061e0872127fa156403c801115e61c74025949d182a48146068ba387561dee2368c108e3b152c9fe81dd0dda2e2c69e8c9917460b4c67f876719b617fc07182b104f61dec38e92010eb6087c000821497472f7c4d88d41174604e45e3803700aa502a5d1c511143f12d42608a1e95e71c849fe80790a222fac6128d351a7a2e8c5ef8d4109160ee45794ba3a93a33fca4e8d350a1e105469c80110a22351426b8ba31a820edc2654ba38a22143c327848b17452bc66c783f11ae50f062898511260200442a5872127fa156403c850f17d6309420a8af106ca011410a87550eba1e9c1bc861f0bf20f041f88bd68783152c0ff8a091af60f043f34af18a1e105469c85130a224c0469a8427076e2bc2612cc2118012fae39080790a1e144c9fe9311082252746068c151812301426b842716011c8603c801117d63094616872118a530f6162828a8e43152c09d8c39008a1c84287841518820de41f88c4a8787156c0248c8c8783143c28983c307822c02616cc57185a0044612854b00f22fac61e852d0aba30e40228c6d18820fcc1bc8c190f5131b62878513011e0f92616c5a50b4e3104a4c8c2c98bf01249024c3d98da309403c8beb0022143c2898c5f1872312c6688c4109ae17d45cc8b73084e145461e83ab188d33462878513082649c262fc54b0a1e144c0228c5f188249c41f38c81a44e0de262fc1ff0a9627bc1b5804507e60de43d087e70bf21e8c3bf92a70c96187a614c2e5155305143a2835c88b3360c26b8d96810b33445544079810a526403c8459245a10446148c5f176e48b420883e70022346c39c87a9190231a24c1c9830882262268dc0d31a3534b60c980aa9a3748b41f3946098db4fe4621445998da01e404280112932317c2d3854708b21ffc39b9285176d33369cc92a698db321403cc011199a01e46364c5b8a22144c2b3856518b531b601e8be318da483419d4d11804a042a1c0c055100901e603c85a7007a00442a5838099a313cc5d34079810a3334a4c803d19a200446888cc900f2152c2fa8507248d34462078cc880f300f42a5850f0a2608443ae87590e6e1ff4055807907ca168422c4cf18ab21b04a454ccd810a48b41f3803d0022152c67887a906f23332678c03d18320042666c50f010a144c2d883e500f248b4208803d0022152c6a2845b07ce00f4055819304a2346a65ac0e9021532c6213848e93ef122c4fb4ca18a8e48aa640c54906f131b6288851300ae015462dcd6b260232d2627c77f249930d62b38588985300fc0198bc69833152ca284b9b8ace15945becc5b260231b2510c1f70e160d8492d92fc8f5b015401983790f521cbca1c40858f5a021462b49ef8a22144c2b3856518524c0461e40858f5a143c2898b7d17364ff46c38c1914420eac0428d5b17a6109c06984ed13dd02163d68b7d1736361c60c808514431b7c28886ed25d228842664085875635bc0428be698334ff46d5846d1b352f7e0aa92c497af11cc6b94bad8a22144c2b3856519424c046ab4b9b8f5a4ff46cd8b7d0f5a11cc6a94b8b8a22144c2b3856519324c0469a4b858a22144c65493011abd2dfe288851319724c046b74b7d8f5a36da510c1550cf5282628885130ace15943dbccad2602358a3d6c09d00221edc3d68a091442351420d83f527f2363c287851316fa114c5bf844117152df6288851316fa11045c34a21941202041fc8a21170a152401f83790f521ce428080aa970b0fe49fc809d039e075c2878d3d09ae13fc2808b8d15320d1c0d84a21813a106a504d3f91ae635ec3dec4731a711eb698893f9013a107c3d68a090f7a)) (q (ReplayFast.packedGroup 6 0x5dc2734bd7854638425e7c1d1039206b25e5c5b507c92f1e2d685530a852eee2ba83a4976f01840f04bb184420b4a5d6c4bd12cd2e8e5d18f5905323ce25d1c2a505363f725ccc35924d61f625c9d0e7053a3eca5bfd45b00d92db66018bfe96d3075c0ea8b07a6ca0a3a4fbc1ef02892206103836f0afa499243fc87f1102150a03cc4b500f1230625b89448f63382471382991c991bb622984f91f3915ee13482a688ab17ac2a143c58dca10d21d1c6dd0dca1b0a1c8c70d0cf101e638193f2801714bc66140058b02001400580790af6304203cc00b27f2160403c89f70745095691684071b6501e62bd8c0c8017002c2ae93f900f20e8c12a8c94858b157464a425599a2144428984170a2a363c6bd8db30bea109c2458b9480f3002c66893f9000a0e8c28785131aee367c6c584d70276369c2fa84271731002e00283a306ce0bbc28785130b02002c2a483c500f21c8412a93fd058a0e446088c791b4e362c67481ff008a17fc22a87e70f420de41f383f324e235da22ac5a10b4a31b46bb43918b020f1439093fd001611bc23c8d8e858b0e8c1c68581000a002c1e2872104aa4ff43d88767058a0ee437685810dbe1a042a4845518f2369c0228391250d115628984550c9e2db222ac5111a12345424585f516dd002e0028c690a9635041d18bc7006e12f425d92b4800b16040058455000a35341e2825488b3181c30d40058016115463483a30a1e144c2c0845900f2300407080051a7231b493885a107ce520a22cc00b08aa31a42a583a3249a1fdc3af87b10082115c1138cfe88ab0f141d1845500ae4fe428785130b0201e412a88c1190a307401b8cd11b66360c22c84271e162e643d9844d0e5e01c2460c58100f2230422a4a098992187a460c547074649343f787f70f561d7c78584271182514c5f748c18a8e3344a298c7088ab4fe41d1850f0a2616045e983c500f21c845d8949d19a22f8c5ed8bcf0bea109c26b8b988017002c22a85490b0200e41e2807904aa2fbca3c8c1c88ab16042bd8bb08017002c1e2845488af0a8c10a44558a921604390825527fa365c63a804516d20854a328bd280170e8c2c0800b078a1c8412a8b01190a345422a8295053e33cc9218d2e88ab1524288858104aa321402282151a021d74325872d099e04e46718be28017002c11387b08723313c3d1400b874616041e284730e42011c1c8800b18fa343414a829f19da28246944391807201145db400b88e615241b382ef0a1e2dfc5c987ab08aa1f9c005839108a6230222ac5110a1e115422b8b0697271d5410a8c7c96ff15242d085a518da31c410a9465179d1ec62c083c50f6232a43908cb9160208ba5bec52f002e48123d8c515195915ee03c83c58f620f142bd93f908fe11dc6c7457ba7f234f423a8d44878b2df402087b101f20e8c17785110a1e144c96a837324ee11942bd8cf701ae00942fc853b053a0f946c38be70a9607fc1b38057042a1d543d587110fce0f147854b7d99122df49fc8c7496fb1ec423b8c688f630e8c5bf87b117262df423a8c7517a6152c01b8057174601cc09c813d17ae34225d1c7270e5e1eac3fb8f0b249a109c6cb8d7308220f725becb7f17260bbc63e8bdb0a9600dc5be87270e5e1eac3fb8f0b088216225becbdb00ae2df45d68072972736dc23a8d9a8f630db4288850f0a2649dc9fc84650af6009429d83e519122f9c67b8d870a9600dc14e8427042a3c2c3d8875c96ff2dfc9fc8db708f636aa5bfcb7f170b11ec23a8d8a96ff363c2388d9e96fb34345ed83c1806a51ea1d1c3a30a22144c5be43a387460f02504c1a90f750f062c087210a22144c9fe83c114124c045bf8d3508e6358a5bfc58100f22e8c39093fd0782144c288854b14124c045bf836b03fe0bbca4e8cd11ac635ac6ab84d70b4a2e4c9158455274128265bf85810e424ff41e080791746011c5048c9908e632b2504cc9d0aba481465683ab08da2e121d1c5110a2628245c28bbb078211dc23a8b7f1ac64c0464c83ab0aba517c1d14bbba7f22dfa5d6c13917ad2e2e01b833a941311c45dd49ef806e0fc660c87f685df28242b2856716fe15942b38b8505de2c045c589ee85df15942b382ef03ba144437685130b022eb45bf8bcb0e420fc414a8bf326020b4c3b38c8e979715942b38b7f170a2e2e5e58b8b27f211dc1e04bcb8aca159c2b08bdf17962eb45bf8beb17e70bbc2b285670b0201e43908ba307e20a5414f8cdf2486347a5e5cbcb0ac22f7c17785650ace2dfc338855d0c3e181c66f829d07e12f5e288937a979715942b38bca85df15942b3856114122e145eb8b8b17be327411382ee97bf144428983ab07412f5e2b2856717ae11dc5ddcbbb16fd2f5e2b2856714122e141778bcb8b021c845808b7e97774fe41e04a5f8f4a1ff42e44a098aca159c5bf85650ace4fe450442ef8aca159c1778b8514be28261e0846d1411297e2c08a5f27fa1c8252fc1dd039e0bbc07c815d0aca159c5c28bad02821bb42c086df0d02193c2888a5e85df159c2b28bcb14160bbc5ef83c18a22144c65293011ab50bbe5eb85670aca2eb45dd8bcb0a321b9c36f858100f21c845d183f1078203a43b38047006e04e41578113042a06a43ad878905de192c30e82550d912f5e2b3856516fd2f2e5e589ef25962f5c36f86ed0b024b1433d8beb8aca) (q (ReplayFast.packedGroup 6 0x6f418547e3897613fc99f43f787ee468c3f1840f081645d2a65c32f165d5136a268656a993274419c89a2a69f206c6854b3380ba087a314c3351665189e3138629269d2aa625c8aa8a98f178436454c3a98625f419889bca5af4b5c2a154c5872612aa547c32d065e2a3a4bdc333064e25eaa61c32b066e25ea2f7d3a10bde187aa60c6f903e60b9ca0b944d27e552fe2d685e2963b2bb416e8b1c96631a1c59854bd9ec642a414e8fe6a97714046d754b982ea0d0418f4b33865e2ccaa5bc5dd0a8552d640186aea96752cc4e653a7898a4e9aa59c44713894c362f583932619437e86f8a36a96303d423453d3a7a652bea5789cf05d22592a57c2e505ce25ca9e9c9b113460bac4af4d15a7a634544e753d3a7a60b9c170899ea7a74f4c4d854ad889a11245a5498d931a0cd419b8978931b263419989b2873f0e7c034471782721c5aa55c019004e02f2a54c39700d1529e356833ea1bf0ba457048158b4e20526dec44d13bd336e37986f10dd60b540f08dbd19b52cb61968b2c9b7b1bcc37880ed1b793eae7d59035053a437aa52c09528f1528e075810c974b2e9426084b514b9528624c83b6a90b0fd47c74a8d8c0e0a32541ca8315d22ccc1968a8ca90300dc925820ca0d3015c02a9068a8ff2d0c5bb82eb149551ee5748337162151e62db82409a03340457445ef8a5617baa33c70503de30eaa32ca0506722912a2dcbb105091b3e96786ce950f0c9c1998335150d2aa608d8aa8a8b30bac1738a1a96430b9c59045ef8a5a17baa2bc54d1939324e19a8c92a8132bb4a048acc950b0ccc1938a8495072a0c53d832915b92a0e19983271505502e37986e50de21b74a0554538b6a0f82a28c08b01120782a1dc013002a0332a1cc0f106220a22a10c0610749503e13493aea76713149d9540b8aee0892a04c1eb19b950062a08468a7f704d496582d4a53f4a7c30d4d2385d612fc69153e986e650144a853c781fa4bc2997c501265d4ed60f4833306b9491e27f92469b5f0b9c6d753ada89a330a9d0c5370a7617ba691c0fd03de0cdc286834d0f321e6c3a187491a4519ce08c862d0ce54e6e17289b098ab0bac62a93e88e9714343a5539982324a229cac62b28294e3e0f88be6a6f7081c10582cea6ab4b9432b532f83ca145c3ef87dd0e861d1c691cd23028915b62b6859ea65700dc9258b8a88ab17b422a5317826a4c5c6854f9f9f3e11bc7c74aa983de2aa298bc61105a94c369658d0a955303ec1998aa89a1b343440552d5808e0432967c37306de128a965c20b06e618442a152c580a201c2944c4bd03e203f498692e28d9f47ec254465b8c0a187a32bc65b0d9e195a93ec17708d149de0bb81aca4eb07ac4be525b881e3bda7cec4a91f3a128a926d2b709d51d2e359874b0331488e40688032445491e19a8ca88ce719cc32a5243826a0b52915d38f0d6d048e0918494a44f05541de4f1789d23c5a3c6c0fd01fe29ea1a8c3510f192e4e5c9903c95e32bc40384d359a6a3842911c6b10da21952906c6fd09fe145a8f2c453092946d625f8b769f3b04bc2344f5983a20b5238ac0710e521c525cec4e909c605ec95b4b8f973a10ec5c747458e8a27da78bd2c9254138ae98083b6994b015c65294869c2700dca2c4dc1872617ba6dec0f103c136ee8f28ee11daa0fcc76b4daf866632a26d5c18102f211a26d1c0371716015c9254d9b826a0b4a6cbc037007a376a2fec5fd0fcd364e37286dd1b0f0d143644d7f808a519a2e5c5cb0eb135be0788cda9ad746d478b840d2305359e3ea879688b700f422d94609aaf00f422d80a89aa737cc14e8e2c9a930a747094d359bea0a747174149829237c20cfd223079506760ce81b7033d34be020821082930a747154147829206e40a34d2d82ce34a608192f09a4706f40cc4d1f88a2120a68dc0ff1ec12e9653384b717492c0e5818443135d291e5238b4105d62d9268ac9b505ba268a686c78528013416682945705c60ba44cf4d05937626c416d89729a07340c4d88ad105c6288a681cd0305d20b745164d0396520b6c5334d0194820ba45ad4c8f991e404c2008eb499ff2e3c25a8b8699f712ec25e8a6699ef06041914cf3a4ea01da674c4091d4d337e02a8c9c93e327c421d89e696a3110c5a84cdd8c5a2f9a24fc065093e0e9a66dc311051d335e25e93fa99ab1c9c0384cc38df2195265ec6870fd132e601a8e0099534bf492d8c20994b1fd403840ad8ce2134a054c0ad000602a264ec03900e2326693a87d699270b9c87d4c8f87fe101c7534c8da4a2129a3e1c7c306f105c60b880f68d9b081c3664b7f806e2dfa644c549273532162ff8cbc987712e461d4c058b6a4c5a142c53f050920562a68814973318fc6024b6d83e62e6257ccaf916d931e603f8d2c97cf1be45f34c718546337262dc50d2759203e25a880e978f15b45e34b6981e22da222bc04108ad315e2a3924c8ea715343a949e18a8e2782629c4f92511313e27c92ce9833154460c4bb182622ec25e8c12917a131060228d04985b18fca074c2583d24cba610c70b06b52c6e2878b1a983301141bc4c118a921f5a11bc07f0b4e08da035c369010201ac3884c058a8214fc8fd802f073612a2601d1f102252ff6276939497f30f44064843297e7191c9da4bef8ada15bc37a4beb8aae485a5f3c4bb1b792f8e31682c097bf) (ReplayFast.packedGroup 6 0x30dc06c818b18ce076c0e6835705f654a46b6873b031e350a699cc6704920d5c09c82fb045a192ca698d4699db513c5e24cd1a84a3462664c03b031a02aa656c54f06ee544a63ec40107fa3c7a5edcbdb1f4e461423b91a697b73e7c23e847122f92e863cc880d05d601e25cac5a70ba1282e9b58c5881af035c63e471d840601fc38842ef8cda132a06bc71d0022152c06b82ef0bea094c6d9471d8e3a35141d08d6314162f6a1d0c5110a260eb41d04a0b8e3a351406b8cd11af61444289842714162e845ca4a0b81ae1c746a28cd11af6109c2898a0b16d60ec42578d9e941732b42268381141532b638e8d4501ae153c09d8db285df0bbc2c487f70ebe2e2c5ed471d81ae35fc287851307ce49c438e40d781ae2f6a625c3e7182b034c22d47b7a73e1f5a06bc0d71b6d095601e8d3281af035c288851300aa015c3db40d7982a035c12a83ef1af509561f3825481b7122ca1b40d7982a1b9c0eb8cad1af65264664807f1afe35142ae93f91b1e0dac91180d701b6038c6768c4a995b305437381d706d202046bf8d450aba4fe46c7922301ae036c0718c4b195a33b6676804b0a4a181c0898321068a1882911c03d03fe1c6439a923c995b0efc6259311048e107a505c2291959036e06d80d919da282c6c7434d8dfe0b9c1a6879924461e5a915c6fd245556ae4b0896304d2257aab8c55b193d2f8e20995709033152c5c593611b2915ee34486f904d20b745f188190d6618b440587810af611ec6614be38f0a1e2c5f147bda7aa05d495487bd035d56a631d84a2ab4f1f543e655a58176108a1d0c5710741568e30292a0ab43012c089558182fe5602acfc229076d5676095959b83f2056aaccc4d3099e0e4cabc5597a962487aacac3ab2b0955e6abc8436ab270e4cabe558d83024d0c233958cab2350141a4558f83025636351831eab17208c3ce835eab13180c3028bde904f18ec2618826ab0f15642f155858aba0e0aaa0c6dd0db65502abfc5370a720e74abf558387264e9c3758430ab0305ec017557f88aa10c421b83d903b2554c2a1557d894a128c0ec86eb086d55ee21884330dd655e60ec84aaa74710c421986e527454d0e0c09342aaef1a6c34f8542aaeb012c902456d8ada167c2b88436821b0064015810c9a23005468855738ade18fc2a15571809202f2ab7c01f021950862159420aadb1d7ca8953218b4e4c82ab5c3e7070555a6069955caacf00541c552d786da0dec96b55658f5650daab1c04b0ab610441c54239a426020c11c816b0e2101b6a96835f03de01b2ab0c64f0b1d557e00f82210511557601980708ae7159c02a87a10ae61d849e1555b898e01d2aacc6150c2e1152aabc3570c7a1bd20c2c099030955560339554a3a3474411255558afa0e92aa9c643095155469b2828aaa9f183430486f4aa9b18fc37a860d0955552e2058c10aa93180c30086f4aa7f07cca9f55478aa6167a3a0c0fd096605143a08494aa8b18e431b8542a96f175ca5b554385ee4ccaaa0c393104e076421b521d80fa48746b4553f8c5651baa9ec5912a793e7634b86930dc6130c1c886171f3a0e6493254698e060b9ca348078aa7b165c932553b8e1a1b0a250c2eb24b101de2508065074d01d631d84a8800301dc0008074aa730124a9bc557240954d62d883e48af315e437a4bef97de167a59bd413166d54ce94d81acaa63156c90251ad88e646b2a97c2f323d154b60f9835e966f2d1c1938b36aa5704a40ac473b8082085439d8104aa5308b40ac55278c0a118aa92c5370b3d548e2b8859eaa430e841d380610869547e2f886aeaa3b0d1c2f086caaa37012c1c25519844e0b52002c0050021513e0ff8055289e0832a88c36f2a212d7638386fd16b9545e28084ed1549366601a8d98901f13b440754fb8aa253eaa6fc5c129bd545634b84e8a62f191c98b4213806e084aa89c54f13094cb634b932c9b37191c6cd4c2d825e30b29eac34527a901ae019806a8eef0d4c3bb4b71897612bc5b855118aea150aa87d50f07fe101c76a550fa212100477050ff8e06145a648c3ed21fd230601e8c9090ff21fc460888690ff130425a887eaa1b250c229894ca7f74fec90f550b87262fcaa84d2df08fa11bc7d054f5a9ea3d022fbc5f729a9541e2578a5ca497342c26748078a96015c92545f7900e17da4f2c08713c95416238847b23554c16982830e9ce711cc7395503a4920832a80c46f205553fe02a80571f7953f62b38ca0a69332dc9a48c18a383152c8e054fb8a9a152481d54f98a96153c2a8918ea9ef442c23b9122a9eb11dc815545787fe515aa79c4ab099d53c626984cb025612aaa77c4bd146d28ae1708a2aa9db3ce409e8feea49700dc9258214a9d710a493154e99f1204f488154e7a3ee0582a72c46f1ce533ce3eb803919e5538e8c991b908de46ba835c05700aa41aaa58c6112961324603f8c90a9c301046f454df8a9a49e2a6ec4c524cd536e0ac815f0256132a58bc2e3162d19ce1718672a89b1c14a268360a9b34fbc2324cdf8aa2337aa6bc54b08b5535638483609aff15446bf45f78e1217daa69c56728c553461e68432a99f1c242fb8807255d53363158490a94b0dbc1b683b8a76b0dbc1b683b4a67f156422c4dc18aea37028d1c8130f3a4ed28bac1d103b2026c8fb46f18de61bc42db8241294a02440f04be397c6))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc9234da5825e34fa6cfc60508d1367637586dd0d010f6e06483da9b2353e4a7d90130a8e40426c7c6150c2e150a6c4c449135d0cbe522832f146535ee51182d9148135d68b18f8308fa450a6b1cad1145a0b9458c4d5184f63c6a6a5c77f1869351e2008d45807e0de26a1c3a90a6a0f9269fc63b094d34ee04080a69a6f3cf414d8fe0969312d45a44d3380860de2692c3ff225134661b78399025e129c230854299fb15242b387c299db02bc68843db87b610d252bc44314ad01ee1c2807b0705339e095863b098e129a666c647248533166668c1086970d2c80a476d8eda2ee2642c14319c531e602a944698ef15f411387b5044931162ae8620984f1eac7854c0f981e0a7415290c0981f3e0c14c8f6097e313240af4bd58c7a550a3b4c5d10ed24a5a1fcd34f0f6909c6296853b0c41087610e8d2517aa0fe46d28c7704e200f45f88cc500fe303c3ae8737080e02aa607cc7707f2544c6d24bf1843a090c69243f9843a09446924271843a3494138821d1a4a0fe45eac24f181d0fe663b854f06aa0874692818306920fe46ce86a7081e29ce2e8956d10010fe61aa85a70b4a33146ac8d74843b07340ea8325043a31140d783f9032236721fcca7307f20c9437483550dc21b242f08a7714ff111c5414a739b520874622829b248a339a1fcc21d188a0c941aa81cd03aa36740d7819106cb29cc5438a8f14fd08766d4821d001e0c940ed86e90dc207349888365021e058417c94c70c390d960e681d5067f02ec0d842378102064c1fc80aa843b08746d282511a4a0d9419f8c77046e339c692821d1b4a36a42ac80450aa2303c1268cc505fe32146c483cb8c0a188219fcc77046e339c6928299008a154410e8da506ea1a9c1b28c0f0316093410a8cc50eb60bfc3c88c85067e36240c180eb23950d966ce8c77046e339c14c8da9008a154437481d508160854239847f0eba36246228737283631e427491eb198909c61288da4846f49146d4421d86aa0d5c6d4821d1916339a10ecc77043a02741e58cc50a9a0dd4022818b046e08543ad879104e2060c0d48d251b3a0bfca534271879633142a68045046e08543ac87fd184e1a9c1378d250d5a3672137c355069108de10e809d06ea062c1e58cc5008a15341aa82991a4a06a41a48d9d0d4e08442049320843b0f2c66285a70a9a0d941248c0f081a00fc03f8c7704de060c62c87310e6e484c3ae8bb9046e087410a426f879633146078c7717aa349403f803f081a169c2a6836504920d545f89213177208dc10e949326450876100827104de1f9c10e871097e30d543fc949317292f565f8829924261d5498943cb8796011463b43cb848634941aa8d591aea0fcc6d4854d17aa09146078c770102169414c931326461d543ae92150e6e0f2c05584d50662506c6428d8897ab090c69283551ab235d41ba8c4501b22f5404e818a97ab0fcc1b282490402303c040818d01561cc4388805517a9334629d8468997f0014aa44c978a224d9a63ec52f0bc5319e8f88111022605349844c37a7aa0c7c34e862097ff40e423d903297eb07340ed815a978b145c24387c58f8a1f7257cc6ff02d213ec5fa4aab8a5614dc310457b865e15ea346c4dd09b61a341e44a6fa9ee3dca459c8b31e4e0ffc77f487ba962342a43cc87b10f200ba50eca1d2736294a50ec2e705d628720a3c147118b07bc9c648b9880a100c77e48b38802101c8c948af8b620f8a414c5930b32150a3bccaf917d91d3e8f68ed507d23b5a39dc20904ad17ee20d9535084516a61ff8c7c8a4303cca0093748697432c14e8f90860715442a591068603152481e427b88de3c4a13cc03d042a325c05240dda206447423b8f6a80db14f429985e280b718f4168400f98ce0924100835506960d5ca36800f00b6346414c8aad15962b5c45982b105720adc10c8cfd045a35b45e289a115ba083c01b81f3018253542f393c90e121d543cd8795038a1fa42d4823880b7003c6338243049e094465f8bff1a9601665dc92130eaa544a007d46d18ce0d5402c8bff007a003c14c8d190486094465f8d4b0a9e544c3ae87590e6e1ff403683490d4e016c5ca406d84a2352c1218cbf18ce00f40c18c5900b7103c6a14059848a093c668400fa8da319c1aa800f05fe32fc6ac8247048a34dc6a58bff0b4a0fec2a793131b224c8c3ae8331287d003e007835706960924633946d00b633f41008d190486093c1288cbf17fe352c1838d9126264a0c3aa875d04b61cb402c82b904321c4445c822d1a8e2f1446285f3282201b202ccc67049e2ffc6c8824906ae22bc676400f86ae0d2c1248c6728da016c67e80590402003c13a82791556037468c8243049e094465f8bff1a9608d42a793130eaa1f9c2b3822d1a8d0376a3680e31a760d5c13a8acd0dd20d54370832505fe0cac5378cbf15aa3564123932d28361b1202dc2b1041a2aac56687550ec21de44cf8ad103e603042f3870900b609ec004816b01ba087c0e2874f0ad21e6c41483012a59016e06081f30a421a2c2fd821f0dae1fa4414805b06050166a368c67049208041a58357186e062c06c8d911aa21cec67e82b1281a2aac56688af0eaa1c443bc805b00b2267c568827b03e6179c384868b0bf61fa436b882906071e543b9874f2a5a0c0c130473b986e34cc39d86711a7e11ec6a1473ba8da) (ReplayFast.packedGroup 6 0x120a449c34f0876224c48a48ab88764774429487d8c5a0b74661485388760cc41b8837311c64d0c49544d788a612540de9272869f0d3c29f85310c32214c1b984d72355214e198837106e6504427f8af889af135c1a7853f0a621864016836d00360dcc239811325b90d3e21d834f269e22ac29f85310c320cc4436836f06e20dcc27f91992356109c43e84332af654340e5844d10be4eec429487d90fa114c49c487d927e235449b82e3122e4fec43e44d789ae22ac29f85310c3210ec1b6837106e64d3c8c688df22fd135e455853f0a62186446588e706da0dcc8c6917f09ae227c28693e891cf14fc298861906620db447b88ef09ee4632465c53f0a621864198836d06de0dc41b9934327464ac447348ab8a7e14c430c836d06e222ac8bb42e38c5a0b8a455c53f0a6218641b88373233e11cc1b891a489eb18b4170865488770cc41b88373088e23cc9a184f52a1a0dbc1b883732af610ec49e44f5888e0cc4479837306e24d0c4a684f506da45ec29f85310c3e0dc41b983e9233d22961b7837311d6342c4654831866221b41928d291061222637186c690630d0c45a46b58d6a20c497e485783da19ca198c86d10ae0cc2171c2e3271d215e3a5880f8d1207dc983434f926a0db41b887ec8663249c19888a5269e249c4a88331114a25544368857069e1c0c276880f1292222445587da91131fc40f8888927f624924aac37106e61a14348928112a10cc63a5886d124e0cc40f585ff0e06140428b87db0fca1e744aa868506e20dcc348895109d61f743a3832924d2308497b888905ae03e496649558e06215c1a788ab8fd222ac2f389588663143429f8531124e1864198818305fa0db41b9895506924b4a4aac68910da1be419886b310421d2407c92f70e95249ea0c8926925f0db41b885e12719249e44989268247114c091489386da0dc44494927924e24bc4a1c44d10bd249e436836f06e20dcc21d8927088e2534407957b1285249e49e8447124d21b61b6837110da24ce20c8253083521b64aa8933089621b242bc36f06e618ac42b4c53866a0b9c61048d586de0dcc46a8d0b126d2be69a188f690af18b442b488d86de0dcc315862d11192466a5a87dc8bff12b42ff8918928f11c48bd4919895a251c2578918928f12bc4a3492388da3e1a43bc33715f117fe1b7836d076a12b46299401124621da071c5ff01c535460e8815c928f12ec4a34bdb85f22fc2491c4c11245246e2e38bda9233246c48c486590ca11344a14c998d0e1bfc3594c5386de0dcca06476b9aa23bda13ec63d059d038e07182ff04fa1dac94b4b3382ea0c6a56fc29f196d2a1e0ff803d01024d62355c731242a1aaa488c2a51f51243e692910292172b7c54348df89ae1fb449548d3806e153c9f848bd844a08ba44dc565198915ce2b98c1090b74ed41b6836f06e622f444d8e5b201a234c685891906da0dbc8b7874b10b6237c8c18819120f0b9ca9f48df86da08b4114890b2205234e1b688bd0a7e00b4469828d218a0a7413491871f122ccc46f489ba76a22f429f802d06e20dcc629901f2046241c469828d1fba09a444d84d72059241e9da836f18a6405c488890f117a241c3a582e512160b9c11488a7205d241e7f78373204611dc4834c53a76a35fc48f844b10b52cce29f802d0a62006c31093d5022524469da88bd0a7e00b41b883731cda399c48888d3051a389c134889b09ae39d2488ce09166638ec9da88bd1222389c14e890692234ed41b783731a162464736853f005a0a3c17e891096670dcc73693b5117a14fc016836f052a389c146828f1a160bf448c891188a6226a487c039008a3822485c2e505b20b9c43b88d317aa248a483c2d706de0dcc68582f505e62464491874b28ce21da482cc9900e5240637186d90cf923ee16d88dd8ad62cca46dc36d06e6461c467cfa908ee46a245dc6e30d89229e2a492b490af236c68589488e971d2c488836d06e2215c449c5e1083121d625695088e971d2c449836d06e2215c3f6c0bb08351d2e45d874b121e1be446788a706a60dc41b981eb0a0e21d428b87db0fc21fb4a0a939e9177229c1b783710bca17a4218890090eb12d426088fb120a4fec43a474b83d61bf41b88373120e4d0c46e816706621a243a588ba920f241c47f89050c764b3c26188fa91ff141c0f586fd095e314c9be851690af23fc485844b10ad5046a0894251149244e26689130955246e2ce94a491370dc41b988df2686246a446c88d1a16226aa12c4f312a150661b8837306fd504628384f1113d503609584a4a80318ec96748cf86de0dcc316862b119e342c482474b82061d2a8abd15722ca11cc89f53fb86de0dcc9d8c12b098a12929cfc8dd0d0e4d0c483538d817610829b3c47508e637a29a7c17727614c8ea48881b01e20452990c60d08c54c4e9a5951b03594c260fc93e695bf0cdc1b24a8786ca2a1c56f527783f249da983c32b0fc54a0e80a910b05463e42921cc0f1e820a6c7f24d8186824c1a35ac32b0d690fd620683f51b0148f61b78399283234fa2d6c5ad0b5e1bd2911c3fd080a3bda8f6c3990c8e4fea8f5c5590795469e2268986a2fb0a7c8b1511d8bbe17642a1478d8f1a28340818a229fc318f47d3c70d0d013e7e5ff8f389b6f1e946bdc7fd0b9d358e6b18d7b05be0b6c5744db3a01a408c23b8f389b53)) (q (ReplayFast.packedGroup 6 0x8241f385e104ae417404e85a70a9e065441985d101b201043fe871882db020c0b685e104720ac447e844910a90ac644b820b040e333496882b10a720bcc59c42b1912e082c1038ccd25a2111c29c82f3174908e6041816d0bc208e444288a084731414496844d10b905b644b820b040e3334041853f06a64db416a82cf17a2045c16b888d0e461e5440592ad120601e4486416b81be0adc0b58843089a22820b5c0830a7e082c10382090652059c820907b255a1e543b7878b061a1b4c347868b04c2030406280c3106621a40b584472102217415885e1109e4db416740df8416082404192eb01bd05ae1048fcb041641ec103904103fa08b48488e190ace152c01b87510a521c7c90082752785020e0418957089a21ba041c2b5056e020c0f481f303de210c41f874b05e60be4428884f109615ec43540838416082404186850d120c7406fc8f1089a2142041c2b70dfe0ad416b83610f2a08b429f83530a8214cc04182f305f2211c30d80df047205b40b5886a847314fc10382092126096c82f416d8f2a1bfc29f8353089a254c0b5c62d0fd1037e3cb88030dfe235c35885f522d9020e15b86ff056a0b5c1b08795010605ac226888301be235a0b5c53f0416081c434884f0bce333443f889710c621449ca886a81070adc37f82b505ae0d84041879b02d605b441f88330f2a1e2c3cd8749056e0ad41168847109608e4428811f0e96219c42182b989f64efa0b6c3610f2a14fc1a982bd0fd105ae29f83530bce21a444180c102320712041c7950f161e643c382b7056a08b416b853f041608240de81650636020c36a85e711e221a441e8883065605ac0b680df11ae0b0c11c825b1f96222c70c40df8416081c66688971282254c46184b92981020e105820902ca0c6c0df879710061e543b782b70dfe0ad4116853f06a6098c13087e90ad2020c15c86350c5618bc42380df04fe0c1471093c3199e0c2a13fc8c9112e23d206fc20b1bfe3f649e18763060a037c13f430b8dfe00dc1068211066a153c35842b98f2a1dbc0df853f04c2082c10481650636218c474830b1281020e3ca876f037e14fc130808304c6082c104816506361e2c1038ccd057220cc428884f065605ac18282391fb2222c71042b98416081c66687950ede06fc29f826306a61bfc3f485690412059418d878b089a235c478883d0c5a0ae41958fd91c4242f411c803728c50c2e19583051c4242f406985f51d8a094c85f42b790aa113448442b58a82082c299889f114a14fc105820704121bfc423830b1096230c0f9952d0bce1e6c3ca876f056e059415a831b059e21b445842b78a7e212c06083530416081c15b887903890c2e2a0820b0a660c2a15ac76f041608240b2831b0a7e0d4c42588ad118622c494585e70d120c143f487d9056a42a2452c20b118e20e48eb42b78a7e0d4c105884b115a230c06085e7038a098c15b82b32151211e19a8846913f22dc185c62123ad0af63ca876f0f360d4c06081f30fb20af40e242398a7e082c0fe8207041209a483d8fd9208a42f41858e21046a08645c5803704721d52445c037289d211e423874b066a0cdc44548978416081c17a827c91271ee44f2488d83ee07c44394885888e225243fc20b040e082418e831b0dc63d6243cc117059914f666684ce8a73082c1038ccd0a8214cc29e853925ce09f443f48758256556a436c6252829219679f82971fc51cee103873a905b0c1c15b82b91059218625d920c90bf215442883291085216e220886090a71404276889c8ddb04342a0802b256e228444189410dda252a268cccd09a1211e45b88c7065622c2422d5a725dd1bb607e86ec9083082c104834325d520c619b8830907315042998620906313ec64c474b841608241a08b328e770be432cc59d045d17fe2f080bb0e7514fe454844d108d06066079008823f060408f453185020c8a21dcb8308822e3a1b9c65f0cd21bd21b8c08f26710dbe28f8a5e86db159c2a5858a86c71bac36e867886b74b7c43a88ce869f1bfc9a9835a86630cd454e414584860c8a091c47908da45fa08fc20b04121a8c191401b823e006c4a184470035047e1b8836d1265006e1b7801b06da047c48f41218c6a048a08fc59d076d027e37286c6805b18f416940238dfa145a00dc86d00460d8c1b9837102424d0c04f802303e221b438185ff0036223408f8d84803704841a793d5004604e42ff853f005a14c400d836f06e6187c088828d2496236a090c02303e221b41a783310bfe0484a0c88ef09da1fc43ef87430876051407f88b48877008c436836385d61d2a090c0230662046408d88a4813f21b4011874b05d621b43818023027217fc1b6836f06e64b8c3ef880d2512045c42d84d3099e12ac31294070cb1008e1a78023125e0d3ca0c809f023f13b4280889e813f21b404f85ff0e061fc497181f51089027e04f8841089a221204fc893013e4fec432409f90da18ac43687030fbe203444985ff06da0dbca038650805300e4482402391260d3c21d886d0bfe00b4011802906c60db400d83731072214c43c84ed27f624a4455862b10be07d43f887df0f9e1f1c45f8495112e02f40de811f024245ec787803f013e1c64418873522aa332424148bf88760cc4471834f068a21b4315885309da1c0c2ff853f0a620dcc3e3880d0c3e22fc8ad86550542) (q (ReplayFast.packedGroup 6 0x40fc7ea826b806601fc2d382731c3a09ac136882e84e71d94900871f04e614a2418cb8b006e1d543ae87570ec21cb4404c77f1c3a0abc44a465381060c9441e89090e0a54b43cc880d0976082c1038209214639dc8dc90dd20e240cc32a854f0b4e0154404435181060c941058207095a113448487052a5a54fc3cc8941101a333427a88d6869f030c10c8083049e0afe77182b981a6390a10dc20921110866105820704320afc435834f109e333416792e710c6189441f84b905d2086c15c434f8ca6219c43482bf10d61c0429f85e701060c9416e862d06a2214404183250e96210442a884310de1a1c27d834e8ca70afc43582190186082c103811f10a220c410c82bf10d6047c4288839095a082c103883f0ca60ba442782b9059e189410dc083068e215410d886e9073030c1058207107220fc32982e9109e333443184b9225520e6061820b040e20c6973884f05ba196613490b48ca709a4061820b107e0b6c85a42bf8432081c32c88588573210c061802b003220fc08580fb1ee508664348083064a0b5c42a945d0f321e6c3cb8787101a1d24401821910d6225c17c884f107e0afc428811f10820d04433886f108605a415c42bf907e030c105802b003209a411cc1111a35086642a870905ae14fc061808304720bcc427862d106221bc1a1885104d20afc10c820b0ca63f949958e2e9063020c2bd8851023e0d044338831108508e632588550106082c103883f05f63334431862b097208e410d889910851bb67d191c91f1504761e6841e8187020c08e82511072093c2998541003200aca38834710b6082c103889d0186167439d841f079a214c7d588470dda19c4117484781060c9441f888b10a91bb6429873b0b3a0eec1c986ed10ba211a08ec5410a66187a061c0c30239227644e891c81871134061489d889a216242dc89d10b6110c49d489d90b621a244cc34710dd22562c58d2100e5216e226885a9123115c0ad45978aaa1882032c065176d16462cb85910619223e0fc92cd03552236065802e8fc707d43f1488b897a0b946544885816a02bc1ed487f8aae012420983ad070d21e62518bf30c7e0a3218ac315069121b61fc95551b35217e37586dd0cf5083e14f820e8e8b03fc17284b302361d141ac485d81a617d473d48479e3a17d478f458f868e06ca2c6c04b285114662c785190b1900d601a8c2e8af315d42bc4845896218ac276845325e61fc241dc845024120d617393ad282d006e00d8d8e9067006c88e482d803652da290c01b0a4120a600d88288ff3006cabb4763803655fa3a8c01b2ae51c8e00d95808e33006c9ba4711803654f2366c01b1f391ad600d95448d63006c9a2468f80365562345c01b29cd18ce00d91748c63006c9bb445580361152317c01b178d17fe00d93508ad3006c3664543803649fa0b1c01b02c506d600d81b48a73006c9324531803647e222bc01b23ed0f6e00d91fa805f006c017430d8036150a185ca1f1361037e105820701be2332183c11506910c1627f86b28603139c2fd42c38dfe1ad215dc32524850ade1248cbe856b019c63b42398e0a08e211ac541046906ee2a081ba856705e429842b18aa20c02142c54b08ad09de0478be284eb1044ab8425b8e162d7212cc5eb07b508e61758aa8846b1904a2d42338bda4c3210dc6ff18a906ee320828482d70c9c54740c7819652a2041c083018e0476434844710b9031e2268083018711244964083818617fc04140c585323d0a061c0c71212030c105820901064bac06240dfa5ce21ca063c0c30416082404192eb018e031445040c78416082404192eb01860ca447880c5889a217a061c0c3018a235c226884e818b037c29f820b040e04748228269018a179c46140c58416081c08e904504d205ac18383050a7e08d41588353018a031c13181bb0eea1dcc0e282bb0dad031e041853f0182031c2f0821b11f9031e103853f02d6031c7dc80830d4e009c104825720ba153c11985d10ff2200490a875f13ca32dc82a8be320a508ce104825b04ad03161058207023a411413a827702d60c1c182853f046608d41a982090e164ab40b6879b0f2a030406287490fd218cc12c825720ba08e412dc3e7295508e61038fb90a9e0ac40b580830d4e07f491c8835047220ea12cc2071f72020c0fe85e104a63aec01e821b107651da10dc44710d105b6956926b04c504760b5853f046608d415880830d4e0d4c10581fd04b6096410d82b51fb20adc38592ad0f2a04740b6816706120f9c2f088350fd242fc318854f24710476956879b04163f6429f82190562020c1a981fd038a046408e82b321520b0c2f082531d8a08b401e90bd1c42152c5c58b7f0eaa112441d87108587082c7ec90bf0a9e082412b94ab1c420f9c5bf844d11a50ad629f825904b60d4c18281bb10590ac60fb81eb112106ee38587071211030e105820901064bac061816502da06ec447884302de110c44e9325113106ee0b2820b0412020c975816702d221444768443264a23920b6c20b0412020c975816d11c2059c44a416d889205b40b3884282db082c104808325d62142061c53f02da030442a853f02da0304421853f02d605b4956879b0e92081c12c8fb90416411406180c5018206ec11c82b10a0a111c0cc829d11850ac629f80c110b908e61038fb90416411404186a703fa) (ReplayFast.packedGroup 6 0x14ac30f4839804a044241bc6ab03420782097c4a7254204bc08848358c76131c33e482f9f5e3e842398f90903f02540f0480785f2057a3f3c3e107be16e427347b78f6e1f9c0a1813f1e5d1f9e6fe81411bbd1edea768e0880cb549430c4005800a01922bcc0050af10dce00283728f170014aa845ad800a16b23bdc00526111dce0028c668cc700143314765800a53623a5c0052a991cee0028b068e4300145f7471f800a514237ac0052a9d1b9e00295488dbf00148e846d7800a555a355c00518051a0e00293648cb300149ee4653800a4f9a326c00527dd15de00285768ad300142b44543800a150a2fec0052435175600291f08b0b001437a41e1800a07822c1c34702ee4dfa2b9c4af14790d3e9f6834e8a5300f401d8f2e8793147c1e4443b93e610ea13cc18d04f114762b587e681ab32c421380d50f5d083e3fb875f041d144e3ab877f290d144625784bd1491143e2ca830c89af14dc30f448b8b3a47d21d0c40d1afd0bbe0698d5684ff00dc660424d92da12d44b940d792c20b644b24005800a035a0eec571075105160a2834883af122c92741cf81a61eda008c0550069001629481d70a22160c13f847508da001400881cf07620bba0e7c3a103ba073c2878513188e357cad0810f004a05843379381084e14ec1f28d76802314a413f846d08ea135c0eb850f00221c8428e8da70bea545a002c27f08e611b423a84d70a5230e46a08b01049a3474002424d8a5209342aa866d0c3e14ec2118c6d083109fe29493f9049a0f9c2c28d3d08fe11e46218d8b160234245e985730cda09fc9744573802215cc00245858a524fe40eb85830b0a310c2ae804b240a044c0748ce50baa007c012810f03ba14440e7851302c217f46ad949f075117f69fc850f0a260e3421383bb1ae619bc1f285db8a764e022eacc4307122c041d58bd3002234246ad8c75052a110c40345858a5215740eb858327f209345c28bd30b0a303420980491ae6481421383ab1ab51616287818f01a613b44c344d7849a178426b45298dbe1b9c26b85290d85160e2c184f90a1e144c2808a9e8b07143c28984ed153d14a62f0824c8a3b00145808d1c867f07dc25a862b1069075e26b8347049a073c0eb833e89af13b4287851313da0b0627f89fc84ff4ff42888d3d1b1631d42a8804506f20ebc33687a91ab6133c5e9872f0d05093628a86e70b061b7c28e86c90d8e0b049fc8529049a362c2398d40849b073c0eb8583035e1b9c36f851d0d8e1b240d8824d28061494988851126e6143c13f8b010a461dec26b458385820d1c28e453f943a2d3451c82e915c514a60e781d70276523c0d6452389da2bea28ec27f0a1e0d4226bcc7508e631a21eec4af097a293a1a8c4ff09da2e321a7c34f153a13c454c434f89e6141c5c642c184fe143c15ec50109da2a6213fc27f07d60af213fd22d04fd0af615e83fd1a710af615e84050276302215ec40307d6360a13fc50f0a2649c41ee827f1a9a103c600427f8812102c60e426d89764b8a135c4690c0a1a4c36342698a1a1aca11cc0bb0365086e7838a030656281210cc8210f26207c3e784d683fb17542ed86b4823f12b408f844119f612bc69f8a5c823f12b425784bb14aa34fc52c411d8b561aac11b411790f204bc25240c38bce533a006c00d1096003422688c28057082c10382f325cd003610c826d047222840f3811711ae04740fe800d0186216c2128083064a082c48483590f321e6c3c187930056086c32c88f1023e21044a5895710ee4ca4051877c805722840418325041600ac00c822d05f2220c08580fb1a6a2e4c28c87f70ebe2e2c1564239822e09b446b811d03fa030c041820b005600641a088f104d209ac17c8239110509ce34b86c284db113410c411d822e07f4006821901060c9429f835312a623642f3826d023a23d408f894f121a2104384945d12b61e5415e8cbc823b045c00688d912a607f410c885b01060c94128824f121a51743ca878b24ae253c225811d126109b629f800d12a6179c08b88d903fa030c42d8083064a06f40b28273121a1c24a2e87990f2a1e1c13f894504da23d413482c10c4a4e9c49043098e62316213fc53f06a6082c10486350fd2503c342832311e909ce46c82fb04d623d4136c11f0e96253c0b488a284d7082c32c411783fa003429f82190182216c2128083064a0d4c1058207199a225c1358953128a24342f381f30e1251749e4879b0f2a045c0e283090fd218945e88745110d045e103820b199a225c4a2811702360b34179888684d70abc04183250a7e225c13f8953121a047c3a5884128ba4f244a788a312b61e6c27d816908961a1c3c9937883fb0034105820705ae07f413e92e7110e0b9448641fd83fa0b6c17288cc83fb00340fe826d0e7609ac47c426d90e60b64438426b85b223420fec8d905b2243206fc63b0cf9003600682d705ce0b7417480de801b14fc10c80c10186020c1a7822d04a2093c1a88653001a09cc28e87010a7e179c10581fd040e08242c2858304da19348518f1b23724374838805504d5003629f85e701060c9441b8b6d04e6003428ec0d31e490036291851d001a20c40698eb684e73a0c2fa8e8084db09cc02a826c84e714fc1a9820b03fa081c1049043209a3f1c83c82630b4e2e2c3b987550bfa1b5a136c20b03fa08244188fe51d6e)))) (q (q (ReplayFast.packedGroup 6 0x218e4318bcb0dad26a693689e708862e021f8cb03089a11044d4436d87e20db2621c2712b0d30e6175939a986f1aec5db4c2f8c2e150a4b5c971088225aa378c4330862072c0ec86f0985316ec2db88ec98431134220898d138d30764b4844d14a1303e1ab863d0b59303657e844d134d2e962958d608e974bd43a5424d849a112c5d24c0997f610346894c038e1a2382600c70d0d8d2fbe21b85d2924f0d5c4934beb8bba287218bc317273a0a425f1c4bd2a0d2f4e28084ff152d2f1e0ba8a54976f1b8c36c8678973b10dc37586e50c2611525ccc47323512e3e2a58d56943b1c3450e4aa1a3024d2481649899542110c4c44b8d88aa10da270c4e108352e1629d8c7c97072e0c15282991eb92e0e85e829d1efd241e7ed8f3305363fe20d5c1c9035509e61528278896312c44834269867209a210cc4f704310c1637e83048e83072c91841e583ca1d025bfc54f172913d638284f48ec714ac3b146cd8e221b321efc60f07bd20760f5881c84db1c0c1364b6d801a00ba2bbc2170aed2a1e91e807486d30da45434b5d82ea30da5a9c1ef18511ef61a287bc8e83046c3a04b49a3da2fca59fc1f728d12c960fc95328c63082c3184b019db60fbc88a48d9854a3dca1f4c3e711b10a1e1ff83e9223505e60bc828695f32c047b2847122012bae57c8aea96433d2414e9046962b2d245a64b07a30a100c8c04b0188de11f47b44afb85a24dec2984945928a081c1664939880a0ff477243eb87d624e248bc475122e45fa57cc3fd08064422308c6111b56206a358d37b0d6129361728a4c91d723ac16c8b20954b0b9c16e8b1492b7256c55284051da928a6a1182d905ca28a2143c083050e0c82575d12f07fe4412554c0f103c101f603e936b24692a9e88192531ed52a964ad9104953f2e8c54ecf7b20020a7485c4a99a4463c542009180850f08f4143831e947328e47274a93921632a2542ca8516ad2a3e1ed84a694bf13fc5a74a55812a09024fec4fd13f9293e53a8ae1066e2bda524c3db093201a251cd165200620648a249fd89fe140454e493993fa2bac49c4a1f8c763e9a486c90d0b090d3619a834c943b1ad449d86b90b090f7e189828a812f025c1ef4a0586261cea501c6e50d9116fe37185be8aef09242bb474583de1d124fecaeb1df123ce1cc839b11e527ce39184e49107075444149f183a2026c29849ed864205e4434831c8ef31de40c549879d4a101480143eb880a0fac1fe8ef2857b13f415e474b8e96554c18646438c8615fa481c6431205256e1fe84011db925661aa81e092af011c355485990b2140454b495589da2a9a30cc52b0a6e18624a9c41317d525462d58087084e51ac65844dfa8be137a4a7ca2115c5253632384ce92970fdc29f49498436283a4a2c71705a1250e38b933c9283012ca9846a19732346461645918d421a742c8493f8aa2537c81f493d8dce187a47cc3230d3a23e2042c0850a0e13c4552467d8dd61b7433e47518d3a1a8441445bf8b7e1d4249bc6e3126d24ee35a867892730fa478449378b7e1c5a351c6a319ed24d637185be92671b9c9e2493187a210d2497c005074d24b601280cc8c931b9c30f852b0c9124aea39828c92532e7423149278e2e1612492c6e306260b42490c4c52b3923be7fa88ef1ee1247e38686d6923b494408b491788fe20ba48ac5af0d3a0c32486cc970c860c32484c9a312be0b7c4cf4903873215fa2b9c4bd0ae51f8e0fa87e30da22f9a160c4ed058123f60f8896491f31a84186464d8c9a4ada47bd4851f2d0fce7478e9907e63a4a47ac57907491c5e32286410619093638b824c91e71fe439184e891e349b447845b98b721612478c44913e123be14e90b291db19843358584826f19640d381a3026d199633286750b0923ae58982dd168923a604880cc91cf43ec8b6864f22c523960fc81aa91c747248ae847f1ef50f061e090f891c31ad433d48df829a054c0f048db8afe14e246cc5d307ed235e10b82490d060b2c2d6830c87830f048b548d588ea44e2362c70d0d8923460e988cf839606ba466c6e30db219ea09bc13703c1232e0fc920a850f0a1c18648c98d6a150a463c6bd0dcd230e7f1829b1e7d22fe7fe84271ff51f0e2a487c2916f10d44ea48b580aa159c59f48b18aee0892249c71903c11246074802e837b1f7c3ed87cf0fa6124424986d1037a1372456c4af0fe24e14a6643cb8aba0f2a455c8ab12be040c4ae48ab81fa03fc4bc48a991523ad42a38eb29153152c2a78f22825b5244145812d110d22964db89dd05c2270a451c2e11361228639184e6913f07540e681ac913b1fe42714899854640ca44bc60710524cfa44ad4430419222e5a982df1649221e01682d30ade167a441c6e909d121e62a78fb490e750146ac487187b61292437c03d1a7521ae37786e10cf9067e2d2819e86230c4418b825690d31a0c14648678532435a431c5b907c9217635685ce8ed3169c3b4485b8ff213a2137c5850d8609ba42cc50709e22a4a0bec17d10ab05e4017452182ee1482429c1cb268d13ae1ab812903c105fe012817f244213aa428c2f70c7a13242ce8fa6909f3c34a58484b81a63952423c7510d9d210e25e80ff05ca1c2c199932e9083018c02f81e0907f074c93791e70bd610da0e7c0390802073a1e0cf811ca645241e087290eae0a14803483d8ce2) (ReplayFast.packedGroup 6 0x26342268a8281df45b49d4824704a20b5c4178a3f216606044d880ef05e60792231ca4f22d1079653b916906ca242ca0440ef84a2091c9d4882f216645b4129804d044e0b5c17d8ccd03ca118c232860901de0b520f2c251048e20bc8598a3f0106094c0f285df0bb2138438b83d522e714c416a41e5999a06044178451170a4adc07782d50c4a07948b4916f927244aa0f2c3651216086c0f28ae491b71b1c37288daa2db17849d484ad048e094416b882f2166060453b8d89129d455634b9320a28314f417d42b18562152c8c8513993be112c5bc50639cfa3c840698d470702418a895d0091afe450a84dc393076d230673e8f212136034c4605093a072424c80a511d81a63a92863c6f5257d29f68d6919081c7431c84d917b01c645ca091c12314f9446e57b850d14e941568019349227939ce7398e62973348845ef412382462e648c3452384a2437c129905514ee07e40d881770a461784586c4ed09fe2c32291c4fd0a45415682a847919854406128810f030229da86fd16308f2450a85ec1f92179436609584a7121b1b6c48650d7a43e47d2135d2fb04d528fe78694b1147d29f68d9918d08de46aa53bc4fd0a0213fc53b85e114f928fe18e831b0c1a36aa51ec3b7072626a2519ca27146628fc41d8a3c94bf13f452f4ba7889a2e9a86ac17709c9243637186eb121943460d881730bfd42ce85994b0a17b06cc954848ca1673c3440d43998bb20e646e08683106541ee83d9168a1533c349de484f909e20bc08792a9276d219e14c886708e6432a851cd7f171e034c722509388e640aa845c28b27421e2a46ed20311b941fe1528f551f2a3e644a88f4ea0fb41f48519092a0fb0a9483f4ec998b202ac040908a823b0a64764907d21a2436486a803d0239428e14e8d7f216d424e7988d7f1ee941fe14c8d7f1ead41ee81c829921c541768b19055a1ba0a64819504ba542410e37186eb0dde24324acc9590519410630e8a4f10b245a2651c44715dd213e4278ca2a0473624606501fa0063cc40c78ea4a02f0f9c45783ea9fbb113425784bd12d912de5f1844d096d36262238d88984310cc1f84ba993ea0fc461083391311262e4e0832913152d6628184ef16b20bac5d44fdb8bfe4b027b4cf690b993eae9498e61081e373a7cdcf9b111d3e8604985fe920b00e402a890496bf2c745af4f9d9dca0ff47754f0980aa159c78446518e0619425abc09111bd2c9e59382d916ad2d9622b806896c31c5c99944b19682274c5b28b6109622bba7cdc0b5015e115c9604acf8a022882475c8eb159d3e5e5a68aa515c5207e048881e959f26c456782e115c102de05b80b108ad36ee074873a81af035c4844b139dc61004885463b8c7218ea514d423145228dc16d8b1292331aec1b945bb830a36ea1cfc6fd1232008a18cc3190b7504ce099839e9f1307d401143778b4e0dda7c3c40d1cb929367c39459149a26c21cfc0cb073d26364c694c912f9293e54b8a4e9f0f437c5a24f8581260f8a583cb0707fa0ffc8d84f69a45e0de24f8c1d913e1025e9558f0d012d3d668ef8ee52282103c89e436f86f20dbc3e14f4d807201146fe4f43a20a4d247f84f0f9fce4d248754a53897a12ec5294f09a5661622783cca725a91ac605a80af0d613bce38f80bc86ef153c1bb82149d2738bc14a8e109ceb08f41864e6780260e9a5d6c0d317592e5e22184bb095e2e5a710c4bb095e27e2648c4bb1361172e2e58210850f0a1c64891089b4f440c6bf8fee929343ac6bf8fe68d4b15340e7421b843625245228329146916ee2dd86a48e9704ac486874b0dd6568ca884d8f80961aaa69ccd392255192635d86490b0924be2b8892e9b17179c0b64d85a68220726c1c5f50a3135de38b82d28c7718ec1d34d73894e47d26b0c0132add357e38b82ce9ab7145479d4d4d8a9215348994d41a63652c22dbc5b70b7617f269fcaa9052134f6025953691e723cc96445978cce19742a186e70b2d34ee07883209a7345f48194d29851a49446d24d1d886210cc37593c09a37115421849558a0213fc4aa4d19a9962d3a59ec327066a2cf254bca97168e0ce454449479eaa3f5414e907e924743647d1829d20591bb68e486ed08f6248a376d1c9128e1bb2689cf891f3611cc7d148e391c644ea62ad40518a9342623a917899f728845a04a97866a0ccc54b4cf78d46090cac74b37a8262cdc57b4b7589da13fc5ba48b99e9a0a7482545a98b5222e48c584071df12e7ea7a901493eb2e7c220844d13e9298625784bd14c1047e25e811e99cb101c81b4cd19d6214547574ccf8f56123a664cf531e8e3ddc4a88f7886630cc45718a77066e2bfa661d0150532432a5f5c5d717d5060615d818086630cc45a7833915150cc6199833099832e0c80249278d7a1ae44934cbf82d2136a52bc395079e0c320d5c1d1035525ae4b5844d14ad043604181a9021932f61528cb6926f1bac49b4ca990f6133a64bc28f27421cea5cfca0108862e7a63ec3e71afd2aa60768aa88bab175408849178dde1b84340482fa5ba245c4174c778dde1b8433d48f79ede3fcc14e90b087e70fcc47b83fb081a3e1225bc95f096e26aa63ac54b26c60842636c6bb0c4131a63088d0a92b303c407689590515319e2da83e298ab2f7c1a44c478e1a19ea5c0c6210b734e8437345b58b6a16e2581ccd107c9)) (q (ReplayFast.packedGroup 6 0x3ba406982c085630324387824704a2038c2ad94bf0bc62e1453c84d11de20ac414544d18b5e0d5490789ed05630d5c16485ac8193094400680e30ab6175c113822d09a20324386893b0756213a064c251013e134411682270bae178400680e32362523c1d5884f0db223c421b843103a603241f184e7056247262338ef0a3631784123825104a64f5c8d881b3097646cc8b182bd1e1a160a282c50529353bc60c090229097212c77851b18bc229e6a4780e28a0b13bc2828a78a35b10d421985ed074d35066a0881aa35726cc2268b10a353115421a519f886210cc02f940a95cb11c48ad4acd87de254241dcad715ce2b3441d8ae4a31b03a4088811302a20bcc9dd8288a147012c2c680eb02a205549028113077606c4851817707364fda8c5c2fb243e4fd28c0c4ff178914c638b85309317262c4e7487181d621c264fc00d170a327c68d88f098f731ec0c78c22a2ff0b2418985849403111c2248a00a2fb222421b517b86aa0a228bccd1129462a3a498c02f111224c2220c4411399431680690c5053244ea126c24d16710c561a48355062945de7c6829d219145d6214841a862b078418a8584921744f419c910087d7327c1f546f19ab21bc2467c061019920b60418595075e20b448547218d721af4390483f886e20fc4674dc19b82115c063516f886a23c25b2cb65005d45b64b4844712e1455e5888cdd15a144f62268a0ca2031134534497992f2113453d50df96c6431e22391d2a147020c8688b24905b20b4302860129e541f64d889b3133e0b8c4af50638e061952825c0d319e53e7640b86ab125a044a52ac1b12552295277cc0390086377a77ac0af016a00ba747c0af016a37060fc85ff112133ee35e8ad98b72187a194cad915c20ca453a4bad9cca487ca254a99a57a44f2304c4cf2282182417d49a982aa5232478c8f1135120be0f28a3f105d160e54184470b052a0617a822494ff04bc37790d88a6320e4088853101d20b5251ac35503c90cbe1978327066a28d250ec31d03c91176063845c8883110422689c6810b1134042497b88520eda471c44d14422ba2446c7030dfa1c1c5d54889819222323b1c05f086d17ee1938a808b073034541844d12f6271204fc6dd013d134636d888881c7094c07184d10b06310c2ec86710cde0ef42ac824704a247ac50b9299166e17ec321c6ed11c517ee338866f077a4a6459b83e70cd6020c17c85fb021e060c8f790630a22455c85190968b07038c26886710cde0ef42c185e116c5160e07184d104a2020c2eb85e10ce219bc2ac824704a60fac3b18a1d0d1e160c3214763801e10043bc45838ce219bc1de8a9907d6020c00d8a3f0b06163c17c8a7f12723e745d68e4e8b074dcca0d80eb0ec60f8400a88390b06044a268c0e30c3a038c35e84d104a215642eb85e104d6020c1298cfb0c0a370454c8b63a3aa2d8a6e0cb712096335a67dc0e30ab2187a663c18d1e79134607184d10c39253e77c8e8f08ea3bd2268c4ad01c615649e682510106094c16b85e10bae089c6e0861f036a134430281550b1e53c467d81d5001e1de42008115057a4ae4663894e99f7156430f86050d7a1ae446385b908520fac27182bd19f5370607185590c3e18141298dc1001e1de4a2084011afe4ae26e0c0e30ab2094411683b70c3e181435e86b90bae178425693cd04a60b5c46385b91b8210a426783eb09c605542c792b9057a41f44a75097a58e40b2744d54b1d11134626882fa8c874c14912439d873a190a831d043094d3b9646d8b329d932bd422689a49947052c0f04b99a166487a41cc015107129f606988aa947b3334304d0b31a1517ee7748ee708de3b922c5ce9f01a637e2291ce0501a63aaa24dc09b07b5117698f802e86cb034c5da42b18bba117424d882d08aa15fa071c25101c608b4123812301de28fc1588bb718020ef459b42b184a6094411382b101c6048c12390b306ca06cc116808305f607e408481b1077a05dc38c93f708c704cc4ea4365a3de333416a86db0c190ac615880e3045a091c128812301de28fc8598a830a460be45db810f18020aec1b284628a4709441238123216603bc52785e10a460aec651452384a2091c09190b3021e0944291907b192246ca2b0c9df089a2de2158c0e304d708b41de40efa1be45a2071c22d044e091c128825301de06cc0aa82b10ac2192c17a867511b6094412382531666060c2c580e320f606cc075826b166e45ba2c5cb330366060c07180eb04d62cdc50d8ae127c62bda2b0c1b302aa134a158c25104a603bc0d98183045a089c12385fb0c960bd433a84c30c1a236c071d09318820ac4108875d0eae1e9c3bf906314fa162c2b0890b01c6219c77889392145038e84982b1188208443ae87a720c636241f880e3181a18241e682c09217020c2ee85390d8d236e9db86231183183c9f2484f8106177446d460d8366020c075826b27ee4afc0bb85370a5e2e1430681b110b62c3c0e69263218d17ee0d9815505f606cc2678ccd01d242cc0888b991a1600541c985fb2a6a0fac51e40e3a126310415882150eba1cdc3d380e31ce629f46088eff1d92316411b909681c739f48b491bd1822038a304d0931afe2304270ce7301a63bfa077d3a922da03bc17a82f909c10d961b2890b0a1a2bb2270c1fb048e0944129882f109e440451f916903cb) (q (ReplayFast.packedGroup 6 0xa0c3418c970466133a471c0b9009914860f2898d1e1a0214471445d889a2ba21ccc1170bc21c3c129824701c623641f3800d009a133c1cc8595075e08a44198d9b185a28947878a1d07e229bc0d581330a4211721ccc0e30a620edc1ab83990f6922be4f882d081e30a3414580f125551dee1138ccc8ad30bcca9544ef891a188c094877a89d708a471541178192045a126c217049215a208bc253022e13bc1268b8509d622bca478107021207e400681b102ee1c64234804f027229e2457c00d1f3513ae0fc800d23ae236424680e90c4604240ba84eb0e9f222447844efa04609345c28a9323ae12345d2800d022e091c9f289150ab63c3412984ef107222bc3a785039fee35fc88544efa082045c1268b851526475c2468ba5001a091c12993e51e1a24542ad853f1aca45a42818b5909de299256dcaff15c60cac56d504193624f4c304844b0a7d2a4e81188d991b22a4c80482a11e81236687d88d91fed0936064824c954b34542248aa499531b6c821424d822e408c00691d7049a3e6c123825326e24102126c1172046475c82c8ca91a72091c9b8881b27b6487c1264ca9a0b2045c81191d711e2091c9b8881b27b62c6c26783931951416608b825303652c9e2578b26a08304240fc848d276e08d40b981b09e2b07d44d141178192045c66490fb131a11241984b69844204c406341178192408c47891d7001a045c2eb85dd1dce0a0c5b44ee78e2e0c3422a859504460e542bf4e738a7e11249e94d65853e40e480a840b1d6d2da65b48cc9a046327e9eb82e7173352b4a594b698b0643ea5a4c1f524e92c4e8989093053e45a253fc22907791c6e48a8320822f032453f811720460604589855b07620e2c1178013002e1c6ca3a4b1383024944537818124a22e7c549c2a3053e3e0a53fc817022e0324123902323ae4f6c31191d90c1e2e141178321075e027c0e9843711e1045e53f810f0192094c549855b0716004c00b902303020d8c928828d051247d408b91d9075a08ba549c10f144a408c1b18b1314a529fe064815f252a523c53f8b850c46091c18d81e501dd29fe064815f252a091ca0193db204529f61c988f094f3424c620820d0eba1cb40398e731cf928fe1269124943b079451f8a6e92773c0478e8eb11032375a488c2291b3521665cc87b4909f3e641f78e9a8d3b1654322c223045d182657482eb1445178e682844b1a0514c61db944b045d1416554828886c7458c488903286170c2c282915c85ef034ca4042d5a662038a158ce4b01a63b9a0b5ceeb01a6393a08fd02b08e23d02064c11f01c6156c128824701920e0c2f09205009608e417a8a4f1d9206048b490a910b1047e071855b04a2091c0648383082217842ec9205009608e4009811f09a60bcc76481812152410208fc24704a200344ea8a4f1d9229fc0c08cd721662fd499a90d923590326128825305aa06cc123825101c6156c06482750562192c08f867707560b5417b84c9044e0bd48548c9f07ce0df41b18531131a41fc0b58443010a40843be8fce8a6328e466480ff1ac90d8e0068a7707e228e42198d1b03ca4cdc44442f7801a060453b8a3907e2079468d869d06390b56158811f01c60eac33b80c904ea091c12882530ab6012c9d489a92146478c59990d508660fc44fa907b0582212c2268628823f091c128853121660b5407182f704720ac40648275045a0be41b18bb70bc60c840e881d3086a047c49d45e384a2079453f851522d114c612882f705aa08e415880c9048e08b45db8a1d14f90bde07182d506fa0ac412382510a6203a4089811105ee236a298c0e30562032413a825104a614c48f1822d06c610d453c453185620be408742d58562038c064855b0bc62e1498a838b002e0b5417a828c85ab094412981b3048e483c0f28a7c8563038c0648275048e0944129870f0562176429881b305aa0eac1d88609109e089c32286e51526079419081d308662ea2549c84f01c60ac416a8251048e0eac30484c508ce032413a870f0bb214c41d882270c8a1b94271825307ce27b442582c093db45148a7908f12a24162322c0e3048e0944006855b15261a0c1868f150afe1b8c32289ec9527094412981b3146a34c2427c2d504a2091c07183ab0c12131425682530a6206cc064827505ae060453b83f108624e8c37282f3063a2a4c41d4609844e182216ac53101c60ac42ec80c904ea091c1288253001a156c16a884f21662da41868b49231b0e542f68430969306cc49d8ba916913c56179828a96d3091c12890b30c1e2da494d832096d3094412981b303ca29fc5a4d5051f0529fe1289162909f09440c08c9104a2094c0d9818114ee213c78a8fa3031a25e253ec25104a606cc0c08a7722d10b5612882530a6206cc07182b106fa17640648275048e00342ad82fb0e2e27c4113822d07762d2416a91f512760e54419828303ca3dec7268a7d1dd124ee5d491628a63038c158837d0bb200342ad853102aa038c2ad800d056217641be825104a624ec37586e5045a428c1dd9511231a184a49dc0e30ab6003415885d906fa14c40a5815101921c3c13a825104a624ec8f1877b036210d45b48a7987e241ec28a905c8a630bec11385309277038c123825104a600342ad810f022603a407380eb063629fc0f2884f10963882427c25120ba29dc8ae44d1a2ba) (ReplayFast.packedGroup 6 0x78c21284350bca0c2c08e825b0ae62f8ca2e94cf0f321e0c156849b058211b4158449b9dd605ac5c7425b89a21ec208ec79f023a096c29182c086172c3425b825a8467126c252416397ea0bea04dc253010a038c06493110366026c2ad822d048e310c2eb86b902c6187c9e6860525320eec11982fb2536139c15e90230b060ade08b8f7c8467187c3028537279a310c00682f3124e487c58b94eb0b06227454e830a82c70214064800d1886175c04d822d02c60eec1ca88f081370214064867101c6341c123855b279a4bac12993110b1e0eac11682270c3e18142c190231982026c08b823308ea040c15889808467045c4c38405053a3b1208bd003053a42ea04dcf771e62379c7a3856b00ae152c4184085856e045c1be84110bb217842ad808504a6091c00685b90c3a08cc0af942b0e824a5431981e1013607e464688170a4212441d691d7184116e62ad800d0b3a138435a8a170c0e22bc2904553a2ba454c23a8f7a843712f410d4117856e156c0428253048e154c08b8d07262206cc2eb931102be003430f81b5071614dc30286072532004c2dc8225144a08bc1d684a323ea160c87945b990b225140e88115057a47d449189f1147d154e042800d0b3a245c6ce84e117d6310a15bc6f5056e154c2f0861c8aa71bd415b8559010a094c2e0800d1a0e175c35c86bd0b72160411485530c0a181c6af88b1111650ac3a588c70bca303438b8e2119fe2c540f994cf0bee0a7c14992c71fbd222e512888a9163256c2248d149117294c6d3479f897a0cba38bd0971afe431237ac59d0b7302141de42b7810a138408b85e104a602142708233022e176400682b7045e16542a9811728560ed420d870f29d61bd409144e18b3a19fa15bca7f010b003404282b709c113ae68395870cd2197c2d642b7876208bc10b82490ab2094c12382b70bc2175c35c86bd071606d42bb801302c60c3445886070f6a4cf426742b7842e09241d885590c3a09c46218a1704ea19a41be8607056e16e4065871728151386042800d09c2156430f86010c0e091c129879f0c3a175c27582cf2532178481193d70b062a9487a8939129113ae2ac861f0c0e180430e86bd042e08a412482b7076e14c467d8429105e013438b44e18ab2094c2ce84c30cd2138411783b70a6213ac0ed8395181e3b9c0b191750dcd20be0878817267a502a416c4ed09fe2e9a3cfc08504a647bc00684e10c3a094c0d9855923de13849e691e30bae1af44a2853104520ebc416806903f24342270c59d098619a432f822f076e14c4275839505a2303c0b186071065021612980850c96167426488cd10be3004270879f075609d4218882f175228e23cfc4e104a602142ce88cd1802132441782470f3e45a2417c10f11b229da3cfc10f105d162e03f8081213d138612980850b3a233412393e523de06cc60084c9001a20e42c585df09c20df41d58411045e32348cf860d07e1138612980850b3a003425684c309922334600824727ca162c2ef85d911c21bdc1f381b301f21e7c9fb84e116260b048498d7f140a212a270d0932692222c27082c08f3f2c3c3cf458b970a162a50cc05b0a61096e12d8bc503e207dc5194a05853e442a445d349178a07c40fb8a188b17408c46c848d23ad148e291858b0efa0bfc75080d31bf5137e1d584de8ddb2a4c445460da7b6236204bc5d3012d0c5e25686ec812b025418b45ed8db21832065c0cb271502c605893de873b17b41ce449184161242096c6070259235e0098a488d4314bc35045bf8dd616fa44bc20b112d20de02388368d3b130c543460d8dca2812042c117010a10441be800d0466091c31983b10756156c064822f042e092430688d70d3a054c7ce48d797f232348cf469d8192214c46c8c208c1b08cc08b80c9001a07e47cd93bb14ca478c110938b192d021611984c5095a045c1f3800d0bc217642ef824701c61c3c306841b0d3a08a45b080e3010a29dc7a189791a2a05ac226947a810b475c46c9251215203e48498d7f22562634042825b03ea2f1234ec531045e0edc4a1869d09d610a446b460d8bc21c3c07185df0272003444781f9021247bc30693bb036229940b9804f191a4f6c53c4c97a7b60fc2646c5d91aee08d41118832962f47d4a858895897627fa290c22f28960eea119c117162e10441be841704660f9c12380c9112a043c0648c970a4122560c18c971a7227c47f78edb112a44522a9c5530a1d24c64c48930962f08cc13581170bc217642ef8253048e0f9c006870f162e323464b489581022252646c8e3021e47bc64891f523ae21648218c8c992f324446c948d23ad30b646c8cb523ad2d6646c862323ad2c5e69c89f11b4d2a4e1758b1693130e5c8be449b83a2076424d47178e2e22ba4c1c989089a260a537d5170a0213b48d34895807a2252532c719036128761468d3b051524567b190f5031e3b4a119c11704660eac12385df0bb21784256800d099e1c3c821852127b2163407284aa8a4303242f0823911b229dc4f8852121e90e6689891e1221508ce123839901c6045c2f084ad07ce24544f88f0f0a42038c2f0800d046628744f889b120fa07d42269156943b1ed426749f193624f4c2268608922b045c1cc80e3001a475c087823381d2091c119862311820a22119c5df01c6178438782330d3a20ca119c35701d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243c3de8a55068e1a9c0c185a11dbe00fc3a991190336421c0d98d450f421ea43d287ab0e721ff405580a90ba2001c28f87ff084606123ffc88516365624a178443071e443a2d0c085068e095c2108885010a353435381830b4217443ff87a71822252c3a98dca9297243c3de8421010a22146a68a55068e1a9c6b285bd013223f48f181b30846252c58d83e28b431084042890f0f7a29541a385a10b4a2fbc47e91e30366108c41c8d3b12962c6a6b2ced70bea36dc6a34d3b88460f8c88b4bef8b4a168448787bd0842021452a834711fa478c0d984231072252c58d83e308e6444a4a5c4510c0a252ca178bee92974cb4a0d9112921f1ef4210808514aa0d1c4a58d3b121e06cc9b98a02921f0214210894b14aa243c52a84211296440c04291290a9a221489382451fde421402285a7190134ee4429229068e020c50f8d3b110a287c914834726da47bc32d84a69a7702d405793890c3e06d43028a8e9297221469d8a1f129602ec210808514aa294e5758a529a7702141a3936d110a3e9c8fa494b8842021452a8885068e4db47d3950f0846294a3dec08524b91d4e040875326d64d7a210c421110a29542988a288843359469d84cf0c8e2ec43da84d3010a0d1c47e8d7726e218c43de80b503964e4c52a80850842108c2e944218842252a6bbc347010a1b2c6b28d3b099e1ed429282391ce53596442834701061c3431e867b0c2e359429c82230c7a1ac48f7802c9acb1c3404283470d9134ee4428fe114aa22141de8a4c9a6f0ef486f4d198ae6437a52aca5519ff15cc6514a55a4ba29542ae838a99f709149b84a558b1e49741a39311009602ec8f18a5527aa330e20f8d5904ad295630384ef29191d963b281f9099d22161a380850d960d1c6618085110a47bc2c7936d0b3a08b411482d30ece4f549c48a5499b334547cb844d124e2bf2442c22d068e02149b682290d6233642aa8083198602ec2ce8cfb0a765624302838b24be28941438a531b4e0ebc2678885095533ee1a385550106330c2ca830d1986336e2ce9388852300bc110829099b30d1c66180af016a02ec66c4171820e05c266cc08308ae08b41148fdb018e23c2661caa50e1a02141a385550106164c29c86c8998302ec86f40858bc20d1c04290de99471784998483f907e498245dc6db11750e2e05d80b5071529560d9825714aa09040fc88388b97153c2e54c978d32361a646c383070a14ac7334c69934603fc4b24745934e278c4b48745138930863618c21185d127624e81e09863546417d4c2f919a1b0a610c6950d2620a2607c03d288a26123b5c6712799066e62c936b1729033e0df80cf033509ee13d876a981b3fdc327903c894b303423e84a4981b402c2388f3297434944a0293bc8fd705a497647d5842e09241038c2e8f9b08c410b825c8c93192430e41c18c561a1c22993ff0f9a1f3c3ea87eb038249ca250cba10941301e5108b42859f4dec167860706190fd61fa8c31180d102620491c480cb15540324a03a3e6441488f846f224923f636e8a02881750b447e44098812496c8c244098816102478c4c01a6aa48325fac58505921e2a579c03715e52d5e0848107041200bc38c8b568ec7512c3b1822481ef074c07b427b84f63bfa5f5c40b1e4d2ea620b86ca974f105c3614b8f8a5614bc4954b53876e134a5a8ce0d027e3cf22bac57529d522d62fa88b48d071c245a9464d899e5284269449d893a193218cc6830632161238ac36700ae1c5259ecdc9080e38b2596c66d15492ca60d18ca2964f324425d8b2695ff2bfc8194b17845a057a57ccd7f1cc5037657c80dc94e7153c5394b15a05e17d48184b138cfe3e9c3104b0f949e4aec1944affaa0240524c3c579074d0ca619485fb930e0ccc2fd4aa5a8924e0254ed0170b511b1634c86c490f721ec3da4a93a1d240fc14e8fb4927f24fc93c4a87876254e246ac47f11a929e62ae95748e37020c38d4a77842e0924a9592cd0dbd292617e8524947f366c5ea84ca89af14ac26b4a3398d21ed2515cca9095527c630380f0931324b46ff4987965a2a2249cc6e1272d24b670882991c5d1fd63fa8000924f0b641738b289147228c56849239c364a5c72b491d970634dc6604917922e3bec79184091e39245e48b918f081646ea48bc40f081a4622183d405060d22f629b852f0b3e22f247ece65045d238681e88c78a96151c81f409583c22aa404a48b1a06e3eb414e90e08f6307dc3d840f783b203dc444488ba0f60ff442a4869967a346242ccbf31239215666191428fcf0e4c68d4441888211345a847b183ea23f23cfd17b10d11c5e3f384e48deb28844d1469d88e6456a319c1a3021517de147892d19b516e6009801f1311160e5158a3a8ae70944042456b896a278a2a9c5770449148e1d5843289a3078c82a44b789921872252c46f1e6d126e37c86ae86170c6c66c88548563041c126425b89fa13fc57f41e3a00642ec14a90f4823b44c48b4829f2071045e1ca8b8c8137096c7bf4085810a038c04d837d082217642f083e70ab60dd4064822d05ae094c12385c1001a18741e58a1715560bd417c8671113a181c94c83bb023a043c0f281e31982096c4aa811684b73cc47a98de71d1a152c60a41e3821e154c1f88393096d04760068aab113a18741f3818323de478c11c869d01f2044400f8a650752) (ReplayFast.packedGroup 6 0x16941fd8c0f09f629ca289cfb31e82202410385131d362e9c7da88c705ae156c4278f990b6209d41288c0311b226c43278fa917161d5c3bf875d0e5a1d543d5854b0066034ca198e131f2a04e41d58a4c909f3ecc7a08b8b0eba1cdc2898e9b077e213a61dc0810066034c1c78cd4918f231c7b94ba79f66144c74d8f4113df2e2c435c7570efe12fa289c51310d63eca463c22710123d02289c0490a260f0c7da82451eaa3d042d388d307ce0e12289cfb30a263e541d58fa904a63d044638b8b10121d5c3bf9561044e3dca289cfb30a263d0249ad36b2465215e02b803715e6084440288190a2607b43aa870118765592427c09d1f32213c43780d31be912fe2a585f5080e481c656421f806e0cec3ab877f0a96159c953821f097e2e6a10fc56700aa00dc19d87550ec2087c3ab877f0eba1cb42a592a700e230d45cd870110ad21ae2fa813b1f69112e2a5803700aa4cac225833a90133d3c02a88091a763a6a404cf4f0ace20247da89ef194120267a7880902763e42404cd7f19be3a6c1ff82531f69112e3ab844b1a951c5614a87fa87b701fc38a43c983a6072c0d6438fa42a1eac02b842707920e3a166c3db145508161028d16826304c416647a38f421ea43d187610e5e2022415d36d11fa150a0cdc6db0dc61bac0cd45e3926a129a086c10d062b003c04e8cf504a616cc3ae87a7001e33d42a8804506f20ffc1fe8db0821b20ac435831502aa0434124821703b6077c377804709a6133c1d58069095603ac67694a2862b178c0ed86e90de6077c37081cd0dde31dc8e58ca7174e28d418a8d3098ef35cc0068c770492085c02380bb015e37044784d7398ee087443581db0dde011c08691f5094e45e425480eb073633b6057802e98ef087443586e903aa1bbc023920519ae0e145b8852f08263c5a435c82b0bc61b84377886b045a19e2435c6f303be011c41582f9021e21ac1d58437110702ec478486b81760e12415c5e3105621ac1c48c769057092410b822f03b607343778389043a058469e882b23e9178e2f190c70bc629e4007809d1afe33d22f1c249042e178ca4e855d23860e2c441941b19da363411781db0dde16745438d73043936361248217286933b608782f90c3a093c49c45e3813a09240078cf50aa2178ca20821d08f211bc676813917362f62676c047285236322f1c5e3008e4dcc3028249042e073411794dd0b3a4c3c44294a28bc7094c007809d19ea35fc2a88249042e08bc2ce85e302722e6c1ff8be08bc70f9c374835719da4ce45ef80ab261e14ec92f85e3050d2b564d88ad505c22bb25b3c30d04462d82390c5590e4112962528db2968307e45a08e2f05f205740fc800d0682360496c80b508ad049eacd812703f200347478d8096830be47334aef96ce2d0419a8aee9ccf399c71791e906823b92733c1f91c5e042411d8e57801a1a2a717c00d1c5e041c0ba835511be042444481f906824aa41268bd51cce395c37293a10c460c7a733c6d9048a0c8272bc3410f3e09145994e2f82ea07e41a081ae8c67039c3194e2d807a5182715c5f51fe537ee01e836c9b6f3f247fa94891fd53686a4888d882fb05f49554d87a04a11c479d4d778db60b243cf41bd895e114c27681bd25f9359641488cc921b24342514d4d82a605347794d458aba317a59dc2b51cc90a16142813d167534ce2aa8da09677492400048318ace152c02a88308ff73f943fd904d1676439c71780551a663b4469dc0d3265534ce7f28b3b21ce1fec82685671c5e094c5c590e90eae1dfc6504cfb84a2475a59dcb3b1a66433a66fc40101a6337a59dc7fb209a38bc02a8fe5006e2cec67d90cb0aae34ec03887270e521eac3ab8cb121a6558c8e190e92a263b4269dcb3b19f6432c1c490dd0aae38bc7f280370ff641340698ed1045a42d463c87270f5632c48e190d299f733ec7f24d339fca34cc8658cfb99f635fa699cb3b0aae0eb4aba4cfb87fa438a59dcfe51ec201043fd904d045a42d4717813d0546540c13f4afd80ae55723fdce2f15fa089c3fd90b495fb2bf411490e71da2094c2fa90e895fb2cec11490e71fca089c85a8e2f17161d743ab87a70efe2bf47688519049e475c30445138a96144c5c54cbd85fa507a5f7c54b00ae2bca59dc1390452439c1038fe5044e42d4717803717161d743968ce3219e019ca2582b51cca04a499e85730dc61fec768824f048a430445d831d03ca02bc7ed47fb81a63f9411490e717161d743d3872d1b46433c3fd90dd0286000257ec22921ce3f942a5956121ba1feca4390ce8ff73f9411490e70a960ad473283ab0ff5294631e8c469297034c942890fa8fa557245ac0330a8e034c45a47ff8a9a0ffc7b447fb9a8e432a3a9c413242d17462a385890ff648ca2d0c81b19990dbe021803f1d35066e2c28373271206d2055c085084202ac52a8aea815710840428a55015644240cd87a918323fd20cdc75f0b663fd2055c4210156066c52a8ed5110a441c2a386a706de1d643fe85f50b9d0dbe52a89851fd1066e442842114aa02ac883834721d602ec2fa8afd16960c9c67d8b3a815710844878885010a3534055819b017612b435385f5169629441b7870b008600e40a3419b815602d42108885010a35341a390f703363dbc69987a90ebe32f47f9419ba85244b423991208157108444280851a9a)) (q (ReplayFast.packedGroup 6 0x67e0cf8be8843b23144fb41df82c6152c6df41db801e1bcc37081db0306012437483550dde03240ef8d5904de095a0efc0d50de6077c45b41db801e012c024889f001e0d5c37986e1002e1e7c025804901aa25e469a87cb183d058e00780d51956058c0e681db03aa06b4006800f0aae035437483550de6077c4ea8437086a15b41e785711ab21044539834904ad067e624819f187d076e06a8d3d001d058e007855701aa317a086c6ed0b06296206ac16301aa04340e681d50ae6093c6328939035e28d20b1c1cd001e058c06a810d03b60ec40ad821d0dde0eb4254848a82c70c3c06a824f1272092410b822f01aa04346ae830f001e09241ab87790a960db432582fb02c604e41d58b9b08791de606a824f021a313469582a5146a0c5605d9022861f035409d800e81ab15cc18780d50492306c18a8c170ace32843fb875f17162fb218ac30f001e0ec41168bfb28561faa187c0d5049201540198573061e08b406980710e5e1ca43fb8757062a36e4a898c7e862b092402a856726563284641430f801e076c3778d55075a0ec42ce84a9043a50ac8fa40d5801e09241aa80d5075a2f745d785670ae62f8420385470bea16242e887f3177a1ff46ac89e1179903565d78355061e3564123824917922f3406a8be0861f2f245de81df0de610dc0078249159a2f3418a83b117ba0c3c5f0840729110c3e007855b0822559c187431583b61bbc10e84a9077608b42ce831523e910f65da8bdd17c22f246ae80e085ef092402a8c1b05ee320a196c05512950c56a0e800e840b18b4831418b865a26f2007c205062a003c1288be0801f08145da818b0742003a102c20503171de40c54205801e08146b68315087a2b7c124856700aa0d5c1288c09190610346628d21005110f621e8248862b003c102831515fa038c1298c631a1e2fec022833b0eba1e9c1fa4afd85ae2b7e1028d5487eb15246a34315840a0c541fa8bdd001e09243bc843d99be31fa1fac2050492085c117800f062a1de404e835504ae35641fa854904920d5c21e82fb1afe04e44828bb4914b2ed45e18bb3114a2f3221ec00f087a09242b3864b191122960c68c0e8ef3355c3bc4315862a062e0c5810d183d0c561aa83151ab2003c04e83f51afe321a18ac09d04ad081656f8249040a2ed402a822d18c60c54007835706ca515c452857319052b7e102822d18c60d5c2ce8a29040a08b4a15866d190d0c5667a8205862a2bf41168c23001e15441028bc317822b7c3ae87a71a8e003a3f5c357144a16745144205801e08143f5831507422bf2611c00f1813337c1244afd8ef2307a3f5c00f062a081412882491836337c5f042059812003c18a8bed08020d94121803f04920d545da8c5d190e015403f9461045a1494398873318c6318439482050fd62bf4639821d18d61814a174c099812062c116800f0492308c5da8c6300aa04f41288c830a9a10340144c0984a2003c0c58315045a35fc2a88249181210345f08c5100aa31c26abc10d0315352e24c94309a7724fc1d888e09a6310b420f4d17911210ca689c18f1cf533b625a90fe80fb17d4069807c8f97034c4bf47398ffa1dfc3e5406f81a600cc3978739248201ba17fc2ff0ed114761b3851c99ab179c1314ccf855a0aac16b93a4993b0bd41ef866487234b6c1c84c85861a14e42d686c88d4b01fc3524c77880e30ee2018f1c98230fb420191a0906f344405e4021803a00822a0c53b0a810dae086883682fb020c0be420586d608120cfc54f033d1fae01c8c7889f313e43f541f189fe07c2601c5e11a3105c63758d76824b04940b8442185ae10822f6c6e90bd92d260fb8b48927b12b48c545978aaa165a096c555025922be9bd88ae91af15347b446a18aba24f2010c02111ad15062a086a0974f539473b4b4f862e344a5a5c68709e2136256dc86915b5237646e848e962f3a8c6bf8ed494e7006ca9d49b785b226da0f8c1f1097a008a532c08303f22992463c2f90cfd21e602591fc8a1f166c287484fa0723d0423a902a907b476418682230519082610494051ab227ca404d17305f5030e0f980c28ce714dc41e45f38bea234a2d8c967089a292a289c44d1685137e3068ec8893f127c38486ff1721127e5a586fb169d064e24f8fb503263e441ff84df1e8113ee02a80390a9a30442b387a119fa32740148cc50ec217cc0f686731c39137e0c98d7f1f21127e7a081931f22094c6bf84011d35064e42784fb1bea064c1d68f9500ae0ec47d48f7302863d0424f887915e5127e24f82531d35127e27d8193075a3e547b983b11f5237d47a08037190a1ca43ab805701a6544c7da825111b2520222dc03704220e043aa8445199d064e0c98fa90a2a3eba0c9cdf50b62127c2098e9b01a63ebc20883e71e8221e422d8d571eaa064c1218f82893f13ec2ab88c71f2a137c2128571093e213c7b988091bea3e645398887162e3a6c01980d30a26094446c8908962f54e427d4a73845213ea463c5b107ce13ec6fa855700ae231c7cc8c3b18be3a6a463cdf50b62104c74d80d308223ed402b955d0e521d5ca898f40909f08b427d480989f608b442984fb1bea2024a9b80491d36034c2d880130aae27542b684c7235a50b420883cd086e3ebc1d182c090132c5c27d45b1995613ea289d21d1f6913ee2898df4833f0fec0409513033e) (q (ReplayFast.packedGroup 6 0x2ac12b81f902121e2c32f86b5047e395a3c5c66f015607e40308257110a1c3430a86171626053440f9479125e1612030c66f0106185430b870d0f1606849b688fd110a02ac0578b1305621dcc2ff80610afd1e2e33780831f3602aa337c2f90cde095c3c58241107206ca337c6710cde02ec52a8d3697ef1afc35d858497eb364c40d4bed89222bea5f4c1f9259a06b25f2c70d18411e8e02a85670f452f86084845a97bb04a422d4bd983521b2a258c41d09612f3621190de979322244ea436b829605441b54ba5966e2ccc527462f8aaa1b9c1864309831e0c222d7c3ab26ad01b603686c11792020c317406d80da2e942d74bc98e421ae42fe45af8c5e1554aa385af06192f0e39281091111095629286070f760954a468345168218725e0c8fb2b5236d23a6c2a50e9916be2d785fc817b02f40a581510dd120de4868836977f1eac3f78d94966300fc2a68d26847b1a2459840958ae608f412b406380c6088404a4bbd9d46101c7fa4bb59c6635fc6fe4ae580e22b948b1400b8512002c1454bb389921382258c3f709612ebe11683ba970339f481c8bef233122460fc800d25b222425abd06b00e525f617c861c85ab15cc2f082d4831725f40c589a2965320a49524afd83f2499a370c6e107712bc6017845f11412b7e785805715e12b666c3846d08f63cda497c6950d764da22bfd36d0afe24ba566cff71553064c539c29d0ff529662a78ff6946b2e2c7e449879be6344c6ed4957a522064a49cc0fb00e124ce7598cc72009003e0078c9c925f003c6424919801e34fa0cdc00f0335175600785d49057003c4154721801e1c82486c00f1a99207e007881e8c93003c3244765801e1d9247dc00f121923d60078bf491db003c4c348df801e2d5a469c00f15b1232e0078b289193003c6c748c5801e255a18cc00f063114160078504916f003c8bf48a5801e422a04ac00f012913ae00784ea913f003c86c487f801e3e72420c00f1b751fae00789188d43003c350474b801e1d2a2cbc00f0b2d1f2e007892e8b6f003c2db47b3801e319a3c7c00f15511e2e0078c288b6b003c2da4779801e24ca09bc00f026d1dce00788de8e7b003c47a473b801e23b2332c00f0cc91c9600788ca8e3f003c464471d801e2102002c00f000915e6007857886e7003c1b946f3801e1e2a2d6c00f0b591bbe00787728cc7003c33146ed801e1cea374c00f0e3d1b9e00786e68dbf003c36f46ab801e1aaa32cc00f0cb1150e00785428bfb003c2fe4585801e16120f0c00f03c11276007849c8dc30eec62f4583a1d643cc23790f089d30eac20c44bf852a0a8c7ae44b985463e32254c00f103e0902078c0f125d5124e00a92108917003c67c80cd0ba9116e00781f9092510f630e819286131c7418443f5801e2e021c3c6a719790da652b91a886cb11f40c94357801e1b6c37186eb064236ea1aac2a500821e3a17bd44b243e4c02137c299246d09563dd90bd291901c617b8f7f04520bdc7bf82371eea09540388f811e62153c7a38de7006e0154137887f1eee09147a985a704222014187c45b0eaa234c3d5843f091d09be7a382f71efe08dc7ba8de700aa3cc401b80711f02153c7bc830f075a3ddc65887b30e4a1cbc3af807304de0852187c2f71efe08dc7ba953904ab3a346f38f3100e23e04a89875d0e6e01c47c08f31247e001c2a7825485ef3cc46f38b8b00e23e046f38f3113de3a342fa854f046e3dd43ab877f18ae30d47bb8f4705ee0eac6a28192846f379c11b8f3085ef3dec0388f81044e3d8c2fa956084df08b41148f6311f63d1a11bc0711f0215342d9875d0f4e1f5c03883ff1f01026ea1b8ce309723652038c0711efe3cc46f38b8b0eba1e9c12382530ae608dc2ad956b013508de74683f51ee901c603882531d1901c60388f75080208da038c5731efa379c1148f4700aa0f0c7468f31006e034c20280710e561cd471682471ea509266518274846f35fc798420d853e0a4c1508f2c83bf0baca2641db8096011c21141d5a27645841d09000839b303481941639a0e032206ac083048a02e4185406ba6de0eda007c249042e058c11781db00d6003c06a8a79039a07540ef8bed18f606b41b2897e83bf003c06a8d4480d701ac0ed9245001e035453c855d02c60d5462f958517ba35745d98bbf175e0f9c2a5829d042a1d7439b81df177a356412188a483bf003c06a8a7904de2eca035c1db248a01aa0cfc25727120902035c00f0aba035462f958500d62e2c3ae8737006e29e40ef8be91892083461f819f046e31441288c32841b2e2c3ab877f001e104425f8c5083bf003c2ae80d518be56140358b8b0eba1cdc2a583e7006e0d540ef8ceb17ee063c62c8c0f1976356467041df97161d5c3bf82490ace035400795850aba317c0ef820d0822328460d420d801e157406a8c5f1826481400b86e903aa13a46cf84751815077e06c829d0a96003c06a855d240a005cac28c5f0492015437481d506d2077c6bc84e91b3e11d46b841df97161d5c3bf800f082212fc17b406b87ce00dc124800f01aa29e40b1820106aa31346778c17053a036410687550eba1cf439b8dad031e3164082806b199635646be41db83b6321c5f281df061e370a0efc1df01aa003c2ad824707860e1c6698c4b183d0c3e0b18dbf17161d5c3bf94fd049109be62c818f17b1) (ReplayFast.packedGroup 6 0x3b6c3ae87590f4e1ff494389e122061d4c88a4551a47615cc91480d3048e09447f7908521e6152ca6b855100fe09e41f38aa68cc7470c88a45b995e6296489b439987321c548494545879a560a299c0451df1148e0218041197114260878070893b1c1437f8baa870b03a49ec43579b6e3fca189c6750e1d03ce079927c852310cc4784021809247fc01041a58512230414641a18b0a0c4c37640218042326c024807b192a04ec296852f24be0e1424e92c917b206940d482452046068459991d70112089c8eb815505ae41ec07c84ad09163474abd8290834306a40d088db135252341ab82b1266512760108c950a5a497c9a58385049e234429188f0870b12741278384893b012441b43858276008424e8c9b109e255c1c2884f006e04ec3658c950a5a497c2a2834f042a1d643fe91bf234a27848de43858d960d3c1c2449d992a14bca2a444b889a2e42010c049004220dc01093150a6614bc2958c9b00f64d2ca479311009205dc5ec81a50352091478680af089603ac3a7849c889705dc07c84ad17be1c5c37186e52af216e424885ff2b32233416b8a8122e6408c83d82918f62297c148905f06b21e643a185090806394c803844b22d5142660e93eb13ed117e2848a00852313f4434402180f600849d188f0804309141278f0d009201ec047827711a2470c8ff852d0a5e20fc3728bdf2392020c578845f00420a4477845f3971a1c5a1c2d16905db0a940c9407b87564cc41c282ed2b2a46bc1d5807a870b0eac24c8c8c87070104152921885db0eacaca934b07060e1403d8caf0a56004c1d384990be63ab417690268be717cc3318dd30ea321aca89466393de3c4a2f9cf11165e39ba2e4c7510cc5169650592328a2b51ac78543778b923d941bb8b891d163db454385151ed50dde5c48e8b0b923d9409d8f710be617247b285a50aba3cbc7b78f710bea2e247458de5048a093c01b8f5111b20dda2d2cb891d1617247b28c950b923d947b78b891d16104c2d24b899bca2e247b88b2f1e5d2e262e48f6517123dbc0698f2f0ae608a46518f4504ea01547b3955d07de51f44374b89971210147b64b899e5e152c5c48f71182a091c7a84b8993de3cba2e4c5c91ee2379412382531ea23a2c2a88f2e8b930ffc6bf8f2e8aa301fc2a881ce8b4b3d9c20f8f711bca09147a883ed1e5d0f1e2d287b90ffa0f1c27885c88d7b1af42c24b53a5962512449c0d313cd17ce2018f6c8b57092c21388930f5d0fb62d583ed0be5036e5df80da940f12ec600462f8cba16d4317403f807e00e40228dc691eb23d42778e4291eb37f45eb8dde91cb23d44728a06969b0ebc6994b2f81a6153c4c288050eba001c6374a9b82364792545c00d17c929d6042936c8263088409840df8e1a018406f49819302113454d4a1b8ea24a924ebc1c71aa1274e25d84af1711253e2338d9b24a125360268bcb021d239607e8103143511f647292c31cb211f473648f581fa03fc53a48e59bd237b42378dea90c715cc12b47f989ce045455587f890a313bc81c46658dae199439ec553045d0226044836b107102f602380bd1e0d1ba601b94e08d8302d402645f781a63b72277c2a3032512c602f806288d3011c11081350f6a1ba4248439b808e03a41268cb482fb03d400a801d004a207c0be9490859303ec19980708503009414082408417187c31e82f510c62c4a07ac6c109de181c10580f510c60ef207ac20b01ea185c4eb86070c7a0d0c14780ed05ea00b41148b1281eb275c9e6855501ea2fdc16582c9045d03d636084ef049e03d43038d6f08ce04541a1828f004a0e6c25840f58c8e2fdc1058bf3243e206c30380f508d24c6c21486bb0d7e1cf400e94530d82187c2ae928c8417275c10582f306861b0447284ef049e206c29285f70b5221444e945f78d82082c11686710d7e0d0c35d88f50c0e30f414780ed003e00bc4eb806b03f61e3c21785f690a34ae46bf894f01a639749b38e5884171b041a18607051e2144105878f005e07ea428c6c109de093c2d4834311ca4c8c01789d7064a437c2568851057a408c9688a8b165e34b45a6420b868614944eb81cb2a56181c1a1828f01da007c01286c109de275c105894d0dd60b4c0668229085e1a3c5a9494d8d7e275c35d86d7129a2fda5e5c7730099275e1a18c8a91cb4a34277c24f0c0e082c2ae8343051e0a2c9918017004a187c8ff84ef083d223e1f889ff05ce1102431c59d270113be35f86bb0dae1a3c431402f868e00ba1f1c2e728dd0e6e303820b180a2f2c2ae8454860312b486b402f911e00bc303828f004a206c58d85250a5a23f40d988d101760f8c8b74097876a437a017d37102ea13bc01782f30ece2392017d371012e08ec017409789de223c2ae8555012e4dc412284231731025e03091f5099e0b5c92c8799101a1c2c9e883bd27e62dbc22689d6805f00bc030888f09de0bec140860708d24cb45fa82c924aa4dc42ae8555048a108c04b90df0c9a5502017c4ef00c2223c17d828102ea1a642ae820b243e342c2698393073600bc5fd8415060223c25fdd371111e1574122804c89df05d49b8888f0aaa02ac30388e509de0424048849100be08ba472c24511c9223e9e68061810a0d1c030478ba3fe005ca18466f8026007472b8cf880c31c3464b866f00c21e2c44780aa8f17018433780830c2e)))) (q (q (ReplayFast.packedGroup 6 0x8ee15881f90ae60d1c43188df0e3a1b2c9c48bc6826301a452a83bc80d3221409881f9045a537403487410212395ca97859d015e119415c93b712b20d0411d883c88cb031c12442b98c3a324471085310572199220dc3d10839031e2988d1480d30534098822900d2041c084800d1112031c22d4069871201a40ead29d11e101a6098814d110608a41d7886311be478c0344131820e04240068bc903aa04c408481f90ee6282c72b866f015e29920eac25103520424a9b8bcc82eb0754774413183a205d40d181f9045a08a40b08a3f165a137a04fc1f9001a04240b9868b0e3205dc0ba81a31282041c30884650262131c24c841b160610dc04f88eb166e43ea486c3ff19f9235617c84e08d6b14bc35a47d592524e22376c2f50dd912ce2598a9a8a3b153c919420184021472015c02b0fa9045e29581168a8318fc2a048cb8ae22d32451c085005d1ba602286e89083235454c483da7ca05d4307831a840f081c41e482f8dd620ba0e0c4f7038115262a48c808fff0c9458747d585e62d9a3e6c71522151ee601c87fe819f079c06747af8e1a30ba185c0830615045e29b81168f3f011c486476b82a2232a3a2c1a5078e2ec20d0c79f0596068237fc1930ff60a5c56646b58a76181c4a1467b9c563fd2332cee30e2a3ada18cc13f06ed00c686f8665099201ec18c800d11e219ec0259311262a163442f88cd0a5a10dc21880311f0919ee86f86650992307481180ff06ee437c33284c90d6a3072332c3190cfe4c440af8c1d063219fc332867b0d6b408c1728b988cf719fc988824906ee04fc2388e388ccb0f2c50f878a8ad715ac4f446418aba1daa11bc2a3053e08da2c3c9b7138514c622684e289cb13242c341ed812a012c023810909ca07b422684210cca190429889c28ccb14c4764464185ca25d427f833525a2259c25685868bbb111452d41ed83da2d0c298c573084507b621082d703da0b945888ab3135e03049f181f1064a1f6c3b78ec90b3a218c3e6822e83db25c45348a2303da1bfc19a952d0f361f8490684ad0b0e16c228dcd011872288c1738a6689cb042404a804b008e108c2b98a4c83db07cc0f68a40891b4b9c320848c89c7138c58c8ae905ba2d6a271c9271145127626283bc874b0d7c957849c812b332402582d7012a0c6429890de8633167486f40958a360b5c04a82290b3a366c5ea84cc812b437c31e82d7012a19ec11782230a3612b40258047003200542b984c9076e16a418c85b50f6615d400d925515b62e64968825b05ca307218cc2d70a3618f41178223012a012c1db8013008e15cc2d483a50cf6005c6a584c90f62085c25680190632199427185e50d1e0d4424f90230a2e1f6c3b784e50fb22714172896889cb2ae41728a10863318f437287d5086a074c0ec84e500b60b4418c8862812b0b5c117851b095a012c02386690e1a2e642ee90df0ae6130c2af85a9021e0254968874509fe112a04ac0470032005c009832515b6476c04a883c8bbb132486f45d78bae177435a451b85ae146c3d7804b008e005400987b9188616a23dcc587153a1a5c3dc806d0b511ee611786391b3a247c11247af80962d8c2c3c59d0779146e16b84e121bd0fae1f585a8870f31641c38b9485a31b8c492884105a11456a1d887e80eb0dec1d9403197be35844504003a38e00c4325803f13ee29e48ff83e7000600cc01e85151c1201d41c993730a3501d6001803d0066192c8e389f7007e29e401891ff07ce145470480750a37381c2368e0a8a2b00f4019803f084a0e241d58e0d1c06159490487af0f561ee43f785152ac6383c2a385868a2b10947028d6913ca383c1238df8800727dc8e3803f006247fc1f38a79084a000c3258a511b8e2a041c483ab1d663aa478587ab0fde365428d88a90a2a10447554a81a38e00fc4fb8a5119a101d69b980752835294653c803123fe109401b8a511502374c9b9941b072601d603a81d929a12a0601b842514a237542368dd694a300dc53c864b07120eac6ec8dd10a96473a4fbc9f7006e00cc75b4a0b829605440f049f79bba00f47084957801a345a01fc03f188238040198ea6920324042cb92a4926f0c7c9b44929821e018413844d187ce134231cc52b0a6e18e458945978b26165a20dc41b21bd14a61bb852900823a8a48ac6051251243e2b28c888aa3154489843a5874a130c1d448db8cda4c3a460c4d3049122be37f958b193121be46c8ec890d701c480f82a3122921a649b88ae8cb7157432d483f879e346a41bc09d26751d4e03894bd05460a5c7ec47438c0e03d4310456f8cda0ec469985710ade53c235ec6b90d791c5e0d98def13011c162b9894101c50e160aa83848ddb16745284675889a2dda331c4d319ae09222a8c71520710f1e36d86e30dd64f94376430f878e1eba124c2491c7501b603694490c2a2e12124c2490aa2449c18795390492198c12991288cc7440c1ff8da6861f198c187867522050c3e33191290492091484285a70aa2449c7f7854f006e0eb4114910d20d20844402830f209d19d66928da68cc7094c124c6750ae619d42a891271fde3b6c114904f0cc6337c12491028ceb3fbc76d8b2f2251198e76d8fef01a6015488a8b01121e21ba2a8c5512252160433a83bd24523fbc4f78b8b1db61d643fe89e10cc519d62a8912924523fbc01b89ef1716) (ReplayFast.packedGroup 6 0x25540f281e383c63b222b2c5e100d914d65c3844d13c514c6209843089bf18dc30944b18f760014a4644998a760a0c120448d82a207ea231c4010f5904366828d03088a043222fcb971c41117625d84af1545116e34d869f165110ee2b3856520d90e7e2a791c086d30df42a092d6869b1314233430398763c8a180c6b514110b0e07493d9000a044a15fc67f13610ae61b48b8c856308b448842938ace17420d7c00503f206ba12dcc251ace4ca20fec0610e1a19e40fe92da84a700147cd423d801a5454555885a847718743fd41b1800a2f6a0d4c00517d10616439818482b73eac0ad419f845619dc404417f8c5205fa0b9c19f02e602ec988826b21bd067e0b9819f000a011ca1481111b4a06a4a46812302762f6405d902320ba41ec22f83dc833f067c00280472851067e0238005291a05cc0d4808905f60c040cf808314ea089c8b9419f8c3a417418a417382e60014267819f0ce22f6402389a902e612b40d4800501f20b5c05d802105ea50a40d8888b1b1106c660e849f27d60874571907b10aa424c433869c833f05cc0028573099905ce66080471352130c0028163844e45020b0cba71cc5056e6eb8f871cf504260128870820f44fc82988311c8903ce25a93f325ca33b2034c00503f2056c44880b50355018e9dc9332800b018c17c8069000a0b540b1400580d20014031815505f2041c08481f9001a03cc3a7836a81e74aa40d8825702e603cc0cf86ca81e705cc30e82410a5a14ec98a80f3024501a600281f900d24eec05d8cc280d31c14031400580c607e400681a903461dac03480050bfe024c0b08705083d0586031800d020e04243a7876a80d3018c08381090ed60034444815500d203061dd89d4815f1234169409f970246f2031c1f900d2018c04f86391682231c29292ff02120034345816104b602bc8f7409f80d2018c0608b410c9604e4264823b1282094c117846304a200fc59b823d013e43b471890f706064ad211ecff9200a37fc4538ffa813f01a404f806309922504084822f029a2d04083800d052a275486f888907ce116c6bf955f216d08ee11d8063099207e4006810702122f24377423b813e08f403491d7045e12c411d425b83461b7c117423d80c62d040fc814d00d2030413884a9047701a411782b104ad0306006823a813f018c034800d013e03042648af70477018462385d725b5030604f806300d2231c03091aa813f018c04f84c91d91027e3538063168201a4952809f018205fc11d844d134108ee195844d134505fe574832b15b9030606086891342113456e40c18dfa1acc060813188ba268a060c8230f3a07dc1af409f821207e4586825b07aa395a031c09f0262137c15c806302fe08ec2568217047a268c78a8aaf09fe4834060922b073e1f6c19286850da61a1c344876f15ce2b5c1328177270508f625681f7047a13fc5f386d1073d08f60fb84ad042e041c084800d05c208f40e9888900be23a414984ff101e48ac1cf89a1064a4e1a149c1f709fe203c906922b073e1f6c19286850da61dbc9f287d9155908f60a684ad021207e4006877308b6194c0bb822115962c34161423b82fe027c15c814d095a04c40838109001a2bb429888890a6a116c110849882ff027c0318131056218740838109001a05fc11d89d1057e2c741108bdd1112110c5aa423b813e04c415880630476187403482e70272444472191351dc6015c01980730e4e1eac59f943682ff018c0fc809f0262085c26f82b9095a0ac421d94dd0e060d3427f817f139218ac11e89b51a2a343443e423d93260d4c0838109001a08845ee87190bfe237c4448093138e17a411e86af1006209211ec6850d0e1a244e585b9137905fe04f813109be0ae42568063069a13fc381861d020e042407c800d03ea3e24915839f0fbe0c9436886850f8e203432a8483052611443fd84b1034a1d149f28bdd0bfe08f4049817e8b7349348ec86a28877187421d8b4713be0b9c15f443b89fe0d344e18ab71f1207d43ed839f0ede1b4c3ec434d83ee0d32031c2b9095a027c4d88063168a2dec19a930a80c715cc15c85b900c6041c08481f9001a1bbc444843a8b7304c415c82b1021207e4006806303461bbc2dc841e80c726c415c814d02620ac404f861d00c6475a258c1f90962237a031c107021207e400689ff1112218c031845a8b731c747d042b9847601a40fc926707760ae226fc4df0476027c30e85c10272444472180570b723fda29ac249013e041c084800d11121dcc0bb8a21105a0b02298cb05088626ca26fc13109be0034083810904422f74444888e89bf08ec04f806901f207e44758d1529ba07d44468b27093213fc5e28375076d126656a8b5f05b20b9c595423b80d207e411d94dd08c608ba11dc131047604240fc81290afa003403387190dbd08ee0838109001a019c11d93008573132c5b8952f0571118e732812b020e042400680672aaa08ee4448be0813f027c098c069045d027e04f91e90476041c084800d147e132c110871911be2f0c9b8886c813f041c084800d02621264265809f08c62f0c4ea4463899600342318718813f132c158944b09be074c0d1817714ea53c4a0d809f0d95137ea25814d03f200343b9871d0dbe17fc29585350a6e024c515932d2591126609881f924ce2dc415cc8eb049104c60348131045e)) (q (ReplayFast.packedGroup 6 0x8d40138464811b2894105938903b9022e08a8065011604b4739408b825a035408a822d0492294c06a822d049204b408a85d723ea196cabe88f0804f04b408a80d50aaa143c30288fb23e900760458115003a009c096822d0aaa4f341148cdb0601022e0968065003a045400a80d52a6e335c5838a470832023c211401d845a045406a8249025a025c8fa808f0116023408a801d004e009409680d50aaa03ec66b83b5027616fca8a8d9f0945025e06a822d049200740138025002a04b408a8555012e47d407d810d1b3e23ec1eb823f0465043634b83d4812f007400a80d523fe025a00ec22d025a175c2b88065047a04342aa801d0b3e0e4c08a80d5091202cc20d423d825a15542b8801d022a08b4013825904520c340eec60706010436143808f2a1d0076096801d03ba0ac408a822d01aa043412489ff098225aa096c59d025a29e4032811521be108c05d810e825b16741b8823d045204541678a2904521674116855504fa1d0c09642cf8b26167432e822d0aaa0b3c514423d845a035411e43718b3a04542d843098d1e150a096c5b7045a1554443827d03a24d6c09642d38bd610d211ec3090632092208ac22d01aa057c08a82d30cce003411680d50b2608f41b885fd0c5e116ca0d8ce72a410dc611e811505a608b406a87410aea27543728667000a003406a85550bd61d2c40b91ac847b0f4c1698115047a08a42c98bd50ece0914127822d01aa4a54006855511f21d040028a7913aa10cc34781e506e22f4c26843d385a604542c9822d01aa00343a086670c5e10e44ea42d3822a155411680d50b3e51242b88741001a2e344ea423d822a08b406a815f21be019453c8422822b117c1d682d3262208b406a9295047a4ec42aa859d279a08a49738741000a16041e991c3086604521e9c22d01aa11947108b2700ba17dc069846d1db108f600685550c0a506c28783d30479117e116859d0aaa4f3411492e701aa50f40638a0286cf186c0f28603063d0b4e116818b81aa057a08ac45f06cd03ee6598bc081ef14ec1e787e681ab155408a800d11962cb407d819f0c02181c169856f00ca0f9c33684ad0b0203dc30e88852752043c40b933d018e108c12780d512922a0c5a4844d031503de2aa8115001a232c59680fb033e181c169856f00ca19b447180f7086e187494e88fc833f20fc28740fb8cda4e0408a85290176148c05c80b3001a19b43038601033e043c07d452985a615bc03284230229148e2c084ad0cda2cb425b888506cf223c1f889ff0882260c32b87032345077e0ef89fe85d328ac26740fb93fe0fc44c1896b01f60ba41bb41df88821ec40ef896a8603357c51242d38cda50f2100c5231e65075e6f4829d1c450456596866d0c3a075c1d783b100ca16a408a88f10862093c47e411583ae22141d880650b52165400683af0cda15541b88201061a497c3028115038e07445159529099d080610083b103ae01942d4888506e200341d7866d0aaa14ec5c681d9039616a41168229049e54a4575936d05a62892100c3b103ae01942d4866d0bb649820ebc66d095a16040eb93d70cae204c3ce92591731075e336853f05ae003433685550602336202ec05d061215cc72081d707620ebc33a8e331c6a15341b387a10f4a1eac3fe82291c2a32c42478e37084a174c70b85a7172a080435385f911b5075e18485730cea09240eb8bb489132ce412441d786120eb471a805d26220ddc2b98e41045238546fe854f1a5e1d543d5924f03ae12243c58e3886cf30646fe430980ba561403286751769017602e865314f20ddc71e836712a6372c0c7830908f609221b3c65300ba0d9c3368a871a661864390841e86cf01743298a7906ee092423d8e3c8613155433693570ade005c6598d9f14aa0f34548405d87ce01741d68bb480bb15cc33b8e3307620df41248e3d00ba0c2423d8376861338f472083e71bfa153c18484130cde38da184ce3d010609242aa841f04ae16f404c884726e60c2202ec6771c660ec41248e3d00ba0ddc071830988da38e202ec5550e86387c71e8e3506ce0f9c06c82291c2a017407c824f0486372c29483091c2d19de1ba86528ceb39042018e3c8cdf093c1228e311c2e0e0c35682ff0ed20ddc32aca491c3d194e1f38bb48c6f38cc6e58e41074237f21b5c36b021d062e0c5944d131518a6261950a8b23164495246138992235206fc2f9098e287c2ce80de8c23133412445ff8f3654b22c7c12b104d163605d858e85ab043c3c68376856f0e4c13ac3cd274508e645b9250819315cc064421b800a1eea071c58d000a21e2064c0c901c60be416a861c81c703242ac80e305aa09d4056958514f2003450b8aab23d6181c44e8ec9048e094494c8239153e086c4aa82b6887b1a9c21e45e9867224e22ebc557075a548a2dcc6950d2635922cbc0612a3a437a06fc70d05f2131c43a8ce701be20d450f86050c2e165c22a8bbb102e057a2d6c343257515960028b248823001449040918122026421c41058ae602cc20f40438cea2772004c75f196e010c39f8105001211fc39780731c150196128806483c70014403406d800a057a032c5730aca0194333866d0b2619742d6822d0aaa020c4148247253208a41678605112e01b41f3841103c601a45148ba51291078e0f28bd303c510462aa808300da104453c889d0472) (q (ReplayFast.packedGroup 6 0x2a545a184bb0a0236bc57a40ef96ee276c25d844316d603bc60384ff09da437c5bc934d16e503be47580ef011207e4002812902ba2c8c51f40efa8fe022452591b51181022616b8089168649640fb879b0fc203bc54a816516ee21841a38b7882cb2bd40778a9505ae2d0c92c879b0fc203240b28a4b03e22ff45bc8b730e1a0184139416581de2a5416b8b4324b21e5c401879b0fc205940a3c59716f103be16b8b4324b21e6c3f0850104da09645bb82f91495022606482d715ea022454a80ef095a2d0c0a3800513b6301c224924716c613b45bc89d511fa23445218b72828f03bc52580ad1686051c57a40ef81122a5403480ee82cb276c0fa8335060a21843448b7716822cd2077caf5149603bc5a181478296051c5bc414b81921b2a0a3c33527c503be5258b4315ea03fc0448a95028e01c40b980ee828f03241938335166a2de401793d481df07bc1168af501fe032416b800106b21e643c182ad097a1c2c0a3916113de3ba2044caf501120ccc5a1408995ea040c0c180c900e2043c0aa8089013a095c0b3804b01de060c57a810300e2022404e810f0192095c0b3801702960bcc546414b83062bd40818071021e05440a58089013a032412b881f05f22ddc05c816525e1059e08781510296207c4ed86ab0f76074c17c884b01734e2430e92bb0481022657a8183020601c408781390112102c1fd408995ea060c0818071021e276c0f38151102e0b5c04488c5017a02e4122849103a60c6c59a8167032a1d1c3cb83591685102e6e680c91dde151c7528b9b044e3aea1fdc22d00010e3e74a8edd027a375a1a2d3d5068a228c365438188a232fa0f4c1e910ee096c19b83fb1cd50c3e00e822e849717d4486412d9dd245844f78e4c810f25fc2268a94806b021c096803500e104b60968a79201100d6801803508f64002096c30f025a00042a38035200237fc88e85f504963f9c0a187f52ac1092e0968001061e3a946ff88b504950c3e096803507760124800808320060c3c80491c308f611b40388fff01d71814075430f8aba4022125c2271f7104b600e9008806b37fc01a8ea500420f9c20b8413200e400c12583ab076204b4000424b806a3a946a29008825b17d42a38ffd1ff622fc187824a806b00d4043c16b200d00d60438dff013a447401a8ffb075604b201ac09d010e00046ff85f50a8e447401a412d800217d44ed408781aa402201ac03319490006802800122d605ac89f8d7f07fa4592000ce51084e00041178e5120b6015420d90050a9e00dc108875d0e5a021c2098277004205cc8af803500e1021e60890050a9e0004728803704221d643fe9151246a1d5490a905b070211144f28245212100067288427048a40142a78e51006e08443ac87fd0eba1cb43aa84270836424490a8e51044e43dc09691511822021c4f29235071e1114205914700020eac0a1915e825b089c87b8e51082609dc010812d22be050c60e840322c9109e8028b2f1dd9106e89f83ff1afe4012205c425084e55548a342bf91ce0afa1ebd00522d63bb45978e5087ab368410643d381ea18721e1c8d706cb147c3e142c380960b0a191c04305ce3b2218fc83909150c060029276859f14dc11186228537393c8b2914f228a16ac847416b99fe156c2b989410536522c2b989410192094446c816a85730ad498041df9072077a14dc57304a2023c0b5c3c303662694527911b02d50776064822e811f032404781dd04a21d4a106c75303bb08341bb82a505363f5a0d6c5731806091c1288ba51fb1045e0d6815102a6045c53c8d3d0cfd071e4bf89c313be096c4ec4117835a054c0a8804b03f2072c0e3800d059e157498887bb01c6339c3fc82b90b220c7c19181dd048a107ca4b85bd022e006c0a242b9803a205c988855d001a36741dd8639075210d415c82772ac618544aa834903ca400c727916722ca27bc77542cf835a054c0a884e0835b0be40d68bdb035a06c402586ab035a13243a041ad835a0b3c009804b06024bfc0af885306ca131c4ea840b086d0d9637286dd0e790c06167804b02be06b406a86ff1d910b3ea9b81ad25fe48149ab852b10be27543b1822e835b076c17c8807099200340ac92cd059e06b405b9312859f214ca958807098e119c9668365059e0c042648ec906e3214489842cf8f1e0c0415e89550bc20b3a1b2c4e7280a183c48c4301900e131c264800d0c824d5c2ae86070026214c4ea840b17190b3e36585ed2a750ac62e384491399047e08f9032821b0434819428791ca01c213ec3430d89096625e8c06847f40dc758840d201d08f6451861c846716b49b4421b800a1082105c547240e172a075c0eb11e64ada0efc2cd099d019e03383ba83bb15cc53c41db8096086a0cfc4991cea0a3a096c0bb004201a208ac115080e101489741159dc2100c76e410d86ca405207dd021206e0fec75840dd90ca3fd204bc2a3052a3d7a047c55b0ae655d2046d487194a1fbc21f8c26811709241bb84712245019607f8192804f064c1528e10803b022c0328027083200741e7812d022a160444a81de803b025c01380d501160194006801d0aaa04b41148115045a143c302808d049247d42a081db01b9009e09685d7001a04542c0808f012e077c66d8026812f04b4552408f825a2a9409685d701aa022c006801d045a15541be819f0a76) (ReplayFast.packedGroup 6 0x39a42de83e0800f05b409e81652b0a01ec0b5931101a60ca401e854b100a368c00382791f2505b609e816500f632bc0b59311000239fc7d8903b2336034c1528057290104f60b28caf00424c44203813d063a26044998b2f25c104f620385f5112617d42a38407027a059400c86a70aba4c44050831d0b9e2604400818d0ebe377c13793cd1bc50596657931108aa05940b68407063a26043a88b2f1cf2063c6f8416d82ca115400c80f5262200848e3807b195e05ac10a80d302da3ec48dd81e721c908560b2816b262239ec6f98405093211d4738416d81a605b486691971f26079e202829d134d05b656f842511e1059622a801901ea4c4401091c700f632bc0b588a902ca3a647828f231bb63b3c14e871302d905960b58021195e22a498891c700f60594201830303ce3c040468dd682cb05ac0108caf1152115400c80f50d4e01ec98884a3093a085478e81651bad128e8e38e9101c23a5a24ec16b004232bc4548455003203d4353847509323c447638dd3053a05960b28212893304f432d4455804205ac98884551d623a1475a8403027a11d432d8eac88ab0ca49888407027a11540698e0b1bbe11d432d8e0688ab101c6578455206a17d44f34455880e04f4657931113ce17d479e84750cb6409a194c16b26223cfc81b840508ea04f432d9028863b295400c4237846e0c747f882a120050c7615282a321e908de7c58f3b046e0dda10fc8b1080e08567658e95053a3ac2100c8fd08a904b629986e90401037e7a5821f1f4900be12780c911fa089c127802f025a228c65381710c0e0a345e882451e1a1a6439d824f01be29f451e412d8d32091418e402f8192093c9b688fd058a00bc6539491044e333409690de81130ca4044412d845a240c24e82fb0c2e0852017c06102e600bc17d892121bd00be064802f0ef50036006812c8257003409540ef801a03ba0efc00d03bd067e006819e8613003418440f7801a03da245c00d0b71122600686b4821300340844369801a0da20fec00d03f912160068b6488f700344344471801a2402232c00d107d117e0068a1a88b700342e44457801a3bd222ac00d0afd094e0068252887f00345ce4439801a143a0cdc00d03350b3600682cc886b00344154427801a45ca20dc00d1261105e0068d5e881700344f943fd801a22821fdc00d113d0e3e0068ca886bf003452b40b7801a02da1acc00d16c10c9e0068d1a863700345c6430d801a2a3a182c00d10b50ba6006894285b3003438f401b801a006a158c00d10650ab60068828852300343914287801a1c42142c00d0d9909a6006868e84b300343674241801a115210ac00d0a8506d600681b4841f003429c41ef801a115a0f4c00d0619079e2fa8c7683530efc5a5419d94d6362c54441958a2218420b6cd970429059e16191d681bb0ec4117409791de025c06e40198032187409ec6710061006609e8c2b003104f6275802101aa561430e84c90ce204f40b38194803315749888021179e0f240d491ff0032005403d958502da197c33484c30f1606743d98290827b13ac010931109fa04f20cec1772b1217ca0b6c55d196636d4174413d871e04542038fad027a39ea0b3c1670a1600c20b3c031022a079c988864b02ce06740b68407071d079e988815f099256120cec40718ee3ac4454820f1b0505b63258031262204540b381e700f64a9463b816d033a17d44358a2283cf101c49d419d879631520cac447141905b608a816718ee17d45348a6303d20ac20b3c9871f5a40dc78f91bb02bb034c1424147889a00b2096c5e3113d04ae2ac93c508aa1af2050cdff02560004050812d02d6394c12287511b990286050812d9c8a35fc1fe8e4e814302840b58e52814338642d3812d1caa00042a585f50b9a20043af80a1290634bc0248e4700e216bc041412d8806393a075c3ff0a9100f63a8816b007a02742a58e5301a60284709932b1b461d7409c800722921cdc05283ab030604b409f85088143152c5c589851b99020e98883e714f2012c2ae8001010652748e186e101d600d4050815d02e6205c4f98167028e39248a78b8b12aa1a9c0b2414793c220043af8b8b028d0576a4e80830aba470c0258a790dc203ac0ae8167a2ce4584236915882bb29e4041855d2386012c37080eb02ba45348a7846d2295057600080830aba470c0258a790dc203aca4e803502ce051c2fa80a107da09140ae908d0eae1dfcab041679c6243bc1f68245210105962fa87590e721d5a0aec00114f2020c2ae91c3008e1b840758147171600d20a3ce4d1c9e11b4725412b803a3952077c2530155037e2699596819f099ca5c40a18a96151c8034089821e0a1a016c0ef001a00b40678b4301122de42cb8a95159e12bc06f8b6e811300b45a192590f2e200c3cd87490fc21e643e380cf01de276c224870b011213fc7c484ad095e2dbc673845115fa2a540ae8af5020609a40ce86b7090a168c05088d6819f00b452584bd01de2d0c12c8acf09fe051c54a402d805a292c5a182e515e900b60778089005a2d040028597166a2de427f8b4306564b4425684af0e82275c3928b6e805b2a5428089db03ea03bc0448b430e16437c4ea815d25a20d7c25684af0f362dbc3a4812b019e1d0457a82d9251e2c7c5b9802d1486085c55e85e502d905765a18a9506662bd2077cb7701de))))) (q (q (q (ReplayFast.packedGroup 6 0x38cc0b58e411c2e169c0958e3f0bea32b201dc18f0076316202ece4301d638cc0b58e41032238dc71e80a100ba0ddc1c18dfc80bb03ac719816b0256064412a8e4100ba38fc2a38e371c7a028435682451c2e0bfc32a876884ab107c98887168323028471e812b01d638cc0b58e4103220ddc02582630826372c1118e3f0a8e17d442e88010ebe390c12a8e1f04de37f2131c0eb1c664c447214191832238fc111c05d1c8506460508e3d032203ac719816b1c821ab409585f50446104c6e5885d10021d7c3a68dfc8447260452a8b90833712c4156412b81d638cc0b5867481d7390c0758e410ab2022c0cd80b7003638f409584730c0a38e2075c2231e9a091470b85a701d5088e1ba85c10c6d03ae721805d01d638fa107c01b0cfd067637c862b0339080600d8bb2838315cc015953b050e30da0cec68709ee070410c951e8297139408b8bda827b179413140c180362a2a044c0891d91024600d870d0d860a1c3d7408980c20224070801b0e1a1b0c34b8a6e8113006c37684c3095a038401583250e1a022413992d11075022600d80e104f901861a3802b8036052c00d870d09161b1a00dc01d01220384386801b0d924a94044802b00c20be4164401b81220224060801b143e4c04187401b8e1a1aec06085790036022407086610b6a04f40ce40c181220224060409181120384386865f0ce2024435d8bf7049e0c3c2bb9263033b107c47840918ce2038430b870d0d92083c070870d0d921a6430b843511fa0224338802b0c2a080411186f3041a0fc2044c61704d2022433883730d320674107809126b9083e440830e833b09a404487eb01c219c432f830904ae0dcc34c86150c2e0184325830f042e22041119475063602fc0e9819d076e470c8cf408984d21c34044873b0c721b5c3b1830e811309a407086150c2e1c3434c92a501120a0c1078c5f0651083e10786bb072a089c1004283802a00948ff841b26ad02260158807254a1a6435d82690056018438682f50de60a14044402b80c2043c07081170c2a185c17c840b082e1aec34c869506061494015814d02a612a412b8355118a0f9c0e98282833b00b43ff819d0a0228e2141c7ff0505105e030810f05f20c3c07088170e1a1b2407a92ff0aa5102e030810f07df045c27242c992d6260c1f882c908810c5e06b844d1ac50a1635d808b050a45543218317094a2d3c5d18b0715424d2468442bf83f2536a094c3970771018e094806281e71c0c07941cb8396145209bc005026d04ae09582be8613185c18443eb81ea27c21b5c17306d50216042842287d3032412b435189fa0d42168c6d905a10b6e50082da824f001409343e182e6472a077c34701dd0176116805c8213005c08441dd8a5a077205ec17301790d6e0428bd886ab00143cf41ad835a3f8a1a2c08506890cc6070842286531ae4497407d880e01f2191c4bd159d0c761f383ea861703841f443038dca11c2168c6e505a10b6e22589ea855b3a4c721424788d2366a0e0c6f90381077629d84648357351436540f1a53203c2070cd190bc202de2b980b71d9208540168dbd066a34641f3816b019209444a480e105ca0c3c2d8848903b905662338b9e816f3b2404584ad016e2a5c5e992d1042902de68c80b7048e085205bc0c9000a07e40ac80b704a206aa123c2db1a3216c41728251019243ec59b85d9048e4f9441e82ad11990b6e064821506460c0c5bd833505b50c0e0b580c90646094464991390a050b6e12890fa857f15cc4ea41c982a6069c0fd40c386160792045c1c9057e15cc04580c904a2475c12385810b8200b45708ab1134a0c0c06142bf8ae6094416d82470116072406482bf0607300c5d242db819207240458cfa85633bdc80691831bf641820e4cc0318860f9c0e482470ae6094404580c9174a05ac141cec901c225220e4cd19011603243da85590ae6176420b89451cca076430e8573019200746ce82da811707241418573145203240e4808b051a14dc297824705120944141857324a2182c38d81d1094e0652141c1c901160a34144852f0a6e032494a824704a21c6a045c0e9019207241418d1902be007c928822528ea502c29b82470bc2094450e86d908be1de4512808a850715cc00b953101d203240e49251045e00741ad41e7913213bc79c41c98ae607220eec223056107261818d190192177c0ee8229110e366c0e881c903b21f2c0f3867d05b5079e68c85df03cd077668c85e104a20c0c064867f03ba088c1588283166e239c02143039a32032400e86070c8a0ac216dc43713a909e61e6840a842b144c4e14213962229ec6c28adc83cf15b44ea40d79212035c17282db136905b601a8ff882cb333411387b4828f180c636413d8e1a093c36440fd86fa238a070c1470b0d01be069806f0f82113a046c005008e012c21189fd0c3a16a41989168807b00142488b6d01ce5252003c16b26220084657807b000e22a401e8eb31e0637641818e9700ae0c744c080fd15e500f6988816b004232bc03d8165000e00f48e38019011a37440708dc6811b22a4353813d1d5217d462b808d1af61fca09ec5f50d4e2e2c9b0820a807b22a48e38eb51d323c147918ddb1dde0a943898212800f05948ff801500321a9c03d802102d64c4409e816d000e02846f98e0f063a06342a5835513020bf41f782570de2) (ReplayFast.packedGroup 6 0x2c2425d826d0fbe1f3c090849716160e3413a40d781122b445118119014e192c50a870305c64a24588810114f50226053864b07e23b2481180d702d202241c9950b026a191c0ee84ab0c9a165421c859b262e08ac5a94089814e04c40448a7a82d3035c098878d014e12ec53d826d0fbe1f1c2808375090d04c606b80a70976192c1f88ec9135e07d43048101162213fc4308be7140e03cc3ef86250b022c243e383932a1604d425584510c9a0dd42404101a04603de05d840a81af029c1f88ec9204603dc06b8a7b000a07e405d81310b1a3604588880f15b903de262950a81af060c0538089897602241f88ec92046038458480d716160f34ac6821301034eac04040d7814e18ac13687db0fa61dbc3ef87cf0a0212ec4d784431b1213e49778c4f08a61b4c3be84950386098455940a7826202244d8802b162226bc2218d8907e23b2481180d702fe0cac053931d14462c2c586868717fa12f43ef87db0f9e1dbc3e9809d1612048422981bd0966136493988dd0daa1df40df82651565035e4d8808900562c441f88ec9255a1e6c3f089af03ea48349f184af1446163c58440899d9203dc06b80891361035e098870b064a26bc2ff80f7068e035c53d40f7864a26bc0fa8b1101ee26c4080813d8f361f844304101874a04c207bcb1102620c941f88ec901ee163c9568b090f361f840d88a7b095e207207bca2302620c949f140d78fc209b2053c32500562c4419b817f168229ea040c3cd264a09cc1bf817b056e50c2004c44d001226c44d280811366022604481c0810302044d689a5001226c481183f1079a029c068c82703b24c62053d023010226b41f884ff079a26ac257813125a20c94195958d134102064d2800913620fc4040858f135623fc0d88978813b130c41395930726076422881a9086502061ff81f10fb612f41f8842509ee1a1c4d28009136204c437a80d705be263c0408629135502063e9876f08a606f426e88dd037e3352004c44d1d92408c38084bb052226b4276800906ea0df41bd808113661a1c04e89ab0c56114c10c848109361f242fa88110ca102761f88ec920460e4c07b8bf9071e0b349d9845107fe12043e281f081033b241ba84ed097636241f8864b14aa25e4136816903d61f7c3ed87dd0f8e1f4c3a38305077e02040cb88ab2b0626ac229848081030efc27684bb0102027413687dd0e8e1f6c3e981eb02d213b421293c70332257c0809583014e26ac3988453242a1a3204ec1eb031a2f12004d023089a027400489b301760212004c009013a113414889ad09da12ec1f88ec90c9610f400283ff033a07c417189ab0fbe267c1c987c71a3e342a004c13d077e02740c1844d052226b425d8d892046038442688490e02192c18a80850c3a26cc343840f0bea17c42e285c30012353c77f80d10c4e02a2004c0f906de11dc9438b4b0f521f4c00487db03e1103e34384ed2326126c23b88210f262d2a18ac315013904f604e87ed204502762268291135a13b425d8d8907e23b2481180e10e02192c4bc826d02d207ac3ef87db0fba1f3c3b787d30e8e0c141df841d131e02742f381971156560c4d5862b08a622b424a838d038610c409e895104c10c160b484ed07e23b2462784db135611441c993b11a160ffc50a9399133d0a461f8902301c20f3420c8ec907e2408c1e680cb231a0df41bd82910609102e52a808487db4a5495d43c180361eba1c5c2951afe2fbc861436585360de47f48bef21f90c9e11f840f19d10a6e3d487a50ebe1ff414d8b9522662e2c7fa429b946a421a101c3f112d60b9422041df9f7a3f1462b8fc283571afc324413b99aa1f6496240218092077c9ab824f00420e24116886e804300840ef824f017604ec0d58bd3048a293c14d41df827601240108413049e09141bd838b03be0eac1f382030a6246349d189570dca23f4113895502f2102a101c2d7095a260c567844083ff07fc1018fd28537104c09d829a83bf008412783ab0762077a14dc03501420004847914f07da459a0efc37b07160914209813b05362ea447e8531130614040ef844113060c9c19983f0864f00d41e080a10002423c1f6914e85370dec1c5824508260f9c193898313ea0d94220833705350c9e1bd838b0166091420983e7009214c48c693a312ae0c9c06586e512aa05e40dd8225081707944f643ff92be11345114365930614344fa403987fe00e41b287b887eb22ac1cac44d0f190e4663e90de870738342fa8e0e86e7364402e867b162e034c709437192fa043a1b4c1d309090ca62a882c306e10c2614c87fa85ff51f405442c984863caa15cc4ef207d0a1e00d8390850b24b4050426f8b42487a0e0c01b038109a675c829d1d0d098e2038935250909668838ff322660e8476f4255877200b20efc255032223c4070810f2b4a06443ea855d009616bc07181df003619a41fa4255832200744ea88f1077a0eec9ec810f107233e43ea80e506d20ea455581fd09ad088e0d3831e8323088c02580050322054443f419193aa007412a83bb0322088c2ae93cd057208ba12ac1530446012c002887e844700744ea9227077a0edc11784c5260106461f789d4831f2d2403687b08127024c467411592b605ac08a412b871e0962075c41f262100ee207803a80bb03ac121805c81d703ac6e5824f00b903ae1118dfd01d6)) (q (ReplayFast.packedGroup 6 0xf400480b900960b0c07193d9107233e407291e320f608241a88913083e0dec2de843f07c902e60578173045a02e208ed00901bb20c482f40b9819202e47ac912a817303242d483b708462bba057c03d021d0236077810e80d7215c6bf917080bf364412c8d7f10ae43f201ec05f00d600f40aa830f031a0cc202fc03d00be0edc02f84c9007a00741aa857302aa04e400480b9096202bc365808c817304d40d484010cc902be02f803d00d600742cd8355029a055405784b10686025418e850280d7017cacf803d800a017c24984c90ae6055401082c30332074c01e81310172095a01ec00500be03740aa82c30042012c1d88817092613242b9814d0486047499e81bb05a21b6c03586c30079047611280c709ae017489b8ee3165e101c1ab40dd82aa037402fc155023a55d41c482c3022e0664295822f02aa017c3da84ca823b06dc11481b702aa001408e80e10342157c0de83c1031a2f4c0dc418d849e011c0c641b981c2124c00483490372095c30680e9059e067a0dec155036e047407081a1000a09f45e981b901d2472c07641b98aa200220d0c155000a205c249865f00362aac1128bed008e03b208ec15502a606dc0028817005a04e408e861d09ae038426582251466342c43d877323fa50ec12385a9264a02541b9411d82aa0474127825103420d0c26583f911d606720d0c1b7023a09442af8243049e001440b8493029a05540ce834911d60b44265870f056600f43da8a33034247643b98241287504760028155026203a48e58493036e03842af8257023a22eca7882cf033e494208ec00502aa00245e9811c835f00fc4ad81ae836f06dc9e581b92892188c0aa8a3e83734f2c0aa814d015e03a40028bd508b603848e5862306224e843b9842d06620fdc5b140af815e4eda0dbc155045e00740aa813900120ab48eb813504a224fc01684471afe53fc01441af9b2201740d783650fae441a0d7c29b00b906a649f82ad0cca412c09a419d9dc644dc88583a11fed066600281531191065e22c8366831b12c4098417f801218740b2913482f70bb481e417781a60e0a0b7c177035d05a6032896a82670e4c5fc81dd02660e741db837b06fa07a4166846116d90596277903c826b1f3480a4131a3ae0022090c715226d046680390f902030a8c03840f3813a214c28240ed8662437a06bc2b9226d029e1068008813b1bfc004405f80be0892049c093052e0a8c7ef40939eb60a5479d40898856024a040cb9f05da4b4a03cc8d90011008e8b6802312ca0224040896f00f225744b8896b0b6202744ba802b064a4ab4968879b095a3f743c980d10242564a04ec0e104b620dc43b4089810225bc03c84f312b9020603c895d12e202044ba8009067225ac2d88447183a0f34455810f087a03447ee92f912c902164558508810325c4042896701c202044b540798046018403c897480470024011897280f325c403c896509fe4ab422392d112d616c43cd8c1d09763f7415b879312e602744b74085888e307203cc965004b0cd400440238c9602140118089004a114423380d700f2029c2268a5c814f008c044802508a2192c042846701ae01e40fa862b01e611245f3844d09da30740538a6880f301e44b640d7852e108411d40798c5625c425d90631022111c3f087d1183a211424a80a703722f9c4ba4025811212ec381802500f207d40bd844d0a2e2c6c2768a6280f3008c4b68b3f12c9009632580230fbe2034012844d12da4f4c03c40258c96008c52e851b00f1008e0808119026a192c0b7802502ca192c011813502de0094076896b0b62564c52a80d681db1fecad5844d02d10096098828b051218fc00b802501da0c3426994c512d505be1a28022826b008c0448345004602242108451010a12ec0b4844d026a31a426a8a21014e13f460e4169884212ec4b88a410892288460e84ed014d04d64b1896f02de13b434884dd0fa61f6c3d887f08113040408c402392d6008c2d8839301120adc2248c1c811312ec011817b0fbe203404481350fca1e740fa817f0c96187404280f90e0652c443d82bb05ae1f8c1ae8a44804725d401187e50f3a05a2011c97509fe25c40bf84510c96187404280f90976008c0db896b0b62111c60e82b7296225bc15d9273264e4a8a0bfc64b097604c409a82dd040a20443f0817b12ea1ec466e417b83ea11344308a68826b25842268a2c8263342c90f84d3072625aa042c4bb010a04c43d887f10fbe1f943e3880d0f3a120c044845102f604d44ba816998a6259209ac64b02d2314c5138a410c8e04d490f84d3088a531451d416994d205a4518417b810a192c0bd91010c9602140bd81310f621fc43f2879d18a61134520417b92ea25949e98da912d905a690f8647026a134ca6285dc8263021427f910112e90216080808509da13f460e80a7023344f44ae40a792d64d34053408581c212ec38187b1178a04641ba8193021e0d6c04288b3183904662d8896b09761c0c3258bc506ea035c7d1810f043609ac124410189761c0c3258183020607ac280810f03262f141ba896b0b623e8c06bc4cf01aa426a053c96f089a298a044c2dd0409002600490231d920fc4053808915a2035c0808a7b0a0209b408c87db098a1514ac195930fa62c2c090c3bf070104060448ad1014e192c4d781f50202138c66e8b108233) (q (ReplayFast.packedGroup 6 0x12d4030880b27e501863c287e9281e4ebc34280cf137900960128993089a2aea012c025038603da012c02501ee11344ca402581ee1134030802b133a03440d8802500450346030802b133a25dc19b93e30255018607b844d01a2267400d80610c2600244bb88430045034635380d1068225dc00488430257071c01140f7801204ac56480f7142604f453681b7158e0be4100802c827b03dc509812b15922664002858d08922afa07bc12b159204e442180f700c229b2095c12b004a284a095c02d029604f2012c02527c5034606881bf133903460e081bd0392266455d8a6d089203440958abe839311344c994c312ee141c0e393e10045071e17c8995020a13920dec1bd0382071c4c9832b27c6008c0d88994838f07040de844d15760cac01681b127c6284a0decab5089a264207bc1bd089211345638a13157e2aec17580f7064629b20e1c44d037907060de813d037f113456441bd933604f44ce80090976264c17381b712ee288427e80f7132d06de25d94ba82c707dc31682e128dd04f60b1899b0012264c0db813d18a506de0fb899282c7058c2268ac682c7058c2268a1315760bac25084c114422b0c22480d1005a13c455f82b71589058e0b1844d036d06ee00281f92a5506de55d8009005a0cfc2088ac282c7058c2268a6c82c711242268abf15760344095c1630059034622681b680eb130c06883d107260ecc0ee807506fa04aa0dcc0091a7200f403c41b788862b020d0cae505da047a0b1cc250f361f84283833725a226640f981f102c612bc5098ac50a8a2b0a0c8d28309de103475b416b82a6275486f808b0e8201b404c801d049e19f420e843714860efc1e785710b320b64016844d038d054e0a98099049e03b20a9c59b049e064404c83b502d60e4c0a9808b04520d64063824900ba543c58b80d30ad5064604c929c82d702640ea415381320ed40af874103aa14ec04c839305a60f642359389024502662ab8153075a0ec4116859d045202643a0815f0012064444780c7063614ec1ac409982a616741148099049e007411683b1075a00240b581910337146c22693d2832300740a98099045a08a41218573075a01740c8819b1f9253fc4a58ff483372cbc89b419180960264127801d045a12c4332416b801223d40b581910046034c771818d8012146c51284ef088a0abc74e88dd1d51041608b8bf0813308b40a983b1003a01e409880e901321d049ec40998aae054c1d6818d045215cc12b822d003a01e4098819b0132041498a419b81d2012c2428110831b08b400e818d00f1058e19b850d115d054e00e822d1a7a054c0af8163033606442d8419b9a7a23d4004416382c6054c69e822d02be046c12441998b8e15820c8c1430631058e1168d3d02a600240b1816b83ce09220b1cd3d013a054c2eb885902be4fd20a9c22d01aa34f403c824301c2002406b88f5004208a4655815309de058c7e38eb71faa034c942947d1b31058e79482c9065a3a120a9c3e700423fdc52c9089182a3b8a08dc59d001200b410a82e501731134011406b889a270a02fc16115fe2bcc5cd805720d900f603580e100be043c05c84c5099200f421185a9001212b429a93d70c562e645a483e2807b02e4035810f02a6124c9d480e1007a231499c818d09d210ac0c840b980d6043c0a980e100be00f486f89d50846106421588c480d7038402f95a521be017c07095a5007a01ac2d48a7d000a002425680f9099e0184046cc1d1732127c172821d023614d2035c03d075e001402f804702e6105425880ef031a039450c861c80bf00f41d595750a5601ec0b582c3009616bc010800913aa107c1e694210332175408781c92a3a2dd483d403d807a043c046834700be30ac113822d030600f41288243049e01ac02582c3044610940b1864b000602bc05c81a1237a466440c819a834310142018f268337339479040b981720e7c05a82ef0eae1dfc3aa87ab1e4e360c8ce848f1d8102e6a7f80b91e4e3acc74f94891d5102e606982ff2ad102be6ee8e811d06151c3a885f5080e16946fc406b811a0d1c02f8c2b044e08b4128824f095a03e4035815b15f23842035c93f05ae01ac48b80a91062215c83640a9847e0c9c5f5901280d70b5c49f80a91afe01ac8c840a99f8e405481e84fb207d017e04683410346069c1a3803d04a2093c07c80a9061e007430e8aab0a4a1c7441c864b0cbe089457d81ed0096017a054c08d068e060c01e824f064a002425680f9015e012c16180e3065233e4111819b0cca109420280d3004602a439987290f7e55a4227805305821a0c13c8a5e816b0e7c10840af811a0944127819d007a07b4a14800909620e62046c0b9001202d48eb82c301d200f404680b7034208a405781a5048a12c40f6819c83533b8c281840d226d069612b81a5078e1ac20d0c0b9001202d48eb822f059e0b0c074803d016e157c0d08c2d25aa005412b41a18172002405a91d7058602dc2af822f059e03a40aac24d04ae12c400ac013002a067c11240b5817200f407c801d0faa043c41c8cf90156187455580b70c96197c1878225016a2fb4161839b03da017e02e950f00bd02d607c8afb016a07b4025825726d2017467b805f07ce16ea02fc25900be3fac44d8fe8817300f411380af0172053661586711146450205cc0af0f7a0324057817304ae) (ReplayFast.packedGroup 6 0x494417c81390192005404c8385238e02d43ac87fd0eba1cb41218227073e0154042809f015a0c4c03d80150692002c45286f300c20f9c216851d246a4282056c01501321a9c1a1800b07ce2dfc2e785f5214d027e5ab8e82810b0054022805524a204e404c94f10db61bac379834300f70d04ac88955013d01560a7943902ae0784064807b0112107a029ce97165e3ec2026c0550ea2021200bc575083d003e02280150486089c00782fb09a6133c16383ab1a164c5c40d8d411b560d0c1a0870f03f608e40f0842d01ed003e064801501320e148e380b50eba1cdc325800f05ea0e8c5d0805303060d04144800b0516005c1f3852f240a0eac0268f2518b2429a029c0c912aa39f48df91bd00a63c82042cddd1c3a3b0a02fc349280a255202ace831c3a41e2029c8b520e9013621d8c74808b005402282c300f10116004801504a20b0c04c88f501ae13bc77189ef2269007e9e6802b2915005602280c9044e08b400f801501d20f8402692510ece09eca7183a100a1013600a804501d20f84116822701920bd4179810f047a01444598d7e805f028408e8000802b007c0179251002a002432182a5169d00be00a8009003e014c022822d044e0b1c17a91cd2712187445181fb02fa017c15280551afe0f9c0268245005e42cc8fa80df08f901360648015009a0fa48639369061604a4318405385da35d2028d1911cc620c4833401f808a08b411380090192005401e80531856014492883eb048a007c15280551afe0f9c0c283f280a3005402280531856228c3389389007a04b4064822d1b22089c00482af058e0bcc0fd80ad099e08440be87550ec2017c15280511afe0f9c017804d07d24da41858b690c61017e0388395010901567a48f8d106237a2028c0511f19014e01e80c9045a3644113800905da0284038905f00aa03fc57940519e9238746f4404580a2009400a805f008a1d9c00a8253015602dc00e8d9100be03a4187824d188208443ab877f0eb61e443ae87a70e5a095c118852505fa085c01e80f90012060c1338221059604ac0f6823d00ba096432586810a3231d43d886f70bce04ec2b187710ede1ddc3c18795054e0d8419e86a91dc2351c8844045802a017c074805104a602ac05b80090372040402285b30eba02fc11481a500a6091414f81a8817f0054074805104a602ac05b822f0abe0b3c0aa4095895a03540dc4051817e00540288767012a02fc028876701d208bca25803d051a19fc1dc88171179014605f801500a2007404ac22900120404022803d011624fc0dc82110eba014c14f805d20a2140c5cd83e702723c1c08a40538e5a028482f8c7921f5014604a822f017e085c15780e9004a043c8e58139169200f40458d910a4a0bf400480f906a600541338c4104ae0844118875b0eae1e443bf8141053e017412c8af31c260144029825d0eea1dbc0e2879502c2187492c86a7067a06240c38edc82c3192c22685188283364462082110eae1dfc3ad878901420004579817500a209743b8876f0f061e54153864f2ac24abc1784095817e03a400a80e1001204046bf83e70962472c04a819c820328148a140bf802a017e004810106ee0a94875847f046d01062fa820a803f21040384015803e01043118537287249449db8767007a00240458015045a3644074817105ae03e41928267004a0d0408788170272282c95080bf077a0e9c12a82a70f021dbc66a8b9b02c1010600a82f505e6007c01e810f068208f402f4015802a08a400f894f003a00f40914015803e00f41de804107a6007c2588013045e0b3c112822f003e00f40458d91049e31041088755242612c4009802d0abe0b3c02080e9059600540a082fd040e0d0c1a0810f02721c3c223844d0b6a35fc70989228283007c01e805f9036048a020c01f007a022c020801d045216742cc893f0282188c9db92510a7612c40098341021e04e41fd942d00bd052e841910900b23b520a0c59d0452366c5ea811b0329010600f803d049e0ef4076401f82c603d430e8141044e058c121822d0296181c07a8cf10c960bd43358a8d191649441ef8d29003e0bf41de88ed04aa15840d8824f008106c648d8d7e808304b46c882110eaa484c0ae82b100822ee484a90991c36036c84e414182c6052c00e83bd0296057c2d883910281052e0b180f51856052a0aecefb1b9e20c475e414b849e052c0b18cf10361052e127816301ea06dc25b8cf101aa04b46c882110eae1dfc3ac87fd001205740a585190b12192c28f851b0b52173488441b782c633c406a802d0012052c0aec4b904b105060ae805d1cb605046f44163849e058c06481b102c6398c11691911062089c83341b18b5235fa0b1c00909de038406b910b07423b8a0aed27b29d1052e2fa91091f1e3bf40ae8e60827b196c00d83ca80833e3c8c7906500820db2095c5250c621d9a080c29f0201049e25f88f681ef260c22089ff12d6348c4fa40d194c2171c5f140cf80e20a748224069877647d41c9889480c300942f38353000a07e42088569089a002468a80610e1201a44fc89bb24b218d43cc87950f0e1fa4a0793af0d0a033c4e04069801207e40028569082201a459f89b880d307e400285691a2a104400492590f32203459f806913f613d42bd84ad024e26fa034c34700d212b40b14061936a27244e787070c5a)))) (q (q (ReplayFast.packedGroup 6 0x3c85690ab056a11bc9b990ae8023004401e808b0006152c0068009001e093c620833b0eba1e9c00f805d052a388c59e8378803f0024001800d002200f4045824f18820cec3ac87fd0eba1e9c39b82430a96007c14a895b18821f5c58b908302960e1c884401f800600342c0822f002200f4045824f18820cec3ab877f003e192c10788190a3229fc0078b3b0ac2433486185c71afd007e001800d0b0208bc008803d049e310419d875d0f4e152c007801f077a002401e808b001e293459d81390b520e2a026c00f0cca04841d08134802300240018011001a093c02640118022003c02e82a31bc50136096833b0eba1e9c0048011025a152c007801f0546024c7448f56803f42ac4ad8378801b000c004800f0132003400f804180020a7c14c90b0803f002400780990006003409380410aba012c01e80030132007c1174041801e1c5489a400d80060264117800d001e00248eb855d014e012c01e8099009a00ac020404d801e00248eb855d014e187426b938901de043c40b82e9044900560078249053e0a5485c400d80060024007800d00ba3a4c14a82a3027a38946f1803d1c4e11b4714400d801a012c01e8003013208bc004824f002a157400fc01f041e010608b863904e233e441c81b517da089200fc00f0c3a4dbc35f80ef105e1b9a00ac00f011e19944f7812080230a5414e8376801b003c004808f0006025c5c587570efe00343258d82801b003c00486ff011e025c5c587570efe00dc30e86a70081000e113822d0012003c001800d009a00540508011053202f463e8e22802b00240078015123a000405e829907ce35fc8644015803e02f41f388311afe005200fc01f00110136127800c805f3b3486483a121c90056004800f020e0a64823400d8006089c11680c9001a056c6bf8e5f0192056c6bf815d0ea23982006c22d044e000c00680c9122e35fc0ae8b2f231d003611682270006003401e80c9002a20c401784791d7e0e84839402f845a03240018227106205745979064802b032420480151afe460a00acd7f10624182006c0c90012003c006804d002a0e840294015801e075a006cc4101923644004800f04221d743d3800d10622c841348d7f2a96087a006c00f22ee245c6bf40038006089c11680c90012003c2ae813d002a01240108055005e29e49888173048a020c20980b307760dac087837125d60a640f781cb085e0be4006805900a2389a02cc4af09762a12028c009001e014441890da80ab093c00ac003045a089c00a802f0aba03240078055021e1f5441c8b5d26d10156064800f05f20544002936f27122324249860303a624da028c00f20ae0a64824402f8012003c5c18011003f20c4007801f054a031200fc00f019d0056001855d0192003c00a93110096051c00f93d9021e1f5407281a70cb206d4017873b186100be698831e803f005402580032622032417c8151000a1874355881709261afc0668d310d410056113822d01920024007801f002a00bc02680512a26014e6e2829d1b9101462a58a70809b003c6a9402f801e35246f0401f844e08b40648009003e003c029829d1d9a2cbc872401f81920024007883104d227bc45c4015801e0522008c00f01420a9414c8de28007002400f8227045a003c0088009019208b40018015007a310411380b50eba1e9c01780511afe11e4064891702b620c483a402f81920e7c73b8f1b230e00bc2068d6b106241ba017ce770fae461a001c009003e089c116800f0006004612780110509000e004801f019208b4113800f00060f5c06e8284803f003c1844003845a089c00f804b001e090c017805500b201ec0c1801f009618cc071803d019223c486f959307760e5c0268bb705ea000c2738137016a02bc044875d06a21cdc79080d30b160292026c01f01c600f4042804d236d01ee00f83e7034e060c02580e3007a03241cf841f00f6021408885d51b4a02241dd8510810b01a449e407b9cee0bbc78d40598c6600f4116810b028a03943718bb71861015601e80c9068e0a1c96d8d11084e0bea017c22d048601541a1800f19ee0bf400f8005019200bc1a78e7d1e42429456991be805f08b400f800502a20be401e804b0192107c4648113005e0224084405585f2007c002834902a204e4071803d01920e7c96d92a11192074c183802f057a39f48d98f211c26117405189d2805f007c0a88005119200f40048005169203241cf800f14e60b5c20f80890776010c5b882151cee465442b944c803f002400acaa9001f015400a801f002a003c0248055005e12c403c402f80aa005400780490132089c258802e80ab093c007c00f0c0e011400a401f8aba007a022cc4500364dba007c00f002a02640228227058600ba026c0c91e3601648dc402f80120bb4017401181ba0002007c0150586003c0228227002a026406491c7016a1d543ae87610e5a0154157804d0021016683888b51ced015602280c9002a02648e380b50eae1dfc3ae872d00aa003c11382fb0c9600441b685190bea41e2008c193236e3a04008907680ab00540ed80450192005404c91c7016a1d643fe875d0e5a003c99a82f30272090c113805900aa02b403d405985fa0d0c1a08ba112aa42948df80591e4101ee741827f20f101861448b7d051501561a481f90a09003e022800f029e0bcca1c815703c2) (ReplayFast.packedGroup 6 0x4c0038a551856000c004800700262954113803705b60bd400d800b068200d419a8b98806f000c00b82fb055e004c11383ab11e210947e388dd2039006e01e81810486011a00bc013007a471c00b8227004d005e00984c9000e104452a8c2b007a000c18083c90eca213a009c007002602ec003801302e60ef41278009058a09140c090b30341004e00983bc802b03fc60e4013800e004c1be837b0aca089c02081fd07760054071948d19f204446d28017155619ac31083a90dce10a420f401781c60df40888da519f220e41bd8bb709be107c5ef835f1a8500561dd8013000e00242b28227008207f41bd80150cd6188400b86e6802b013400a801b17c601d40b4401b800601441c180370045004e003801b044e0eec009804b01c64c4467c8041176e000c14383fd06a240d47058fc1206e22d47584013808229f400181b3050e00ec8ff8aab04e21574335866100260ea40f481470b0a5624214835101f60f74816403b850e000c7cf8bff07ba034479f401b8aca001e003801b044e00ec001803d004204b41fa8f291e7e3cf41258f328077001c00d8021007a089c09c824f007630ac1798003001204b46c8824507d603c448e890700922a0c2268383088e33ca024c003200e092c7dc403b8012006c003802f849e00f40108181069a0202003c227003600f400391c7004f3644017401f800636448e38ddf1e523cfc79e8e851e661e8c59840078006002400d803d238e007c11383ab006a001c3208d3b02f6009c01d85f5009203fc79488b51d09012600194ff00e63c2439787f703bd00ee001903e800f000c00d8009007a007c01a83ab044e060448e86710aba30ac0228673000e4504301837d029e055c1f4881f007617d4461403b950605e41b492ba803f007c6c8801b007a471c113802f8116023a00fc0030486006c01e82270756007c1fa8ddf1e7e3a140418f2a803f006c00f8641069a00f4001884e803f002400d8227005e0124121803d238e00ec0018eb706962a4c4a3801f16621a9c3d083492426149a024c00305e6006c26484c5005e002401e91c704860124353801f03561aec2f7897b122a4ae2024c003007a12dc1a48eb71526251c17e80a9003e316c3b6402f8006002400d803d044e00bc01d8eb717262a4c69a88b501a622ac794403b8ce214f4a13402f8006006c26481390756002401e91c7044e090c03e802f008e157435f88d3084a00ec7078df71b8e37e42038567010a1742023c003007a34ec75b8a931a6a251c03d8262805f000c01e84b706923adc5498d35128e0bf4569401b803600bc02384b1003600240178245049e0124975826b00b3000c015804701c600d4541936d025e016458a4049803600bc122824f04d6205c024402f84d6006c02584b1005e006c004810f02a2045c04486cb092623249c481d3046502260018035131a187475b80d3131100be017826a80fb000c049903a805f006c025848d175e00bc07580890d5500be00d8baf01c6012c24681130d56039c183800311c2022420f82bd005e3adc81a9037204200cc03e405f81c6017a00dc01b04d5007e001834b152602a440a89468037026c00f809f048a093c051800900364f3c0348a9e8147000c01a855d03ca4a64310409f8146007c04d8227013e000c01a813d131a0794a02895519a2034c70540a3803e026c1138243027a017c04fc01b0081017e001834900be0bf470590371d622b4c7e7401f8006002400f8035004e026c00183630d962634485813f1ab5007e04d8227049e090c00f404d80063ada00fc0031d6e013400180151d6e007c04f8e831bee0e0c6fc8407052501360268022813f000c5a8902e8137000c004809b027a157494d8807013e00d40cb93cd27122a7c95d83fb00b1027e001809b027a157494d8807049e090c183809f0d761afc5d79389036a16142ba841f057a40b40018ad88077000ca7f80730e4e1cac3d587351e16406c80c8f351f9a00ec754409fa53e0d2204dd1cd0012026c0c092510341026e001824f0486026c00188e117262a4c69a8eb7128e17d4131409ba4a2047a024c0030092030c01a408b80063644647808a812f17d40004053805a17d4029409380063acc7068fc3065a3f4201cc5f50071022e045809300063acc70684631f85023e001808e812717d41e1408f9d6a383c7e284632025022e0018e011f76404445a8ea680f7000c8e383ab0706021475a8f3f03fe3f4c0d6901b00a201ea042c0030bea3acc0018e0d1fa2020ea7f894a80f703641ed405580063adc7088fc7116a40fa029c003207901460018176809b034c01740418006010200fc003003e04fc742404180d23efc81790311c1222d475740378006007c7df902f116a40c200fc00316a204fc00f8f3e805f000c708401f916a3ca200ac0032065004654985f51725003e1af83d1046900360cc802c8007000c004800f002200348eb801d0081003600480030022005401e808b001a003c127804d003a096414a802e802b003c37f801d024d004600680030012003c00880a7007a022c00a80a1053e017200ac015001e475c0538581045e152c01b8b8b0eaa1d743ab87ab0e5a1dfc04d801f05320a548768583056a4dca00fc0370b0208bc5c587550f561d74396854b0eae1dfc04d87a7001e475c053801f053e42dc94390be803f)) (q (ReplayFast.packedGroup 6 0x1e043c1876f0f321f6495789c2800300040018229003a51240038009002200f40028b591a72366c5b840058022000c000803d000e05aa000c003005a00942f38007045e085c0048011007a4a5400280f9002e000454b85fb0ffe4aac133823104be1dc43c1800f0061005e0088003001200f4003804300de29e4121824f045e038409c861d0d4e03d459d81af001f00b4007844d13b9004600180070012010c0078377057e005a007c02d05ce01aa000c0010092008c3278042800f03241168006800700fc008800f000615cc00e8047026208a40748037048a069496a4037801200fc001800f0b3a15cc008801d008e00dc517813101d2166c2ca82571072067a023c003003a00440078078807f003c0088003012a4a5401f801d026203a42cd8229008e018c9c88358808f003c0988003012a02649288122807f062c03c4011800600740078011006e000c2ce819a8023000c008803d001e16740a94039927e017402a804d08c600fa008c003003a0024001800f0b3a02642b9893f01ae23d4121824f045200440c89283007252bc03983af01a6063201cc13902be00a41d7806080230174023805500821a94026400f845a000e0018573001e00ac0038011045e00e401e867f10722aac67c82250c7a2fb402583bc803f014c0238547003d00e62b9800300be00e200cc019014d00d6038801b08ee00d202fc00f000e029c261846700f2181c022805e807300242b9800f000e01e40538607045e000c01580110606019c01c8069065e4f9462283b926061b04318944a80730284000801b00720462034d465066a0ccc507401180060fbc00184c90ae6001c0af4003800615cc008819a800715cc0038011000602ac00780750ae6001c008806880eb12b430e81b880d301a412440038ae60044003819b05aa000c33d407380060432037c003039901b60018cce80cf000c3db4061800653fa02fc003257101660018fea80ab000c7f4405380063fca028c003055501360018ea28093000c7f3404780063fd2020c0031f9100fe0018fb68077000c7dc403780063fda01ac0031ffd00c600182a8805f000c7fd402380064002010c003200d006e001816c802b000c79d4013800602840a190008023000c003800f0026094c2568011027208bc004803d002a06e442992cd041a364409684b72712135c30386a71256088400d824525560a3c65383e700420a845418ddf1e6611346794021800604640b688151f95006e004803d041a218c4a68019850218c41ea4013877a003c003806d02be012c00480130c3a12c49c483ed092601649b4401382ce0022008c00f0022006400380128033001c00ac03d095a00240dc93cf041900461de8007252a1d040af800f04a604e400180e3000e01740078fe7045e0eec33d82f715061094008824504ee0f14190401180063fd47518bbd00dd003e00880070122001c008824f0486003c013819b007a00244298027002a108c64f40158756223c06384370dd64cf49e783a2801f00440038243049e083c0178007002203bc121824f077a000c117815f041e012c0718015039a0eec29082f727ae0dec258800f08f5005607a86bf105e1a82008c0030012093c1218011004212b426484c30032323c19880150119006601e84c30992001c1d580270406006c00c804501fa2fe411a831680430ef400380110cfe36741218105027a08bc1dd80670a420bdc31e80210096043c98880b117d90086001863d0aba04143db802329160a0c57d837d089200c2008c243049e00240038021002200d40cd8012806b00f425b817f11ea035c01c92828023000c01e80070c3a0274013816500220d344274021877a090c1278007004200be0cd8027800601747f98ff51f923a8c715854704c50086121824f000e057c036805e803f000c02e8ff304923fac06d8fec802300f406b83ab002217d428d401b80060274233884e8027000c02e8ff31fea00e47f4401180063fcc5de8db6800f000c0038009003e00f4008801b002600842cb86710ac201948048335146d008600f801b000e134a00fc0070026007c2cb85610022006c004802121be02ec113803f004d008600187b1005a1bec1ba8035066a28dc07f94ef2301007e0018007005a006c66b8b148023001c00f801b001200b4008803d0ce2019405c4011800e004c00f801b0012093c1a08bcd0006165c008883919f2068c02580e314f22db45db8da509ce0082008c0030b2e00b45e780110cc2157409e84a7028e3154010401180220bd403040218a222dd4816401f8036089c17d8013000e0d042698003005a09bc9fa8b1480370be40098005000e006c2c690de8037000c30e8053207d004e00380090026021c00d83330429006e001802d012e401a009c007049e2f340038013049e29e4113824300aa01f200bc103010d004e0018007005a002404381031e7e17d479e400b8c3e00ac3104007800e004c00b8227029a000c00480130016005c010803d0036130c0ac8b931a6a2a4c01c834a8037000c010803d0c9a2e7a00bc00b002600240038411099202ec127802f18564e24451816f2a4e497c47881250196115a005c0030012004c01e80170016323c113801f08460052005c003002e0024009803d000e089c005858d185600dc17a801b24a2213a01bcc2b007a133c09981688017) (q (ReplayFast.packedGroup 4 0x1451485b100ba01340208067006601fc00a864b045e19fca258a79001d0016127800101c2001c0028099003a08a408d8038800b002c00380030002009419280090b62019c07c83030c961ec4070822f041e19fc00282671676016c3da81d101ca4dcc0a2801f03da0442005c001000e12b4004803d001a02540dc80a7045e181c0088b8f0015004625681b9007a029c30380450cbe00ac0708003176200443608cc1095a06e401e825704e20062008c0030ac200b404385e9089a259a006c0e10002001c1278243001a0c5c02e804d008201fc00880158132007402a893f039d00460708026801f03842d48a2900aa014c4878058801b002400080070006003426687b5001e181c022400f807a01942d8400d849e000c0764001800200240038003001a00f4263800f04a600ac0538a9708ce00d2007c00101c2001c06080070012003401e8003001e0d040fc81bb01e60c3c5558a76801f021c5e9810300290036001802d004a179c000800901c204e40f1880701f2003c0158561152e0284010801b001a17146798029120a1f64027805700761dc40178bad28961e0c2be863b00ee01b2007c0070002000c007816b041d003e1928001100e03e4003818f252a078c18180250012000c0a28267000a05ac4634005805a179c1878051042e) (ReplayFast.packedGroup 1 0x8007000600145268662800b0004003800300160014015802d0ac20034004833500d5003602480130b610016005800101c2001c001824f0486)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35008 : (runProg 6 (evenMask 217) (s35008,get4 s35008 0) p35008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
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
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h36 h40 h42 h48 h58 h68 h82 h84 h86 h88 h90 h104 h106 h110 h112
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R Z7243 u82 82),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4902 u72 72) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1937 40),Z6064,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2940 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4100,Z7423,(R u1 Z201 1)⟩,⟨Z1273,(R Z5128 u36 36),Z1273,Z1273⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6224 u82 82),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨Z3122,(R (R Z6882 u58 58) u68 68),Z3122,Z3122⟩⟩,⟨⟨(R u42 Z477 42),(R Z4524 u96 96),Z7646,(R u42 Z477 42)⟩,⟨Z1454,(R Z5561 u90 90),Z1454,Z1454⟩,⟨(R u48 (R u42 Z2361 42) 48),Z6458,(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨(R u63 Z3269 63),(R Z7005 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4759 u72 72),(R Z7759 u110 110),(R u79 Z660 79)⟩,⟨Z1757,(R Z5793 u120 120),Z1757,Z1757⟩,⟨Z2647,Z6622,Z2647,Z2647⟩,⟨Z3563,Z7126,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R (R Z7268 u82 82) u110 110),(R u65 Z26 65)⟩,⟨(R u84 Z951 84),(R Z4974 u90 90),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1975 u110 110),(R Z6100 u58 58),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6807 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z258,(R Z4178 u120 120),(R Z7467 u58 58),Z258⟩,⟨Z1300,(R Z5169 u120 120),Z1300,Z1300⟩,⟨Z2230,Z6264,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z6904 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4582 u36 36),Z7675,(R u15 Z530 15)⟩,⟨Z1497,(R Z5615 u36 36),Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6510,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R (R Z7033 u58 58) u110 110),Z3326,Z3326⟩⟩,⟨⟨Z702,(R (R Z4814 u72 72) u90 90),(R Z7812 u110 110),Z702⟩,⟨Z1812,(R Z5854 u120 120),Z1812,Z1812⟩,⟨Z2700,Z6678,Z2700,Z2700⟩,⟨Z3632,(R Z7162 u58 58),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3976 u72 72),Z7296,(R u1 Z43 1)⟩,⟨(R Z1075 u87 87),(R (R Z5009 u96 96) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6140,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3057 127),(R Z6827 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4401 u90 90),(R Z7587 u58 58),(R u15 Z308 15)⟩,⟨Z1364,(R (R Z5485 u87 87) u120 120),Z1364,Z1364⟩,⟨(R u48 Z2261 48),Z6314,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3221,Z6929,Z3221,Z3221⟩⟩,⟨⟨Z581,(R Z4682 u120 120),Z7695,Z581⟩,⟨(R u86 Z1534 86),(R (R Z5708 u36 36) u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2538 113),Z6552,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R (R Z7052 u58 58) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z733 15),(R Z4847 u72 72),(R Z7852 u58 58),(R u15 Z733 15)⟩,⟨Z1874,(R Z5982 u68 68),Z1874,Z1874⟩,⟨Z2753,(R Z6708 u58 58),Z2753,Z2753⟩,⟨Z3696,(R (R Z7184 u82 82) u110 110),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4018 u72 72),Z7357,(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),Z5046,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2125,(R Z6182 u82 82),Z2125,Z2125⟩,⟨Z3101,(R Z6846 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z424 1),Z4478,(R Z7628 u110 110),(R u1 Z424 1)⟩,⟨Z1401,(R (R (R Z5532 u36 36) u90 90) u96 96),Z1401,Z1401⟩,⟨Z2338,Z6418,Z2338,Z2338⟩,⟨(R u127 Z3252 127),Z6980,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z616 u68 68),(R Z4738 u72 72),Z7725,(R Z616 u68 68)⟩,⟨(R Z1631 u24 24),(R Z5755 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R Z6586 u110 110),Z2594,Z2594⟩,⟨Z3498,(R Z7106 u58 58),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),(R Z4868 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1920,(R Z6022 u68 68),Z1920,Z1920⟩,⟨(R u86 Z2799 86),(R Z6732 u68 68),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3762,(R Z7224 u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R (R Z7247 u58 58) u82 82),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4912,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,Z6072,Z1941,Z1941⟩,⟨(R u113 Z2952 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4120,(R Z7433 u58 58),(R u65 Z221 65)⟩,⟨(R Z1282 u90 90),(R (R Z5138 u36 36) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,(R (R Z6232 u58 58) u82 82),Z2189,Z2189⟩,⟨(R u63 Z3128 63),Z6888,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z496,(R (R Z4542 u96 96) u120 120),Z7650,Z496⟩,⟨Z1467,(R (R Z5574 u90 90) u120 120),Z1467,Z1467⟩,⟨(R u42 Z2365 42),Z6472,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3273 63),(R Z7012 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z681,(R (R Z4765 u72 72) u120 120),(R Z7763 u110 110),Z681⟩,⟨(R Z1762 u106 106),Z5805,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6654,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3585,Z7132,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R Z7281 u82 82),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4981 u36 36),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2015,Z6108,Z2015,Z2015⟩,⟨(R u63 Z3023 63),(R (R Z6814 u68 68) u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4358 u87 87) u120 120),Z7567,(R Z271 u22 22)⟩,⟨(R Z1312 u58 58),(R Z5191 u120 120),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2240,Z6276,Z2240,Z2240⟩,⟨Z3186,(R Z6908 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z544 79),Z4600,Z7680,(R u79 Z544 79)⟩,⟨Z1503,(R Z5650 u120 120),Z1503,Z1503⟩,⟨(R u49 Z2524 49),(R Z6520 u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R Z7037 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z714,(R (R Z4818 u72 72) u90 90),(R Z7836 u58 58),Z714⟩,⟨Z1817,Z5868,Z1817,Z1817⟩,⟨(R u49 Z2718 49),(R Z6686 u58 58),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3641,(R Z7166 u58 58),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3993 u72 72) u90 90),Z7327,(R u65 Z68 65)⟩,⟨(R u86 Z1110 86),(R Z5015 u36 36),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6154 u110 110),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z3068,(R Z6831 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z341 79),Z4422,Z7594,(R u79 Z341 79)⟩,⟨Z1371,(R (R Z5507 u87 87) u120 120),Z1371,Z1371⟩,⟨Z2288,(R Z6336 u110 110),Z2288,Z2288⟩,⟨(R Z3227 u110 110),Z6966,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z591,Z4692,Z7703,Z591⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5719 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6560,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z7058,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4853 u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,(R Z5994 u68 68),Z1894,Z1894⟩,⟨Z2774,(R Z6718 u68 68),Z2774,Z2774⟩,⟨Z3713,(R Z7190 u82 82),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4038 u72 72) u120 120),Z7365,(R Z139 u68 68)⟩,⟨Z1236,(R Z5055 u120 120),Z1236,Z1236⟩,⟨(R Z2134 u106 106),(R Z6196 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3109,(R Z6861 u68 68),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z440 65),Z4490,(R Z7632 u58 58),(R u65 Z440 65)⟩,⟨Z1410,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1410,Z1410⟩,⟨(R Z2345 u110 110),Z6432,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3256 127),Z6987,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4742 u72 72),(R (R Z7729 u58 58) u110 110),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5763 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),Z6594,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,Z7112,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z761 15),(R Z4874 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1925 40),Z6030,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z2826 63),(R Z6738 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3767,(R Z7228 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R Z7254 u82 82),(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4957 u87 87),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1956,Z6084,Z1956,Z1956⟩,⟨(R u113 Z2958 113),(R (R (R Z6763 u58 58) u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4146 u96 96),Z7441,(R u65 Z232 65)⟩,⟨Z1287,(R Z5149 u36 36),Z1287,Z1287⟩,⟨(R Z2210 u47 47),Z6246,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3140 63),Z6892,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4552 u96 96),(R Z7659 u58 58),(R (R Z509 u90 90) u106 106)⟩,⟨Z1479,(R (R Z5585 u90 90) u120 120),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6484,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,Z7024,Z3317,Z3317⟩⟩,⟨⟨Z690,(R (R Z4801 u72 72) u87 87),(R Z7767 u58 58),Z690⟩,⟨(R Z1789 u36 36),(R Z5815 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2681,Z6662,Z2681,Z2681⟩,⟨Z3602,(R Z7136 u58 58),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7285 u82 82),Z35⟩,⟨Z1023,Z4990,Z1023,Z1023⟩,⟨(R Z2024 u104 104),Z6122,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3031 63),(R Z6818 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z282,(R Z4374 u90 90),Z7575,Z282⟩,⟨Z1343,(R (R (R Z5421 u36 36) u87 87) u90 90),Z1343,Z1343⟩,⟨(R u42 Z2245 42),Z6284,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3199 u58 58),(R (R Z6913 u82 82) u110 110),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4614,(R (R Z7684 u58 58) u110 110),(R u79 Z555 79)⟩,⟨Z1510,(R Z5658 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z6530 u58 58),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,(R Z7042 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4824 u72 72) u90 90),(R Z7844 u110 110),(R Z721 u110 110)⟩,⟨Z1858,(R Z5956 u68 68),Z1858,Z1858⟩,⟨(R u113 Z2732 113),(R Z6694 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,Z7170,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4002 u72 72),(R Z7342 u58 58),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5026 u120 120),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2083,Z6162,Z2083,Z2083⟩,⟨(R Z3092 u58 58),(R Z6836 u68 68),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4430 u36 36),Z7607,(R u40 Z360 40)⟩,⟨Z1390,(R (R Z5518 u90 90) u120 120),Z1390,Z1390⟩,⟨(R Z2292 u106 106),Z6344,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3237 63),(R Z6970 u58 58),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z603,Z4708,Z7709,Z603⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5729 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6566 u58 58),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3465,Z7070,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4858 u72 72) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1901,(R Z6006 u68 68),Z1901,Z1901⟩,⟨(R Z2778 u22 22),(R Z6722 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3722,(R Z7199 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4070,(R Z7391 u58 58),(R (R Z164 u20 20) u36 36)⟩,⟨Z1242,(R Z5103 u90 90),Z1242,Z1242⟩,⟨(R u42 Z2140 42),(R Z6204 u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3113,(R Z6872 u68 68),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z449 65),(R Z4502 u120 120),Z7637,(R u65 Z449 65)⟩,⟨(R Z1419 u20 20),(R (R Z5543 u36 36) u90 90),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u48 Z2351 48),Z6440,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3260 127),(R Z6991 u58 58),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4748 u72 72) u120 120),(R Z7740 u58 58),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5777 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6606,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3539,Z7116,Z3539,Z3539⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4880 u72 72) u120 120),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1929,Z6038,Z1929,Z1929⟩,⟨(R u40 Z2862 40),(R Z6745 u68 68),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3794,(R (R Z7234 u82 82) u110 110),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R (R Z7261 u82 82) u110 110),(R u65 Z22 65)⟩,⟨Z934,(R (R Z4968 u90 90) u96 96),Z934,Z934⟩,⟨(R (R Z1971 u104 104) u110 110),Z6092,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z3012 u106 106),(R Z6782 u68 68),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4158,Z7447,(R u65 Z239 65)⟩,⟨Z1293,Z5160,Z1293,Z1293⟩,⟨Z2217,Z6256,Z2217,Z2217⟩,⟨(R u127 Z3154 127),Z6899,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4568 u36 36),Z7664,(R u15 Z518 15)⟩,⟨Z1491,(R (R Z5605 u96 96) u120 120),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6494,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,Z7029,Z3321,Z3321⟩⟩,⟨⟨Z694,(R (R (R Z4810 u72 72) u87 87) u120 120),(R (R Z7793 u58 58) u110 110),Z694⟩,⟨Z1799,(R Z5829 u120 120),Z1799,Z1799⟩,⟨(R u84 Z2688 84),(R Z6670 u58 58),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3616,(R Z7151 u58 58),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3938,(R (R (R Z7289 u58 58) u82 82) u110 110),(R u1 Z39 1)⟩,⟨(R Z1048 u22 22),(R Z5003 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,Z6132,Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z6823 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4379 u90 90) u96 96),Z7583,(R u86 Z292 86)⟩,⟨Z1356,(R (R Z5455 u87 87) u96 96),Z1356,Z1356⟩,⟨Z2252,(R Z6292 u58 58),Z2252,Z2252⟩,⟨Z3208,Z6919,Z3208,Z3208⟩⟩,⟨⟨Z565,Z4632,Z7691,Z565⟩,⟨Z1519,Z5674,Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z6540,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R Z7048 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z727 15),(R Z4832 u72 72),(R Z7848 u58 58),(R u15 Z727 15)⟩,⟨(R Z1868 u68 68),(R Z5966 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2743 113),Z6702,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,(R Z7177 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4010 u36 36) u72 72),(R Z7349 u110 110),(R u1 Z100 1)⟩,⟨Z1141,Z5034,Z1141,Z1141⟩,⟨(R u42 Z2090 42),(R Z6170 u82 82),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3096,(R Z6842 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z414 1),Z4462,(R Z7623 u110 110),(R u1 Z414 1)⟩,⟨Z1395,(R (R Z5522 u36 36) u90 90),Z1395,Z1395⟩,⟨(R Z2316 u47 47),Z6410,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3248 127),Z6976,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4728 u120 120),Z7721,(R Z612 u68 68)⟩,⟨(R Z1627 u24 24),(R Z5746 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),Z6578,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3491,Z7102,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4863 u36 36) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R (R Z6014 u68 68) u110 110),Z1911,Z1911⟩,⟨(R u86 Z2789 86),(R Z6728 u68 68),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3756,(R Z7216 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z194,Z4086,(R Z7397 u58 58),Z194⟩,⟨Z1254,(R Z5110 u90 90),Z1254,Z1254⟩,⟨(R u42 Z2147 42),(R Z6216 u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3118,(R (R Z6878 u68 68) u110 110),Z3118,Z3118⟩⟩,⟨⟨Z459,(R (R Z4514 u36 36) u96 96),Z7641,Z459⟩,⟨(R u84 Z1440 84),(R Z5553 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u42 Z2355 42),Z6450,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3265 63),(R Z6997 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4754 u72 72) u90 90),Z7754,(R u79 Z656 79)⟩,⟨(R Z1735 u36 36),(R (R Z5787 u36 36) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6614 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,Z7120,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z785 79),(R Z4892 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1933,Z6052,Z1933,Z1933⟩,⟨Z2912,(R (R Z6749 u68 68) u82 82),Z2912,Z2912⟩,⟨Z3810,(R Z7238 u82 82),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R (R Z7244 u82 82) u110 110),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4909,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1938 40),Z6066,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2943 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4110 u120 120),Z7424,(R u1 Z211 1)⟩,⟨Z1274,(R Z5135 u120 120),Z1274,Z1274⟩,⟨(R (R u42 Z2159 42) u58 58),(R Z6226 u82 82),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨Z3123,(R (R Z6883 u58 58) u68 68),Z3123,Z3123⟩⟩,⟨⟨(R u42 Z478 42),(R Z4530 u96 96),Z7647,(R u42 Z478 42)⟩,⟨Z1455,(R (R Z5563 u90 90) u120 120),Z1455,Z1455⟩,⟨(R u48 Z2362 48),Z6460,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7006,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z671,(R Z4760 u72 72),Z7760,Z671⟩,⟨(R Z1759 u106 106),Z5794,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2652,Z6624,Z2652,Z2652⟩,⟨Z3566,(R Z7127 u58 58),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7278 u82 82),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R (R Z4976 u90 90) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6102 u82 82),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6808 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z262,Z4182,(R Z7482 u58 58),Z262⟩,⟨Z1302,Z5181,Z1302,Z1302⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨(R u127 Z3166 127),(R Z6905 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4584 u36 36),(R Z7677 u58 58),(R u15 Z531 15)⟩,⟨Z1499,Z5619,Z1499,Z1499⟩,⟨(R u49 Z2516 49),Z6512,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3327,Z7034,Z3327,Z3327⟩⟩,⟨⟨Z703,(R (R (R Z4815 u72 72) u90 90) u96 96),(R Z7813 u110 110),Z703⟩,⟨Z1813,Z5855,Z1813,Z1813⟩,⟨(R u49 Z2705 49),Z6680,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3633,(R Z7163 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3978 u72 72),(R Z7306 u58 58),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5010 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6148,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3061 127),(R (R Z6828 u58 58) u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4410 u90 90) u120 120),Z7588,(R u15 Z314 15)⟩,⟨Z1366,(R (R Z5496 u87 87) u120 120),Z1366,Z1366⟩,⟨Z2276,Z6318,Z2276,Z2276⟩,⟨(R Z3224 u110 110),(R Z6931 u58 58),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z585,(R Z4684 u120 120),(R Z7696 u58 58),Z585⟩,⟨(R u86 Z1535 86),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2540 113),(R Z6554 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,Z7055,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1879,(R Z5986 u68 68),Z1879,Z1879⟩,⟨Z2755,(R Z6710 u58 58),Z2755,Z2755⟩,⟨Z3697,(R Z7185 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4026 u72 72),(R Z7358 u110 110),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R Z5048 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R Z6186 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3105,(R (R Z6847 u58 58) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z426 1),Z4480,(R (R Z7629 u58 58) u110 110),(R u1 Z426 1)⟩,⟨Z1404,(R (R Z5533 u90 90) u96 96),Z1404,Z1404⟩,⟨(R Z2342 u110 110),Z6426,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3253 127),(R Z6981 u58 58),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z617 u68 68),(R Z4739 u72 72),(R Z7726 u58 58),(R Z617 u68 68)⟩,⟨Z1659,(R (R Z5758 u36 36) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2596 49),(R Z6588 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,Z7107,Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z4870 u72 72),Z758,Z758⟩,⟨Z1922,(R Z6024 u68 68),Z1922,Z1922⟩,⟨(R Z2800 u120 120),(R Z6735 u68 68),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3763,(R Z7225 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R Z7251 u82 82),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4916,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,Z6078,Z1942,Z1942⟩,⟨(R u113 Z2953 113),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4134 u90 90),Z7436,(R u65 Z225 65)⟩,⟨(R Z1283 u90 90),(R Z5139 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2191,Z6234,Z2191,Z2191⟩,⟨(R u63 Z3137 63),Z6889,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4544 u96 96) u120 120),(R Z7651 u58 58),(R Z506 u90 90)⟩,⟨Z1470,(R (R Z5578 u90 90) u120 120),Z1470,Z1470⟩,⟨(R u42 Z2366 42),(R Z6478 u110 110),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7014,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z683,(R Z4766 u72 72),(R Z7764 u110 110),Z683⟩,⟨(R Z1763 u106 106),(R Z5808 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6656,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3589,(R Z7133 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R (R Z7282 u58 58) u82 82),(R u65 Z31 65)⟩,⟨(R u84 Z1005 84),Z4983,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2016,Z6110,Z2016,Z2016⟩,⟨(R u63 Z3024 63),(R Z6815 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4368 u87 87),Z7568,(R Z272 u22 22)⟩,⟨(R Z1313 u58 58),(R (R Z5418 u87 87) u90 90),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2241,(R Z6278 u110 110),Z2241,Z2241⟩,⟨Z3192,(R Z6909 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z545 79),Z4604,(R Z7681 u58 58),(R u79 Z545 79)⟩,⟨Z1504,Z5652,Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6522,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3353,(R Z7038 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z718,(R (R Z4820 u72 72) u90 90),(R (R Z7839 u58 58) u110 110),Z718⟩,⟨Z1846,(R Z5872 u120 120),Z1846,Z1846⟩,⟨(R u49 Z2719 49),(R Z6688 u58 58),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R Z7167 u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3994 u72 72) u90 90),Z7330,(R u65 Z70 65)⟩,⟨(R u86 Z1111 86),(R (R Z5018 u36 36) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u40 Z2046 40),(R Z6156 u110 110),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3071,(R Z6833 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z344 79),Z4424,(R Z7596 u58 58),(R u79 Z344 79)⟩,⟨Z1382,(R Z5509 u90 90),Z1382,Z1382⟩,⟨(R (R Z2289 u106 106) u112 112),Z6338,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3228 u110 110),(R Z6967 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z594,(R Z4698 u120 120),Z7706,Z594⟩,⟨Z1553,(R (R Z5722 u96 96) u120 120),Z1553,Z1553⟩,⟨(R u49 Z2545 49),Z6562,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z7063,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4854 u72 72) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,(R Z5996 u68 68),Z1896,Z1896⟩,⟨(R Z2775 u22 22),(R Z6719 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3716,(R Z7191 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z146,(R Z4042 u72 72),Z7368,Z146⟩,⟨Z1238,(R (R Z5092 u36 36) u87 87),Z1238,Z1238⟩,⟨Z2135,(R Z6198 u82 82),Z2135,Z2135⟩,⟨Z3110,(R (R Z6862 u58 58) u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z441 65),Z4492,Z7633,(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5540 u90 90) u96 96),Z1413,Z1413⟩,⟨Z2347,(R Z6434 u110 110),Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z6988 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4743 u72 72),Z7730,(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5765 u36 36) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6596,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,Z7113,Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4875 u72 72),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1926 40),Z6032,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2846 127),(R Z6742 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3773,(R Z7229 u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R Z7255 u82 82),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),(R (R Z4963 u87 87) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1957,(R Z6086 u110 110),Z1957,Z1957⟩,⟨Z2961,(R Z6766 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z233 65),(R Z4148 u96 96),(R Z7443 u58 58),(R u65 Z233 65)⟩,⟨Z1289,(R Z5152 u36 36),Z1289,Z1289⟩,⟨(R Z2211 u47 47),Z6248,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3151 127),Z6893,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4553 u36 36),Z7661,(R (R Z510 u90 90) u106 106)⟩,⟨Z1480,(R (R Z5598 u36 36) u96 96),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6486,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z7026 u58 58),Z3318,Z3318⟩⟩,⟨⟨Z691,(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z7768 u58 58),Z691⟩,⟨Z1796,Z5823,Z1796,Z1796⟩,⟨(R u84 Z2682 84),Z6664,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3613,Z7143,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3895 u72 72),(R (R Z7286 u58 58) u82 82),(R u1 Z36 1)⟩,⟨Z1037,(R Z4991 u96 96),Z1037,Z1037⟩,⟨(R Z2025 u104 104),Z6126,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3036 63),(R Z6819 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4375 u90 90),Z7576,(R u86 Z283 86)⟩,⟨Z1349,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1349,Z1349⟩,⟨(R u42 Z2246 42),Z6286,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R Z3200 u58 58),(R Z6914 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z556 79),Z4616,Z7685,(R u79 Z556 79)⟩,⟨Z1512,(R (R Z5660 u96 96) u120 120),Z1512,Z1512⟩,⟨(R u113 Z2529 113),Z6534,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3373,(R Z7043 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4825 u72 72) u90 90),(R (R Z7845 u58 58) u110 110),(R Z722 u110 110)⟩,⟨(R Z1865 u104 104),(R Z5958 u68 68),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2733 113),(R Z6696 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3651,(R Z7171 u58 58),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4004 u72 72),Z7343,(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5027,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2084 42),Z6164,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3093 u58 58),(R Z6837 u68 68),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4432 u36 36),(R Z7611 u58 58),(R u40 Z366 40)⟩,⟨Z1392,(R Z5519 u90 90),Z1392,Z1392⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6346 u58 58),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),Z6971,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z604,(R Z4722 u120 120),Z7718,Z604⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5730 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6568 u58 58),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3467,Z7071,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4859 u36 36) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1905,(R Z6008 u68 68),Z1905,Z1905⟩,⟨(R Z2779 u22 22),(R Z6725 u68 68),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3733,(R Z7200 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4078 u96 96),(R Z7393 u110 110),(R (R Z165 u20 20) u36 36)⟩,⟨Z1245,(R (R Z5104 u90 90) u96 96),Z1245,Z1245⟩,⟨(R u42 Z2141 42),(R Z6210 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3114,(R (R Z6873 u58 58) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z450 65),(R Z4504 u120 120),Z7638,(R u65 Z450 65)⟩,⟨(R u84 Z1428 84),(R (R Z5545 u36 36) u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u48 Z2352 48),Z6444,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3261 127),Z6993,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4749 u72 72),(R Z7744 u110 110),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5780 u36 36) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6608,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3540,(R Z7117 u58 58),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z766 15),(R Z4881 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1930,Z6040,Z1930,Z1930⟩,⟨Z2870,(R Z6746 u68 68),Z2870,Z2870⟩,⟨Z3795,(R Z7235 u82 82),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R Z7263 u82 82),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4969 u36 36) u90 90),Z935,Z935⟩,⟨(R (R Z1972 u104 104) u110 110),Z6094,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z3013 u90 90),(R Z6783 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z244,Z4168,(R Z7449 u110 110),Z244⟩,⟨Z1294,(R Z5162 u120 120),Z1294,Z1294⟩,⟨Z2218,Z6258,Z2218,Z2218⟩,⟨(R u127 Z3162 127),(R Z6900 u58 58),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4572 u36 36),Z7665,(R u15 Z519 15)⟩,⟨Z1494,(R Z5606 u96 96),Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z6496,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3322,(R Z7030 u58 58),Z3322,Z3322⟩⟩,⟨⟨Z695,(R (R Z4811 u72 72) u87 87),Z7794,Z695⟩,⟨Z1800,Z5831,Z1800,Z1800⟩,⟨(R u84 Z2689 84),(R Z6672 u58 58),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3618,Z7158,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3939,(R Z7290 u82 82),(R u1 Z40 1)⟩,⟨(R u86 Z1057 86),(R Z5004 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z6134,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z3050 127),(R Z6824 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4380 u90 90) u96 96),(R Z7584 u110 110),(R u86 Z293 86)⟩,⟨Z1357,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1357,Z1357⟩,⟨(R u48 (R u42 Z2254 42) 48),Z6298,(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,⟨Z3210,Z6921,Z3210,Z3210⟩⟩,⟨⟨Z567,(R Z4638 u120 120),Z7692,Z567⟩,⟨(R Z1521 u22 22),(R Z5677 u120 120),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2534 113),Z6546,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R (R Z7049 u82 82) u110 110),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z728 15),(R Z4836 u72 72),(R Z7849 u110 110),(R u15 Z728 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5968 u68 68),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2744 113),Z6704,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3668,(R Z7178 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4012 u36 36) u72 72),Z7350,(R u1 Z102 1)⟩,⟨Z1142,Z5035,Z1142,Z1142⟩,⟨Z2109,(R Z6172 u82 82),Z2109,Z2109⟩,⟨(R Z3097 u58 58),(R Z6843 u68 68),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u1 Z415 1),Z4468,Z7624,(R u1 Z415 1)⟩,⟨Z1397,(R Z5523 u90 90),Z1397,Z1397⟩,⟨(R Z2317 u47 47),Z6412,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3249 127),Z6977,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z613 u68 68),Z4730,(R Z7722 u58 58),(R Z613 u68 68)⟩,⟨(R Z1628 u24 24),(R (R Z5750 u96 96) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2573 113),Z6580,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R Z7103 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1913,(R (R Z6016 u68 68) u110 110),Z1913,Z1913⟩,⟨Z2796,(R Z6729 u68 68),Z2796,Z2796⟩,⟨Z3758,(R Z7217 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4088,Z7412,(R u1 Z195 1)⟩,⟨Z1259,(R (R Z5112 u90 90) u120 120),Z1259,Z1259⟩,⟨(R u42 Z2149 42),(R (R Z6218 u82 82) u110 110),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3119,(R (R Z6879 u68 68) u110 110),Z3119,Z3119⟩⟩,⟨⟨Z471,(R (R Z4516 u36 36) u96 96),(R Z7642 u58 58),Z471⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5554 u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2358,Z6452,Z2358,Z2358⟩,⟨(R u63 Z3266 63),Z6998,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4756 u72 72),(R Z7755 u110 110),(R u79 Z657 79)⟩,⟨Z1750,(R Z5788 u36 36),Z1750,Z1750⟩,⟨(R u113 Z2635 113),(R Z6616 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3555,Z7123,Z3555,Z3555⟩⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R Z4893 u72 72),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1934,Z6054,Z1934,Z1934⟩,⟨(R u49 Z2927 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3811,(R Z7239 u82 82),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7245 u82 82),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1939 40),Z6068,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2946 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4112 u120 120),Z7429,(R u1 Z212 1)⟩,⟨Z1277,Z5136,Z1277,Z1277⟩,⟨(R (R u42 Z2161 42) u58 58),(R Z6228 u82 82),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨Z3124,(R Z6884 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z480,(R Z4532 u96 96),(R Z7648 u110 110),Z480⟩,⟨Z1464,(R Z5565 u90 90),Z1464,Z1464⟩,⟨(R u48 Z2363 48),Z6462,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3271 63),Z7007,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,(R Z4762 u72 72),Z7761,Z676⟩,⟨(R Z1760 u106 106),Z5795,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2658,(R Z6626 u58 58),Z2658,Z2658⟩,⟨Z3572,Z7129,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R (R Z7279 u82 82) u110 110),(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R Z4977 u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1977,(R Z6104 u82 82),Z1977,Z1977⟩,⟨Z3018,(R Z6812 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z268 u22 22),Z4188,(R (R Z7485 u58 58) u110 110),(R Z268 u22 22)⟩,⟨Z1305,(R Z5184 u120 120),Z1305,Z1305⟩,⟨Z2237,Z6272,Z2237,Z2237⟩,⟨Z3175,(R Z6906 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z539 79),(R Z4588 u36 36),(R Z7678 u110 110),(R u79 Z539 79)⟩,⟨Z1500,Z5630,Z1500,Z1500⟩,⟨(R u49 Z2517 49),Z6514,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3328,(R Z7035 u58 58),Z3328,Z3328⟩⟩,⟨⟨Z708,(R (R (R Z4816 u36 36) u72 72) u90 90),(R (R Z7814 u58 58) u110 110),Z708⟩,⟨Z1814,(R Z5860 u120 120),Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6682,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3635,Z7164,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3980 u72 72),Z7321,(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5011 u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z2040 40),Z6150,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3062 127),(R Z6829 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4411 u90 90) u120 120),Z7592,(R u15 Z317 15)⟩,⟨Z1369,(R (R Z5500 u87 87) u120 120),Z1369,Z1369⟩,⟨Z2277,Z6330,Z2277,Z2277⟩,⟨Z3225,Z6960,Z3225,Z3225⟩⟩,⟨⟨Z588,Z4686,(R Z7701 u110 110),Z588⟩,⟨Z1536,(R (R Z5715 u36 36) u96 96),Z1536,Z1536⟩,⟨Z2541,(R Z6556 u110 110),Z2541,Z2541⟩,⟨Z3437,Z7056,Z3437,Z3437⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4850 u72 72) u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1887,(R Z5990 u68 68),Z1887,Z1887⟩,⟨Z2764,(R Z6713 u68 68),Z2764,Z2764⟩,⟨Z3708,(R Z7186 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4028 u72 72),Z7360,(R u65 Z129 65)⟩,⟨Z1155,Z5050,Z1155,Z1155⟩,⟨(R Z2131 u106 106),(R Z6190 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3107,(R (R Z6855 u58 58) u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z434 65),Z4482,Z7630,(R u65 Z434 65)⟩,⟨Z1406,(R (R Z5536 u90 90) u96 96),Z1406,Z1406⟩,⟨(R Z2343 u110 110),Z6428,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3254 127),Z6982,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z618,(R (R Z4740 u72 72) u96 96),(R Z7727 u110 110),Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5759 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6590,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,Z7108,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z759 15),(R Z4871 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1923,(R (R Z6026 u58 58) u68 68),Z1923,Z1923⟩,⟨Z2806,(R Z6736 u68 68),Z2806,Z2806⟩,⟨Z3764,(R (R Z7226 u58 58) u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R Z7252 u82 82),(R u1 Z11 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4918 u120 120),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨(R u113 Z2955 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4140,Z7439,(R u65 Z226 65)⟩,⟨(R Z1285 u90 90),(R (R Z5145 u96 96) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2203,Z6242,Z2203,Z2203⟩,⟨(R u63 Z3138 63),Z6890,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4546 u96 96),Z7655,(R Z507 u106 106)⟩,⟨Z1471,(R Z5580 u90 90),Z1471,Z1471⟩,⟨(R u42 Z2367 42),(R Z6480 u110 110),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3291 127),(R Z7015 u58 58),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z688,(R Z4767 u72 72),(R (R Z7765 u58 58) u110 110),Z688⟩,⟨Z1765,Z5810,Z1765,Z1765⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6658 u110 110),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3591,Z7134,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R (R Z7283 u82 82) u110 110),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4988 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2019,Z6112,Z2019,Z2019⟩,⟨(R u63 Z3025 63),(R Z6816 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4370 u90 90),Z7569,(R Z273 u22 22)⟩,⟨(R Z1314 u58 58),(R (R Z5419 u87 87) u90 90),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2242,(R Z6280 u110 110),Z2242,Z2242⟩,⟨Z3197,(R Z6911 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),(R Z4610 u120 120),(R Z7682 u110 110),(R u79 Z550 79)⟩,⟨Z1506,(R (R Z5653 u36 36) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2526 113),Z6524,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3357,(R Z7040 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4821 u72 72) u90 90),(R Z7841 u58 58),(R Z719 u110 110)⟩,⟨Z1847,Z5942,Z1847,Z1847⟩,⟨(R u113 Z2727 113),(R Z6690 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3644,(R Z7168 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z3995 u72 72) u90 90),(R Z7331 u58 58),(R (R Z87 u68 68) u82 82)⟩,⟨(R u86 Z1112 86),(R Z5019 u36 36),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z6158,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3079,(R Z6834 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4426 u96 96),Z7603,(R (R Z349 u72 72) u87 87)⟩,⟨Z1388,(R (R Z5510 u90 90) u96 96),Z1388,Z1388⟩,⟨(R (R Z2290 u106 106) u112 112),Z6340,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3229 u110 110),Z6968,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z595,(R Z4700 u120 120),Z7707,Z595⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5723 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z6564,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7066,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1899,(R Z5998 u68 68),Z1899,Z1899⟩,⟨(R Z2776 u22 22),(R Z6720 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3718,(R Z7193 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4044 u72 72),(R Z7369 u58 58),(R Z162 u20 20)⟩,⟨Z1239,(R (R Z5099 u87 87) u120 120),Z1239,Z1239⟩,⟨(R u42 Z2137 42),(R Z6200 u82 82),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3111,(R Z6869 u68 68),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z446 65),Z4494,Z7634,(R u65 Z446 65)⟩,⟨(R Z1415 u20 20),(R (R Z5541 u90 90) u96 96),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u48 (R u42 Z2349 42) 48),(R Z6436 u110 110),(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨(R u127 Z3258 127),Z6989,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4745 u72 72),(R Z7731 u58 58),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5766 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6598 u58 58),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,(R Z7114 u110 110),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z763 15),(R Z4877 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1927 40),(R Z6034 u82 82),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2849 127),(R Z6743 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3774,(R Z7232 u82 82),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R (R Z7256 u58 58) u82 82),(R u65 Z20 65)⟩,⟨(R Z889 u22 22),(R Z4966 u90 90),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1960,(R Z6088 u110 110),Z1960,Z1960⟩,⟨Z2992,(R Z6767 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z237 65),Z4154,Z7444,(R u65 Z237 65)⟩,⟨Z1290,(R (R Z5154 u36 36) u120 120),Z1290,Z1290⟩,⟨(R Z2212 u47 47),Z6250,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3152 127),(R Z6897 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4556 u36 36),Z7662,(R (R Z511 u90 90) u106 106)⟩,⟨Z1483,(R Z5599 u96 96),Z1483,Z1483⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6488,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3319,(R Z7027 u110 110),Z3319,Z3319⟩⟩,⟨⟨Z692,(R (R (R Z4803 u36 36) u72 72) u87 87),(R Z7790 u58 58),Z692⟩,⟨Z1797,(R Z5825 u120 120),Z1797,Z1797⟩,⟨(R u84 Z2683 84),Z6666,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3614,(R Z7144 u58 58),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3903,(R (R Z7287 u82 82) u110 110),(R u1 Z37 1)⟩,⟨Z1038,Z5001,Z1038,Z1038⟩,⟨(R Z2027 u104 104),Z6128,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6820 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4376 u90 90),(R Z7577 u58 58),(R u86 Z290 86)⟩,⟨Z1350,(R (R Z5451 u87 87) u120 120),Z1350,Z1350⟩,⟨(R u48 Z2248 48),Z6288,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3201,(R Z6915 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z557 79),Z4620,(R Z7686 u58 58),(R u79 Z557 79)⟩,⟨Z1513,(R (R Z5669 u36 36) u120 120),Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z6536,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z7044 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z4827 u72 72) u96 96),Z7846,(R Z723 u110 110)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5962 u68 68) u82 82),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2738 113),(R (R Z6698 u58 58) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,(R Z7172 u58 58),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4006 u72 72) u96 96),Z7345,(R u1 Z91 1)⟩,⟨(R u86 Z1122 86),Z5030,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u42 Z2086 42),(R Z6166 u58 58),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R Z3094 u58 58),(R (R Z6838 u58 58) u68 68),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u40 Z371 40),Z4440,Z7618,(R u40 Z371 40)⟩,⟨Z1393,(R Z5520 u90 90),Z1393,Z1393⟩,⟨Z2295,Z6404,Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z6972,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z607,(R Z4724 u120 120),(R Z7719 u110 110),Z607⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5731 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),Z6570,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,(R Z7081 u58 58),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4860 u36 36) u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1906,(R Z6010 u68 68),Z1906,Z1906⟩,⟨Z2787,(R Z6726 u68 68),Z2787,Z2787⟩,⟨Z3735,(R (R Z7201 u58 58) u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4080 u96 96),(R (R Z7394 u58 58) u110 110),(R (R Z166 u20 20) u36 36)⟩,⟨Z1247,(R (R Z5105 u36 36) u90 90),Z1247,Z1247⟩,⟨(R u42 Z2143 42),(R Z6212 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3116,(R (R Z6874 u68 68) u110 110),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z452 65),Z4506,(R Z7639 u110 110),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),(R (R (R Z5548 u36 36) u90 90) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u42 Z2353 42),(R Z6446 u58 58),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3263 127),Z6995,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4750 u72 72),Z7746,(R u79 Z647 79)⟩,⟨Z1712,(R Z5782 u36 36),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6610,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,Z7118,Z3542,Z3542⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4882 u72 72),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1931,Z6042,Z1931,Z1931⟩,⟨(R u40 Z2871 40),(R (R Z6747 u58 58) u68 68),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3799,(R Z7236 u82 82),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R (R Z7264 u58 58) u82 82),(R u65 Z24 65)⟩,⟨Z936,(R Z4970 u90 90),Z936,Z936⟩,⟨(R Z1973 u104 104),Z6096,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6792 u58 58) u68 68),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z247,Z4170,Z7450,Z247⟩,⟨Z1296,Z5164,Z1296,Z1296⟩,⟨Z2219,Z6260,Z2219,Z2219⟩,⟨(R u127 Z3163 127),(R Z6901 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4578 u36 36) u120 120),Z7673,(R u15 Z524 15)⟩,⟨Z1495,(R Z5607 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2512 49),Z6498,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3324,(R Z7031 u110 110),Z3324,Z3324⟩⟩,⟨⟨Z696,(R (R Z4812 u72 72) u87 87),(R Z7795 u58 58),Z696⟩,⟨Z1808,(R Z5835 u120 120),Z1808,Z1808⟩,⟨(R u84 Z2693 84),(R Z6674 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3619,(R Z7159 u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3963 u120 120),(R (R Z7291 u58 58) u82 82),(R u1 Z41 1)⟩,⟨(R u86 Z1058 86),(R Z5006 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z2033 40),Z6136,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3051 127),(R (R Z6825 u68 68) u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4384 u36 36) u90 90),Z7585,(R Z295 u72 72)⟩,⟨Z1361,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1361,Z1361⟩,⟨(R u48 (R u42 Z2255 42) 48),Z6302,(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨Z3214,Z6922,Z3214,Z3214⟩⟩,⟨⟨Z579,(R Z4640 u120 120),(R Z7693 u110 110),Z579⟩,⟨(R Z1524 u22 22),Z5679,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2536 113),Z6548,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R Z7050 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4838 u72 72) u96 96),(R (R Z7850 u58 58) u110 110),(R u15 Z731 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5970 u68 68),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2745 113),(R Z6705 u58 58),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,(R Z7179 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4014 u72 72),Z7351,(R u1 Z104 1)⟩,⟨(R Z1150 u24 24),(R Z5044 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2121,(R Z6174 u82 82),Z2121,Z2121⟩,⟨Z3099,(R (R Z6844 u68 68) u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z420 1),(R Z4472 u96 96),(R Z7626 u58 58),(R u1 Z420 1)⟩,⟨Z1398,(R (R Z5529 u90 90) u120 120),Z1398,Z1398⟩,⟨(R Z2318 u47 47),Z6414,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3250 127),(R Z6978 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z614,(R Z4733 u72 72),(R Z7723 u110 110),Z614⟩,⟨Z1629,(R (R Z5751 u96 96) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2575 113),Z6582,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,Z7104,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4866 u36 36) u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1918,(R Z6018 u68 68),Z1918,Z1918⟩,⟨(R u86 Z2797 86),(R (R Z6730 u58 58) u68 68),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3759,(R Z7222 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4092,Z7418,(R u1 Z199 1)⟩,⟨Z1260,(R Z5114 u90 90),Z1260,Z1260⟩,⟨(R u42 Z2151 42),(R (R Z6220 u82 82) u110 110),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3120,(R (R (R Z6880 u58 58) u68 68) u110 110),Z3120,Z3120⟩⟩,⟨⟨(R u42 Z472 42),(R Z4518 u96 96),Z7643,(R u42 Z472 42)⟩,⟨Z1447,(R (R Z5556 u90 90) u120 120),Z1447,Z1447⟩,⟨(R u48 (R u42 Z2359 42) 48),Z6454,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6999,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4757 u72 72) u96 96),Z7757,(R u79 Z658 79)⟩,⟨Z1751,Z5790,Z1751,Z1751⟩,⟨(R u113 Z2636 113),Z6618,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3557,(R Z7124 u110 110),Z3557,Z3557⟩⟩,⟨⟨Z811,(R Z4897 u72 72),Z811,Z811⟩,⟨(R u40 Z1935 40),Z6056,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2930 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3813,(R Z7240 u82 82),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R Z7246 u82 82),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4911 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1940 40),Z6070,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2947 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4114,Z7431,(R u1 Z213 1)⟩,⟨Z1280,Z5137,Z1280,Z1280⟩,⟨(R (R u42 Z2162 42) u58 58),(R (R Z6230 u58 58) u82 82),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u63 Z3127 63),Z6885,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z486,(R Z4536 u96 96),Z7649,Z486⟩,⟨Z1465,(R Z5572 u90 90),Z1465,Z1465⟩,⟨(R u48 Z2364 48),Z6470,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7008 u58 58),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z679,(R Z4763 u72 72),(R Z7762 u58 58),Z679⟩,⟨Z1761,(R Z5804 u120 120),Z1761,Z1761⟩,⟨(R Z2669 u20 20),(R Z6628 u58 58),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3575,Z7131,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7280 u82 82),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4980 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1978 40),Z6106,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3019 63),(R Z6813 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4328 u87 87) u96 96),(R Z7487 u58 58),(R Z270 u22 22)⟩,⟨(R Z1311 u58 58),Z5186,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2238,Z6274,Z2238,Z2238⟩,⟨Z3177,(R Z6907 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),Z4592,Z7679,(R u79 Z543 79)⟩,⟨Z1501,Z5641,Z1501,Z1501⟩,⟨(R u49 Z2518 49),(R Z6518 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,(R Z7036 u58 58),Z3351,Z3351⟩⟩,⟨⟨Z709,(R (R Z4817 u72 72) u90 90),Z7835,Z709⟩,⟨Z1815,(R Z5867 u120 120),Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6684,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,Z7165,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3990 u72 72) u87 87),Z7322,(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5012 u36 36),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6152,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3063 127),(R Z6830 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4418 u90 90),(R Z7593 u110 110),(R u15 Z320 15)⟩,⟨Z1370,(R (R Z5506 u87 87) u120 120),Z1370,Z1370⟩,⟨Z2278,(R Z6334 u110 110),Z2278,Z2278⟩,⟨(R Z3226 u110 110),Z6965,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z589,Z4688,Z7702,Z589⟩,⟨(R u86 Z1546 86),(R (R Z5716 u36 36) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2542 49),Z6558,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3452,Z7057,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4851 u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,(R Z5992 u68 68),Z1892,Z1892⟩,⟨Z2767,(R (R Z6714 u68 68) u82 82),Z2767,Z2767⟩,⟨Z3710,(R (R Z7187 u58 58) u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4030 u72 72),(R Z7361 u58 58),(R u65 Z130 65)⟩,⟨Z1235,(R Z5054 u120 120),Z1235,Z1235⟩,⟨(R Z2133 u106 106),(R Z6194 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3108,(R Z6858 u68 68),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z437 65),Z4484,(R Z7631 u58 58),(R u65 Z437 65)⟩,⟨Z1407,(R (R Z5537 u90 90) u96 96),Z1407,Z1407⟩,⟨(R Z2344 u110 110),Z6430,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3255 127),Z6986,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4741 u36 36) u72 72),(R Z7728 u110 110),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5760 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6592,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,Z7110,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4873 u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1924,(R (R Z6028 u58 58) u68 68),Z1924,Z1924⟩,⟨(R u63 Z2815 63),(R Z6737 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3765,(R Z7227 u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R (R Z7253 u82 82) u110 110),(R u1 Z16 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4920,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1944,Z6082,Z1944,Z1944⟩,⟨(R u113 Z2956 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4142,(R Z7440 u110 110),(R u65 Z227 65)⟩,⟨(R Z1286 u90 90),(R Z5147 u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2204,Z6244,Z2204,Z2204⟩,⟨(R u63 Z3139 63),Z6891,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4548 u96 96),Z7657,(R (R Z508 u90 90) u106 106)⟩,⟨Z1478,(R (R Z5584 u90 90) u120 120),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6482,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7023 u110 110),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z689,(R (R (R Z4799 u72 72) u87 87) u90 90),Z7766,Z689⟩,⟨(R Z1788 u36 36),(R Z5814 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6660 u110 110),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3601,Z7135,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7284 u82 82),(R u65 Z34 65)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4989,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2022,Z6118,Z2022,Z2022⟩,⟨(R u63 Z3030 63),(R (R Z6817 u58 58) u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4371 u90 90),Z7572,(R u86 Z281 86)⟩,⟨Z1341,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1341,Z1341⟩,⟨(R u48 (R u42 Z2243 42) 48),Z6282,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨(R Z3198 u58 58),(R Z6912 u82 82),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4612 u120 120),(R Z7683 u110 110),(R u79 Z551 79)⟩,⟨Z1507,(R Z5654 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2527 113),Z6528,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3359,(R Z7041 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R Z720 u110 110),(R (R (R Z4823 u72 72) u90 90) u120 120),(R Z7842 u58 58),(R Z720 u110 110)⟩,⟨Z1852,(R Z5954 u68 68),Z1852,Z1852⟩,⟨(R u113 Z2731 113),(R Z6692 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3645,(R (R Z7169 u58 58) u110 110),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z3998 u72 72),Z7338,Z88⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5023,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6160,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3091,(R (R Z6835 u68 68) u110 110),Z3091,Z3091⟩⟩,⟨⟨(R u40 Z357 40),(R Z4428 u96 96),(R Z7604 u58 58),(R u40 Z357 40)⟩,⟨Z1389,(R (R Z5511 u36 36) u90 90),Z1389,Z1389⟩,⟨(R (R Z2291 u106 106) u112 112),Z6342,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u63 Z3233 63),Z6969,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z601,Z4702,(R Z7708 u110 110),Z601⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5724 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6565 u58 58),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3463,(R Z7067 u58 58),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4857 u72 72) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1900,(R Z6000 u68 68),Z1900,Z1900⟩,⟨(R Z2777 u22 22),(R Z6721 u68 68),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3719,(R (R Z7198 u82 82) u110 110),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4046 u72 72),Z7390,(R Z163 u36 36)⟩,⟨Z1241,(R Z5102 u90 90),Z1241,Z1241⟩,⟨(R u42 Z2138 42),(R Z6202 u82 82),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3112,(R Z6871 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z447 65),Z4496,Z7635,(R u65 Z447 65)⟩,⟨(R Z1418 u20 20),(R (R Z5542 u36 36) u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u48 Z2350 48),Z6438,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3259 127),Z6990,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4746 u72 72),Z7736,(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5776 u36 36) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6600 u58 58),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3536,Z7115,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z764 15),(R Z4878 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1928 40),(R Z6036 u82 82),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6744 u68 68) u110 110),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3793,(R Z7233 u82 82),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R Z7260 u82 82),(R u65 Z21 65)⟩,⟨Z917,(R Z4967 u90 90),Z917,Z917⟩,⟨Z1969,Z6090,Z1969,Z1969⟩,⟨Z3002,(R Z6781 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),Z4156,Z7445,(R u65 Z238 65)⟩,⟨Z1291,(R Z5156 u36 36),Z1291,Z1291⟩,⟨(R Z2214 u47 47),Z6254,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3153 127),Z6898,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4560 u36 36),(R Z7663 u110 110),Z512⟩,⟨Z1490,(R Z5600 u96 96),Z1490,Z1490⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6490 u58 58),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3320,Z7028,Z3320,Z3320⟩⟩,⟨⟨Z693,(R (R Z4804 u72 72) u87 87),(R Z7792 u110 110),Z693⟩,⟨Z1798,Z5826,Z1798,Z1798⟩,⟨Z2687,Z6668,Z2687,Z2687⟩,⟨Z3615,Z7150,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3931 u96 96),(R (R Z7288 u82 82) u110 110),(R u1 Z38 1)⟩,⟨(R Z1046 u22 22),(R (R Z5002 u36 36) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),Z6130,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),(R Z6821 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z291,(R (R Z4378 u90 90) u96 96),Z7578,Z291⟩,⟨Z1355,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1355,Z1355⟩,⟨(R u48 Z2249 48),(R Z6290 u58 58),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3203 u58 58),(R (R Z6916 u58 58) u82 82),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z562,Z4628,(R Z7687 u58 58),Z562⟩,⟨Z1516,(R Z5671 u36 36),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6538,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7047 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4828 u36 36) u72 72),(R Z7847 u58 58),(R u15 Z726 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5964 u68 68) u82 82),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2739 113),(R (R Z6700 u58 58) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3663,(R Z7176 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4008 u72 72) u96 96),Z7348,(R u1 Z92 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5033 u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2089 42),(R Z6168 u58 58),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z3095 u58 58),(R Z6840 u68 68),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z406,(R Z4458 u120 120),(R Z7622 u58 58),Z406⟩,⟨Z1394,(R (R Z5521 u90 90) u96 96),Z1394,Z1394⟩,⟨Z2300,Z6408,Z2300,Z2300⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6974,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z610,(R Z4726 u120 120),Z7720,Z610⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5741 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6572,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,Z7097,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4862 u36 36) u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1907,(R Z6012 u68 68),Z1907,Z1907⟩,⟨(R u86 Z2788 86),(R (R Z6727 u68 68) u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3739,(R Z7215 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4084 u36 36),(R Z7396 u58 58),(R (R Z167 u20 20) u36 36)⟩,⟨Z1248,(R Z5106 u90 90),Z1248,Z1248⟩,⟨(R u42 Z2145 42),(R Z6214 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3117,(R (R Z6877 u58 58) u68 68),Z3117,Z3117⟩⟩,⟨⟨Z455,Z4512,Z7640,Z455⟩,⟨Z1430,(R (R Z5550 u36 36) u90 90),Z1430,Z1430⟩,⟨(R u42 Z2354 42),(R Z6448 u58 58),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3264,Z6996,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4753 u72 72) u87 87),(R Z7747 u58 58),(R u79 Z648 79)⟩,⟨(R u42 Z1730 42),(R (R Z5786 u36 36) u120 120),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u113 Z2633 113),Z6612,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,Z7119,Z3543,Z3543⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4891 u72 72) u120 120),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1932,Z6050,Z1932,Z1932⟩,⟨(R Z2881 u24 24),(R (R Z6748 u68 68) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3800,(R (R Z7237 u58 58) u82 82),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R Z7267 u82 82),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z4973 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6098 u58 58),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6806 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z249,Z4172,(R Z7464 u110 110),Z249⟩,⟨Z1299,Z5167,Z1299,Z1299⟩,⟨Z2224,Z6262,Z2224,Z2224⟩,⟨(R u127 Z3164 127),(R Z6902 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4580 u36 36) u120 120),(R Z7674 u110 110),(R u15 Z525 15)⟩,⟨Z1496,(R (R Z5614 u36 36) u120 120),Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6500,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z7032 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z697,(R (R Z4813 u72 72) u90 90),(R Z7807 u58 58),Z697⟩,⟨Z1809,(R Z5836 u120 120),Z1809,Z1809⟩,⟨(R Z2694 u120 120),(R Z6676 u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3620,Z7161,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u72 72),(R (R Z7292 u58 58) u82 82),(R u1 Z42 1)⟩,⟨(R u86 Z1059 86),(R Z5007 u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u40 Z2034 40),Z6138,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3056 127),(R Z6826 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z300,(R Z4388 u90 90),Z7586,Z300⟩,⟨Z1363,(R (R Z5478 u87 87) u120 120),Z1363,Z1363⟩,⟨(R u42 Z2258 42),Z6310,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3216,(R Z6928 u110 110),Z3216,Z3216⟩⟩,⟨⟨Z580,Z4648,Z7694,Z580⟩,⟨(R Z1525 u22 22),(R Z5684 u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2537 113),Z6550,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z7051 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),(R Z4843 u72 72),(R (R Z7851 u58 58) u110 110),(R u15 Z732 15)⟩,⟨Z1871,(R Z5978 u68 68),Z1871,Z1871⟩,⟨Z2750,(R Z6706 u58 58),Z2750,Z2750⟩,⟨Z3690,(R Z7183 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4016 u72 72),(R Z7352 u58 58),(R u65 Z126 65)⟩,⟨(R Z1151 u24 24),Z5045,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2122,(R Z6176 u82 82),Z2122,Z2122⟩,⟨Z3100,(R Z6845 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z423 1),(R Z4476 u36 36),(R Z7627 u110 110),(R u1 Z423 1)⟩,⟨Z1400,(R Z5531 u90 90),Z1400,Z1400⟩,⟨(R Z2319 u47 47),Z6416,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3251 127),Z6979,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4737 u72 72) u90 90),Z7724,(R Z615 u68 68)⟩,⟨(R Z1630 u24 24),(R Z5752 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2593 u82 82),Z6584,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3496,Z7105,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4867 u36 36) u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1919,(R Z6020 u68 68),Z1919,Z1919⟩,⟨(R u86 Z2798 86),(R (R Z6731 u68 68) u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3760,(R (R Z7223 u82 82) u110 110),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4098,(R Z7422 u58 58),(R u1 Z200 1)⟩,⟨Z1261,(R Z5127 u96 96),Z1261,Z1261⟩,⟨(R u42 Z2154 42),(R Z6222 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3121,(R Z6881 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R u42 Z475 42),(R Z4520 u96 96),Z7644,(R u42 Z475 42)⟩,⟨Z1452,(R Z5558 u90 90),Z1452,Z1452⟩,⟨(R u48 (R u42 Z2360 42) 48),Z6456,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨(R u63 Z3268 63),(R Z7000 u58 58),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4758 u36 36) u72 72),(R Z7758 u58 58),(R u79 Z659 79)⟩,⟨Z1754,Z5791,Z1754,Z1754⟩,⟨Z2645,Z6620,Z2645,Z2645⟩,⟨Z3559,Z7125,Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4901 u72 72) u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1936 40),Z6062,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2932 49),(R (R Z6753 u68 68) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3816,(R Z7242 u82 82),Z3816,Z3816⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35008 ok35008)
