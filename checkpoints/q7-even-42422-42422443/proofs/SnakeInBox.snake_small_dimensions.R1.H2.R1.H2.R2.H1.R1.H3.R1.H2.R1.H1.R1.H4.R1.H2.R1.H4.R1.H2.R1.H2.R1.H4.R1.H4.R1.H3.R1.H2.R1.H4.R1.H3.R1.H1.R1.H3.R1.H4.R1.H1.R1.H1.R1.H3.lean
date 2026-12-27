import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s16145 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150593966940080570422) (lf 57349) (lf 57349)) (node (lf 64325255864371) (lf 15570878524) (lf 64325255864371) (lf 64325255864371)) (lf 136905372803301) (lf 3277173)) (node (node (lf 13758505101) (lf 945860934504169484) (lf 13758505101) (lf 13758505101)) (lf 67624059232299) (lf 16712114357) (lf 1135006073083625524)) (node (node (lf 14698111123) (lf 93467615658026) (lf 14698111123) (lf 14698111123)) (lf 13758972044) (lf 140754468946164) (lf 8855247882485865283600)) (node (node (lf 55528894308389) (lf 6789203550022498926628) (lf 55528894308389) (lf 55528894308389)) (lf 15101305037) (lf 3490079) (lf 8855446047466539712540))) (node (node (node (lf 1335435) (lf 1080976073640771648) (lf 1335435) (lf 1335435)) (lf 64324987297813) (lf 1639371844329750628) (lf 3539327)) (node (node (lf 13892706439) (lf 990896932388569124) (lf 13892706439) (lf 13892706439)) (lf 68723570860061) (lf 16577880247) (lf 1135009371618508858)) (node (node (lf 120956816408716) (lf 1114220) (lf 120956816408716) (lf 120956816408716)) (lf 7583948817) (lf 2056439) (lf 9150449830861283524624)) (node (node (lf 1035927981061849222) (lf 127554355560484) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1827035) (lf 3506479) (lf 1008911876090232872))) (node (node (node (lf 11208351879) (lf 1080983771027472474) (lf 11208351879) (lf 11208351879)) (lf 101717107957927) (lf 16040911023) (lf 819744752848519196)) (node (node (lf 945853788618670227) (lf 1098983324787834936) (lf 945853788618670227) (lf 945853788618670227)) (lf 96718788228421268288241696) (lf 136905641238713) (lf 1008926176385433690)) (node (node (lf 1269903) (lf 134149814779916) (lf 1269903) (lf 1269903)) (lf 135804116164807) (lf 8657838145) (lf 8855446040869469945872)) (node (node (lf 11409850508) (lf 7748542329347709157414) (lf 11409850508) (lf 11409850508)) (lf 1990885) (lf 3440961) (lf 6863008549512073887796))) (node (node (node (lf 11476885643) (lf 9298140915524447191126) (lf 11476885643) (lf 11476885643)) (lf 66524816023605) (lf 16846315699) (lf 131952334995496)) (node (node (lf 12416458889) (lf 127552745177100) (lf 12416458889) (lf 12416458889)) (lf 8486466157489704943750) (lf 16846315739) (lf 8855139796094808195088)) (node (node (lf 1319057) (lf 127555697311764) (lf 1319057) (lf 1319057)) (lf 9224371956933029675210) (lf 3318163) (lf 7084387479601361141788)) (node (node (lf 1466419) (lf 127555294691378) (lf 1466419) (lf 1466419)) (lf 7852564517) (lf 3318163) (lf 9150512901047276126260)))) (node (node (node (node (lf 155659) (lf 8265006138411358617658) (lf 155659) (lf 155659)) (node (lf 29140480991253) (lf 1900742) (lf 29140480991253) (lf 29140480991253)) (lf 136355080093924) (lf 3375481)) (node (node (lf 13758603405) (lf 105014366601236) (lf 13758603405) (lf 13758603405)) (lf 94905178124558541550665754) (lf 16443547829) (lf 981884785264377910)) (node (node (lf 8043618171440365453450) (lf 97865662562354) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 113813078204559) (lf 1056887) (lf 8264961079325340647440)) (node (node (lf 12148056197) (lf 828752495416639524) (lf 12148056197) (lf 12148056197)) (lf 139103322218653) (lf 3309861) (lf 819754091852234792))) (node (node (node (lf 2483134469) (lf 8265123235300205346880) (lf 2483134469) (lf 2483134469)) (lf 134702591025317) (lf 7584211047) (lf 810737552788455440)) (node (node (lf 9731956873) (lf 12819152934) (lf 9731956873) (lf 9731956873)) (lf 68723570810909) (lf 9150697582724241866934) (lf 1008911880586788928)) (node (node (lf 270351) (lf 134149546344556) (lf 270351) (lf 270351)) (lf 7584096273) (lf 2023615) (lf 1008918476381487120)) (node (node (lf 32438747488267) (lf 7453250308979743342630) (lf 32438747488267) (lf 32438747488267)) (lf 12987084341976450695200) (lf 3277107) (lf 131955086458920))) (node (node (node (lf 13356032135) (lf 1117015866581385312) (lf 13356032135) (lf 13356032135)) (lf 9076653869361651925158) (lf 17248952553) (lf 927831143905607708)) (node (node (lf 1243022086335799300) (lf 15570878559) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 1153027620231119008) (lf 1153058410315284664) (lf 1135030262339436640)) (node (node (lf 1826967) (lf 90163980304404) (lf 1826967) (lf 1826967)) (lf 1108007568553951382) (lf 17249050817) (lf 9298239956233342550032)) (node (node (lf 11142112669538808283150) (lf 15570616358) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1990887) (lf 3547567) (lf 7084387492795500675124))) (node (node (node (lf 1155085) (lf 9298167939321234718810) (lf 1155085) (lf 1155085)) (lf 12416639157) (lf 68727597867109) (lf 864786796906020910)) (node (node (lf 12349259912) (lf 97865662087188) (lf 12349259912) (lf 12349259912)) (lf 129206509478091) (lf 16846119099) (lf 112159850037264)) (node (node (lf 15101075617) (lf 15569747988) (lf 15101075617) (lf 15101075617)) (lf 9224371956382669815962) (lf 3408145) (lf 9297996768450533867548)) (node (node (lf 92487031319405306755432466) (lf 134152364916786) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 16443547813) (lf 3490145) (lf 9150593965840568942644)))) (node (node (node (node (lf 1204357) (lf 8043744288718243676218) (lf 1204357) (lf 1204357)) (lf 33538930286613) (lf 7315742795) (lf 3539321)) (node (node (lf 3154239495) (lf 778260) (lf 3154239495) (lf 3154239495)) (lf 1126004372998078618) (lf 7986896951) (lf 864793393975787578)) (node (node (lf 85835946946058649289785356) (lf 127555697967160) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1071978770998050958) (lf 1007711) (lf 8264979093723850162192)) (node (node (lf 30239724216359) (lf 9002839860469435924516) (lf 30239724216359) (lf 30239724216359)) (lf 139103053652125) (lf 3162411) (lf 1135006070465789992))) (node (node (node (lf 303109) (lf 9298276011418640646208) (lf 303109) (lf 303109)) (lf 134152566751396) (lf 7449731119) (lf 112161125957648)) (node (node (lf 3422724115) (lf 105015306321970) (lf 3422724115) (lf 3422724115)) (lf 516143) (lf 1693419988264583224) (lf 119860458971226)) (node (node (lf 778263) (lf 747674507984289804) (lf 778263) (lf 778263)) (lf 14430134419) (lf 2105473) (lf 8265069165716397735952)) (node (node (lf 12550791339) (lf 7453286337776762372134) (lf 12550791339) (lf 12550791339)) (lf 1153045214564941984) (lf 3424567) (lf 1080987063388209192))) (node (node (node (lf 2885787659) (lf 8265123242996786741326) (lf 2885787659) (lf 2885787659)) (lf 1515577) (lf 7718199347) (lf 1080953531236483100)) (node (node (lf 5838921751) (lf 1900735) (lf 5838921751) (lf 5838921751)) (lf 21744091140) (lf 2056315) (lf 6641530507245635469328)) (node (node (lf 4362346525) (lf 801731996492808212) (lf 4362346525) (lf 4362346525)) (lf 104576584825608357357895706) (lf 17248952545) (lf 864776894657396764)) (node (node (lf 8781505959233624260750) (lf 127554757820458) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1925283) (lf 3293509) (lf 8265006135112823734324))) (node (node (node (lf 1206980094371930116) (lf 9298276029010826690656) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 12953526453) (lf 16712114419) (lf 1080959579020197934)) (node (node (lf 3959660571) (lf 801730902752641060) (lf 3959660571) (lf 3959660571)) (lf 8634058124478226456770) (lf 68727329366077) (lf 1116971880478474256)) (node (node (lf 352291) (lf 134155988795412) (lf 352291) (lf 352291)) (lf 68725718605853) (lf 3277077) (lf 927853683893977116)) (node (node (lf 8929061901273753084066) (lf 1098979471933276216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 15638257863) (lf 3342691) (lf 918839889314185270)))) (node (node (node (node (lf 1204359) (lf 9298239979323086733370) (lf 1204359) (lf 1204359)) (lf 64325255864341) (lf 16040943787) (lf 3359103)) (node (node (lf 13892722831) (lf 105014366797860) (lf 13892722831) (lf 13892722831)) (lf 35738222026781) (lf 16712130791) (lf 981886984287633466)) (node (node (lf 121506840682637) (lf 134149546344508) (lf 121506840682637) (lf 121506840682637)) (lf 925775) (lf 2105595) (lf 7600923328666862616592)) (node (node (lf 127005338427527) (lf 13288898596) (lf 127005338427527) (lf 127005338427527)) (lf 778331) (lf 3326251) (lf 1116992771199516712))) (node (node (node (lf 9597689991) (lf 1135020369486250062) (lf 9597689991) (lf 9597689991)) (lf 93694038668630720082395158) (lf 16175194287) (lf 1134996725959720976)) (node (node (lf 14161207443) (lf 1098983324385181746) (lf 14161207443) (lf 14161207443)) (lf 1564847) (lf 136905775554745) (lf 1008919577168183374)) (node (node (lf 1319055) (lf 801717706734059532) (lf 1319055) (lf 1319055)) (lf 1802450) (lf 8658034785) (lf 8265105194513416765456)) (node (node (lf 1400997) (lf 9002812839971183280166) (lf 1400997) (lf 1400997)) (lf 942187) (lf 3359035) (lf 9297969756748374245422))) (node (node (node (lf 10403029131) (lf 9150666037728258162766) (lf 10403029131) (lf 10403029131)) (lf 35737953558569) (lf 16443662515) (lf 105564055535656)) (node (node (lf 1761431) (lf 16376127604) (lf 1761431) (lf 1761431)) (lf 1035945575865442498) (lf 16980599027) (lf 918820095554453520)) (node (node (lf 6510092321) (lf 127555294609428) (lf 6510092321) (lf 6510092321)) (lf 138003542139083) (lf 3187075) (lf 918833290499489820)) (node (node (lf 1581201) (lf 828760191998033970) (lf 1581201) (lf 1581201)) (lf 7852630117) (lf 3391835) (lf 1080976072835465268))) (node (node (node (lf 13758472331) (lf 105012755857420) (lf 13758472331) (lf 13758472331)) (lf 1116998273120780468) (lf 16443662517) (lf 864790095440904244)) (node (node (lf 10537361547) (lf 1098968478159634468) (lf 10537361547) (lf 10537361547)) (lf 8634058124478159274122) (lf 114852675792889672121417788) (lf 7084360451406527102992)) (node (node (lf 1400995) (lf 7453232293481722200100) (lf 1400995) (lf 1400995)) (lf 16980353243) (lf 3391773) (lf 1135019266753396764)) (node (node (lf 1482805) (lf 15570763832) (lf 1482805) (lf 1482805)) (lf 16577781959) (lf 3342701) (lf 1117004869988712502))))) (node (node (node (node (node (lf 90117) (lf 918839889582620730) (lf 90117) (lf 90117)) (node (lf 33538661834789) (lf 1900604) (lf 33538661834789) (lf 33538661834789)) (lf 1117024664621465828) (lf 3309941)) (node (node (lf 10537246853) (lf 12818939916) (lf 10537246853) (lf 10537246853)) (lf 32439015923739) (lf 16980549861) (lf 837769597188259894)) (node (node (lf 12550627467) (lf 93467616051242) (lf 12550627467) (lf 12550627467)) (lf 120960038027404) (lf 140754468946140) (lf 9150395787665754980368)) (node (node (lf 10773348921001831055364) (lf 801730897652367396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 16980386013) (lf 3178789) (lf 9298167905236374257692))) (node (node (node (lf 7158066364012550996100) (lf 1117004870659801152) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 101716973740197) (lf 1639378441600868458) (lf 734172510832263184)) (node (node (lf 13892968591) (lf 105014367191076) (lf 13892968591) (lf 13892968591)) (lf 35738221977629) (lf 16577781975) (lf 112163072270400)) (node (node (lf 120957017759884) (lf 16375677044) (lf 120957017759884) (lf 120957017759884)) (lf 925793) (lf 2056431) (lf 9298023783451228373008)) (node (node (lf 31338833174565) (lf 1099005863434027044) (lf 31338833174565) (lf 31338833174565)) (lf 1827031) (lf 3522863) (lf 1116998268757737512))) (node (node (node (lf 13355835527) (lf 1117012568046501978) (lf 13355835527) (lf 13355835527)) (lf 135802102669491) (lf 16040714415) (lf 837759151358033948)) (node (node (lf 1243008891726479364) (lf 1564732) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 11806492703664705601568) (lf 141303956185273) (lf 1135026963804553306)) (node (node (lf 1564827) (lf 1098955282677858316) (lf 1564827) (lf 1564827)) (lf 118211661586583) (lf 17249050873) (lf 9150593946049359642640)) (node (node (lf 1433647) (lf 8117477210822571278374) (lf 1433647) (lf 1433647)) (lf 1876163) (lf 3473729) (lf 7084369478396991160372))) (node (node (node (lf 13624369291) (lf 8855446079352376918102) (lf 13624369291) (lf 13624369291)) (lf 66524279119913) (lf 16309182643) (lf 136350381572136)) (node (node (lf 101165808402568) (lf 76974941634572) (lf 101165808402568) (lf 101165808402568)) (lf 1663051) (lf 16846315707) (lf 9297861653864642740240)) (node (node (lf 1581217) (lf 1098979471933243412) (lf 1581217) (lf 1581217)) (lf 8191345281055680184474) (lf 3260685) (lf 8264979100320919928860)) (node (node (lf 32439284441139) (lf 97863783120946) (lf 32439284441139) (lf 32439284441139)) (lf 827429) (lf 3375457) (lf 8265123228703135580212)))) (node (node (node (node (lf 9518673074317735018500) (lf 8855301948771138011194) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 64324987412517) (lf 1900652) (lf 64324987412517) (lf 64324987412517)) (lf 136355549880550) (lf 3424633)) (node (node (lf 7526974222789667537028) (lf 105015306240020) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 138001260109995) (lf 9298276040563618513076) (lf 1008906383028650038)) (node (node (lf 1286173) (lf 1098976174741028914) (lf 1286173) (lf 1286173)) (lf 131405532717199) (lf 1056879) (lf 9150404794865009737744)) (node (node (lf 15369412773) (lf 101166076067876) (lf 15369412773) (lf 15369412773)) (lf 16980353229) (lf 3326245) (lf 837768490630152232))) (node (node (node (lf 106501) (lf 8855446067257749012544) (lf 106501) (lf 106501)) (lf 101167217918116) (lf 7584211023) (lf 819744752043212816)) (node (node (lf 9731940489) (lf 860288695306485802) (lf 9731940489) (lf 9731940489)) (lf 532543) (lf 2039929) (lf 1080969474624847936)) (node (node (lf 778273) (lf 738667307118788620) (lf 778273) (lf 778273)) (lf 1728595) (lf 1958111) (lf 1080976070419546128)) (node (node (lf 58827831894059) (lf 8117333095634495160358) (lf 58827831894059) (lf 58827831894059)) (lf 140752589668572) (lf 3309875) (lf 136353133035560))) (node (node (node (lf 9731907719) (lf 1135030265090900064) (lf 9731907719) (lf 9731907719)) (lf 9076653869361651925142) (lf 140753663541480) (lf 963859940924637212)) (node (node (lf 1237015) (lf 13557555274) (lf 1237015) (lf 1237015)) (lf 1630403) (lf 1121531563521933496) (lf 1117024659922944112)) (node (node (lf 1564815) (lf 11006148628) (lf 1564815) (lf 1564815)) (lf 1108007568553853078) (lf 17249018097) (lf 9298275985030361579536)) (node (node (lf 11142328850567594852390) (lf 990883184735125542) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1892547) (lf 3178821) (lf 9150422829054728552500))) (node (node (node (lf 1206973497100812292) (lf 9150666044325327929434) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 136901614297269) (lf 68727597867061) (lf 112161864310830)) (node (node (lf 101165808402568) (lf 9127297044) (lf 101165808402568) (lf 101165808402568)) (lf 113813212455051) (lf 9298289549712696230074) (lf 927820693310341136)) (node (node (lf 1335331) (lf 134148203708436) (lf 1335331) (lf 1335331)) (lf 1810525) (lf 3457297) (lf 8265006121918684200988)) (node (node (lf 102816619602099) (lf 1099005864373551154) (lf 102816619602099) (lf 102816619602099)) (lf 134155989721252) (lf 3514795) (lf 9298167918430513791028)))) (node (node (node (node (lf 1335429) (lf 8265123232001670463546) (lf 1335429) (lf 1335429)) (lf 64325524332597) (lf 7315742763) (lf 3187075)) (node (node (lf 5301985295) (lf 134153237331988) (lf 5301985295) (lf 5301985295)) (lf 1126004372998013082) (lf 7986798647) (lf 878307492936286266)) (node (node (lf 85837127537679366701088780) (lf 1114172) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1071978770998018190) (lf 974959) (lf 8855274904083629555728)) (node (node (lf 56628540203047) (lf 11006345252) (lf 56628540203047) (lf 56628540203047)) (lf 9298167940976811278492) (lf 3244331) (lf 864791188308672552))) (node (node (node (lf 9463472261) (lf 981897982155374670) (lf 9463472261) (lf 9463472261)) (lf 134152768102564) (lf 16175194347) (lf 927831143100301328)) (node (node (lf 5570207763) (lf 945860937054306354) (lf 5570207763) (lf 5570207763)) (lf 1581247) (lf 1693423836756623416) (lf 123158993854560)) (node (node (lf 86441664369572614215221262) (lf 6567806579146423091212) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 8929206034056095482002) (lf 8658067577) (lf 8855364976076177129488)) (node (node (lf 12550758539) (lf 8117369124431514189862) (lf 12550758539) (lf 12550758539)) (lf 140752589668512) (lf 3473719) (lf 1117015860944044072))) (node (node (node (lf 5033271307) (lf 8855446074954330406990) (lf 5033271307) (lf 5033271307)) (lf 35737953558581) (lf 16577896691) (lf 1134996726765027356)) (node (node (lf 1237139) (lf 1900639) (lf 1237139) (lf 1237139)) (lf 127008023109831) (lf 8389615707) (lf 6715317483540607893520)) (node (node (lf 6509830173) (lf 990883183660941332) (lf 6509830173) (lf 6509830173)) (lf 121510733439179) (lf 17248952513) (lf 1134992876326158364)) (node (node (lf 1581231) (lf 1098971775351881770) (lf 1581231) (lf 1581231)) (lf 1990819) (lf 3342661) (lf 9150449850652492824628))) (node (node (node (lf 9731940491) (lf 12818907156) (lf 9731940491) (lf 9731940491)) (lf 136902151184565) (lf 136905641320629) (lf 1135002774548742190)) (node (node (lf 6107144219) (lf 90169080774692) (lf 6107144219) (lf 6107144219)) (lf 8043708269824413548682) (lf 68727329235005) (lf 1134986279256391696)) (node (node (lf 417827) (lf 6272640672762163413028) (lf 417827) (lf 417827)) (lf 68725987057693) (lf 3293461) (lf 981896879422521372)) (node (node (lf 8929043885775664726162) (lf 13289062456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15638257831) (lf 3178861) (lf 8265006136212335362102)))) (node (node (node (node (lf 1335431) (lf 9298276008120105762874) (lf 1335431) (lf 1335431)) (lf 33538661720085) (lf 16846250187) (lf 3383707)) (node (node (lf 11745222795) (lf 945860936114782244) (lf 11745222795) (lf 11745222795)) (lf 68723839311931) (lf 16712130775) (lf 1008908582051905594)) (node (node (lf 87971467575436) (lf 1622152) (lf 87971467575436) (lf 87971467575436)) (lf 647185) (lf 2105591) (lf 7896071233846752313360)) (node (node (lf 819750800901554310) (lf 127556637720612) (lf 819750800901554310) (lf 819750800901554310)) (lf 778327) (lf 3359023) (lf 864793387331960872))) (node (node (node (lf 10134560903) (lf 981902380201885782) (lf 10134560903) (lf 10134560903)) (lf 93696104730989123407855654) (lf 16040943823) (lf 89620666974236)) (node (node (lf 12013756563) (lf 12819300408) (lf 12013756563) (lf 12013756563)) (lf 1581121) (lf 136905775456441) (lf 1080977171206242382)) (node (node (lf 1564833) (lf 1044936278015410188) (lf 1564833) (lf 1564833)) (lf 1999058) (lf 8658034753) (lf 8265123208911926280208)) (node (node (lf 1400973) (lf 909818389160493094) (lf 1400973) (lf 1400973)) (lf 13060808272824844976162) (lf 3350935) (lf 8265006131814288850990))) (node (node (node (lf 11476770955) (lf 9298239990318203011150) (lf 11476770955) (lf 11476770955)) (lf 66524816023607) (lf 16577880275) (lf 13691543592)) (node (node (lf 14429642899) (lf 16375513183) (lf 14429642899) (lf 14429642899)) (lf 963883583311200390) (lf 16980599019) (lf 7600761199080276983824)) (node (node (lf 1319069) (lf 1098976173398310932) (lf 1319069) (lf 1319069)) (lf 121510733373595) (lf 3227907) (lf 8264952078723155656732)) (node (node (lf 1974465) (lf 1044936280565547058) (lf 1974465) (lf 1974465)) (lf 893029) (lf 3473755) (lf 1117004869854494772))) (node (node (node (lf 9731940485) (lf 860277698176778252) (lf 9731940485) (lf 9731940485)) (lf 1531963) (lf 16980582645) (lf 112162266964020)) (node (node (lf 12550643867) (lf 91268592402470) (lf 12550643867) (lf 12550643867)) (lf 121509793849485) (lf 139105067245789) (lf 918833289694183440)) (node (node (lf 1466531) (lf 8117315080136474017828) (lf 1466531) (lf 1466531)) (lf 14832853149) (lf 3490077) (lf 8855364982673246896156)) (node (node (lf 33538930286643) (lf 134152767569976) (lf 33538930286643) (lf 33538930286643)) (lf 16577781927) (lf 3285391) (lf 8043744286519220420662))))) (node (node (node (node (node (lf 155653) (lf 7600923351756606799930) (lf 155653) (lf 155653)) (node (lf 33538661834773) (lf 16375513148) (lf 33538661834773) (lf 33538661834773)) (lf 1117024664621465828) (lf 3342709)) (node (node (lf 112710479093893) (lf 105012756578316) (lf 112710479093893) (lf 112710479093893)) (lf 67623924949035) (lf 139104664461493) (lf 864791194952532022)) (node (node (lf 14698111115) (lf 1098971776694517802) (lf 14698111115) (lf 14698111115)) (lf 14765629580) (lf 139105000128732) (lf 9297969740255699828752)) (node (node (lf 88255274414891845003001860) (lf 1044932981091090468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15101304989) (lf 3227941) (lf 9298239962830412316700))) (node (node (node (lf 1089541) (lf 8265069192104676802624) (lf 1089541) (lf 1089541)) (lf 134702591025331) (lf 1639378441399517284) (lf 89619861667856)) (node (node (lf 1187857) (lf 1098983323445657636) (lf 1187857) (lf 1187857)) (lf 68723839311925) (lf 16577781943) (lf 927847087293972544)) (node (node (lf 270363) (lf 15570370668) (lf 270363) (lf 270363)) (lf 794641) (lf 2056383) (lf 927853683088670736)) (node (node (lf 162731479343142) (lf 6567806593440074252326) (lf 162731479343142) (lf 162731479343142)) (lf 1827023) (lf 3162419) (lf 1135012667535654952))) (node (node (node (lf 11208417415) (lf 1135026966556016730) (lf 11208417415) (lf 11208417415)) (lf 101717107859607) (lf 1974385) (lf 864780749122306076)) (node (node (lf 1243022085866012676) (lf 1622111) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 11806492703664705568800) (lf 1153058410315284712) (lf 1080987066810892384)) (node (node (lf 1237135) (lf 801730896981164052) (lf 1237135) (lf 1237135)) (lf 1108007568553951430) (lf 17249050865) (lf 9298167898639304491024)) (node (node (lf 25841409253391) (lf 909818391442309158) (lf 25841409253391) (lf 25841409253391)) (lf 1876131) (lf 3506497) (lf 8264961099116549947444))) (node (node (node (lf 13624500363) (lf 8855446081551400173658) (lf 13624500363) (lf 13624500363)) (lf 66524816023593) (lf 2007157) (lf 138549404860456)) (node (node (lf 10738647176) (lf 1098955284020101132) (lf 10738647176) (lf 10738647176)) (lf 1486246156383641610) (lf 16846250203) (lf 819734300642836496)) (node (node (lf 1843361) (lf 13288046612) (lf 1843361) (lf 1843361)) (lf 9224371956933029675162) (lf 3293453) (lf 8855274910680699322396)) (node (node (lf 63225878470707) (lf 1098976173398392882) (lf 63225878470707) (lf 63225878470707)) (lf 16443580645) (lf 3408225) (lf 9150566944242804670516)))) (node (node (node (node (lf 1106053) (lf 9150449853951027707962) (lf 1106053) (lf 1106053)) (node (lf 64324987412501) (lf 16376463476) (lf 64324987412501) (lf 64324987412501)) (lf 136355549880548) (lf 3449251)) (node (node (lf 3154255887) (lf 12818284564) (lf 3154255887) (lf 3154255887)) (lf 855786745484361882) (lf 8121147479) (lf 1080963977066709046)) (node (node (lf 33537050976269) (lf 101164197052472) (lf 33537050976269) (lf 33537050976269)) (lf 1071978770998051014) (lf 1056863) (lf 9297978747454954586128)) (node (node (lf 1026919682161262724) (lf 1044936279626022948) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14832738461) (lf 3424553) (lf 864790088797028392))) (node (node (node (lf 2483200005) (lf 9150593972437638709312) (lf 2483200005) (lf 2483200005)) (lf 1098979476296319140) (lf 7584210991) (lf 837759150552727568)) (node (node (lf 720655664502898824) (lf 12819185706) (lf 720655664502898824) (lf 720655664502898824)) (lf 516155) (lf 13872528070710259515448) (lf 1135012670153392192)) (node (node (lf 221199) (lf 765688905285664780) (lf 221199) (lf 221199)) (lf 14698602707) (lf 1958079) (lf 1135019265948090384)) (node (node (lf 10994736874783047434250) (lf 765703203366191142) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 123709958095008) (lf 3326259) (lf 1008919572671741992))) (node (node (node (lf 9731907717) (lf 1135039061183922288) (lf 9731907717) (lf 9731907717)) (lf 9076653869361651826838) (lf 7852679251) (lf 981874339434151964)) (node (node (lf 3691175955) (lf 14094426194) (lf 3691175955) (lf 3691175955)) (lf 1663171) (lf 1153058410315186360) (lf 1135039058432458864)) (node (node (lf 8191210140627507527822) (lf 127554354970644) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 9076798001593970114710) (lf 17249018081) (lf 810733698323644444)) (node (node (lf 11142328850567594819598) (lf 801734196187250730) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892515) (lf 3227973) (lf 9297996781644673400884))) (node (node (node (lf 1206980094371930122) (lf 9150666047623862812768) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 12953526455) (lf 13724918087124272316468) (lf 981880387217866798)) (node (node (lf 12349341832) (lf 15570370580) (lf 12349341832) (lf 12349341832)) (lf 129207314800843) (lf 2072701) (lf 1008885487810969616)) (node (node (lf 303139) (lf 884756) (lf 303139) (lf 303139)) (lf 68725987057755) (lf 3490065) (lf 9150449837458353291292)) (node (node (lf 133603213615283) (lf 12348522552) (lf 133603213615283) (lf 133603213615283)) (lf 16040927463) (lf 3162467) (lf 9150666023434607001652)))) (node (node (node (node (lf 1597573) (lf 8855446063959214129210) (lf 1597573) (lf 1597573)) (lf 31339638464533) (lf 7181262891) (lf 3391869)) (node (node (lf 9731956875) (lf 860280998322323492) (lf 9731956875) (lf 9731956875)) (lf 9224227823600260169882) (lf 7986667575) (lf 112162669617210)) (node (node (lf 85837127663781805736280076) (lf 15570370620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8781650092016033906830) (lf 974943) (lf 9297996761853464100880)) (node (node (lf 56628003266567) (lf 127554355167268) (lf 56628003266567) (lf 56628003266567)) (lf 1826911) (lf 3260715) (lf 112162400288808))) (node (node (node (lf 11074084997) (lf 1008919579919646798) (lf 11074084997) (lf 11074084997)) (lf 30239992635415) (lf 16175194343) (lf 1008895936393117712)) (node (node (lf 5570453523) (lf 12819251250) (lf 5570453523) (lf 5570453523)) (lf 1564859) (lf 1693423836756607032) (lf 131955086876784)) (node (node (lf 1319067) (lf 765688906493804556) (lf 1319067) (lf 1319067)) (lf 16443482323) (lf 8658067521) (lf 9150512881256066826256)) (node (node (lf 15772115115) (lf 1044932981225308198) (lf 15772115115) (lf 15772115115)) (lf 876645) (lf 3506487) (lf 1135030259721961512))) (node (node (node (lf 5033517067) (lf 9150593980134220103758) (lf 5033517067) (lf 5033517067)) (lf 31339772813353) (lf 16846332147) (lf 98966985670696)) (node (node (lf 1237127) (lf 1900767) (lf 1237127) (lf 1237127)) (lf 118211393151111) (lf 8255332411) (lf 6862891436130552741904)) (node (node (lf 4362346513) (lf 127554757672980) (lf 4362346513) (lf 4362346513)) (lf 138003542139091) (lf 17248821441) (lf 6862999529118679597084)) (node (node (lf 1433745) (lf 11409391658) (lf 1433745) (lf 1433745)) (lf 8929278100447367282850) (lf 3293515) (lf 9298023803242437673012))) (node (node (node (lf 10537246859) (lf 115461539823698) (lf 10537246859) (lf 10537246859)) (lf 16711622837) (lf 16980549875) (lf 819754099167117364)) (node (node (lf 6107389979) (lf 11006967844) (lf 6107389979) (lf 6107389979)) (lf 8634004080183119200394) (lf 68726792364093) (lf 8264925050528321617936)) (node (node (lf 1351843) (lf 6567788577942053109796) (lf 1351843) (lf 1351843)) (lf 15101305051) (lf 3326229) (lf 1008918477186793500)) (node (node (lf 8929061900174174208146) (lf 127556637884472) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 16040911047) (lf 3244397) (lf 9150449851752004452406)))) (node (node (node (node (lf 1597575) (lf 927853686309896256) (lf 1597575) (lf 1597575)) (lf 64325524299813) (lf 16846250155) (lf 3441023)) (node (node (lf 13892706443) (lf 12819136548) (lf 13892706443) (lf 13892706443)) (lf 33539064504349) (lf 16712130743) (lf 1080966176089964602)) (node (node (lf 990879889489084556) (lf 111059802095690) (lf 990879889489084556) (lf 990879889489084556)) (lf 7584096335) (lf 2105583) (lf 8265006115321614434320)) (node (node (lf 1035927981531652258) (lf 15570599972) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 778319) (lf 3440943) (lf 1135009369000722472))) (node (node (node (lf 11208302727) (lf 1008923977966157910) (lf 11208302727) (lf 11208302727)) (lf 93696104730989123407855638) (lf 16040943791) (lf 783715955829489692)) (node (node (lf 14161240211) (lf 127555697631288) (lf 14161240211) (lf 14161240211)) (lf 11806208975238779568160) (lf 141303956283625) (lf 1008923975214694486)) (node (node (lf 1826977) (lf 9395732492) (lf 1826977) (lf 1826977)) (lf 16376365266) (lf 8657969249) (lf 8855419019271705673744)) (node (node (lf 11476967565) (lf 127554489384998) (lf 11476967565) (lf 11476967565)) (lf 1892581) (lf 3375425) (lf 1008918478394753070))) (node (node (node (lf 13624254603) (lf 8265123247394833252438) (lf 13624254603) (lf 13624254603)) (lf 66524279136297) (lf 16577880243) (lf 119857706909736)) (node (node (lf 14429905047) (lf 134153237332076) (lf 14429905047) (lf 14429905047)) (lf 1035941177349128326) (lf 16980599003) (lf 8043483056850111528976)) (node (node (lf 12953329821) (lf 101159096746004) (lf 12953329821) (lf 12953329821)) (lf 138003407855819) (lf 3285391) (lf 9150395794262824747036)) (node (node (lf 1974417) (lf 9002839868166017318962) (lf 1974417) (lf 1974417)) (lf 7315693605) (lf 3490139) (lf 1135019268364009524))) (node (node (node (lf 10537279629) (lf 860288693293219852) (lf 10537279629) (lf 10537279629)) (lf 33539064487979) (lf 16712114405) (lf 1008905283517022260)) (node (node (lf 14698127515) (lf 127554490007590) (lf 14698127515) (lf 14698127515)) (lf 14765629642) (lf 141304224719069) (lf 7600869285471334072336)) (node (node (lf 1351717) (lf 747687705345048612) (lf 1351717) (lf 1351717)) (lf 139103053766861) (lf 3522845) (lf 8043744272225569259548)) (node (node (lf 31339638579237) (lf 127555697737784) (lf 31339638579237) (lf 31339638579237)) (lf 15503777959) (lf 3482023) (lf 8265123229802647207990))))) (node (node (node (node (node (lf 155655) (lf 8043645209526441345082) (lf 155655) (lf 155655)) (node (lf 64325524299827) (lf 134148204101692) (lf 64325524299827) (lf 64325524299827)) (lf 131957033582820) (lf 3252619)) (node (node (lf 13758472325) (lf 1098983321835044876) (lf 13758472325) (lf 13758472325)) (lf 67623924883483) (lf 16980549813) (lf 112162401181750)) (node (node (lf 14698373275) (lf 97865662169138) (lf 14698373275) (lf 14698373275)) (lf 131405532717255) (lf 140754468896988) (lf 7084369458605781860368)) (node (node (lf 10773348927598900822020) (lf 9002812838871671652388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 139103322218701) (lf 3260709) (lf 9298275991627431346204))) (node (node (node (lf 1409392645) (lf 8043744292016778559552) (lf 1409392645) (lf 1409392645)) (lf 134702322573477) (lf 1639378441600868452) (lf 783715955024183312)) (node (node (lf 1224996691971784716) (lf 801731999512805414) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 68723839311901) (lf 16577650871) (lf 981890282822516800)) (node (node (lf 270359) (lf 134155988959348) (lf 270359) (lf 270359)) (lf 925713) (lf 2023663) (lf 981896878617214992)) (node (node (lf 162731479343140) (lf 765703200144965670) (lf 162731479343140) (lf 162731479343140)) (lf 1843297) (lf 3227955) (lf 123158993305640))) (node (node (node (lf 13355901063) (lf 1080987069562355808) (lf 13355901063) (lf 13355901063)) (lf 7010591510958326464662) (lf 16175194345) (lf 112161126055964)) (node (node (lf 10182836931262867980292) (lf 1827014) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 17248559289) (lf 9445854497302812360888) (lf 1117015863829921888)) (node (node (lf 1564823) (lf 828752495148040212) (lf 1564823) (lf 1564823)) (lf 999917328870719638) (lf 17249050849) (lf 9150666003643397701648)) (node (node (lf 61026049810471) (lf 9002920926362240368678) (lf 61026049810471) (lf 61026049810471)) (lf 1925351) (lf 3522881) (lf 9297978767246163886132))) (node (node (node (lf 7453250302387237781643) (lf 9150593986731289870426) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106115288719541) (lf 68727597867123) (lf 837765199141748782)) (node (node (lf 12349341846) (lf 90169080578068) (lf 12349341846) (lf 12349341846)) (lf 120410416455883) (lf 16846250171) (lf 864770297587630096)) (node (node (lf 15100813457) (lf 491540) (lf 15100813457) (lf 15100813457)) (lf 9224371956933029609626) (lf 3326221) (lf 9150422815860589019164)) (node (node (lf 92487031301390908245950482) (lf 11946262578) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 15638241445) (lf 3440993) (lf 8855446060660679245876)))) (node (node (node (node (lf 1138821) (lf 9298023806540972556346) (lf 1138821) (lf 1138821)) (lf 33538930286629) (lf 1925227) (lf 3506553)) (node (node (lf 3154239499) (lf 1564692) (lf 3154239499) (lf 3154239499)) (lf 1126004372998078634) (lf 8121147447) (lf 1135007172595253302)) (node (node (lf 51131384569877) (lf 12349145144) (lf 51131384569877) (lf 51131384569877)) (lf 999912930287337614) (lf 1007735) (lf 7084387473004291375120)) (node (node (lf 1368103) (lf 828752498637864996) (lf 1368103) (lf 1368103)) (lf 16980353181) (lf 3457321) (lf 112162266054696))) (node (node (node (lf 172037) (lf 9298167925027583557696) (lf 172037) (lf 172037)) (lf 134152768102578) (lf 7449927727) (lf 864780748316999696)) (node (node (lf 1204243) (lf 1098983323848310826) (lf 1204243) (lf 1204243)) (lf 516151) (lf 13872528070710259515448) (lf 113263389204558)) (node (node (lf 188431) (lf 801717702841499660) (lf 188431) (lf 188431)) (lf 16309215443) (lf 9445859000902036996286) (lf 8043708236831480463376)) (node (node (lf 10994736881380117200906) (lf 801731997163995174) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1153045214564941984) (lf 3359031) (lf 1135020364117164072))) (node (node (node (lf 79174032212100) (lf 8043744299713359953998) (lf 79174032212100) (lf 79174032212100)) (lf 9076653868811560468630) (lf 7852679219) (lf 1008895937198424092)) (node (node (lf 3691175943) (lf 1098993770618060882) (lf 3691175943) (lf 3691175943)) (lf 1728707) (lf 1153058410180968632) (lf 702640709391581200)) (node (node (lf 2214830097) (lf 1098968476816801812) (lf 2214830097) (lf 2214830097)) (lf 104576584825608357357961242) (lf 17249018049) (lf 837755296490520604)) (node (node (lf 11745452199) (lf 828755793951522858) (lf 11745452199) (lf 11745452199)) (lf 1990891) (lf 3260741) (lf 918839889179967540))) (node (node (node (lf 1206980094170578948) (lf 9298240000213807661152) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 16711622839) (lf 13724936101522781798452) (lf 1008901984982138926)) (node (node (lf 1269787) (lf 134149546344468) (lf 1269787) (lf 1269787)) (lf 120410416439435) (lf 68727329366109) (lf 1080943082922639376)) (node (node (lf 319523) (lf 16375513108) (lf 319523) (lf 319523)) (lf 53332555816989) (lf 3178773) (lf 9298023790048298139676)) (node (node (lf 6863008549520194945170) (lf 127555697344568) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16577798375) (lf 3309923) (lf 9298276004821570879540)))) (node (node (node (node (lf 1138823) (lf 9298167921729048674362) (lf 1138823) (lf 1138823)) (lf 64325255864357) (lf 16040943819) (lf 3416479)) (node (node (lf 9731956871) (lf 860285396368900132) (lf 9731956871) (lf 9731956871)) (lf 35738222026805) (lf 16712130803) (lf 927843788759089210)) (node (node (lf 121506572230797) (lf 9127690300) (lf 121506572230797) (lf 121506572230797)) (lf 794703) (lf 115457138689183988937637950) (lf 918839886764048400)) (node (node (lf 56628540137479) (lf 1098968476816998436) (lf 56628540137479) (lf 56628540137479)) (lf 794719) (lf 3309867) (lf 1008906378532012072))) (node (node (node (lf 11074117765) (lf 1080977173957705806) (lf 11074117765) (lf 11074117765)) (lf 65424633258023) (lf 16175194319) (lf 1080953530431176720)) (node (node (lf 12013723795) (lf 990896933328093234) (lf 12013723795) (lf 12013723795)) (lf 1564855) (lf 136905775554793) (lf 138552156643452)) (node (node (lf 1319063) (lf 9002776796880513089548) (lf 1319063) (lf 1319063)) (lf 16376365266) (lf 8658034801) (lf 9298086833846011674640)) (node (node (lf 8633913991695749628042) (lf 801732000385220646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 942181) (lf 3522871) (lf 6862999539014284247086))) (node (node (node (lf 9597722763) (lf 9298167932724164952142) (lf 9597722763) (lf 9597722763)) (lf 66524279136309) (lf 16443662547) (lf 102265520603176)) (node (node (lf 1499287) (lf 1564780) (lf 1499287) (lf 1499287)) (lf 127007486173319) (lf 8255135803) (lf 7084252365015470014480)) (node (node (lf 6509830161) (lf 97860561813524) (lf 6509830161) (lf 6509830161)) (lf 121510733439131) (lf 3162371) (lf 7084360458003596869660)) (node (node (lf 1974447) (lf 1098971775352274986) (lf 1974447) (lf 1974447)) (lf 1876069) (lf 3359067) (lf 1008918478797406260))) (node (node (node (lf 112710479093899) (lf 1114207) (lf 112710479093899) (lf 112710479093899)) (lf 16711688377) (lf 139104664576181) (lf 837768497676632116)) (node (node (lf 10537361555) (lf 127554355789860) (lf 10537361555) (lf 10537361555)) (lf 8634058123378647646346) (lf 114852675792889672658288700) (lf 6715425569931664982032)) (node (node (lf 1368227) (lf 747687702123823140) (lf 1368227) (lf 1368227)) (lf 14832853197) (lf 3375389) (lf 1080976071224852508)) (node (node (lf 8929061901273685835922) (lf 1044950574619574328) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16040911015) (lf 3309933) (lf 1008918478931623990)))) (node (node (node (node (lf 1204363) (lf 1008918479602712640) (lf 1204363) (lf 1204363)) (lf 64325524299797) (lf 15772246187) (lf 3506559)) (node (node (lf 11745222791) (lf 11006631972) (lf 11745222791) (lf 11745222791)) (lf 68723570860085) (lf 16577880279) (lf 1116994973108994106)) (node (node (lf 120957017759898) (lf 1900680) (lf 120957017759898) (lf 120957017759898)) (lf 6510206993) (lf 2105535) (lf 8855301925681393827856)) (node (node (lf 1035923583015338118) (lf 134151425392676) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1843423) (lf 3457327) (lf 112163071459368))) (node (node (node (lf 13355786375) (lf 1008926176989413466) (lf 13355786375) (lf 13355786375)) (lf 93696104730989123407757334) (lf 16040911055) (lf 810737553593761820)) (node (node (lf 14161436819) (lf 105015709368376) (lf 14161436819) (lf 14161436819)) (lf 11806492703664705601592) (lf 141303956283577) (lf 1008926174237950042)) (node (node (lf 1269911) (lf 1098955282677465100) (lf 1269911) (lf 1269911)) (lf 1999068) (lf 8657969217) (lf 9150566924451595370512)) (node (node (lf 1351821) (lf 91266713354278) (lf 1351821) (lf 1351821)) (lf 1925349) (lf 3408193) (lf 8855446057362144362542))) (node (node (node (lf 13624270987) (lf 9150566962934502342742) (lf 13624270987) (lf 13624270987)) (lf 35737953542185) (lf 16846315731) (lf 123156241842216)) (node (node (lf 12416376969) (lf 801717708613107724) (lf 12416376969) (lf 12416376969)) (lf 1035945575395639430) (lf 16980598971) (lf 8264843985735028801552)) (node (node (lf 15100813469) (lf 12348489748) (lf 15100813469) (lf 15100813469)) (lf 120410684874907) (lf 3293443) (lf 9297969746852769595420)) (node (node (lf 131954281660560) (lf 990889780730888242) (lf 131954281660560) (lf 131954281660560)) (lf 958565) (lf 3539291) (lf 8265069185507607035956))) (node (node (node (lf 112710479126669) (lf 105012756185100) (lf 112710479126669) (lf 112710479126669)) (lf 33539064422427) (lf 136905641205941) (lf 1080962877555081268)) (node (node (lf 12550627475) (lf 801734201287524394) (lf 12550627475) (lf 12550627475)) (lf 120960038027404) (lf 1153060609606975708) (lf 8264952072126085890064)) (node (node (lf 29139809902597) (lf 765702100633337892) (lf 29139809902597) (lf 29139809902597)) (lf 139103053766813) (lf 3359007) (lf 8265123215508996046876)) (node (node (lf 31339638579221) (lf 1098979471933669432) (lf 31339638579221) (lf 31339638579221)) (lf 136905372803303) (lf 3178869) (lf 8855446061760190873654))))))
set_option maxRecDepth 524288 in
private def p16145 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x97409743af87b213ba1cfc39f075d184e26d8a2a85cb01541724601856229ba2fec2ab14a117ae0b68a5c8bc30e6451f45dd805a285a2e4c54114690b16017898a855f0aac16241af82e206ba0d6c171035908fe157823e839b0ac40e641c98562072211dc2af047508e6157823883970ac40e5418582da06120c3c16d030d07a60b981e885830aac16042bf85560afa15ec2ab05790d461cc83508b8f17242e345b78b9216da2d1c5c90b4504ce2f581328af717ac2bd45bb8bd617722b6c5eb0ad9162e2dd858a8acf16ec2b345ad8b7616b2005c5e1001515962f085648b3f17f42cf458f8bfa163a2fdc6170c29176630b85d88b03186c2c0455b8c36156a2ebc61b0bad16e630d85b88b5f186c2d745f18bf618021ddc61307750ab630982ac8a2f188428b45ef8c3e145a2f6c61d0a2d160630c8516877717b41dd457f8be20eea2afc5ef077504ce2c081328ab715fc099400b8abe002a2abc55b00150ab62ab800a85130ab4144434f87320d3a1d4c39707512a460ac8a90951f0ad454743b3873e0eca53bc2b314ed29a61d18a6894fb05e453e4a6384e229c2120c3fd048128ce2a08a32949310545314a3b88c62922514c2cd147528661ee8a2893f7057c4fd47a382f628621d0c2b50f45074615c81d0831b05d40c64315874a0c521b0c3a106c10be616682f885e70b3417942f1859a0bc2187c3a5061d0c361d2830c86270e941894249856e0922126c2b70499093e15b824e852b0ad414a428f856a0a3a146c2b5051906860bb81a0833b05dc0ce41ef82f607ba0f9c17b03e50cce1678332833705dc0cd42df85960b7a1a6c3a306990d2e1d1834a86930e8c1a4424b856e092a0fbc17b03ed07c60bd81f083eb05ec0fa41b782f206da170c2cb05c10b7616582dc85b30b2c16c42db85960b6a17ac2cd05e90bde16682f6868b0e8c1a2434787460d1a164c2b305910da61d0836886cb0e841b2436387420d8a1b3c3a106cd08061668200875b0e7c1d643ab873e0eaa1d8c39f076128561d18a14824705ec091424582ee091254dc0d701c92a661f284050c1b0f24245458d8c1a16322d8c60d0b612a5e27487e4952b03ec08d4a938ae6180a04fc17b09be13640fb409b813e026c0114a91872e15041d443af87060eba2bec5c90af929fe0ac8a7e951f137c1474a8d87e61022545c43508660f52123c2b701ae091a305c60d0c15238648a88e1021a23b2544c3f308092a1e07c807502352a162a28500950705940734a818a8a28ac53c83d494ff0e5c2a083a9146e0b0a53ec2cd083e0f5253dc39f02ca151c1d74291856a0a422ccc5bb0b3129e61fd83f70a5d079e0b981e681c7056c0714a2b8a8a28aa53bc549059129d60b080ea94e7035c1264a718566058c1644a6f811a0732149c2b505251106299846b09ed10f6220843d07a929b60b88051035d0ece2a883b2899b148428c84cc94d72104426836d108d29a606c834885cb10541728a6294cf00ac52f4a65826a04fc0724a6382e201540d74a6188ae0ce252fc3db05a115661ed841302e2014401585588ba317842e84a5d816600b41108a1714b7161c06245738bc215ca52cc449088e14ba52bc5d30aeb16ec2ba479387fa1e4a188c39f01320c4252ac2b30aaa05a41644a538a92140a528c535058128b61ec8a2c949f16a42c14a4d8b4a15ba525ca430a8614ba076c55501d9130e25d84c30a5d169630985a481db0e7c0b483b281d303a409b80ec949302fc199423d855e08f2519c2ab146509061208792948f16f42cdc61b0b35291609d814b015915e630b8578825f123c0974a4389b613641ea419f82ee067a3c9c1770f2529061f284c108090dfe26e837f0a0528fe0798350947b10b40c881cc8a0f0e9405185069477017417b4a3988360f5251bc5c50bd317ac2f44a35855e0964519c159058904be1578191085a0734097823e9463035c0b1826d01d528be15a84e7145710cc29749fb873e0e141d7412388c602fc0f94121824204d409149ed877628ac212498b841a02c4063459180c20f341e583c7036e03fc011456187ae27e41f383e5131627ec01889ed13f216242b085d107ce1642267c4df0a5d132e267851b099528962a284fe89df13bc21249ed944a27b2516c4f1084928ae2f986130bd928a60b68029030d289e2088420944b05b410e81869447104c2104a2182b6039a303c5cd0beb181c2fa4a1d89e211ba2c8c98b006228722acc1af0b2215642e582d0943f16242b085d105a128761eb82d094370f7c01782d09433118427481f4942f0f841108186942b129c06e83489423031c2c3c5870ae317ec2b847f5896e12f42974427873e0eca211c2cd0fe909161f98245008a06821dac427076a108a4eec41108491fd620f806505e91e8e273828e8a0f110c18845058a0a146428345d5874a0c422d4c6130b21169e06c814c8abb15742d442e585ca165c2b085d48b27169c30385928ad717f42b5479981aa034c011479380920682161c2ab0585095612a826104a6097c3cc42558f261fd412a87a28f27095c1318792840303e407e82f6830705b40c141fd93ba2844100899703fa27924eec9dd042607ec10789869427147c28c80fb0521080610082171305284650889dd93ba081c10e898093bb264410189dc942326244ec820b13e1283e19183191069) (q (ReplayFast.packedGroup 6 0x226440687cd11452036292851f0a01201e40688068f9b00bc15a82b3043e13c450e87cd0faa180c14c8ace90e722fc301480d90e621f42c38aad101a06fc43c480d83f222040df80b3005e21fc50e880d0c0522060df888090e721cc113c2b5056e116411381f090fb06fc442458787be06142c388a510e706fc443458787b60ad415b845903e2089c451418587c62ab42f1803110e606144408879016622ac4438af10b0e21f2455c873030a21e40188221155a22042f1816f15dd06160c2888e8b0f22ec0d18586830b178c0b781851436174c2c585dc830b00c415c82b305a2174c2e6858b0bea061457881df037623742228a23115d061601888ab1176061245fc5d1143522ee15a82b703f208540f88459118122ae01885e305720acc0d181df117e06ec22288ab082610861688607084121d61e083c9081121ce43985e31176068c0188215030a16242b9887515e515fe057857e90eb2ab405588a910e92bce2f18031034608540c285890ae62ab44548880917722ec5568af1067521ce43c80ab10e52bbe57785dc95e30ad415b8459044a07c2577c0b314b528762268a1c943f0774203405b856a0ae402d4183943e060a1d7c413075d2bb615c82b303bd291604081de800b09f400248cf85720acc52281de915302cc062457f81660ad415b8aad03ee11644674415882a15fc52445e39152178c3494aeb879e122a02dc05b036d01ae028806a95af0ad415c8ad1883e01940db4acf8ae6031a565c0170115202e168880b0ba52b1601f82de956707e40c34aad856a0adc555c0bf08c607da002c003000a06bc2c981e8954f0a643e6475f80a201ba3abc27d082629b23aac7570eaa0a6c3af4587818a161c0c24a9787e20b7a406c5730189201e15a82b703e207bc1e0801103191816403827888db113c23643e187c2113c23686051017162c0c3480587ce2012403c51f0a521312402c18d006a0392401c03507d20632349c147027603922f1c2b70572118601e819a88bb0a942fe40c188c2117204bc16501b20ec428d834a80f301e44048381100501e6553870f00f20ca4405407986d60cd404b8761152e200c1bb838b101e0aa43e4847909122a9c387880709a6054c40686910d262a2c2f185e105c60c0403c8087063e20142ea81410272051405080230182089407345e38a72175c2f183a8954f0774191880a953f03640724a9788f6120440782a90f91025e1c68802812b025404b802294f701340258022892b1294127423f8a9a109a068c49501a208fa537c37302292166247823e891b123425740f781ee046a05cc0bd0172053242ac2b501f6053239ac73506360c9c42c47358e8e0c6439a47ef8886028c18942eb813a0baa3f6c159153d1fa63f48743063621523f4c325062e1cd23f2c2530e15103617382fc8817102c1de840c8fc306c414947db865a0d223e9c0dd06951d7606c834a810b0cb4290836480ef0e3409f80d501a62aac04280768e070b9c28c851d06cf0d9c2cbc1410ba905a62b9859682bf159c2e9407f80fe05a43ae87d302be1fa4192870282bf057c56747d38fda1f4c381807f82d21d743ed807f02411f4e3ae816906522acc3f4475d8fb60e340b4438789ce06d414942ff856a2b5a0b4c7db02d229bc17f41698fb60e2c3ed875d02d21f4c0a887ef157e16fc2fd85c50b7614d4153836b06ee1f9407984d309ee0d3c232832b06750bfe17f83870e061f843f68545064a0eac3f447e1865229ec3f447cb89ba2ab21c3c2ff0e061f6c1c383250fd10bfe3f787db0e062a9c19287e905fe1fb4181c55107550bfe55383250fd21d740b487d302a22afc2e2857b0b760c843f082ff00d20c0c1b887e505ce0eb41d581350a320d9a181c2a702a22b1408a8ad101e62b2c54b87ca85ff0c843f08aa70eba0c0c1b887e505ce0bfa181c3210fc22a9c3ae81690fa6054455f85c50b762b141814aa7864a1fa41c087da82d30764381816903b61fb20b4c3290fd21f6c0b48555154d2ba606b80e6947f151c51f4ae782b6046a572c2c3022a15ec2e243898a8e0e22571c3e708112b8607b80f900452b2e07780f315952b7e0ad8a6502352b7628d85210a052b6e044812095b3127c2974ad789c60a4422ec45d0a5d0806100831495ab00ac0374ad389ce0a4a1cfc547073d2b46078829902292afe1538abe959f15441d845a78746169a27cc535058613e4566c5fb0b7d2b2e1b387e4823b0cb45344085810a0472125c0d704952b261c58304958f11d427f4ac585c60b9c30c87e4958704e40a280e4958300f40cf4abf8a6a0b0a55ec38707550e260af838907612aee0b2839e957315445514ab78aa2166255ac3fd05bd2ace0af83ac82cf0e040b383ac956303cc1b88aaf89a60d421c2c15f070a0eb2556c2e706cd2aae0ad811c85d70bac0334aa985ce141a553c38107612a9608384e906cd2a8e1c083aa9543059c2134a9f8a820b0a54ec03503192a0607480d704f129ce1f2840894df02041824a5d86d60eaa528c035131528fe0b3839e946b157c0274a2b8862073250bc4d3069d16660b284268aff16642bf498b87ce06322afc03900760532005c00b0abd17be09985ee8c4310dc189461f86d60cfa30ec15b01c901de03b80228c3710dc225461989a6178230bc0bf08c607d230ac177150113be15b8a72825f) (ReplayFast.packedGroup 6 0x1ece3d9825904ca200240dc161015a03921fbc3f703390fb61f683e7080d1e563d5879f04b61e5240bc3e70c151ece416825d0fe51e5e3d0879704b61eca3f2c8f71222068c47e47db87b626823c3c2990f0d1dc63bb83190ee11e1e07887b680f314ec03c82ae8a7f14fc15740ad826e051405647638f0e0a6c15387628f0f205c14c87828edf020418040bf817e0cea3b3c7db07251c3e387829b054e1d9a387c7870532206a37ec29314760a3a2f3c4b50bcd13fe246872280cf04fc0a280670f310de61bc84fe89630c5c37e407980f212c237cc72305521be2246c48d0dae0a843874705853a0a7c3b746d58b3e16ca299c0330115123614d82a70da911ae235853302aa098422e8079091911de4ae89d9041226221dbc52308ee0edc54546f78dee298c39046f78e0a098412d86f68e0b1f9403f46d18e0a0a9415386d08e0b1b8c151870495ff0c5c39b489586ee2252412c8250e392bf630b83389597004c010808a801b00345654ac78a4614745634abf8a46149c55f4afb80c21062160c53b058120263b58809054220ba170c3f505c12be622c81f2861f02641874af78a7214ec4154831855220c220cc419036d2bd61fa82d888ef11dc5424769852e0a8c152876888c711642314af3852206da45fc483117d295e1528a5685eb0a8c152878680b3105c17a405780b2015c0a646eb8dda0c5c375446388c60cea47cc2cf11f12bc6243850095df0fb42034acf832223f230ac52d0a4614ac2938a8b0c2a05e40bd8acf049d2b961978348888314cc0a98440959f04fc14a499f81f607ac148444185520dcc23584410751182e1f68402887710fc21d45fb83da0a422f3c3d5059e0b2c1a2446382f60b3c23183d48a13087c4cf44b5865e29a2258c4b50a1212c22f2c1530dad11062f385e50c1617ec257850f08812afe1b4813f06992a4e1c6830491df037412748dd8a3a149c262480b91ba23bc54989a28967202c2594ab5807e0c3a549c20d04422612548c13f049d23be46e894c8bfb037412645d982a20a9c2fe45bf8bb216fa405c17d101623bc104890a876f148c28e83b694df08842924a638e0e095c37c4a5f808a068252dc617049d23e61988022833f01240cf44b3901623e2038c079096501b605c8332800701c4001806c900f00fc4034a5788d609844f84a4d807e0b7251ec44f016207a251dc0bb03e502d622880b4821f081408748e782aa239a51bc15314dd01de09b8076916f0dbc45b44cf856a133a50ec3db13b928461588a3c93d70e041d647cb82a22afa2eec37d0f9505b60b685dc92e3152453146a192e227ac35082990ca527ae14d82a70c8525c634886ad054219120d6c051082606b2478c35305ed1f4e25387d290ff0fb41f7852e847b123c11e4853836221fa399c04705b51cc6399873106360c9c42947318e661cc418c874091d3105c17c4733864a0c8c18b8732906b010c0a647258e4a1ca418d88348e4b0c9418b87248e5723a419283230e5523a63948327108d209618d882491cf0af4523860091bb23744f5822112b12376105820912e110ee21d83d49183148c2ea435b80c60d6c17b48bf8a3a148c27f48bb82ba0b2245cc481099522de07988b382a60452458c5390919079e22781e6915f08940f948ab84da039a452c4570665228e22c848a9143295c063489b87d208a40c648998452200a44bc0330156013a44ac33306750ebe1d786078c0e299a3afc75f05a1224e0ac8541055e28dc548475f8ba6159c037415f8ebe057c52f488d8c1617b2445c3cf0665121624285d29113019420f82f8910f11640fa40c3804e02cc06185710b9e299a0c1c031030505260628a9308dd04f60a4813d01c922161678a3a910300fc16d487f89d2041c149442187b6108243ec0491569133e2a284ce90f702c4227820d018a21e652681e89017202c105820d11cd202e474822111e1201e1f882dc8ac7031c2b885628f73152c262878b8a4e112a0c3ca11030d165620f82f68abb137c28044858aea03121dbc4850a0102d605a820303d21ee40c3410f805a09f405881af0b2a16a42ae858303d20edc0c3405b80b60326057878b0192043c10182091119043e01883e3030e16242b980c9111e02c406240c987c600c444588b10436061c2c485730192043c45b8335115222ca3c5c78b0a491f361f187c78062061a3e0c031030e02c452d478b8f16222c11088b88f7316942c147b782a22b923c5c20b0412224a2bfc00903d114961f18031101501e62e3861080b702bc44b887b00f2222444c82050bc60ad415b82b900b6225413e87b70f161f0202dc899040a02c402d857f1146103c45283db089e14923c5c1910f1514962f1816f0a4a147c15b82b908ca13c428087b913da064c3e340799112225c03c82308b5b14ec2c3c4af0c22171c15741858a760aba03cc0b103f206141dc83b7114601e444c4185913207e4058857f112a09f401781e90b5a06122bfc05b1146103c1ed8078830b174c52f88a2815f06142c3880710f602bc0fc87cd114a22242bf8889113206ec44a88a3082601e601782b505660b442e985cd0aea17d40638425021e0a9c150807911411f360c288071146061455688071136161c05781f9111221cc50e8898815f2ab415a82b703de07c405784590f99203645f85f708491f36452889b1112))) (q (q (ReplayFast.packedGroup 6 0x214167816d0a3a0e641cb86c10d7e219c2a5886506c20c9c41f873b01322d042cb85d486170944167830781b22a0a167c39907360e5c42e854d10bd0b3616680850a3e147428c813b07320e541cb88670fea12fc45e42cd810a0e642a6855110d60c9c42181670e7d05b604282cd0aaa151c2a6816d0276116428d84650a220e64095850d07360b3c430882710be2c941b5830b060e094412d824b0ff50c2e1cc839b054e0a6c3be8a1310210c1e27b8acd05810b3e042813b08ae146c53442cd82da04ec22b80850a360e641cd839714d221720b6c13b08ae021428e851902da0b9c1668365026a04fc1d6839b072e21ec41e42cd810a146428e813b08ae05b41738375096a2cca0b6c30d0d621752042c13b0b321034042845708a605b4166836906910b3609d8457072a0e7455d416d8276021422b840d072a2aec1838426810b0d84206830b059a02142cc8395072e05b41bb86b2859b0b3c16682cb157d05b621d816d10c62ce41ea82ed0baa052c5a1852e86170214206859902760e641ca83970d821afc19a842705a6234c1b0843b07aa0c2c24d8b1c86170d240a281470baa106c2974085881a166409d8399072a0e5c04286c10d7e0c2c1a682d3060e2aec39c8361967604ea1a6c40d02760d3422b8426869b1664206808507320e5c1a6830b0d7e1b0421d8313028a20fc1748850869b04ec1f288c8861716641cb8399010a0bf441f4085881a02141968360810b10342cc82e708aa050418580850699115617382ed081a166409d83971682127c22a86b3059a04ec59d83d4893f103409d832d06ca04fc598849f16770f94469449f893e103659d8599072e0e6c1cc885d081a16645994b3b8b320e6c1cb8399167621725a3c10709d20a42538c27714e12d161f88ac4968714841a086b0869b02640a58145072a14bc1a682cb05a604ec1cb86b316720f94225872a869b0d341ae830c968310fc1698312967b0bec5144abb9456115c5a0449f86260b4c2ea82ed05ce0b3409d8395072e2cf455d83d5093e2d06229814706912aee1cb8abb167f2adc3594b3d859a115c1a983d507561aca55dc6b30d6a2a841938630893f2ce429785d5093e0bb41ea416d87920f341698862827705b4448813a94730dd41d548c184ee077a1b1c353067d0406080802282db23140b683f111a505b60b68a4d10ed05b609d816d065a0d8a431c43b061a0c4c176814510a32c7c1ea484f8a9614bc4528b38907710dc577436382762ccc173836311a60fc4562887686c70e6c1cb836282db04ec1cd839702da20ec173883c907704ec1b0839b072e05b459d4369827e0514460836882db0364469842705a605b41a4849b08111ac60a0830906d1109e1a38345028a149c189413b82760cea1cec399072e0e6c42e852714d10cbe1cd83991075008601083d485ab151c55d413b85aa05b41ce839907360cbc09d838107560eb428e854d0aa204dc469840307e22c7c427413b85aa0cbc09d851d0a9a15440b6839d0732234c20183f1062620ca09dc2d5065e0b3c0b68399072a0e6c550842710a204ec431843716361754189883b0d620d041698a390a5d23e621b8a630a5d218e1ce839910652146393832710810cbe09c83ad084e15441c0832f073a0e64193883301321c9a197c39910810b561ce839907360e5c42e885110c60b54197809d061220fc47c8087060123e61cb83990d7e0e6c47c885c865f0e641cb883f073a0e641cb8851167a17541cd885d10c60b4c35f82cf02da0ba419783d4967b0e641cb839b10ba1afc1ce8851059e05b459e4863872e0e6435f839d10a20e6c42e82cf02da218c1898b3d865e10ea431c39707321afc1ce8851073621740b68145163e0d2c293849f061a1ce61ea82e9107d165e17483d486c70c3418784370e720c9c431436186c20d8c291859696770ddc41e4abf957e0c3259cc4e109ca0f5259bc4370ba92cd604c831296670e6c1cb883c9663149c183834c965f0fbc24f83d4965b0fc42044b2b839e067a4eec21d0a49236e2a5844a913f10dc583489186ea2c92168c5f313b905b646d88d307ce0f5c44f803105a2174c2c5816d1121213e189884e9653126c5344b27806a00f40274b2195a217522cac0650b2901260248b20964b05941d64b2388020ffc1ea4b2187fa0b7258fc4a306952c761e383bf08112c6e22f845b0a5d28ae22a84530a5d024e0498a2a892f126424b83d4963309d42054b1784de13ba58ac49b0989008601082f69627126c1a54b11854e1eda587c3f90a5d2c360bb81d0914b004c00d804e85b70cfc45283388087010c16d4b0b82aa0b0a584cb0306192c1e0278039007e0c4a582c2d916070b7c02185d4960300fc027407180e20aba45dc27111752bde28c852109912bc61c7850494b703743e98a15033e296a572c4870a09298e20083ff148528ee06b824e847f059411f480987e2101a3a7c29b0e9d1e6e3a887a505421e6a3c2c29b0f091d8e3b18808941f148c28e8af091fb06cc47e47db87c61f6a43dc49f15c91fe629b8af68fe3153455044b5893e12d22fec4a70bf9067e1fe819e87230e4456d47958f2a1fe43f888228ff3096413287f88fe309743f8458d933a068c4e441a5834a16342e0484784fa21ea41bc847141e0c5c41b4847941e211a4d0c06306be042247ec1030525) (ReplayFast.packedGroup 6 0x5ec0bb8191090a1a2a1e5c17b02ea0f2a270c38b15c90a560bd817504e61382142c26902f605dc12342378caa096433a4235850a08d411b85ee82db0a540eb816c89cf151422544e1890208b224cc64f05321a6a18ec62f0c5a0a64311416d89c2126414a816d09ce0c7435c83210c69139e24c829502da18dc35d831f0d890c76194831d0c6513860ea8294893313840bc8177052a14740e8813913d61262270caa309330a540ea8631052a05dc0bc84990d6a10e40e881390765126614a816d06421aba0b6c0a3088605b214ac2950cde2adc24c429589c218f424c82950cd205d40bc85410afe19cc27385450cce0704034878706d60dbc28184dd0cd915fe14a86690a82138431e82a706e615fc33381070cda0d842c3c06905b115fe14a866909c218f416c80690f0d139e0bd8179151d12660ba817909ce12640e044e981120b62273c29503bd139603e81c089c305d40bc81c1011219aa14ac1d903b6189c338832901da19ba083c1070529126604081d50cd50ba600a8a6314b1041624f84ee810f052c1d2854b086e021c58d8a2b0675021e0828087086e152c2258015086e0264050814b074a12ec26183ff08020b7c186841b0042213c48d4087802a041404384370a9602640a2844b07fe161c1748b23114a1872082c437010e026409c8141153e2c1c019811a810f10dc2a58099029604e41d2810509362ca458d84e109ca12640438b07153d13964528a9e89c304141d284370a96052c5948b1b093608fc04c809d0272100c24c86b3064a18c224cc0150a960e940a584370a5e09d422584e1164610740e04403811600cc54f4337802a138c2738b22820b005421b854b0132052c0a28139074a041422584bb080622940724105886e152c22580150932041421b8275029605041d284c309820ffc200858705d2138419b84e3164629f40bd828c866f0ba4275845f066d13860a2813910090cde0518ad103820bec19b4499820a10dc050809d02960e9427484c307fe0b7c186841b05ed041600a8105093213942708b2309d310dc46d42a185421f5224cc57f086e152c0a583a50a5e12642c3414f82a605440a7871c820b15fc0828596852b05ec0bc84e90529165e1e685868b2705440a7862e8b0f10dc05082df061915fe21b854b02960e942bf84c3089515fe17682e7086e152c04c84e108960054591855d95960b622acc14501cd153e0b1826d14ed153626f8a848a57056c08d849d827e039a1e5c27104550f0e1388a548493127412441e984fa07a42c98a4885970c84513401d81f60a3200ac2cb141214ac00e83c30796005450f804e83070f8c0c1450d843a086c4b744f78a1a13da295c2cb1235079e2908500832f079c0cb415d82ba29da28ac437061914460ad811e8a1b0a9c03744f780de1da455344b5896a08740cb44b5896a253c1038944896b081410f8986895f14944c6449f87f2129c562448584da091a1aec37d05f10cf61ae833c88fb11f43b282a7103111f614c878488e30efc575445d8552203a06dc0db0691115e2a4855c88ab0ee40f4445387260d4c19d444d929a08144c244278dce096c37241af84fa15fc0d742e1886e0b82208c1b103a1103612e87c28807150c47c43bb8b7617821cec4a711dd0e560dc81d08573005c007804e8523100424b422785222b420f8c3c90782100a0f3c20b043a08844ab4197832e082410d89e4832f25ac101895a832b127458b416f81e20a8408a40c98a9e29c2057ca61091501be3aa87690e0a1d82029c8d7056a0adc05788d900a622d41138459113a07c402dc1f90a49014e029839500a601a406440539106014c45688c304fa1562029c053005600c444181bd1139014e46182b9056a2b44465888f016208140298069037a016a029c88300a604342b1806e815f0f6c15a82b9015e22b456888cb032a220c0158a6700a6172c2e98575111e05bc10f88c282df10442f1816f116a2ab445488cc82df16940b7844f01620eec156819703cd06560de88c313ba2272057c88f015e299c1ce8195116902be44780af116a0eb650d839d841a02c41ccc02f09090e560df889c832b104c1ed85e302de2ab4057888f119a00ac0288a67016611342e582ad0b520eec0ca81ac86d30e8c56c4365867e23c419d43618a6a03cc1b887b6869b138c2fd432f89be294a0e5c42d0322072c36a823a8617099451943078a4614ac28e887f14810b660bc817503810b3e1e383bf08090b061e683c5080905b60bc8b0c82632b8408d412b88fa11c41ea411d87e20b62082c49b023904060828100810b021443b88d3100e2312042c0850a3604c408e812a82771e0419386de826304ac042813b07360e5c098883c82770ddc3814131912204ae095813102760b34197413b84a20c1a098c397073202140b683610d7e0e6c42e84ab0a361d7416985e7163a234a095c30b02da02141cc8397025621a42a482cf105104ae0b6813b0c22171c30485af0616021428c8399025604c41cb836510520d341604365810a0e641cb855310ca0c9c0ec873a827704ec23285150a1a12ba1a6c45d054e0a6c3f1877f1026284c4cf81e1047a1ff2185c16d010a0e641cd855506160b3c413430b810a15440b684ab06c2231446982d308050b3e09d84650a2a04ac2868586859b0e04592416d810a05b418582cc82db)) (q (ReplayFast.packedGroup 6 0xac40ba8179020e07040348acb02de034410581530ab6032c127838b15b9082e53f864481a315dc2de88b301a105be002817b02ee0dac56e8a3a820f07740ba83c502ee0f340bc81c1015624540ca840481a31fb43224029849e0dac56e4021800a05ec0ba80208027004c0ed80130052197c33081d906521892014c01302f605e40028a8f00521a6c32780d101f70a744b8867c81a305dc0bc857f134d00a6009817b02f2001454781d90052024e34e83290c5900a6002816d02f605dc0bc80c912e212141608555005206440f189a4805305e44e88641053a19d2009c0130d5200a402ac0b50d4500a60ee83250c5d004e02a817b02f2001454780130532193c01481dd064a0c72014c05500260a6400dc0b50c8d004e0bc817512fe05ec4e68177134e05b40e183c5079a004c0ef80b50cb6068c48089cf13a202ac2028a41126a12ac4e9802904160f82009c1dd02f2006c009804f120101560bd8179000a2a3c34d817b02f2001454780930d2205ec0bc8005151e195c0b6862d011a190c0a98175038201a402a81c903221a0c053817b02ee28cc185825104921a7a02ac16d0c5a023402a85a0812705ec0bc8005151e077405a86948043121c116401d8fda2c2c31a40058126001400e81dd016900160498005003a05b40ba817909d21a840e080690042191432986230a6a02340aa82c3014f171402ac56d014d0086002816d038600740ef809309d20a340ba8179038201a43508593004218e404680a7003a1ab40bd81750ad6170c15e825104be08ac3404021803a001404984e90d4200840b6862f011a1a44078859302ea070c0bc81df038201a405385690af205bc083836b0605008600e8593000a05b40e181df012613a40ba8179038201a435087cb0b8a15b401080d10c5900863e585c50ada00742c9816d004201541b980fa851b007435086590cca195c31d802100aa0dcc32f4093800a0a7c0ee809305190a7e00e816d0386077c3188325167d0a3600e86a2812700740b681c303be05d40bc81c100fa1a84049801d0d421adc34a86b30c8e0dcc010427b82ea05e40e080890d45044e07e8510821f13a432d410782ea05e4354829f146d03ee31a80d1811a029a05ac16d038605d40bc8a450381024e0ba83c5079a05e42ae81c1015624543f8840480ab154452e80218a6a03c40ba8179053e1eda002c01d02f605e4083828f051a165c268851901de04d407d80050d5a199434786c30ca609640a8802100aa024c1a840558bbe171c519853f0d920ecc366402182da001433285970d1e064400e86ad02f605e414680fb0ca6041c3618135051e146413d817505c6070402a82a301260b2c01082fb0b5217cc50e4021859609ec010811281270dac1b783b10d9101560ba817702f2269c4bb89bf004329241ee85a905a100160bd8179051a03ec09a80ef051e14642cb801d02da0afc1b085d7032202d4322825905b200140bd8179051e148c14680fb003a191429a82e300aa0a94083864d0b2e175c09f813501de1464268852104f60f440108113069e0cac04983930c9e1dbc172831f0c45024e04982af0b8216c406883490c95024e0aa8aa10c4501560b685db0bbe167c2e3809314660abc324864f02aa0c44311402182f605d40bb8179136626ac4bd82cb082601540878952800b0a940b681070c9a0644002802107a5001613d817b02ea05dc0bc89c512f226a44d884f509e20f7420989c3138e001419a89c087a70ec4327836d0b9216fc55743d18bde193217dc17502ee05e44b98a4912f102d60b6801d02f605e414680fb057e0d842cb85d70322041c0ba82a705521a9c1b880b503820b2e083827b02ea05dc0bc897d135a272c01085e1138902d6083801d054e1a9c1b882a902f205d40e08113016a164c04086a2822705d40bb81790a4a25ca05ac175003a05e40e0810704f605dc05a897b07b600844bc8a490d460b942d4876f0be60b2c3174021802a0f4c1e283d1079a008205ac015082605d40bc81c100d2041c13d83d302f60f141e88177079a0f7405a89b30f9a160c2d48a491362008617d8020816b041c00e86a702f605e414680ef051e134413d8005069e177c2be87c10225001622880050169175e34282a70c810d8632c82a70c750afe00e816d06c20afc0c885d686c305ec0bc828d01f6165c08381750d0a1a241b08640857f007415f85d782f605e414680fb020e05d432c865d0c760d8614f8360857f007413d810702f605e4147828d01f605dc4d3813501de14640b685d70c8a193429a8259057e17142de85bb0b36024c2f782e5155d17be1b5836d0762193a2f0ca49149e1f3227cc15109f1175e0bd8179051a04d41478519020e175c1b5837306e20ec435f45d782ea0074083817b02f20a340e0806901de175c35385351621175e0ba801d02f605e4147828d038201a40a0852302da0d842f085770b36175c04986190d4a0b8c2ea45e180d203bc08a85930156299200ec1d9003916660f189ae8b2f05ec0bb8179051e0a342908a90879718941948660853f01a40e0401d83b60a7c00e80c907960b041e283d3091605ec0ba880b0aab18a4194867e890b05ec0bb8484853f15544fd8aa30ab900763648597003a0f2c33e401d82f605e414f82a90d360074327459782ee076c2bf80c9058226f22bfc65f02da) (ReplayFast.packedGroup 6 0x541db40fb802a10ea07ac0150c2903c600a8a7a812b005404a40d1802a10f203bc01500ed033e00a8a8a819b005452540cb802a290a05ac0150f31008e00a8022814f00541ea409b88be0d541994099802a1fd420e812a8127180c2e88a66811f1884046c1390ab1006e1e0801a81030aec27b40698a5a0c1a02ac4dd06f100a600a81c302da026a00ec895067d006e1e48462802705c420a400b852e1c12002c0550016023c00281dd03b605d40bc81c100d205b431886a3011a055c05387ec800b00a404080050026006c0ae801d001605b40bd81770cc209c433f809901261a3204cc4850035020600d8485011e1a1c0098005003615240478099117619ec00e800b002600140b6817b02ee078c4d781910652020204cc01d0026001400d815d001605b40bd81770c4a09c424286290c56024e0c88598801700a4005409181321752014c17502f21394009400b8026043c005801304f600740bd8177052e00a4128824704a205ec0ba822b046d00a600e802902da015451985c10b7a16c42cd8091003a0a5c0478687050a19ea048c08d03220724300827d0a2608ea02ac055011f13a400940558d66004c1c480048053004c27486308017076c005801d82f605e40028a8f00260e4434a400b800a004c00d85491176006c00e800b0cc200a4242868c805305b40bd817502ee078c0c8897504362542005c01b000a004c0ae801d02da05ec0ba8177079a002c31284850c56078c0c88975043a26e452089b48017004c002801b0a920dfc00e839100161214343400b82da0234002801302ba09440f1802900aa002c32d40818712197a005c1e302da0ac40bd817502d605dc0bc81911422229c4d289750b3a16840d581a904fe06040bf85b1026608ec06780cd09261244005405582da0234002801302ba094409380550322284436a823880ab03243314029891e0154042802880ab05b426b828103961972014c48f0a6e05b421682b10a2e16dc2d1812f0cb500760028013072219ea009c01d000a28fc009401d800a004c2a3817502f2070455e8aca803705b40e181de802705ec0bc8005151e006c00e80130d3603ec3274013803a076400d817b02f200145478013065218b4311829d12e218a2009c01d0026006c0bd8179000a2a3c34e8651053a044200ec01300aa05e40ba81c102f605e40028a8f00361264009801d05321a740148329063900a60bd8179000a2a3c0408694803b05ec0bc8005151e006c24c801300521942009c01d0036004c0bd8179000a2a3c0b6817503b607740e0831d00d2023c24c80910c8618ec13e819104b217242e085bd0b62166c11d85130c0102460aa816d011a0a6432b80a70b91023e0ba8179000a076c222801d0036004c0bd8a8f09da05b40bb86450d22196413e829d032226dc4ba802181ea0ed200ec01b02f605e40028a8f003a008404781db0d0a1914348829d050a19e2010c01d003605ec0bc8005151e1a6c327868b0d520a74010867c811f007400d817b02f20014547808f01221a7434686ab053a19fc010c2670041024600e805503b21214194862a811f1914242864080530ca43238081063900760bc8005003605ec547801d0c86190414b82850c7d00760bc8005003605ec547829905461a0c1428676803705ec0bc8005151e05d400d8029003a1a0c320808f0d0a15040488545038201a43c3836b06de140c26e8688812302d4343408f83b2076c31583290d19007601480d1002605ec0bc8005151e032c321801d011e1a440ec81db0125023e0bd8179000a2a3c0b6808f0322195a047c16d0fda03c42e2812d0122023c2bd8106803b05ec0bc8005151e190c014801302da05d40bb850b085a10c40e3869d0d2e076c0ee8691038200740348acb0b8a15ec17288b713760b9c34c411192e219fa065c17b02ee032c4d781e3002605b40d5817702ea25dc00284ed137e0f7421280f58bf2162c3e640f18fda291c0e640cb802605b40d5802901a20e5c00284ed056205ec0ba816b038e064c065898301ea03c42a087ed0b7a0454143858113c6124408841158fda16f42dc816d03260a2426a817b02ea260c00284ed02d6278c088c3dd13d903d60b6819103b2076c1e540f182da064432c40cb82da06440e281c7072e0ac414181e3046a150406581db0cb103460ac815702a619140ec86228197150429c853d0d561b2c14a867e8053006c345801302da05ec0bc8005151e1a6c2c38029035613b40ba816b02ee197c0c889af12ee26fc0f281e307ba19f447d80ab0c6a25c435489ed04b210bc473402982da05dc49881910cbd006e00d84850d52193c359817b02ee0e7435e839b02a205e40028a8f0d3603c40b68175038201a40408635011a00a42e28b0b057a14ec12882490d8d00a6002816d056205ec0bb857b026604540658028803705ec0bc8005151e05d400d80ef01a2070404081110c86188c07a831f0c9a1774324411181de05ec0bc8005151e03c4079862d0d320c7c2ee869681a305ec0bc8005151e1a540788646803712140b680d1011a006c31781dd00a9006e0b680d1011a1214088862303ba006a088c16d002603443f685c50af6071404780910252041e0bb817512ee05ec4d7800509da05ac0bc81c1137e01a420983dd02221094058802d0bea155a068c397090a05ec0bb800502da)))) (q (q (q (ReplayFast.packedGroup 6 0x9e2005c2a100de020400542a181020a8403742bb864a0c8c3774023813a008a147c27303bd098651d827884b7028c0ef40298052077a12bcb29142a09e20f9c0d90692146c2908527063d03960f980d301c9095605e89a084a708fc13c424b929a087c4d1412388be0cca018c03104a9028619d8123014107ae29085270a520c7a0cec7ef0f26028a089c1eb049614841474017833a044c26f818f0bc606740cd80450226005c00c82ba8493094c03f87d104b61f120dac249036a0fea129c25704a6098440043d187a20c9424b43fb84920fea095c00502550b2614582c8892f1b4437c86d6820f00142a2810689070224549447583ae067a1a3c4750906029a1a1c33b06860d1a06dc1f71556036a24ac18b07d506d60da80a689271e9c19286e8823b2c0c08e441d837e08ca164c41d09d506860b18553059105e606c87d3163e068204cc1790131109e21386f0866f0fc419b449187e2246a221c281014d028e22180a303a10fee56980a6868f0cec19f83410ecd0d1643e8a150f260d141a383fb14bd04460888988816f02dc0fa436386c60cea242c01d06a511fe21882f888e70c1418083590581118e292899c88bf06a408440598896186c02c4107820e112a170c2e10895117600d81f6814312d405044518406265221ec37d111110ee1cb8300826f04fc09b4439867e10e419d40bb877a183205bc0b7017508264b0898d0412276a1a9c33b067e0d941a9888a88730d5c1994417862e0bda1f4c03513162a741f484ca873715241cd4317882e0c5a21ac7a906461e9a219c881158a10fc0484431878e0efc1e7829084ab00ac12a442f8a42146426242b185621dda216cad1168e222207dc0fb06250ac64268821000e2102101c2b10436080c4ac42b193c208244b44137826e046a103c54b056106be06b81ae8303081c0c04129800a04a20afc02b02bd006e1e7801a8353138c0d4441588b222ba0bfc22502fd044e0c78112881b0a9c27c4405894e296a10ec21b043a258a1fac15b150e0b921f0caab06750f7613484ee86f70cec19f837b06650be618082f907a70ddc18243d187a20f4c15282a70eb50ca6194840887b70f6c1ee826107461eaa1eec79f04c6208a1edc78f07461f3a1eac8310ed90f4e3e882a90ed50f463c1882f05461faa0f6c39306ae0cea05dc0bb029906a60f6828e802b0ffc2a5801503510f361e6879b054e0a643ce43cd8ea61d3c3a842a185421f22005c00b08b90f2e08a8a84878b01840db40b9867202e416d409b81360cfa18fc31f04590ede08a82388763151428143a588720fda11ac23503ed0e8e12f826500fd0e6e26e822c8347148c2814197932a27bc0d189bc81ff03fc078412b889610cc21a812a80c7065c03180f0832710cc21a819302a50e6645f83988227178c0894399958e033a1cbc44b0c3623a21b4c54b088e12ec15841ab845a0a1c0d5836886f31464291844a849707ac1254255805e24aa09ec25502790dc628d878a86db18242564369883613aa1b0c7d711261f3a024c39d00921f4a09ec13d00fe0994206409b81360cea1aac3ef09510d3e09c80e6867b0a045204329951a125211ac2b5045a08d41944337808e0b7a022c0450335092e134824a8653138c053431f86d2128c05342dd86e61d6212bc257105904ce09982dc863b129425080a6862f106c116430b897212fc11643078a86140217fc825062e1c6208fc1410272047a08cc119022e0532110c15b0b4d04464f8822112b9033608880cc85f7038406f805685d3038406f814c843308644cb42e780722ad2172c0b51441095e12b87f2816712c437f400381660434013856300050b661108a0485a303040f942cb89de06541f784088587111c57742c188360be215fc1db04f106960d282ae857b0af442b831b0e890af61928afe8577137408442b1856a0cdc116429f8152053214bc6eb06360c943d64197856e035c0a640a1832e02844a44295966a2c1a148ca7d06010a3606c80e6805300a40e84045808a01040a6413d84aa1e2403f825b0f19011e09e8046826704f40994099827a0262144c13d05d1015e09e8056850f04f458d4285827a28aa141c13d14690a0609e887e84ff04f452c427b827a133a060c13d0181099e09e8854817304f405c4249827a0bfa123c13d0abd08ee09e8612847304f426140cd827a033211bc13d0fe908d609e8a2e845b04f4297414d827a0532036c13d163601b209ec13d07460e9444088c68417077439241fd87920f0420341cf839e07020f2c8850675072605881c883c70fcc20341cd83a2077a0e5c46f077228b20e4c3991435071e396836d0e4d07160e2884b107e0dc43ba41c5838a1de41b68772838b0dbc1b98844835f0934127826903e906ae1ac833c835313240c9c47f08e6029a0c0c44f07b213c4209846f0bfe16a42d281ae82ff0f9426088a282f7126c264400786e2001a0bbc0b501c9011e023883482e32a0430e416f85ee106c281416b83ea07f2089ca7907e62352050c997041a260a011c0a1004503ce1c58504818b0dec089400781e6285c2df85d88003000400380c482bb075c56841538a4e1474263413387ea2c3a00ac015052104ae00a812a8263005459c412d802a2cba080c015020104a600a8130822b00545314111802a125a087c0151645019e00a8066820f) (ReplayFast.packedGroup 6 0xae000816f044607e401584f1009613c4028814912650146278802f81260ee4039402b93aa00040b78223005624e401788468057043402883df005502c608680270162113c13e8879018d0006111816f045207e44f48173016200040da89d7128609f4013810d018e15bc2d485a508aa29b20dac0b1036a24dc0178a67021a22820dac94102d302c4013810d0eae05a40634001927e281c4e9802714ce01442e585d3055a15d4000414987be00bc0a44181800600d40c08ab7009e0b9c392418184ea00d4580840b141105de5808a0082df25b4114896f03f205bc27881770302024e1ec809308dd06060df822912de05bc111892f030206e44964177837e08a44b7816f09e20f6411183b9089e24bc303842482df23ac01a804f007e2592097c59b0b5e04ba0acc2b7094e08ea0a4c0b1089e05220a2c21f0162113c0f4405781b2015c0a241578a4e0712091c1590006055a05ec0bd024502860fc80a0829700140da41458006100a08ec3f10239039e2dd8aae813b2234256405f85ee017c178409182ee1e943c882a30ea5013604083250ec5012621f85d5028a0d3c024843f0122175413b8507010e077a024c43f0baa051409c80e7042e10fc2ea809d0272050418682d305ae0fc41fe80910296141c1e483c7077a0a0c01980490602139c3954049850600cc08083010e56076c17083790092122c112804c80930c0402481f908c50126128816f03ea2a54024861f05220c94159404980920d8210bc43f0baa04e404885070766083607681de83530f9c0f140b381660c6c19287de808721f40518043035107be00181de805700ac3af4075800a01d20f6c003118106ee0dd829283cf0f7c23741d5910e04420e6ca5101d1071628d8243043901c629d826500e106ce5048a4d123d068e0018b00807b00f444b4023888e008a027c003009d05de0bb82a9054e1e320bbc74d054a1d420b7c51b0aa609820b3c1bb0399058628d81e68197032c23d8af08197032c2054029837200a208fc4fd09f60a1422140cb8722032c1c7816081970e3c21b854506fe0014282850302420f94065816f07e2047c18a416195b607741c48724829b242448384f11215051e087842e8287000c09fc035160102de13380b6825314740d14103841a28f2080c0110032013a07fc2d303d5030619681c4816f02dc12740a981820b24116409b86c6165204ac34107f2116c254407d8a3a148c280406d82822bec590404d95e60702025c41300e5000e001806d00960584026807d025101b6001807d1035000e00180ab00d901ee1d0809480e70f64406406d800601cc002807b02c205da033c91f152e246a030c47b01e501263ee82dd0fad000e0248003028a02a453a400380920584574800500c20134024816103b2040407380b501a6036404d847902860774240840b027e06e40018a090e660bac3ca400380c20134002804902c2076408080e701a602d406c809b08f2050c0dc806703ba1204205848703f202940368b25066a27bc4b0893b000627da036c0e701b2051c0a680ff020601b207fc0d9027e03fa0a6c0b905de01b20a1c1c1045606cc0fb409b813608bc47e845c820301240b0828d0092018408083e9027b04f42b08a9c82030704030804d000a01240b081dd01ce034c05a81b300ca07bc3b78433061e04043f888368203102c09e82090201040e17783928203102c25740ff81fe0bac00280b481ff102c3998a0880db102c031c8811411018602481610205012640d80df009205840ee80611632234414f40619036037c02480611132058452881d900c5012640d806111320cec1958175009a012c1288161028603fc08080bd04aa01b40b3839f009209c40ee8aa10a3a0ac2024c899067605d454e83c106660764024825280db206c030817511320cec07f825502820cfc036814d060207b20a6c899141e03cc0ee82b480db206c030817511320cec05e80ff04aa012c02681010286050419f8161153a29441e0833303b201243b782790726150c03640619036013402580df02c207740e080a903aa01840b38aa1047e2c9428e851f08160dd40a685950b220c445268a0880c3206c05481c101be058410b80610299085e0ee8ad702961dbc41b406183ba075440d80a90382001403080ff078a106456883bf042e0ad62ea883685630c441588771063220cc40e8007107108e6101844d08a101b619d83d511ba2c5403641a990fa07440518af4820702b407540f18472102a04ac1a9014d018e1ea829e809301340b08331012a03c42d380630206185c2028507009103fe08180fe8567212440f883d08d6212a148c71711261ca210ec2b505a1071e1b9872c81f7071c394405f80be03ea10bc3cf042d07ae0f585e684330acc1cd406382c2018a10bc3c7052105be02e816e84271ecc3cb41118222085c10982191291084e1098211129d0446088821d1322087c4a341eb8a3607aa0abc1570bc9085e10a820f042e25aa12ec26504ba1c1a16cc2d90a1a14244a5408189fe123438a82990dc501fe040807e8297052c29685d485b3259c16c899285eb0bd413c43d5856e1812011c02306250d261a48701064a1f9a1a4c32706461bfa15ac2b503dd04b6096875c863f003c0c6407580ea020c0ad817685eb0c7413042a1828204e408d408185ea0f52037c1651536)) (q (ReplayFast.packedGroup 6 0x79e5648447000a06b458e80cd0a8a03ec1f281e7021a0fc402f8447163a00140f383f107ca087c1d580b08403185c13041f7839a0f9c54681c2819b0f241e783c1019a21d2029c16500a506560ca84928337112411b40a38362028a0a0c1e7097a29ca020c141040100b60cd8041042900261f18a19005a1624004856515a9044e0d8811283cb07943d88003064a1bba0f2c2cd0f51071e00284bb040d06ae21e830083430e2c197419583ba10d2065c0cb09cd04ae2a5812b0f71054e0a988da8327079403e411f83b60e1400184830e5502b6002854b0326112a055c0ab015903ee1f2811e80f7001403d40c5800603ec1d380b106d61cac06284dd086e0d9c51282ed000a0d1c0868194818b0c941d381c7018a03ee1d381ab03420c940ee80fa8357000c19283a701621cac393836f04161514065861a83430e9c1918a6a818f031c1ed41958732139a0c3c6fb064a1f5a0a5c0ab057214ca04cc325105501ce0c3882080d3002c02ec1b10381005600182b90202100400a84bb0586055c11f805d08e61c9202ec4bb000a06041b484c1080201cc1ff854b00ba01a45a281ab165101a60438b36802b000c09a808d08020ffc2a5801500d20b0c0eb823f02960264568811104661754059406983820056001813502020014528817b002a01a41c3819503ee068211bc44703cd08d613a88b8845f1cac28a8724842b067c1fb831283ff077444f41bd80061cc20d0c481045d05ee0018b2681d7259c23b821503fe260a06ac0d5000603a409a816e81ab00d4074404582c6011407580d5051a019a070cb011411011600181630192068420581d302f6295409a81bd02de011401a858d01c108c607480050a5600cc172422d87ce2cb2114c25101d1088e091814f0ed505ee4fc890f04461124223817b0066068c4f9417b8452243c2b089f307e22d14204809902f508a648781c1028627ca111c561101227ca110c23f0e6105ae0fc816a8423109c12e8210843f20ec18642178002262a108c6f10e42096438541e380060f9c01a804f03c6102c5778039019200aa107cb2b0381083600283ca8417000c36c820d064a082a106c77700060c9c36c420b956e1dd209ac135093907ae00281eb07e204b20dec16301ae22aa067c005019e08d2098c145026206f20fec38b07061c920e3c6d9038e1ca20fdc6f7064a09220e1c0e9090e0774080822f02c22a141ee809e82db23b447b821b1229034600280ce813b070c0b680d0810b021404e41f3810a17b20f4c0850b01079e1f28173014d077e0b18a9e82bf057c2044187864e1c5a045c251010714ac041808a82372b0c189402d805a061a03ac033022e05ba038ca6502b601d408d405782aa01c2029c05300ad0076029801c804f014c01341cb80a60ba208fc053023d02de02980b68153014c05441c980a607ca08cc0530231071602983368133014c04c41bd80a6105a0dac053062d06b602983b68173014c05c41ab80a606aa099c0530265062e029830a808b014c022418980a60882066c0530199011e02980468303014c144417580a60a1a0b9c053050905be029828282d3014c2d3415f80a60a020abc05304fd0536029823a8293014c11b414580a608b2086c0530a8a1374140410385fe0c9441240f5807e225a078c00301c30aec37683270f61031e1ee8794817b247c404891a8163082c41b40ad80a60bec29940a580061c5a049c5511471022e00283f480fb08c4000822e80e7000454e4069879e005443a405d8892111c00280230a2a0c4c01981410382052c0ae404b841e07ec1088944806f10dc08e8514805f05f40888524804f0f9c000817509822a6403482cf023d00760ab845902fe105444384fd09f608b407a833c8003000400e8229123205bc0fc81c9005d007600e816f005e0004114802703f2113c278887303cd0076017800102de08a44948917003a240c02582c50ae2173c50d401d84520004494816f003a0f7c017891703f209f4058810311c616ac2d280370ae617fc162846d021612ac0a2891d00ba022c0ee840b1249012e08681bd11c5009e0b7802f03f206fc4728169004d00be000822304520534483807313d205bc0fc802f037a012c47f40738446279a017c4f1005e237a035c07d09cd00a6001872a804f06e4482401d844605bc00e80291436174c2ba82c500022424035816f003a286c2e685f50b9e17c40fc802680d705bc00e80291436174c2ba82c50002088c483401d803a08a400089268053000400e81bf11c1007600e83e707e209d4204401d837e007200fc913124613c4490401d82ea08a400083e7003e09d443a80cf08120fbc43a875d0d262b0c13f830506020c4c1ac801d0581007e1f38029003e20ec59a401f805201ac0008229119e02b41f681fd01e22c4c239801d803e0072014c06b04e606240dc828f15da09ac0ce83ed035203c4014801f08e501ae000827100060f9c5448817158600ae1ca81de800300ac000837704520cec24180e101be000c0c58035044605d40dc804f16020ae4080806b00a6091a035c109017a2c7c03d405182a20612015c229067d009e27883d9039500060df81b9005624f40158001030205bc111822903f2072401389e3139a299c0af83af0826012c21085cb0ba6042c4ef84ed088a16a42b38453035a01ac0e180a50419) (ReplayFast.packedGroup 6 0x76c0ad8a95054204dc56f8023007e0afc24f80b7041e080205bc15b04ae0d1416f83c9016d01060ed8279070a02c421b815b01ae2b9c07b82a101f2010418a841b023211c43e9835281af048406b815b00ea1872090c51102420e1456d80b101f62992053c13b0646029a091c14f024605040ea410d864e0c8c08640a7864a0512016c793005902661a68387014d015e04c816e80a3014402b85c50a1e0eea0aac00f042d05060aa813c8007000c15e40db8006036a033c00300cd01ce0018072800b00140a041dd800608ba0ecc0030fd1075600182228263001409840b3800602ca0e4c00303f501d600180748207000c081405f800a017a026c0030099059e0018166828f00140a341018006040207fc00501fd071e00183488277000c09d41c5800a0bd20e1c00307a106d600281c88367000c10841af80060a5a040c003010106b600182b8833f001418e414f8006053a087c005021d01de00280768337000c39a418d80061b3a0c4c0030e25061e0018710814f0014053418180061bd20bfc0030e6d05ee001872e82ef000c3a1417380061d020b7c0030e3d05ae001870882c3000c36e415f80061bea0a9c0030de5052e001870c8293000c3a5414580061b8209fc0030da504f600186de8267000c3a3412980061d2208fc0030e350436001871c81ab000c39040cf80061b6a05ec0030dc502ae00187448123000c391405980061cf201dc0030e7500de11288a2806b152c02c4023806a013c01c80910396008c0c683c1077a06e44018a510076000c08082b9027e05ec055803704da047c19d833f08720d5c1a581090a421bf201bc037036502ae01a804f007202440e58023031a0f04401803b0006040409f80ab162610e2055c1db009e00e40e58003020209e43e98438812300d4011880314a2013c01d8003057204fc0bd83e9008a08c409e809102c20932011c00302f6000406a804502ca008c01b81bc8047000406a8165019e00040018101027e00d400281e30016008c08640918996000c0bb89f5012201fc1d1826314161f542788a0c80ab102c15f8157073a080414581c0806f06e412d4033922e280c01b803311e6002c48c83d90372240451185f70ba2286c4b34037940600cc47983e7088a02f2019ca030452243400e891914de259a006c03300160032019c1290706003409481dd088e00dc0748033160e07f201bc00d041a2c742a28055088e051409980b11452175401b813901562a7a099c38b025100360a2812903ba04cc1c5800c8267151430d8379026628220a2c38f02531414094800b09cd050e1c680b0825b04a413d4119871e0ec2072c45903b209b457c810101c90456273800b0a99012e0ea804a821b018c05840fb806607fa075cab7016210dc075803301ea0a52075c015156e152c070c61b0161018e0318153083a0052031c06303ba0ae458e841d05f1018e0ee837100c61d7409f823281b700cc07040cf83ba04fc50440cd88ea17f2025c0eb0096257c10d82051301032e0018220817308fc014402d8fde00b205ac15b03120712057c2f105e60efc18f409f8a96071c30d403d836a0c02005c01d001606fc074803d002a078a01ec3e5007a111c305403d801600740748143011a0c4c005801d01d206fc00183e508160ae405a84088017000c002801d07ca027c074808d026a00cc01e8b0102020ae40b782e505860b2c0b281630626059c224817300162c7409683e508122c7400280af01f6043416d40af87ca122c0fc802a801711240b98005003a0f9425b818107fe081c067822b001603ac059409f803a0f9404f83f1081203a41f88015080d027e001801d07ca027c16182b9011a0c4c0578409081602d61f78ab702ae11cc05840af80060054110409f803a03a2013c48f0b590076260840b004e07e400e84c107ca10241f8802b8a4a2662013c1db000a13041f28279004e11640bf824301a2053413d80fb15f9009e1f281db098209e406b8328803b13041f2800111360044013827901ae00ac00e832880570f9400084c1015e00ac0138279013e05640f5409f800213041f2802b015e151444d801105b61374281402b8002200c56184c1004e0f940018a89102e00aa013c00110062b0c26081df03b628c40b18027102e07c454c8355043202e2033c15502a21b8200cc01907e6075c0cf8ac112350066223809f01d202d428281db0a8a03340a284dd04f602d404f806710ea2c7400c891b07e2032c59e8b04819729a410083dd0195033605a81608197036c03e40b5813e019c58e80050922066a04fc0190a8a019c58e81dd000a0ae40198b07013e0f940cd80fb02be043416082fd0196052a04fc8970072077415c8005006602d4282811901e614ca033c06708020b0a033c005022a15140338500806300540744019800a111c066801907ca019c58e8a73006203ec08683f100be29cc1f881dd060608ba033c005022a0522018c447000a2c7407d8304803303cc106854d003207740028447019a03a40fb810102d62adc0e181868033079c2a681610a8a140402a844703ba00140d680cd003200c408081db14d206bc100809f00f900c60028447019a06b40f3854500aa058400c854d163a1114276891b12420fc40538ae307ae00c453488f5076a17e40ed858b1566080200cc1dd06760ccc00c810100cd))) (q (q (ReplayFast.packedGroup 6 0x196000806680c700040f240578002015a02fc00103510166000816680ab00040e340518002029a027c00101e10136000847c8093000458c404180020fb201fc0010ff100f600081bc807300040cd40378002102a01ac00103dd00ce0008188806300043ff402d800205ca015c001028900a60008132804b000409440218002205200fc0010f7d0066000877a802b0004436401180021f62007c00110dd0036000885a800f000402c4005800207b2001c0290003001c0058001000600140118232800f0034000800303f2076c0748023095e001c55b8213064a06ca006c00f001a2822007c0dd094e0d2c00080cc801b000443e801e800b03a4000c005001a0f4c00180010032041a000c003001a003c000833b0022005424a8a09038200140068301086203fc4444015801a000c000800f004207e400381c100fa112422380a9012a00aa008c0030326003e0108003000209440038ab7000a0034232801d044a07040ed81d70082048c270848900220dac1bb8335002a00b4218861b06020de40da853105c6089c0778a03001e0094192882f0f6a21a43c1805110e100960a58149004e0242007c123004a0c9401885c50c1e0abc00788b1023d00c62f483a8804b048c01282af054e1714073877e804b1e843dd87f30322272200ac00300020894002800d002a0c02010c2690005007e1b884ee802300140068304801f20b419280d480072adc001800f086e186c2738553003e0042007c00306f2003c002800d038200840d583b08043003400781c103b6007c55b8003000a070c48a81ad08fd005600681d7085a0702008c1c31405000e0088475000a00341808447001e2adc0e081db03ae2b4408a800301d2011c0104003800e00441f8800d001e076c0018ac5093e041402a8a688023001c43a8003001600140068301002206b408087d3090900460038447000a0034180800f0382019458e811b05f1003e0018007156e008c0078b1d10ea07341f3898b033e034454681db002209840fa8047022a0082007c005001a0c041828015004a1514035837d001e0e5a012c023002a001c0ed803f156e027a001c007057e005400382bf156e00140068025000606b400f803103b606bc0eb81c108c2065c180830508620d740e140038066009455b8035005a0e9422584e7122a154c00182a5020500d60128007057e2adc3f281af0c36154c0e4891080672adc0598031800e0afc55b80250c36154c0e4843709ce007c0e189ee804b001c15f8ab7001a2c740058111016610dc0ed81c10392075c22480e9035a007c08081b7043a04544af81c313e20eb44ec4015804603a2007c00f1135001e0958447000e005400e833a802b003401840078a9605d4087800d002a001407484bb00790016002891f156e0014223800703ba02c408e8b3702722a7a003c007004a001448f4025804a10dc00680330a9601b41ff84bb080205740988155038100ce0ed8875163a00cc571822d00020f9c10b83f307de017c0e280110f46055a019c00d003a026c0e04025801a108c0e080b1000e000404980ae800f03a4002c005000e2adc04780b0800b00940028007011a2adc05881ad06ca2cda012c005003e00cc003808d026a03ac55b80250046103c1e38ac502d2058c01a879502b20d0a01ac44512be10844c78a6f13fd001655b80b1086e03ac01a83f1163a001201ac00703b603ac1b88475018e27e2003c01f035a040455b80b1086e001c01a80490612072c026801d09ce0de401b82f706b600e201bc3c7077e0bb420f8087006e01ec084404d86a60d0c19d836506820532024c1ad000e00d40268a08806b003400a8034800f2adc0588437001a001c00a88da800f2adc0588437004601242838b09009e001c0ed807304a2224a003c023156e02c402484371612141c0ca81db00e6007c105812301be094442487bd0a7606940c887f704d2129c50a8405065609ec4258767000e2a9441f404f956e06540ed8073003e048c128836b018a21243de853b034a06443fb8269094e2854202812d0181013658e801d06c900e61af83388067013c01c81a3156e1884058401f8082020a006cab7003e0034019801d01b500ce00f802305b203d4015400d809a00cc0ec800d000602c400f81db020601bc0318a57016501be00f800b01b5013600f823f0066008c02680b30256002c16c404d803e08fc01980b104ea02b40058062806703ec00fc1db01d22adc023800d003e00860e18032803f03a4026801d003e07e40df88f512421114010404d81d201bc000804d0fb6010448a81f903b6111449288f70f8e16142fa807304160a9c1da404d957200cc00680e903b601040268a6506f206ea037c12b01d2076c0378171001a027e0e18914810f062c2384075819e05ec269840c80e701d455b807280ef063c0514075814a0c9440f407180ee038a030c06108f60c1c26d84d9028e02e2036c437013d014e1c28052808f120c02083850051010609080410a960e140ad804700ea00540d68ae701c203f421d4047808204841c281430a96021c21b861b0626299405a40418242056c020807500e101065738385007e00040ad8a95008202c40e081d700d901061c68120807f04841c6812102b6010401f800d022e011c05b80d301b20b7c1e480bb06f502de01f861d070a03ec058403f8082) (ReplayFast.packedGroup 5 0x602d8011002a00640068035000205f44af821b039e065a00cc00d00ae097c00882350005005600a801784ea000a00ac01102fa0b640068015020200d4000817d00ba221a00ac0110026002c101401382fa0b62006c0c90005000607a8a09006e00043f7800c80130024007c0050005003606480348013011401a4007808206e402f81d08007000c01b891e80070034004800700060e1416a80ed00fd0036001800d00a6008c003838505aa0f0c01a8057001e0022006c00d00060b541c28007001200d402b870f0362010c014400f80ba1c3a003c007001b03b4001400780060e1401b8035000e003400783270319003e00680370006280c02b8265006a001c29d82ab070a0b54007829b054a004419380810362044c429813f02c2123c2698015024e049400984ad010a182421585af019e01dc42c401389a6123c232846909e6119c03e81e1047a16d42d985b10b76163c0f98a1706a2069c21485eb0026255200ac48f00ae099429d82ab034a14fc013818f0b7a13cc27880a303d210ac03a400f870a0b5419380bc801b00dc0018035000e015c29d838505aa054400482a7001a09940d2818f06320c9c04080a302fd003602b82a300220a9c1c282d502a60f3419081b1022606743d74009806e280a003c0570a760e1416a806300ca09940d2818f00120c6c0078019000e0032007c057014601345014009870a0b54012802b000f0a9c501400380120054007803500ae013c132801711260c941918051007a000c1b78aa9000d005e00a800f00ae013c132803f006a0024091803700a200f400b81a5031e028c50182990041005e001803d001e00d428382e31552002402880150246013c00b846500ae09940c285c50b760c9c01d8ab1015603cc001401780ae099403c400f809e00dc00780451406008c0b18271002208e4072850d0495003e038801100da002400a80371406003c0288441053a0c8c192800300d60684019400f801201440048071002200dc50180e904da0b1c0b182a9005a00c400781d3002e2b3c00f402d802a00240368071002200dc5018327005a04f40e9853705520a740c080ab030e115c2a7846502d6123c097836c80e309c4022406d84a20112004c0370116042c0ad8047000627f40448a95127601c44af8023131a030c00489f703f2185c104405780da043402b4067882200d2029c05301ea019a036c2cd00e5019e1c080968073120400840298fde00e200ac067002a0c940144055822208cc008c06d00aa05944f5801080df13340058af680db0154166832702bd01ae0358325064e003a035c025064602aa033c327064605da000c0010195)) (q (ReplayFast.packedGroup 3 0x401b800b00120032008c02305b1002613780a0800f001c004400f83f2012a006c049002100163f080088003000400681f9123e008c080800304de09dc002899b008e03d416c806115f201a4228400d802e0042000c00d000609d40be800f00020044009801d0965004e000891e801f003c00a80110016004a007c0150016003c000817d001a09c41348a6515860f8442981b10fc20704290852300b20904122834b0325005600a800f001a05f411283eb000209a45618a6503a602fc19d801b15560274429809900ce0ccc1fe819902f1003e007800c802b0044000817d02d900360748001830600040058015005d) (ReplayFast.packedGroup 1 0xc01180008007000c000c00101d1000e0038003020200040378135000a003a003c00100aa00e400140018002002c00680110002002456180068013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16145 : (runProg 6 (evenMask 217) (s16145,get4 s16145 0) p16145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h34 h36 h38 h40 h74 h76 h84 h86 h88 h94 h98 h104 h106 h108 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u35 := (R u40 (R u36 (R u34 Z1819 34) 36) 40)
  have u44 := (R u40 (R u36 (R u34 Z1829 34) 36) 40)
  have u52 := (R u40 (R u36 (R u34 Z1830 34) 36) 40)
  have u4 := (R u40 (R u36 (R u34 Z1831 34) 36) 40)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s16145 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5648,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1292,(R (R (R Z7702 u35 35) u52 52) u94 94),Z1292,Z1292⟩,Z2684,Z3847⟩,⟨⟨(R u86 Z289 86),Z6078,(R u86 Z289 86),(R u86 Z289 86)⟩,Z1456,(R u106 Z3007 106),Z4418⟩,⟨⟨(R u79 Z657 79),(R (R Z6782 u4 4) u94 94),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R Z3225 u94 94) u118 118),Z4823⟩,⟨⟨Z879,Z7215,Z879,Z879⟩,(R u106 Z2385 106),Z3465,Z5187⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5722 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1308,(R (R Z2776 u22 22) u38 38),Z3886⟩,⟨⟨(R u79 Z344 79),Z6218,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1510,(R u127 Z3057 127),Z4510⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R (R (R Z6876 u4 4) u44 44) u108 108) u118 118),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,(R u40 Z2040 40),(R u127 Z3253 127),Z4857⟩,⟨⟨(R Z967 u84 84),(R (R Z7290 u52 52) u118 118),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u127 (R u79 Z2443 79) 127),Z3542,(R Z5264 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5808 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1369,(R u127 Z2850 127),Z4138⟩,⟨⟨(R Z455 u74 74),Z6490,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1629,Z3112,Z4696⟩,⟨⟨(R u79 Z748 79),(R (R Z7030 u44 44) u108 108),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2229,(R u63 Z3274 63),Z4898⟩,⟨⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z7371,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,(R u113 Z2527 113),Z3616,Z5509⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5856,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1407,(R u113 Z2956 113),(R Z4242 u84 84)⟩,⟨⟨(R u76 Z608 76),(R (R Z6728 u4 4) u52 52),(R u76 Z608 76),(R u76 Z608 76)⟩,Z1817,(R u127 Z3162 127),Z4765⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z7115 u52 52) u74 74),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,Z2342,Z3326,Z5127⟩,⟨⟨Z1235,(R (R Z7585 u52 52) u94 94),Z1235,Z1235⟩,(R u49 Z2550 49),Z3756,Z5564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5659,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1296,(R (R (R (R Z7788 u35 35) u44 44) u52 52) u108 108),Z1296,Z1296⟩,(R (R Z2697 u84 84) u100 100),Z3858⟩,⟨⟨(R u86 Z293 86),(R Z6102 u74 74),(R u86 Z293 86),(R u86 Z293 86)⟩,Z1470,(R u106 Z3011 106),Z4450⟩,⟨⟨Z669,(R (R Z6816 u4 4) u118 118),Z669,Z669⟩,Z2016,(R u63 Z3233 63),Z4834⟩,⟨⟨(R u86 Z907 86),(R Z7227 u94 94),(R u86 Z907 86),(R u86 Z907 86)⟩,Z2390,Z3495,(R Z5222 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5743,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1329,(R u63 Z2811 63),Z3994⟩,⟨⟨(R u88 Z385 88),(R (R Z6274 u44 44) u108 108),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1519,Z3068,Z4538⟩,⟨⟨(R u15 Z728 15),(R (R Z6883 u4 4) u118 118),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u40 Z2050 40),(R u127 Z3259 127),(R Z4872 u38 38)⟩,⟨⟨Z1037,Z7299,Z1037,Z1037⟩,(R Z2477 u44 44),Z3559,(R (R Z5282 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5812 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1389,(R u88 Z2903 88),Z4158⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z6591 u35 35) u52 52),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,(R Z1655 u94 94),(R Z3120 u108 108),Z4718⟩,⟨⟨(R u79 Z753 79),(R (R Z7042 u74 74) u94 94),(R u79 Z753 79),(R u79 Z753 79)⟩,(R Z2238 u108 108),(R u127 Z3294 127),Z4902⟩,⟨⟨(R Z1150 u24 24),(R (R (R Z7389 u44 44) u52 52) u108 108),(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R u113 Z2531 113),Z3620,Z5521⟩⟩,⟨⟨⟨Z247,Z5865,Z247,Z247⟩,(R u76 Z1423 76),Z2976,Z4326⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z6735 u4 4) u74 74),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,Z1900,(R u127 Z3166 127),(R (R Z4775 u38 38) u84 84)⟩,⟨⟨(R u79 Z794 79),(R (R (R Z7125 u52 52) u74 74) u94 94),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2347,Z3393,Z5137⟩,⟨⟨Z1260,(R (R Z7626 u44 44) u108 108),Z1260,Z1260⟩,(R u113 Z2576 113),Z3762,Z5582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5693,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1300,(R u49 Z2706 49),Z3864⟩,⟨⟨(R u15 Z317 15),(R (R (R Z6151 u44 44) u74 74) u108 108),(R u15 Z317 15),(R u15 Z317 15)⟩,(R Z1496 u94 94),(R u63 Z3031 63),Z4470⟩,⟨⟨Z692,(R (R Z6826 u4 4) u52 52),Z692,Z692⟩,(R Z2027 u104 104),(R u63 Z3239 63),Z4845⟩,⟨⟨Z922,Z7237,Z922,Z922⟩,Z2394,Z3517,(R Z5234 u84 84)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5752,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,(R (R Z1339 u74 74) u94 94),(R u63 Z2826 63),(R Z4014 u38 38)⟩,⟨⟨(R u1 Z414 1),(R Z6406 u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u63 (R u15 Z1573 15) 63),(R (R Z3095 u44 44) u52 52),(R Z4602 u38 38)⟩,⟨⟨(R u15 Z737 15),(R Z6921 u94 94),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u106 Z2113 106),Z3264,Z4879⟩,⟨⟨(R u86 Z1051 86),Z7324,(R u86 Z1051 86),(R u86 Z1051 86)⟩,(R Z2504 u104 104),Z3575,(R Z5307 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5828,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1394,(R u49 Z2932 49),Z4178⟩,⟨⟨(R u15 Z531 15),(R (R (R Z6678 u44 44) u52 52) u108 108),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z3124,Z4754⟩,⟨⟨(R u15 Z761 15),(R Z7055 u74 74),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2319,(R u127 Z3298 127),(R Z5062 u84 84)⟩,⟨⟨Z1181,(R (R Z7441 u52 52) u94 94),Z1181,Z1181⟩,(R u113 Z2536 113),Z3639,Z5538⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z5871,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,(R u76 Z1432 76),(R u106 Z2994 106),Z4358⟩,⟨⟨(R u15 Z621 15),(R Z6751 u4 4),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1918,Z3195,(R Z4782 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7171 u52 52) u74 74),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2358,Z3417,(R Z5157 u38 38)⟩,⟨⟨Z1283,(R Z7642 u94 94),Z1283,Z1283⟩,(R u113 Z2623 113),Z3774,(R Z5599 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5706,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1304,(R u113 Z2739 113),Z3880⟩,⟨⟨(R u79 Z335 79),(R Z6190 u94 94),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1503,(R u127 Z3049 127),Z4494⟩,⟨⟨Z712,(R (R Z6838 u4 4) u94 94),Z712,Z712⟩,(R u40 (R u36 Z2036 36) 40),(R u127 Z3248 127),Z4851⟩,⟨⟨Z962,(R (R (R Z7260 u35 35) u44 44) u108 108),Z962,Z962⟩,(R u63 (R u15 Z2417 15) 63),Z3525,(R Z5245 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5795 u38 38),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1362,(R u127 Z2841 127),Z4046⟩,⟨⟨(R u65 Z447 65),Z6446,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u127 (R u79 Z1599 79) 127),Z3101,Z4634⟩,⟨⟨(R u79 Z744 79),(R Z6969 u118 118),(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R u63 Z3270 63),Z4890⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z7331,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,(R u49 Z2518 49),Z3589,Z5430⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5835,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1399,(R u113 Z2947 113),(R Z4210 u84 84)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z6686 u44 44) u108 108),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R Z1812 u100 100),(R u127 Z3151 127),(R Z4759 u38 38)⟩,⟨⟨(R u15 Z768 15),(R (R Z7104 u52 52) u74 74),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2329,Z3318,(R Z5106 u38 38)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z7567 u94 94),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R u49 Z2546 49),Z3735,(R Z5556 u38 38)⟩⟩,⟨⟨⟨(R u86 Z283 86),(R Z6030 u74 74),(R u86 Z283 86),(R u86 Z283 86)⟩,(R Z1442 u84 84),(R u106 Z3001 106),Z4378⟩,⟨⟨(R u79 Z646 79),(R Z6763 u4 4),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1923,Z3201,Z4815⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7180,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u106 Z2380 106),Z3452,(R Z5164 u38 38)⟩,⟨⟨Z1288,(R (R (R Z7679 u44 44) u52 52) u108 108),Z1288,Z1288⟩,(R u113 Z2634 113),Z3817,(R Z5623 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5654 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1293,(R (R (R (R Z7724 u44 44) u52 52) u94 94) u108 108),Z1293,Z1293⟩,(R Z2694 u100 100),Z3848⟩,⟨⟨(R u86 Z290 86),(R (R Z6082 u44 44) u108 108),(R u86 Z290 86),(R u86 Z290 86)⟩,Z1464,(R u106 Z3008 106),Z4422⟩,⟨⟨(R u79 Z658 79),(R (R Z6791 u4 4) u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1974 u104 104) u118 118),(R (R Z3227 u94 94) u118 118),Z4824⟩,⟨⟨(R Z887 u22 22),(R Z7216 u94 94),(R Z887 u22 22),(R Z887 u22 22)⟩,(R u106 Z2386 106),Z3488,Z5189⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5723 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1316,(R (R Z2777 u22 22) u38 38),Z3978⟩,⟨⟨(R u79 Z346 79),(R Z6226 u118 118),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1512,(R u127 Z3061 127),(R Z4518 u38 38)⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R (R Z6877 u4 4) u44 44) u108 108),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,(R u40 (R u36 Z2047 36) 40),(R u127 Z3254 127),Z4858⟩,⟨⟨Z972,(R Z7291 u52 52),Z972,Z972⟩,(R u127 (R u79 Z2446 79) 127),Z3543,(R Z5266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5809 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1371,(R u127 Z2852 127),Z4142⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R (R Z6514 u44 44) u94 94) u108 108),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R Z1630 u24 24),Z3115,Z4706⟩,⟨⟨(R u79 Z749 79),(R Z7036 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2230,(R u127 Z3291 127),Z4899⟩,⟨⟨Z1129,Z7373,Z1129,Z1129⟩,(R u113 Z2528 113),Z3617,Z5510⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5857,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1409,(R u113 Z2958 113),(R Z4246 u84 84)⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z6729 u4 4) u118 118),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,Z1871,(R u127 Z3163 127),Z4767⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z7117 u74 74),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,Z2343,Z3376,Z5134⟩,⟨⟨Z1236,(R (R Z7586 u94 94) u118 118),Z1236,Z1236⟩,(R u49 (R u34 Z2551 34) 49),Z3758,Z5577⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z5660,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1297,(R (R (R (R Z7846 u44 44) u52 52) u108 108) u118 118),Z1297,Z1297⟩,(R (R Z2698 u84 84) u100 100),Z3860⟩,⟨⟨Z295,(R Z6118 u74 74),Z295,Z295⟩,Z1491,Z3013,Z4454⟩,⟨⟨Z671,(R Z6817 u4 4),Z671,Z671⟩,Z2019,(R u63 Z3234 63),Z4836⟩,⟨⟨(R u86 Z908 86),(R (R Z7233 u44 44) u108 108),(R u86 Z908 86),(R u86 Z908 86)⟩,(R u106 Z2391 106),Z3496,(R Z5223 u84 84)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5747,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,(R (R Z1335 u74 74) u94 94),(R u63 Z2814 63),Z3998⟩,⟨⟨(R u88 Z391 88),Z6302,(R u88 Z391 88),(R u88 Z391 88)⟩,(R u63 (R u15 Z1563 15) 63),Z3071,Z4542⟩,⟨⟨(R u15 Z730 15),(R Z6884 u74 74),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2083,(R u127 Z3260 127),(R Z4873 u38 38)⟩,⟨⟨Z1038,Z7303,Z1038,Z1038⟩,(R (R Z2501 u104 104) u108 108),Z3560,(R (R Z5283 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5813 u38 38),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1390,(R (R Z2906 u104 104) u118 118),Z4166⟩,⟨⟨Z512,(R (R Z6610 u44 44) u108 108),Z512,Z512⟩,(R u113 (R u65 Z1701 65) 113),(R Z3121 u108 108),Z4722⟩,⟨⟨(R u79 Z754 79),(R (R (R Z7048 u44 44) u74 74) u108 108),(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z2240 u108 108),(R u127 Z3295 127),Z4903⟩,⟨⟨(R Z1151 u24 24),(R Z7393 u118 118),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u113 Z2532 113),Z3632,Z5530⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z5866,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,Z1424,Z2978,(R Z4334 u38 38)⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R (R Z6737 u4 4) u74 74) u94 94),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,Z1901,Z3175,(R Z4776 u84 84)⟩,⟨⟨Z811,(R (R Z7127 u74 74) u94 94),Z811,Z811⟩,Z2348,Z3395,Z5144⟩,⟨⟨Z1262,(R Z7631 u52 52),Z1262,Z1262⟩,(R (R Z2593 u98 98) u118 118),Z3763,Z5583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5698,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1301,(R u49 Z2707 49),Z3866⟩,⟨⟨(R u15 Z320 15),(R Z6166 u74 74),(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1497 u94 94),(R u63 Z3036 63),Z4472⟩,⟨⟨Z693,(R (R (R (R Z6834 u4 4) u44 44) u94 94) u108 108),Z693,Z693⟩,(R Z2028 u104 104),(R u63 Z3241 63),Z4846⟩,⟨⟨Z935,(R (R (R Z7243 u44 44) u94 94) u108 108),Z935,Z935⟩,Z2398,Z3521,(R Z5236 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5791 u38 38),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1340 u74 74) u94 94),(R u127 Z2834 127),Z4018⟩,⟨⟨(R u1 Z415 1),Z6426,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u127 (R u79 Z1589 79) 127),(R (R Z3096 u44 44) u52 52),(R Z4606 u38 38)⟩,⟨⟨(R u15 Z741 15),Z6933,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2135,(R u63 Z3265 63),Z4880⟩,⟨⟨(R u86 Z1057 86),Z7328,(R u86 Z1057 86),(R u86 Z1057 86)⟩,(R (R Z2505 u104 104) u108 108),Z3577,(R Z5308 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5832,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1395,(R u113 Z2940 113),Z4186⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z6679 u44 44) u52 52) u108 108),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1808,(R u63 Z3127 63),Z4755⟩,⟨⟨(R u15 Z762 15),(R Z7064 u74 74),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2326,(R u127 Z3299 127),(R Z5072 u84 84)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z7443 u94 94),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R u113 Z2538 113),Z3641,Z5540⟩⟩,⟨⟨⟨(R u86 Z276 86),(R (R Z5958 u4 4) u74 74),(R u86 Z276 86),(R u86 Z276 86)⟩,Z1433,Z2995,Z4366⟩,⟨⟨(R u15 Z622 15),(R (R Z6753 u4 4) u94 94),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1919,Z3196,(R Z4783 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7173,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2364,Z3418,(R Z5160 u38 38)⟩,⟨⟨Z1285,(R (R (R Z7655 u35 35) u44 44) u108 108),Z1285,Z1285⟩,(R u113 Z2624 113),Z3810,Z5604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5707,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1305,(R u113 Z2743 113),Z3881⟩,⟨⟨(R u79 Z340 79),Z6210,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1504,(R u127 Z3050 127),Z4498⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R (R (R Z6851 u4 4) u35 35) u44 44) u108 108),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,(R u40 (R u36 Z2037 36) 40),(R u127 Z3249 127),Z4853⟩,⟨⟨(R Z964 u84 84),(R (R Z7262 u35 35) u52 52),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u63 (R u15 Z2420 15) 63),Z3536,(R Z5247 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5802 u38 38),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1363,(R u127 Z2846 127),(R Z4122 u84 84)⟩,⟨⟨(R u65 Z449 65),(R (R Z6474 u44 44) u108 108),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1606,Z3106,Z4638⟩,⟨⟨(R u79 Z745 79),(R Z6979 u52 52),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R u63 Z3271 63),Z4894⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z7345 u94 94),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,(R u49 (R Z2524 u33 33) 49),Z3613,Z5460⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5836,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1401,(R u113 Z2952 113),(R (R Z4218 u38 38) u84 84)⟩,⟨⟨(R u79 Z551 79),(R (R Z6687 u44 44) u108 108),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1813 u100 100),(R u127 Z3152 127),Z4760⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z7106 u74 74),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,Z2330,Z3321,Z5111⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z7575 u52 52),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,(R u49 (R u34 Z2547 34) 49),Z3738,(R Z5557 u38 38)⟩⟩,⟨⟨⟨(R u86 Z285 86),Z6034,(R u86 Z285 86),(R u86 Z285 86)⟩,Z1447,(R u106 Z3003 106),(R Z4386 u38 38)⟩,⟨⟨(R u79 Z647 79),(R (R Z6768 u4 4) u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1959,Z3209,(R Z4817 u38 38)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7184,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u106 Z2381 106),Z3456,Z5169⟩,⟨⟨Z1289,(R (R Z7681 u44 44) u108 108),Z1289,Z1289⟩,(R u113 Z2635 113),Z3823,Z5638⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5655,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1294,(R (R (R Z7726 u44 44) u94 94) u108 108),Z1294,Z1294⟩,(R Z2695 u84 84),Z3849⟩,⟨⟨Z291,(R Z6094 u118 118),Z291,Z291⟩,Z1465,Z3009,Z4426⟩,⟨⟨(R u79 Z659 79),(R Z6792 u4 4),(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R Z3228 u94 94) u118 118),Z4825⟩,⟨⟨Z888,(R Z7224 u52 52),Z888,Z888⟩,(R u106 Z2387 106),Z3491,Z5191⟩⟩,⟨⟨⟨Z35,Z5728,Z35,Z35⟩,Z1318,(R (R Z2778 u22 22) u38 38),(R Z3982 u84 84)⟩,⟨⟨Z353,Z6230,Z353,Z353⟩,Z1513,(R u127 Z3062 127),Z4522⟩,⟨⟨(R u15 Z726 15),(R (R (R Z6881 u4 4) u52 52) u118 118),(R u15 Z726 15),(R u15 Z726 15)⟩,(R u40 (R u36 Z2048 36) 40),(R u127 Z3256 127),(R Z4868 u38 38)⟩,⟨⟨(R (R (R Z995 u4 4) u24 24) u52 52),Z7294,(R (R (R Z995 u4 4) u24 24) u52 52),(R (R (R Z995 u4 4) u24 24) u52 52)⟩,(R u127 (R u79 Z2447 79) 127),Z3553,(R Z5267 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5810 u38 38),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1375,Z2859,Z4146⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R (R Z6583 u35 35) u44 44) u108 108),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,(R Z1631 u24 24),(R Z3118 u108 108),Z4710⟩,⟨⟨(R u79 Z751 79),(R Z7040 u74 74),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2236 u108 108),(R u127 Z3292 127),Z4900⟩,⟨⟨Z1141,(R Z7375 u118 118),Z1141,Z1141⟩,(R u113 Z2529 113),Z3618,Z5517⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5863,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1412,Z2965,(R Z4250 u84 84)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z6730 u4 4),(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,(R (R Z1894 u33 33) u38 38),(R u127 Z3164 127),(R Z4771 u84 84)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z7119 u35 35) u74 74) u94 94),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,Z2344,Z3378,Z5135⟩,⟨⟨Z1248,(R Z7587 u94 94),Z1248,Z1248⟩,(R u113 Z2569 113),Z3759,Z5579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1298,(R (R (R Z7847 u44 44) u52 52) u108 108),Z1298,Z1298⟩,(R (R Z2699 u84 84) u100 100),Z3861⟩,⟨⟨(R u15 Z308 15),(R (R Z6126 u74 74) u94 94),(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1494 u94 94),(R u63 Z3024 63),Z4458⟩,⟨⟨Z688,(R (R Z6818 u4 4) u94 94),Z688,Z688⟩,(R Z2024 u104 104),(R u63 Z3235 63),Z4837⟩,⟨⟨(R Z914 u84 84),(R Z7235 u52 52),(R Z914 u84 84),(R Z914 u84 84)⟩,(R u106 Z2392 106),Z3510,(R Z5224 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5748,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1336 u94 94),(R u63 Z2815 63),Z4002⟩,⟨⟨(R Z401 u104 104),(R (R Z6330 u44 44) u108 108),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u63 (R u15 Z1569 15) 63),(R Z3093 u52 52),Z4550⟩,⟨⟨(R u15 Z732 15),(R Z6886 u74 74),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u106 Z2110 106),(R u127 Z3261 127),(R Z4875 u38 38)⟩,⟨⟨(R Z1046 u22 22),(R Z7305 u118 118),(R Z1046 u22 22),(R Z1046 u22 22)⟩,(R (R Z2502 u104 104) u108 108),Z3561,(R Z5288 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5815 u38 38),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1392,(R u49 Z2920 49),Z4170⟩,⟨⟨(R u15 Z524 15),(R (R Z6654 u44 44) u108 108),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3122 u108 108),Z4726⟩,⟨⟨(R u79 Z757 79),(R (R Z7050 u52 52) u74 74),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2241,(R u127 Z3296 127),(R Z5059 u84 84)⟩,⟨⟨(R Z1154 u24 24),(R Z7412 u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2533 113),Z3635,Z5531⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z5869,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,(R u76 Z1426 76),(R Z2989 u42 42),Z4350⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R (R Z6745 u4 4) u52 52) u74 74),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,Z1911,Z3177,(R Z4780 u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z7165 u44 44) u74 74) u108 108) u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2351,Z3397,Z5146⟩,⟨⟨Z1268,(R (R (R Z7638 u44 44) u94 94) u108 108),Z1268,Z1268⟩,(R u113 Z2621 113),Z3765,Z5584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5702,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1302,(R u49 Z2719 49),Z3874⟩,⟨⟨(R u79 Z328 79),Z6174,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1499,(R u63 Z3037 63),(R Z4478 u38 38)⟩,⟨⟨Z695,(R (R (R Z6836 u4 4) u52 52) u94 94),Z695,Z695⟩,Z2029,(R u63 Z3242 63),Z4848⟩,⟨⟨Z936,(R (R Z7245 u52 52) u94 94),Z936,Z936⟩,Z2401,Z3522,(R (R Z5238 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5792 u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1355,(R u127 Z2837 127),Z4034⟩,⟨⟨(R u1 Z426 1),(R (R Z6430 u44 44) u108 108),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u127 (R u79 Z1595 79) 127),(R (R Z3097 u44 44) u52 52),(R Z4610 u38 38)⟩,⟨⟨(R u79 Z742 79),(R Z6935 u94 94),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u106 Z2168 106),(R u63 Z3268 63),Z4881⟩,⟨⟨(R u86 Z1058 86),(R Z7329 u52 52),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R u49 Z2510 49),Z3578,(R Z5309 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5833,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1396,(R u113 Z2943 113),(R Z4198 u84 84)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z6680 u44 44) u52 52) u108 108),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1809,(R u63 Z3137 63),Z4756⟩,⟨⟨(R u15 Z766 15),(R (R Z7079 u52 52) u74 74),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2327,(R u127 Z3300 127),Z5103⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R u113 Z2540 113),Z3668,Z5541⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z6006 u4 4),(R u86 Z281 86),(R u86 Z281 86)⟩,(R u76 Z1436 76),(R u106 Z2997 106),Z4370⟩,⟨⟨(R u15 Z634 15),(R (R (R Z6759 u4 4) u44 44) u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1920,Z3197,Z4809⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7175,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R u106 Z2375 106),Z3420,(R Z5161 u38 38)⟩,⟨⟨Z1286,(R (R Z7657 u35 35) u52 52),Z1286,Z1286⟩,(R u113 Z2632 113),Z3813,Z5606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5717 u38 38),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1306,(R u113 Z2744 113),Z3883⟩,⟨⟨(R u79 Z341 79),(R (R Z6214 u44 44) u108 108),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1506,(R u127 Z3051 127),Z4502⟩,⟨⟨(R Z719 u74 74),(R (R Z6861 u4 4) u118 118),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u40 Z2038 40),(R u127 Z3250 127),Z4855⟩,⟨⟨(R Z965 u84 84),(R (R (R Z7284 u44 44) u52 52) u108 108),(R Z965 u84 84),(R Z965 u84 84)⟩,(R u63 (R u15 Z2421 15) 63),Z3539,(R Z5257 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5803 u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1364,(R u127 Z2847 127),Z4130⟩,⟨⟨(R u65 Z450 65),(R Z6483 u52 52),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1627 u24 24),Z3108,Z4678⟩,⟨⟨(R u79 Z746 79),(R (R (R Z6987 u44 44) u94 94) u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u106 (R (R Z2187 u74 74) u98 98) 106),(R u63 Z3272 63),Z4895⟩,⟨⟨(R u86 Z1108 86),(R (R Z7350 u52 52) u94 94),(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u113 Z2525 113),Z3614,(R Z5477 u38 38)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5853,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1403,(R u113 Z2953 113),(R Z4234 u84 84)⟩,⟨⟨(R u79 Z557 79),(R Z6710 u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1814 u100 100),(R u127 Z3153 127),Z4763⟩,⟨⟨(R u79 Z787 79),(R (R Z7107 u74 74) u94 94),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2338,Z3324,Z5113⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z7577,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R u49 Z2548 49),Z3739,(R Z5558 u38 38)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z6054,(R u86 Z287 86),(R u86 Z287 86)⟩,Z1452,(R u106 Z3005 106),Z4406⟩,⟨⟨(R u79 Z648 79),(R (R Z6776 u4 4) u52 52),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R (R Z1971 u98 98) u104 104) u118 118),Z3215,Z4818⟩,⟨⟨Z864,(R Z7186 u118 118),Z864,Z864⟩,Z2382,Z3458,Z5178⟩,⟨⟨Z1290,(R (R Z7685 u52 52) u118 118),Z1290,Z1290⟩,(R u113 Z2636 113),Z3830,Z5643⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5658,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1295,(R (R Z7732 u94 94) u118 118),Z1295,Z1295⟩,(R (R Z2696 u84 84) u100 100),Z3854⟩,⟨⟨(R u86 Z292 86),Z6098,(R u86 Z292 86),(R u86 Z292 86)⟩,Z1467,(R u106 Z3010 106),(R Z4434 u38 38)⟩,⟨⟨(R u79 Z660 79),(R (R Z6807 u4 4) u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2015,(R (R Z3229 u94 94) u118 118),Z4827⟩,⟨⟨(R Z889 u22 22),Z7226,(R Z889 u22 22),(R Z889 u22 22)⟩,Z2388,Z3493,Z5192⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5738,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1323,(R (R Z2779 u22 22) u38 38),Z3990⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z6243,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,Z1516,(R u127 Z3063 127),Z4534⟩,⟨⟨(R u15 Z727 15),(R (R Z6882 u4 4) u52 52),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u40 (R u36 Z2049 36) 40),(R u127 Z3257 127),(R Z4871 u38 38)⟩,⟨⟨(R (R (R Z996 u4 4) u24 24) u52 52),(R Z7296 u94 94),(R (R (R Z996 u4 4) u24 24) u52 52),(R (R (R Z996 u4 4) u24 24) u52 52)⟩,Z2454,Z3557,(R (R Z5281 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5811 u38 38),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1388,(R u88 Z2892 88),(R Z4154 u38 38)⟩,⟨⟨(R Z484 u42 42),(R (R (R Z6584 u35 35) u44 44) u108 108),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u88 Z1650 88),Z3119,Z4714⟩,⟨⟨(R u79 Z752 79),(R Z7041 u74 74),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2237 u108 108),(R u127 Z3293 127),Z4901⟩,⟨⟨Z1142,Z7376,Z1142,Z1142⟩,(R u113 Z2530 113),Z3619,Z5520⟩⟩,⟨⟨⟨Z244,Z5864,Z244,Z244⟩,Z1421,Z2966,Z4322⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R Z6731 u4 4) u74 74),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,Z1899,(R u127 Z3165 127),(R Z4773 u84 84)⟩,⟨⟨(R u79 Z793 79),(R (R (R (R Z7123 u44 44) u74 74) u94 94) u108 108),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2345,Z3380,Z5136⟩,⟨⟨Z1259,(R (R (R Z7625 u44 44) u108 108) u118 118),Z1259,Z1259⟩,(R u113 Z2571 113),Z3760,Z5581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5662,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1299,Z2700,Z3863⟩,⟨⟨(R u15 Z314 15),(R (R (R Z6150 u44 44) u74 74) u108 108),(R u15 Z314 15),(R u15 Z314 15)⟩,(R Z1495 u94 94),(R u63 Z3025 63),Z4466⟩,⟨⟨Z690,(R (R (R Z6824 u4 4) u44 44) u108 108),Z690,Z690⟩,(R Z2025 u104 104),(R u63 Z3237 63),Z4838⟩,⟨⟨Z917,(R Z7236 u118 118),Z917,Z917⟩,(R u106 Z2393 106),Z3512,(R (R Z5226 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z5749,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,(R (R Z1337 u74 74) u94 94),(R u63 Z2824 63),Z4006⟩,⟨⟨Z406,Z6346,Z406,Z406⟩,(R u63 (R u15 Z1572 15) 63),(R Z3094 u44 44),(R Z4590 u38 38)⟩,⟨⟨(R u15 Z735 15),(R Z6888 u74 74),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u106 Z2112 106),(R u127 Z3263 127),Z4878⟩,⟨⟨(R Z1048 u22 22),(R Z7321 u94 94),(R Z1048 u22 22),(R Z1048 u22 22)⟩,(R Z2503 u108 108),Z3572,(R Z5291 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5823,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1393,(R u49 Z2921 49),Z4174⟩,⟨⟨(R u15 Z529 15),Z6670,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u113 (R u65 Z1705 65) 113),(R Z3123 u108 108),(R Z4751 u84 84)⟩,⟨⟨(R u15 Z760 15),(R Z7052 u74 74),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2318,(R u127 Z3297 127),(R Z5061 u84 84)⟩,⟨⟨(R u88 Z1156 88),(R Z7423 u94 94),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u113 Z2534 113),Z3637,(R Z5533 u38 38)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z5870,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,(R u76 Z1430 76),(R Z2990 u42 42),Z4354⟩,⟨⟨Z618,(R (R Z6747 u4 4) u74 74),Z618,Z618⟩,Z1912,Z3194,(R Z4781 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z7166 u44 44) u74 74) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2352,Z3412,Z5147⟩,⟨⟨Z1282,(R (R Z7640 u52 52) u94 94),Z1282,Z1282⟩,(R u113 Z2622 113),Z3773,Z5586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5704,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1303,(R u113 Z2738 113),Z3875⟩,⟨⟨(R u79 Z331 79),Z6182,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1501,(R u127 Z3045 127),Z4482⟩,⟨⟨Z706,(R (R (R Z6837 u4 4) u94 94) u118 118),Z706,Z706⟩,(R u40 (R u36 Z2035 36) 40),(R u63 Z3247 63),(R Z4850 u38 38)⟩,⟨⟨Z937,(R Z7247 u94 94),Z937,Z937⟩,(R u63 (R u15 Z2411 15) 63),Z3524,(R Z5243 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5793 u38 38),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1356,(R u127 Z2840 127),Z4038⟩,⟨⟨(R u65 Z446 65),Z6434,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u127 (R u79 Z1598 79) 127),Z3099,(R Z4618 u38 38)⟩,⟨⟨(R u79 Z743 79),Z6945,(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R u63 Z3269 63),Z4882⟩,⟨⟨Z1075,(R Z7330 u118 118),Z1075,Z1075⟩,(R u49 Z2511 49),Z3579,Z5419⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5834,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1398,(R u113 Z2946 113),(R Z4206 u84 84)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z6682 u44 44) u108 108) u118 118),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1810,(R u63 Z3140 63),Z4757⟩,⟨⟨(R u15 Z767 15),(R (R Z7096 u74 74) u94 94),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2328,Z3317,Z5104⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z7488 u118 118),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,Z2541,Z3733,(R Z5555 u38 38)⟩⟩,⟨⟨⟨Z282,(R (R (R Z6011 u4 4) u44 44) u108 108),Z282,Z282⟩,(R u76 Z1439 76),Z2998,Z4374⟩,⟨⟨(R u79 Z645 79),(R (R Z6761 u4 4) u52 52),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1922,Z3200,Z4813⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7177 u94 94),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2379 106),Z3451,(R Z5162 u38 38)⟩,⟨⟨Z1287,(R Z7675 u52 52),Z1287,Z1287⟩,(R u113 Z2633 113),Z3816,(R Z5621 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5721 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1307,(R u113 Z2745 113),Z3885⟩,⟨⟨(R u79 Z343 79),(R (R Z6215 u44 44) u108 108),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1507,(R u127 Z3056 127),Z4506⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R (R (R Z6875 u4 4) u44 44) u52 52) u108 108),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,(R u40 Z2039 40),(R u127 Z3252 127),Z4856⟩,⟨⟨(R Z966 u84 84),(R (R Z7286 u44 44) u108 108),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u127 (R u79 Z2437 79) 127),Z3540,(R (R Z5259 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5807 u38 38),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1366,(R u127 Z2849 127),Z4134⟩,⟨⟨(R u65 Z452 65),(R Z6486 u118 118),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1628 u24 24),Z3110,Z4694⟩,⟨⟨(R u79 Z747 79),(R Z6991 u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R u63 Z3273 63),Z4896⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),(R (R Z7351 u94 94) u118 118),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,(R u113 Z2526 113),Z3615,Z5503⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5855,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1405,(R u113 Z2955 113),(R Z4238 u84 84)⟩,⟨⟨(R u76 Z599 76),(R Z6718 u4 4),(R u76 Z599 76),(R u76 Z599 76)⟩,(R Z1815 u100 100),(R u127 Z3154 127),Z4764⟩,⟨⟨(R u79 Z788 79),(R (R (R Z7113 u44 44) u74 74) u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2339,Z3325,Z5114⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z7584 u94 94),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u49 (R u34 Z2549 34) 49),Z3741,Z5562⟩⟩,⟨⟨⟨Z288,(R Z6058 u94 94),Z288,Z288⟩,Z1455,Z3006,Z4410⟩,⟨⟨(R u79 Z656 79),(R Z6780 u4 4),(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1972 u98 98) u104 104),(R Z3224 u118 118),Z4822⟩,⟨⟨Z878,(R Z7191 u94 94),Z878,Z878⟩,Z2384,Z3460,Z5183⟩,⟨⟨Z1291,(R Z7687 u118 118),Z1291,Z1291⟩,Z2678,Z3842,Z5647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16145 ok16145)
