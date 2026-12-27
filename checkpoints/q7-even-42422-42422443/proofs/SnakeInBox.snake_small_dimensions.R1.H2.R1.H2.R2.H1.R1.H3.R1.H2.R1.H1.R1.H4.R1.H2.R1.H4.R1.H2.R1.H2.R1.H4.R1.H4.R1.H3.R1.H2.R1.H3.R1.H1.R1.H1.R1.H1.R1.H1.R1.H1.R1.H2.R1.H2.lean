import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s33692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260771) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 95667980976156) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 14764728412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091597) (lf 97867675353126) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79791760605864921497911300) (lf 13087506460) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1966224) (lf 1008905279020367912) (lf 1966224) (lf 1966224)) (node (lf 5973401625) (lf 115457848393736) (lf 5973401625) (lf 5973401625)) (node (lf 70926621122617) (lf 11946229810) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1187857) (lf 131952334995520) (lf 1187857) (lf 1187857)) (node (lf 66524279119897) (lf 13690830912) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369885) (lf 120955675049996) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 909835981346619460) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 1080949679992307736) (lf 12550627467) (lf 12550627467)) (node (lf 127008023060679) (lf 918836583665762362) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852630117) (lf 7969939277134040809492) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 950376) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 7527082315773431414812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 8707493781512778776584) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943823) (lf 108862791794726) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033287691) (lf 1597480) (lf 5033287691) (lf 5033287691)) (node (lf 31339638579237) (lf 918844280247222312) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526426767385) (lf 6272559594774731063308) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056315) (lf 990893079265837112) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1135020368882270286) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 117661435084876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 738671710534139924) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 15838576708) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230797) (lf 13422362648) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745221) (lf 1135017065582231616) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 8707610890496253411364) (lf 16577781927) (lf 16577781927)) (lf 3244349))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 10920724715757726105608) (lf 7527172387765978988572) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 6241853509) (lf 8117315064743311228936) (lf 6241853509) (lf 6241853509)) (node (lf 1990771) (lf 93465468174378) (lf 1990771) (lf 1990771))) (node (node (lf 81000833945388945089052676) (lf 13691543628) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 64325524299797) (lf 1008926169741606952) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 738667311682322444) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 990893080876646456) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 810733704834072708) (lf 1117024662070427760) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221977629) (lf 131956025983066) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564942040) (lf 801722104512135188) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293453) (lf 7748542346939895201862) (lf 3293453) (lf 3293453))) (node (node (lf 188431) (lf 109955995140120) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 9298077857433082495048) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205353373736) (lf 11006345252) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 1597464) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 12482723880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311441748167) (lf 990866690986704904) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147507) (lf 129753781469226) (lf 8121147507) (lf 8121147507))) (node (node (lf 918820095354028164) (lf 918841538044854318) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16577405079) (lf 112162266251316) (lf 16577405079) (lf 16577405079)) (node (lf 68725987057755) (lf 9395732492) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 14093533244) (lf 1056887) (lf 1056887))) (node (node (lf 84626873552489231146975240) (lf 123154966773776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 565315) (lf 1008905279020466228) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 972858889278619668) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 990902976481296458) (lf 3522845) (lf 3522845))) (node (node (lf 4362346521) (lf 1117010363385823256) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688525) (lf 9150593984532266614870) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 11006705700) (lf 15772246187) (lf 15772246187)) (lf 3539287)))) (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 10773348927599102173218) (lf 109961632350236) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 113813078204559) (lf 950367) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218402152652) (lf 8707691956389057855526) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 79174032212100) (lf 927848736091652124) (lf 79174032212100) (lf 79174032212100)) (node (lf 11289920812058490978322) (lf 900822184887795752) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 66526426882121) (lf 129751499767816) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 8707836078174203740210) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971784712) (lf 1080973874818842696) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279021593) (lf 15033172032) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103053766861) (lf 7969939272735994298380) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034785) (lf 1062958370958917700) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 109955994943512) (lf 1286173) (lf 1286173)) (node (lf 127008023044231) (lf 8043681238323460374586) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564517) (lf 8117540251321749930004) (lf 7852564517) (lf 7852564517)) (node (lf 3326251) (lf 990907374527807570) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 9297969746852769595420) (lf 15503515783) (lf 15503515783)) (node (lf 1089988771729391762) (lf 7748299118475156291592) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16040714415) (lf 129753513033766) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 119857706909736) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834773) (lf 1080973869248479272) (lf 33538661834773) (lf 33538661834773)) (node (lf 136904298930377) (lf 666609715228344332) (lf 136904298930377) (lf 136904298930377)) (node (lf 8255135803) (lf 7969885253729721565240) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 1117010368419266646) (lf 12013756563) (lf 12013756563)) (node (lf 138001260044443) (lf 138552156323916) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 7748380189865518874644) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 115455700910148) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 14630469656) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101460469257547055112) (lf 1135019264605519936) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 62129454243881) (lf 801730897652367396) (lf 62129454243881) (lf 62129454243881)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 9150485866255372320796) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5973254165) (lf 93467615510536) (lf 5973254165) (lf 5973254165)) (node (lf 7718199347) (lf 945849385739649066) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887797112474236461060) (lf 14631067738) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 99517816152213) (lf 1117024657037197352) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003407855819) (lf 747674510937079820) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 557116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 810733704834072708) (lf 9663873040) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11658900736126696767540) (lf 136354475212896) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1153045214564909216) (lf 7748461254658811691028) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 13288505414) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 123151745286168) (lf 1319055) (lf 1319055)) (node (lf 120410282221707) (lf 9298140907827865796680) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742795) (lf 90167738597412) (lf 7315742795) (lf 7315742795)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 112163272884248) (lf 13355835527) (lf 13355835527)) (node (lf 16040452267) (lf 13825065000) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 909801896486141960) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 990885384295252010) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 1080971124630487086) (lf 5301739535) (lf 5301739535)) (node (lf 16577257623) (lf 131953475846196) (lf 16577257623) (lf 16577257623)) (node (lf 6241869853) (lf 909804095509397516) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 15838576700) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210760) (lf 7379535378184181071888) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1630403) (lf 8043681235024925491252) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 81371645640724) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 120960372670546) (lf 3178789) (lf 3178789))) (node (node (lf 6510092321) (lf 1117024657037197336) (lf 6510092321) (lf 6510092321)) (node (lf 59928551661581) (lf 14966489108) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 945846089486581796) (lf 68727060930637) (lf 68727060930637)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436549) (lf 119857237147676) (lf 125906229436549) (lf 125906229436549)) (node (lf 1071978770998050958) (lf 6051162634893771505672) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1957999) (lf 91266444918822) (lf 1957999) (lf 1957999))) (node (node (lf 109960827576454) (lf 1008895937198424092) (lf 109960827576454) (lf 109960827576454)) (node (lf 16308936883) (lf 109955995140136) (lf 16308936883) (lf 16308936883)) (node (lf 8120967257) (lf 972852293282758664) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955257345633878072) (lf 12348522552) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731940489) (lf 981896882039767116) (lf 9731940489) (lf 9731940489)) (node (lf 16644513972) (lf 112163608428616) (lf 16644513972) (lf 16644513972)) (node (lf 123709890863261) (lf 972854493111320588) (lf 123709890863261) (lf 123709890863261)) (node (lf 8657838145) (lf 972888576092618820) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 123151745089560) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466154191170060422) (lf 9298077849736501100602) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 990873288862040084) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 1062968266563846232) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 8855274910680699322396) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852466259) (lf 90169080578056) (lf 7852466259) (lf 7852466259)) (node (lf 13577380161132323242088) (lf 990883184466690086) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 11678277678) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412501) (lf 1008918473160097832) (lf 64324987412501) (lf 64324987412501)) (node (lf 1117015867454570696) (lf 8117234002149041668108) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980598971) (lf 120958627840056) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 1080983768276009050) (lf 1220629) (lf 1220629)) (node (lf 137451504222362) (lf 136353267253326) (lf 137451504222362) (lf 137451504222362)) (node (lf 1843297) (lf 765693305077186580) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 118754235842628) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084556) (lf 16912449560) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118760746303624) (lf 1135030259721961536) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642313) (lf 801730901410463780) (lf 66528037642313) (lf 66528037642313)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 117660831105059) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 9298077833243826683932) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7852498965) (lf 7969822176946659196936) (lf 7852498965) (lf 7852498965)) (node (lf 16846315699) (lf 1062942977796112426) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720901) (lf 16107462768) (lf 86321394720901) (lf 86321394720901)) (node (lf 101167217918100) (lf 109962840309806) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675210) (lf 828739301277106188) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 6979878972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237139) (lf 85771570872336) (lf 1237139) (lf 1237139)) (node (lf 516155) (lf 138555109113976) (lf 516155) (lf 516155)) (node (lf 942183) (lf 9932603412) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 118760812511306) (lf 3293461) (lf 3293461))) (node (node (lf 1237135) (lf 963880277192015896) (lf 1237135) (lf 1237135)) (node (lf 8634004080183119200394) (lf 9150548943038434689100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 90166933356580) (lf 16040960235) (lf 16040960235)) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 119859854393368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 16107044904) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191327264458147414166) (lf 990866690986770440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023667) (lf 11945869362) (lf 2023667) (lf 2023667))) (node (node (lf 11745239183) (lf 102265520652346) (lf 11745239183) (lf 11745239183)) (node (lf 135252279607446) (lf 109963645616186) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510321741) (lf 990868890010025996) (lf 6510321741) (lf 6510321741)) (node (lf 2105583) (lf 115455700910140) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 7527172381168909221904) (lf 6107144219) (lf 6107144219)) (node (lf 97926681079912863791333380) (lf 7896125296833490157620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 909808495569223700) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 120960775323736) (lf 3309861) (lf 3309861))) (node (node (lf 123156108116112) (lf 85766202261532) (lf 123156108116112) (lf 123156108116112)) (node (lf 121509793849485) (lf 557119) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314408012) (lf 990882084955062308) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 1026919682161262724) (lf 138548935098396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107619411) (lf 7453115184498247565320) (lf 6107619411) (lf 6107619411)) (node (lf 16175194347) (lf 945847186716393510) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812045835) (lf 1134996726765027356) (lf 1812045835) (lf 1812045835)) (node (lf 16308986035) (lf 119852807749672) (lf 16308986035) (lf 16308986035)) (node (lf 8120901657) (lf 990866692597579784) (lf 8120901657) (lf 8120901657)) (node (lf 140754200477880) (lf 101162854875192) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3422724115) (lf 963883583041880142) (lf 3422724115) (lf 3422724115)) (node (lf 33539064422427) (lf 131954818023496) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008927827197264028) (lf 90169885884436) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 17249018097) (lf 14093533252) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280084) (lf 11677319192) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 918844280247222336) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 747687702123823140) (lf 6912794663) (lf 6912794663)) (node (lf 3326259) (lf 1062970466124005468) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 1008892084880932892) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241804309) (lf 738665113464373256) (lf 6241804309) (lf 6241804309)) (node (lf 1657395039200706664) (lf 101166478721066) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7453250302387237781643) (lf 1335360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 1008919572671741992) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357961242) (lf 6125057699778824273932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 8117513249515194957880) (lf 16846250171) (lf 16846250171))) (node (node (lf 3557007381) (lf 1080987066810892384) (lf 3557007381) (lf 3557007381)) (node (lf 68723839311931) (lf 131955757547606) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 801722102096216084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293449) (lf 120954064437316) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 1008905279020367896) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 7600977402648716738632) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820840) (lf 8117396144929766834212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227973))) (node (node (node (lf 2617319431) (lf 1008913528579162128) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 9298239962830412316700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 909801896486076424) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 115460130095146) (lf 8121131061) (lf 8121131061))) (node (node (lf 702640716170477700) (lf 16644595832) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606359) (lf 136351119769646) (lf 12416606359) (lf 12416606359)) (node (lf 9224371956382669815962) (lf 8117396131735627300876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606910172) (lf 108858631045180) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1761431) (lf 102264245534736) (lf 1761431) (lf 1761431)) (node (lf 96718788228421268288241696) (lf 9297996781644673400884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 81371645575188) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 13556940874) (lf 3473689) (lf 3473689))) (node (node (lf 2214830097) (lf 1008918473160097816) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688581) (lf 9298140910026889052236) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 111061680865316) (lf 16040943819) (lf 16040943819)) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 136352529055768) (lf 40133852274697) (lf 40133852274697)) (node (lf 1966254) (lf 900818886352863272) (lf 1966254) (lf 1966254)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 11945934898) (lf 2039929) (lf 2039929))) (node (node (lf 11745222791) (lf 1135009371618508858) (lf 11745222791) (lf 11745222791)) (node (lf 35737953542169) (lf 131953878499386) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555702301) (lf 108861046964236) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958111) (lf 118755041148988) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 837755296490422296) (lf 12550643867) (lf 12550643867)) (node (lf 98531217821732469624815622) (lf 8265123228703135580212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 120956211920916) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 14764802140) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 1008892084880736284) (lf 417827) (lf 417827)) (node (lf 120960038027404) (lf 13556768842) (lf 120960038027404) (lf 120960038027404)) (node (lf 132507057873101) (lf 1062939679798427684) (lf 132507057873101) (lf 132507057873101)) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 98966515908636) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339913230) (lf 852063) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590605) (lf 828753594928267302) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 79791760605869319544422404) (lf 837759151358033948) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1466419) (lf 1080962874132037672) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 118756383326216) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 129754318340146) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9346855575561) (lf 138549404860480) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953443865) (lf 13825065024) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890977997) (lf 9396092940) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067553) (lf 13288128580) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 327704) (lf 14698111115) (lf 14698111115)) (node (lf 118210990497927) (lf 1008908577555349562) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315693637) (lf 8117513229723985657876) (lf 7315693637) (lf 7315693637)) (node (lf 3244331) (lf 15838642284) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 8043591149838238384156) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 133605092909203) (lf 666607515668217864) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040943791) (lf 118758396592166) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033385995) (lf 112161125400616) (lf 5033385995) (lf 5033385995)) (node (lf 31339638579221) (lf 963880277192015912) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709622509769) (lf 6567707499954620760076) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389615707) (lf 101162049634360) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 981902379597906006) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 123158993305676) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 747678906030800916) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 950340) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 13690830872) (lf 88521223348365) (lf 88521223348365)) (node (lf 48933166948361) (lf 927853678659469376) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 747687705881919524) (lf 15503777959) (lf 15503777959)) (lf 3277117))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 8043681221830785957916) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7852499033) (lf 8707610875103090622472) (lf 7852499033) (lf 7852499033)) (node (lf 7852679251) (lf 891806189405896746) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887797105876965343236) (lf 13825761358) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64324987297813) (lf 1080987063388209192) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139083) (lf 6789149493632830849036) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366077) (lf 1062950674377801784) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85771907383428) (lf 1135039058432458864) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311925) (lf 136354072559706) (lf 68723839311925) (lf 68723839311925)) (node (lf 1013431976714764448) (lf 828743699323617300) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326221) (lf 118760544075846) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614215221262) (lf 112155286831128) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416455883) (lf 8265105225299742343240) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 972867685371576356) (lf 1925227) (lf 1925227)) (lf 3342663))) (node (node (node (lf 11208302727) (lf 107214866432024) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 524328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804250415315) (lf 74773770502152) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147495) (lf 11409457194) (lf 8121147495) (lf 8121147495))) (node (node (lf 918820095555379332) (lf 963877534318641198) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12013854871) (lf 117659824472116) (lf 12013854871) (lf 12013854871)) (node (lf 53332555816989) (lf 76972793757708) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 14496235580) (lf 1056879) (lf 1056879))) (node (node (lf 84628054144109948558278664) (lf 131951059927056) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 581699) (lf 1080962874132135988) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 990873288056537108) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 111058459885642) (lf 3359007) (lf 3359007))) (node (node (lf 6509830169) (lf 1135024762163740696) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710733) (lf 9150666047623862812768) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 129753378816036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359067)))) (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 10773348921001831055364) (lf 112160655638556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532684431) (lf 1826932) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399416012) (lf 91264028999718) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 900799099506311300) (lf 963877533110681628) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 92487031319405306755432466) (lf 918836583665713192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106505241) (lf 9127755784) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950812216) (lf 972875383832248370) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224996691971768328) (lf 1117002671837872200) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11511308769138242388008) (lf 16107044928) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 121510733389981) (lf 8117513225325939146764) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034753) (lf 108859436351556) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537051025429) (lf 112155286634520) (lf 33537051025429) (lf 33537051025429)) (node (lf 8486466157489772093634) (lf 8265042167208377647162) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6778560549) (lf 972858890352525332) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 115456506396754) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 837755296893321244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1089990970752647314) (lf 8707529810309797806088) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8855513644349823500462) (lf 11141021734) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 119859854393384) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299827) (lf 1117002666804314152) (lf 64325524299827) (lf 64325524299827)) (node (lf 123159866687688) (lf 7453151215494289850380) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980599027) (lf 111063023042616) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 1135024766928781398) (lf 14161240211) (lf 14161240211)) (node (lf 102816283967642) (lf 117661569302606) (lf 102816283967642) (lf 102816283967642)) (node (lf 1827035) (lf 747678908983590932) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 1062964968028782660) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 15033171992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12101532535098123534344) (lf 1117005965339246656) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66527500755017) (lf 97867541135396) (lf 66527500755017) (lf 66527500755017)) (lf 3440961))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 9298059818845317169180) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852466197) (lf 97865662087176) (lf 7852466197) (lf 7852466197)) (node (lf 16577880275) (lf 972870983906525226) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720907) (lf 14631329882) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716973625493) (lf 1135039055815114792) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410684874907) (lf 765688907030675468) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 115454224400444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 98966516703364) (lf 79169132363792) (lf 98966516703364) (lf 98966516703364)) (node (lf 11658900734477227950108) (lf 138553498501216) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 843877) (lf 8117396136133673811988) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 972886378143219782) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 131948912050200) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 8855446071655795523656) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 11006410788) (lf 7315742763) (lf 7315742763)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 113262784528408) (lf 11208417415) (lf 11208417415)) (node (lf 11745419407) (lf 14362001448) (lf 11745419407) (lf 11745419407)) (node (lf 135804116164807) (lf 9127362568) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 93466273841194) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 98966985769012) (lf 5301985295) (lf 5301985295)) (node (lf 101167016493206) (lf 136351522422836) (lf 101167016493206) (lf 101167016493206)) (node (lf 68725718605901) (lf 9395798028) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457138689183988937637950) (lf 950332) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84628054252200188107194376) (lf 8264979093723850162192) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1663171) (lf 8265042163909842763828) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 108861583835156) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 14093713490) (lf 3195173) (lf 3195173))) (node (node (lf 10805813393) (lf 10469310492) (lf 10805813393) (lf 10805813393)) (node (lf 59929625468941) (lf 11409285162) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630988) (lf 972867686445547556) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3260781) (lf 1106053) (lf 1106053)) (node (lf 98967120789636) (lf 123155772080156) (lf 98967120789636) (lf 98967120789636)) (node (lf 1071978770998018190) (lf 6124949611188743929864) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211023) (lf 91267250225190) (lf 7584211023) (lf 7584211023))) (node (node (lf 109960827576452) (lf 1008913529384468508) (lf 109960827576452) (lf 109960827576452)) (node (lf 102816485367955) (lf 112155286831144) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510288921) (lf 8707836055084459556872) (lf 6510288921) (lf 6510288921)) (node (lf 136905775325369) (lf 945857082320977976) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715085) (lf 1008918479804039244) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 113263120072776) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 6125057704176870785044) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 111057654333508) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 131948911853592) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489704943750) (lf 9298167921729048674362) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 8707854076080038838292) (lf 7047274567) (lf 7047274567)) (node (lf 3227955) (lf 118755041280088) (lf 3227955) (lf 3227955)))) (node (node (node (lf 872488965) (lf 3473785) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 9150422815860589019164) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973368853) (lf 7969732104954111623176) (lf 5973368853) (lf 5973368853)) (node (lf 1657386792662171752) (lf 1062940778773151782) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476885643) (lf 12080930868) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286629) (lf 1080976068271767592) (lf 33538930286629) (lf 33538930286629)) (node (lf 136354476007624) (lf 666609717644263436) (lf 136354476007624) (lf 136354476007624)) (node (lf 16846315739) (lf 12348883000) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004497941) (lf 1080983770423492698) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126002723126591642) (lf 138552290541646) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12987084341976450695256) (lf 7453250299084138692628) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3383707) (lf 118755041148996) (lf 3383707) (lf 3383707))) (node (node (lf 990878240020267148) (lf 98960341893144) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13490503816) (lf 1117024657037197376) (lf 13490503816) (lf 13490503816)) (node (lf 66528037642281) (lf 828752495416639524) (lf 66528037642281) (lf 66528037642281)) (lf 3547567))) (node (node (node (lf 738671712145571973) (lf 10939924496) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1053944579064422562) (lf 8265123215508996046876) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7852302357) (lf 8117396129536604045320) (lf 7852302357) (lf 7852302357)) (node (lf 16309182643) (lf 93466273546282) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787525) (lf 16107044931) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517749035156) (lf 117659421818926) (lf 99517749035156) (lf 99517749035156)) (node (lf 8191345281055680184474) (lf 828739301813977100) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224653533) (lf 7785185340) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642899) (lf 702640711002193936) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 7379535397975390371892) (lf 516143) (lf 516143)) (node (lf 843843) (lf 945837291111677972) (lf 843843) (lf 843843)) (node (lf 3326229) (lf 120959835799626) (lf 3326229) (lf 3326229))) (node (node (lf 999887088542466190) (lf 1008916274136809496) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8634058123378647646346) (lf 9298122895628379537484) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846266603) (lf 1062939679261229092) (lf 16846266603) (lf 16846266603)) (lf 3490127))) (node (node (node (lf 1122313) (lf 123156241842200) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 16643981352) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061571222) (lf 1062924286098440200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 990889780730888242) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892722831) (lf 918841538850160698) (lf 13892722831) (lf 13892722831)) (node (lf 135251876954262) (lf 112162668904506) (lf 135251876954262) (lf 135251876954262)) (node (lf 8389402717) (lf 76972793823244) (lf 8389402717) (lf 8389402717)) (node (lf 2056439) (lf 115456506216508) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 9298167898639304491024) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 8043699249423435006004) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 8707773011286746021908) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 14496366680) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 900805692213231644) (lf 303139) (lf 303139)) (node (lf 130305886871693) (lf 778308) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 990882085760368676) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 6862999529118679597084) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839151123) (lf 76974940848136) (lf 5839151123) (lf 5839151123)) (node (lf 16175194343) (lf 91266444984358) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 1135014318951071772) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 123151745286184) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769417) (lf 1062924286098735112) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905708208312) (lf 12348588088) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5570453523) (lf 981897981551394894) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232299) (lf 136352864600136) (lf 67624059232299) (lf 67624059232299)) (node (lf 1135030266232520860) (lf 7748371182666264117268) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018081) (lf 14496235588) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280076) (lf 12080021528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 1008916274136809536) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 91270471270436) (lf 16040911047) (lf 16040911047)) (node (lf 3277113) (lf 129750157590632) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 1080949679992602652) (lf 57728185999397) (lf 57728185999397)) (node (lf 7852417093) (lf 747672308961034248) (lf 7852417093) (lf 7852417093)) (node (lf 16175194349) (lf 93463052255274) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 1597504) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 1008923970718318632) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 6789140486433576091660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 945857084602859576) (lf 16846119099) (lf 16846119099))) (node (node (lf 83417800140907063963435012) (lf 1080987068958376032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33539064504349) (lf 136353804124246) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450662432) (lf 7453286327881157722132) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326217) (lf 129749620686916) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 1080962874132037656) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 8265060189303468556360) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807456308923179341512744) (lf 828752498369429540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 1080971122617221136) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9298275991627431346204) (lf 1433647) (lf 1433647)) (node (lf 103366625961301253300994070) (lf 9127297032) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 118758665027626) (lf 8389566517) (lf 8389566517))) (node (node (lf 7526974222789667537028) (lf 16912769148) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577405107) (lf 102266661453876) (lf 16577405107) (lf 16577405107)) (node (lf 1810525) (lf 828739304229896204) (lf 1810525) (lf 1810525)) (node (lf 139105000063196) (lf 13556596796) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 13745439023113) (lf 9664200720) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601568) (lf 900818886352961588) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 909808493555908628) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 8117513259410799607882) (lf 3490073) (lf 3490073))) (node (node (lf 4362346525) (lf 1117004865827602456) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710789) (lf 9150593979034708475980) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 115459727441956) (lf 16040943787) (lf 16040943787)) (lf 3408215))) (node (node (node (lf 40134926016521) (lf 138551552344088) (lf 40134926016521) (lf 40134926016521)) (node (lf 16107552912) (lf 918833285130780712) (lf 16107552912) (lf 16107552912)) (node (lf 6510288983) (lf 891787500795248648) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393833) (lf 972875381953036338) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 1135014320964337722) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023605) (lf 136351925076026) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057693) (lf 111060070252556) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058960071049438) (lf 120953259130940) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14698127515) (lf 85766202163224) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 9298140896832749518900) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852597349) (lf 9932963860) (lf 7852597349) (lf 7852597349)) (node (lf 3424553) (lf 129757136912476) (lf 3424553) (lf 3424553))) (node (node (lf 1351843) (lf 1080949679992406044) (lf 1351843) (lf 1351843)) (node (lf 129756131049612) (lf 14093639762) (lf 129756131049612) (lf 129756131049612)) (node (lf 139104127639757) (lf 765703200144965670) (lf 139104127639757) (lf 139104127639757)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 102265050841116) (lf 55528894308389) (lf 55528894308389)) (node (lf 100949364644899552838074382) (lf 15838576735) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167116) (lf 101166210285606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 110510650499207) (lf 89620667170844) (lf 110510650499207) (lf 110510650499207)) (node (lf 11289668610479358230546) (lf 1135006070465789992) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 66526963769431) (lf 120955406614536) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 11946328114) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224988445433233416) (lf 963880284506996808) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023593) (lf 14362001472) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103322218715) (lf 129751768203276) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 972886377069330500) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 98959536488472) (lf 14698373275) (lf 14698373275)) (node (lf 127007083520135) (lf 1080966172667019322) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 945837292588253204) (lf 7315693605) (lf 7315693605)) (node (lf 3260715) (lf 972892976018292818) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 8264952078723155656732) (lf 11745419399) (lf 11745419399)) (node (lf 1089990970954113218) (lf 666607516205088776) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040911055) (lf 120957419880486) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033517067) (lf 113260637044776) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864371) (lf 981894675969933352) (lf 64325255864371) (lf 64325255864371)) (node (lf 136904298930391) (lf 6789068428839538032652) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615675) (lf 101162854940728) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 1008923977362178134) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 131955086458956) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 747678906567671828) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 972892974139195460) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 13825064984) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259970569) (lf 1008918473160097856) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720617126) (lf 765702100633337892) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 8265042150715703230492) (lf 1400875) (lf 1400875)) (node (lf 6241853461) (lf 765686707470549000) (lf 6241853461) (lf 6241853461)) (node (lf 7852679219) (lf 909820588183814186) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797112474236461066) (lf 13826023502) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 101716973740197) (lf 1117015860944044072) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510733373595) (lf 747674508521160716) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 108856349327420) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 98966516703378) (lf 1135039060579942512) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723839311901) (lf 138553095848026) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 828743699860488212) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375377) (lf 13288407110) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 113254932676632) (lf 1319067) (lf 1319067)) (node (lf 129206509478091) (lf 9150548940839411433544) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449976939) (lf 990882084149493796) (lf 7449976939) (lf 7449976939)) (lf 3424585))) (node (node (node (lf 13355786375) (lf 109964249595928) (lf 13355786375) (lf 13355786375)) (node (lf 11745452199) (lf 13422362664) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748119) (lf 74774575808520) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 945849388021465130) (lf 8121147479) (lf 8121147479))) (node (node (lf 1171471) (lf 981891932828155950) (lf 1171471) (lf 1171471)) (node (lf 16577355943) (lf 119858847760436) (lf 16577355943) (lf 16577355943)) (node (lf 6241869901) (lf 76973599064076) (lf 6241869901) (lf 6241869901)) (node (lf 1007735) (lf 14764703804) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210772) (lf 136349106503696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 614467) (lf 7527172400960118521908) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 81370840334356) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 1062960570519355466) (lf 3490079) (lf 3490079))) (node (node (lf 4362346513) (lf 1080987063388209176) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468997) (lf 9396019212) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 11006804004) (lf 1941613) (lf 1941613)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 88255274414891845003001860) (lf 113260167282716) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1071978770998051014) (lf 129750157590591) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135037413930598604) (lf 11140562982) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 900799099506311300) (lf 981874339434151964) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550840499) (lf 1008908577555300392) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882073) (lf 8117513223126915891208) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 990889782341763122) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956877) (lf 927853686511222860) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289616048152) (lf 16643981376) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103053766813) (lf 945832895347048460) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 13556596804) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569883) (lf 113254932480024) (lf 51131384569883) (lf 51131384569883)) (node (lf 7896134315035445444742) (lf 9298059835337991585850) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676901) (lf 8707836061681529323540) (lf 15906676901) (lf 15906676901)) (node (lf 3440943) (lf 1062964968565866578) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 31338833174565) (lf 7527109337371195686940) (lf 31338833174565) (lf 31338833174565)) (node (lf 8929206034056095482002) (lf 666607519426314248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1974385) (lf 945847188998209574) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 131952334995496) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 1135017065582231592) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354476007638) (lf 81373255860236) (lf 136354476007638) (lf 136354476007638)) (node (lf 16980599019) (lf 115461069619256) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 1008926174237950042) (lf 14161436819) (lf 14161436819)) (node (lf 137451504287914) (lf 123159127523406) (lf 137451504287914) (lf 137451504287914)) (node (lf 1827031) (lf 747678909788897300) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 115456506216516) (lf 3326211) (lf 3326211))) (node (node (lf 8117288054694580748428) (lf 16107044888) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119310502125705) (lf 1117010363385823296) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500754985) (lf 7969795170742057713700) (lf 66527500754985) (lf 66527500754985)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649227) (lf 8043699236229295472668) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852499013) (lf 828737102253850632) (lf 7852499013) (lf 7852499013)) (node (lf 16577880243) (lf 990885382684442666) (lf 16577880243) (lf 16577880243))) (node (node (lf 112709673787531) (lf 15033720928) (lf 112709673787531) (lf 112709673787531)) (node (lf 828761849185206420) (lf 1135043453861691432) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 138003407855771) (lf 93467883945996) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 118753161936956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 918813493921251344) (lf 1237015) (lf 1237015)) (node (lf 11658900736126696718364) (lf 136355548954736) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 876645) (lf 828743703081713684) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 108859436630086) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 136347495432216) (lf 1269903) (lf 1269903)) (node (lf 8634058124478226456770) (lf 9150593976835685220424) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449960491) (lf 945846087204765732) (lf 7449960491) (lf 7449960491)) (lf 3408207))) (node (node (node (lf 13355901063) (lf 117658683621400) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 14630469672) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 945830694041976840) (lf 135804116066455) (lf 135804116066455)) (node (lf 2040055) (lf 1062942978333311018) (lf 2040055) (lf 2040055))) (node (node (lf 9731956875) (lf 1080962877555081268) (lf 9731956875) (lf 9731956875)) (node (lf 135252279705766) (lf 138550545711156) (lf 135252279705766) (lf 135252279705766)) (node (lf 51133398229021) (lf 945832893065232396) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 972892974139195452) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 918813493921579024) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 8855337974269622157364) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 111060607123476) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 129756465823826) (lf 3227941) (lf 3227941))) (node (node (lf 15100813469) (lf 810733698323644444) (lf 15100813469) (lf 15100813469)) (node (lf 12249124504285601153092) (lf 11946156082) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429788193594314408036) (lf 8707836070477622345764) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1138821) (lf 1138821)) (node (lf 125356406513826) (lf 131951865233436) (lf 125356406513826) (lf 125356406513826)) (node (lf 8781650092016033906830) (lf 630578718649188360) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 909818389160558630) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 1080953531236483100) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 113254932676648) (lf 133603213615283) (lf 133603213615283)) (node (lf 8120901705) (lf 972852294088065032) (lf 8120901705) (lf 8120901705)) (node (lf 141303956054201) (lf 990893079265771576) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805715081) (lf 1080976073842098252) (lf 10805715081) (lf 10805715081)) (node (lf 33539064487979) (lf 117661166649416) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053652125) (lf 738671706776043540) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050865) (lf 1062960569982206020) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 136347495235608) (lf 51131384569869) (lf 51131384569869)) (node (lf 1646665) (lf 9298239979323086733370) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 990873289667346452) (lf 7047274535) (lf 7047274535)) (node (lf 3277107) (lf 1062968267100749912) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 9297996768450533867548) (lf 57728185999399) (lf 57728185999399)) (node (lf 6241804357) (lf 8117306057544056471560) (lf 6241804357) (lf 6241804357)) (node (lf 1657395039200723052) (lf 1062940779310055462) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624369291) (lf 12483584058) (lf 13624369291) (lf 13624369291)) (node (lf 64325524332597) (lf 1117004865827602472) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 8707529812508821061644) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 129754720993336) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946361877) (lf 1135026963804553306) (lf 1946361877) (lf 1946361877)) (node (lf 35738222026805) (lf 119861129461846) (lf 35738222026805) (lf 35738222026805)) (node (lf 12986944728738600517664) (lf 93468420816916) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178761) (lf 120953259130948) (lf 3178761) (lf 3178761))) (node (node (lf 990879889489035404) (lf 900818886352863256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118760746303624) (lf 1135039055815114816) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129453998121) (lf 101166076067876) (lf 62129453998121) (lf 62129453998121)) (lf 3178821))) (node (node (node (lf 1105927) (lf 963877532305375248) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 9298167905236374257692) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308438262711205956) (lf 74771354583048) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1126035163082014898) (lf 108863060230186) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 112710479126669) (lf 16107724912) (lf 112710479126669) (lf 112710479126669)) (node (lf 101167217803412) (lf 123156980039726) (lf 101167217803412) (lf 101167217803412)) (node (lf 9224371956933029675162) (lf 101164465455116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754468946156) (lf 13288128572) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 1237127) (lf 9664004112) (lf 1237127) (lf 1237127)) (node (lf 11806208975238779568160) (lf 8264979113515059462196) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 972858889278554132) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 13556842570) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 1117002666804314136) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 8265123241897275113548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726091) (lf 90167738662948) (lf 15906726091) (lf 15906726091)) (lf 3391829))) (node (node (node (lf 13745036271623) (lf 123158389325848) (lf 13745036271623) (lf 13745036271623)) (node (lf 16174669969) (lf 16912449576) (lf 16174669969) (lf 16174669969)) (node (lf 9076798002144061472918) (lf 74774575874056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023655) (lf 97864319991858) (lf 2023655) (lf 2023655))) (node (node (lf 11745222795) (lf 1008913531397734458) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 113262180548666) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 1062926485121695756) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 990910671452045372) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 85764591550488) (lf 10537361555) (lf 10537361555)) (node (lf 47834058006599) (lf 8265060178308352278580) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 115458653700116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 129756868477016) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 918820090991149084) (lf 319523) (lf 319523)) (node (lf 130306960629901) (lf 1826884) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788193594314358860) (lf 1062939679261524004) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 810733699129049116) (lf 1368103) (lf 1368103)) (node (lf 7718264915) (lf 7969624018563054534664) (lf 7718264915) (lf 7718264915)) (node (lf 16175194319) (lf 1062940778772856870) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 1335336) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 131948912050216) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 74774576168968) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153058410315055288) (lf 945857082321043512) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10134659219) (lf 1008919579315667022) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 138551887888456) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135028616763637916) (lf 7969732111551181389844) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17248952545) (lf 14764703812) (lf 17248952545) (lf 17248952545))) (node (node (lf 86322065875085) (lf 12482723864) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745223) (lf 1080973869248479296) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 7969741127546529169444) (lf 16040911015) (lf 16040911015)) (lf 3359035))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 1116978477548437532) (lf 57727112224777) (lf 57727112224777)) (node (lf 5570600981) (lf 91268592222216) (lf 5570600981) (lf 5570600981)) (node (lf 17248952557) (lf 909820588183748650) (lf 17248952557) (lf 17248952557))) (node (node (lf 42333143965709) (lf 13423108168) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538661720085) (lf 1117010363385823272) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439179) (lf 738667309266403340) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 972878681561825336) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626131) (lf 1117015865977405536) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860085) (lf 138552827412566) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474265) (lf 97866467393556) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178765) (lf 7785480260) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 102258876825624) (lf 221207) (lf 221207)) (node (lf 99739700883462732043010058) (lf 8855355999663247949896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 108807751456828358694338600) (lf 8707691955289546227748) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 107212852920344) (lf 4765048839) (lf 4765048839)) (node (lf 25841409253391) (lf 11677319208) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151126) (lf 945830694041911304) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389300) (lf 120957688315946) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 918813498284261508) (lf 16912449603) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416508055) (lf 12080119860) (lf 12416508055) (lf 12416508055)) (node (lf 6510321755) (lf 828739305035202572) (lf 6510321755) (lf 6510321755)) (node (lf 140754468831452) (lf 945866977925742652) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 18143619751945) (lf 109960827043856) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806492703664705568800) (lf 918833285130879028) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 9932668948) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 945866980207509578) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 1117005965339246616) (lf 6509830173) (lf 6509830173)) (node (lf 42336231399437) (lf 9298167931624653324364) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 118758262374436) (lf 16846250187) (lf 16846250187)) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 107212853018652) (lf 40134926082057) (lf 40134926082057)) (node (lf 16107552912) (lf 963869282075574312) (lf 16107552912) (lf 16107552912)) (node (lf 5973401673) (lf 111059801817096) (lf 5973401673) (lf 5973401673)) (node (lf 66528440393785) (lf 1062947375842623538) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 13892968591) (lf 119857706909760) (lf 13892968591) (lf 13892968591)) (node (lf 31339638497305) (lf 138550948364346) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369933) (lf 115458116829196) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 120954064437308) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 900805692213133336) (lf 12550627475) (lf 12550627475)) (node (lf 127007486189767) (lf 9298167918430513791028) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047258181) (lf 129752305074196) (lf 7047258181) (lf 7047258181)) (node (lf 3457321) (lf 14764900444) (lf 3457321) (lf 3457321))) (node (node (lf 1368227) (lf 1116978477548240924) (lf 1368227) (lf 1368227)) (node (lf 1062970472097464460) (lf 14966997074) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091621) (lf 765703200681836582) (lf 139104396091621) (lf 139104396091621)) (lf 3162467))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 10773132748219717271556) (lf 10469507100) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 131405532717255) (lf 950335) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 7969822193439333613606) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 110510650499205) (lf 918841536836894748) (lf 110510650499205) (lf 110510650499205)) (node (lf 11289920815357093109794) (lf 102258876825640) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 53332287348761) (lf 9127657480) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528305946681) (lf 972875383026942002) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224996691971784716) (lf 1008916280780783688) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023577) (lf 14630469696) (lf 66524816023577) (lf 66524816023577)) (node (lf 123709890977949) (lf 9396191244) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 108858631045188) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 4295295000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 1116994970222854202) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564549) (lf 945837293393559572) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 990907373722501202) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3178869) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 8855247889082935050268) (lf 15503581351) (lf 15503581351)) (node (lf 981902380672499858) (lf 81372987424776) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040911023) (lf 11140923430) (lf 16040911023) (lf 16040911023))) (node (node (lf 9597722763) (lf 117660831105064) (lf 9597722763) (lf 9597722763)) (node (lf 33538661834789) (lf 1008916274136809512) (lf 33538661834789) (lf 33538661834789)) (node (lf 136903762043081) (lf 666609714691473420) (lf 136903762043081) (lf 136903762043081)) (node (lf 8255332411) (lf 108863999754296) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161207443) (lf 1080981571400237142) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109979) (lf 136353133035596) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 91269397528596) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 990907372917112900) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 14362001432) (lf 121506840682637) (lf 121506840682637)) (node (lf 57730333745161) (lf 1117004865827602496) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 93469494558756) (lf 66528037642343) (lf 66528037642343)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380318601250) (lf 8855337961075482624028) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7852466245) (lf 765686708007419912) (lf 7852466245) (lf 7852466245)) (node (lf 8255332403) (lf 11409063978) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887797112474035109892) (lf 14362632278) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101716973740181) (lf 1135030259721961512) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003542139035) (lf 91268860657676) (lf 138003542139035) (lf 138003542139035)) (node (lf 68726792364093) (lf 111055641018428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 98966046916740) (lf 702640708586242064) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570810909) (lf 131956428636256) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 101165002326036) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440913) (lf 129755660517446) (lf 3440913) (lf 3440913))) (node (node (lf 1319063) (lf 117653516058648) (lf 1319063) (lf 1319063)) (node (lf 113813212455051) (lf 8265123239698251857992) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 90166933291044) (lf 8255283307) (lf 8255283307)) (lf 3162443))) (node (node (node (lf 11208351879) (lf 112161125400600) (lf 11208351879) (lf 11208351879)) (node (lf 11745452175) (lf 13690830888) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415303) (lf 891787497708224520) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130803) (lf 972870984980430890) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 1008913530592428078) (lf 3154255887) (lf 3154255887)) (node (lf 16577355927) (lf 123157382692916) (lf 16577355927) (lf 16577355927)) (node (lf 8389369947) (lf 891789696731480076) (lf 8389369947) (lf 8389369947)) (node (lf 1007727) (lf 852028) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252196339615170568) (lf 138548129792016) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 680003) (lf 7896107282434980642868) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 1062930883168206868) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 118761349382226) (lf 3522847) (lf 3522847))) (node (node (lf 6509830161) (lf 1117015860944044056) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 9932890132) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722712141) (lf 8117513238520078680100) (lf 62129722712141) (lf 62129722712141)) (lf 3440987)))) (node (node (node (node (lf 548875) (lf 3178861) (lf 548875) (lf 548875)) (node (lf 10773348927598900822020) (lf 117658213859356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 999912930287337614) (lf 5460866824533992112136) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135039063399366860) (lf 972868784883204134) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 109960357789828) (lf 981891931620196380) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 1135009369000722472) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 945830696323792904) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445145505848) (lf 101159633649720) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956873) (lf 963882483530252364) (lf 9731956873) (lf 9731956873)) (node (lf 16711622837) (lf 16912449600) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218701) (lf 972854492306014220) (lf 139103322218701) (lf 139103322218701)) (node (lf 8657969217) (lf 945866977925742660) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 117653515862040) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486430125394151096454) (lf 8265060181606887161914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15839568036) (lf 972858891157831700) (lf 15839568036) (lf 15839568036)) (node (lf 3506479) (lf 990910673062690904) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 8264979100320919928860) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973368901) (lf 738665109706276872) (lf 5973368901) (lf 5973368901)) (node (lf 62129856946281) (lf 972868785957175334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 138549404860456) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 981896874993221672) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354006221000) (lf 7748299120674179547148) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599003) (lf 118759604551736) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 1008926176385433690) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 137451504287898) (lf 131955220676686) (lf 137451504287898) (lf 137451504287898)) (node (lf 1827023) (lf 6567806583544469602324) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 990910671452045380) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084564) (lf 16643981336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14497161414) (lf 1135024762163740736) (lf 14497161414) (lf 14497161414)) (node (lf 66528037642341) (lf 8117369123332002562084) (lf 66528037642341) (lf 66528037642341)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 129204361715851) (lf 8265060165114212745244) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241689621) (lf 101164197019656) (lf 6241689621) (lf 6241689621)) (node (lf 16846315731) (lf 93465468239914) (lf 16846315731) (lf 16846315731))) (node (node (lf 112710479093899) (lf 15033983072) (lf 112710479093899) (lf 112710479093899)) (node (lf 101167217918116) (lf 11677466670) (lf 101167217918116) (lf 101167217918116)) (node (lf 138003407790235) (lf 97865930522636) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 120952453627964) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838675991) (lf 1008885487810838544) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 138554572243056) (lf 532543) (lf 532543)) (node (lf 876647) (lf 81368424349716) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 115462277578826) (lf 3277077) (lf 3277077))) (node (node (lf 1826971) (lf 918844280247222296) (lf 1826971) (lf 1826971)) (node (lf 8043708269824413548682) (lf 9298167929425630068808) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 990882084149559332) (lf 7181262891) (lf 7181262891)) (lf 3440975))) (node (node (node (lf 13356032135) (lf 117660831105048) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 15033172008) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 972852292208853000) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 101167015591986) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956871) (lf 1080971125033140276) (lf 9731956871) (lf 9731956871)) (node (lf 135252279705750) (lf 12482773050) (lf 135252279705750) (lf 135252279705750)) (node (lf 68725718605853) (lf 972854491232108556) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 990907372917112892) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 1008885487811166224) (lf 3959660571) (lf 3959660571)) (node (lf 5167980613) (lf 9298059832039456702516) (lf 5167980613) (lf 5167980613)) (node (lf 1925283) (lf 8117477200926966628372) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 14093811794) (lf 3260709) (lf 3260709))) (node (node (lf 15100813457) (lf 837755296490520604) (lf 15100813457) (lf 15100813457)) (node (lf 130306960629963) (lf 778300) (lf 130306960629963) (lf 130306960629963)) (node (lf 13429734148749317144652) (lf 972867687250853924) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 136349911810076) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 630578719186059272) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 11140628518) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 1080971123422527516) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 117653516058664) (lf 12550824083) (lf 12550824083)) (node (lf 5973286937) (lf 990866691792273416) (lf 5973286937) (lf 5973286937)) (node (lf 140754200477912) (lf 101162049568824) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 720655664502898824) (lf 1135019269370642508) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 67624059232307) (lf 123158724870216) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135030266232520908) (lf 738671707312914452) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17249050849) (lf 111058459639876) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127537679366701088780) (lf 138546786926616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166964805) (lf 9298276008120105762874) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 81371645935636) (lf 7449927719) (lf 7449927719)) (node (lf 3309875) (lf 120954064535644) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 918820090991345692) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852499027) (lf 8707601867903835865096) (lf 7852499027) (lf 7852499027)) (node (lf 1657395039200723048) (lf 828755793951522858) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624500363) (lf 13087752250) (lf 13624500363) (lf 13624500363)) (node (lf 31339638464533) (lf 1135019264605519912) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961290) (lf 666609718449569804) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846250203) (lf 12348981304) (lf 16846250203) (lf 16846250203))) (node (node (lf 3556974613) (lf 1135026965952036954) (lf 3556974613) (lf 3556974613)) (node (lf 35738222026781) (lf 123159664394326) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 765693307493105684) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3211529) (lf 1062970465587003460) (lf 3211529) (lf 3211529))) (node (node (lf 270363) (lf 918833285130780696) (lf 270363) (lf 270363)) (node (lf 14497161352) (lf 1135043453861691456) (lf 14497161352) (lf 14497161352)) (node (lf 66527500509225) (lf 7969822192339821985828) (lf 66527500509225) (lf 66527500509225)) (lf 3195205))) (node (node (node (lf 1543577607) (lf 981891930814890000) (lf 1543577607) (lf 1543577607)) (node (lf 1053944578863022218) (lf 9150666010240467468316) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544308438262711205908) (lf 891787497708158984) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 8389599349) (lf 111062083518506) (lf 8389599349) (lf 8389599349))) (node (node (lf 112710479093893) (lf 16644333688) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416606375) (lf 131953073193006) (lf 12416606375) (lf 12416606375)) (node (lf 9224371956933029609626) (lf 7748461250260765179916) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754468946140) (lf 972886377069330492) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429642887) (lf 918813493921382416) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601592) (lf 8855274923874838855732) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 81370840268820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 129755928952906) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 963882476215304216) (lf 2214830105) (lf 2214830105)) (node (lf 1679437) (lf 9150566957436944203852) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 108862657576996) (lf 15906726059) (lf 15906726059)) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 131954482479128) (lf 22541666230281) (lf 22541666230281)) (node (lf 1425552) (lf 98960341893160) (lf 1425552) (lf 1425552)) (node (lf 9076798001593970114710) (lf 108860778528776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 909824986230325298) (lf 2023639) (lf 2023639))) (node (node (lf 13892706443) (lf 1080971125435793466) (lf 13892706443) (lf 13892706443)) (node (lf 35737953542185) (lf 123157785346106) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057741) (lf 76973599129612) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023663) (lf 118754235842620) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 10469212184) (lf 10537361547) (lf 10537361547)) (node (lf 98531217785703672605851654) (lf 9298077846437966217268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 118757188632596) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 14496464984) (lf 3211559) (lf 3211559))) (node (node (lf 352291) (lf 981870486713860124) (lf 352291) (lf 352291)) (node (lf 129757137707210) (lf 13288333382) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104396091627) (lf 90167738957860) (lf 139104396091627) (lf 139104396091627)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253730) (lf 7379508363183486566428) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 63227757748243) (lf 630578721601978376) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194287) (lf 91267250290726) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885804043) (lf 548904) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286643) (lf 138546787123240) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769369) (lf 1062924286635638792) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200232120) (lf 972878680487919672) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10403094675) (lf 1080977173353726030) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 113263388508236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232406172) (lf 738671709728833556) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1157563659344281824) (lf 852036) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 121506572230805) (lf 524312) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 1117002666804314176) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 8117315080136474017828) (lf 16577781959) (lf 16577781959)) (lf 3178813))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 1134992876326354972) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852417045) (lf 7969741112153366380552) (lf 7852417045) (lf 7852417045)) (node (lf 140753663541484) (lf 11408998442) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887580933094851559428) (lf 13423370312) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299813) (lf 1135024762163740712) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139091) (lf 90169349013516) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 990893080071340088) (lf 2072701) (lf 2072701))) (node (node (lf 99516339626117) (lf 1135030264486920288) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723570860061) (lf 123159932829786) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 7969795161945964691476) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 129750157590596) (lf 3244301) (lf 3244301))) (node (node (lf 516123) (lf 900822184887795736) (lf 516123) (lf 516123)) (node (lf 99740291179273090748661770) (lf 9150503904843137646664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487591464) (lf 90164517371940) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 1335320) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810471) (lf 12080021544) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215052822) (lf 972852292208787464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 11409358890) (lf 2023543) (lf 2023543))) (node (node (lf 918820095555379338) (lf 16913031292) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16577405095) (lf 109963242962996) (lf 16577405095) (lf 16577405095)) (node (lf 53332555817037) (lf 76970377838604) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056891) (lf 111058459639868) (lf 1056891) (lf 1056891))) (node (node (lf 31337759285257) (lf 112159850332176) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 981883680853590068) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 945837291111743508) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 972888577971781706) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 1008923970718318616) (lf 2214797329) (lf 2214797329)) (node (lf 59929625469003) (lf 9150666036628746534988) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 120957285662756) (lf 16846250155) (lf 16846250155)) (lf 3490135))) (node (node (node (lf 79790579942186610048679940) (lf 10940022812) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16107552912) (lf 981883680853491752) (lf 16107552912) (lf 16107552912)) (node (lf 8120901719) (lf 8707773004689676255240) (lf 8120901719) (lf 8120901719)) (node (lf 66528440295513) (lf 118759201898546) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7600842263877932630150) (lf 123156241842240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279119913) (lf 13422362688) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241755165) (lf 118756651761676) (lf 6241755165) (lf 6241755165)) (node (lf 8658067577) (lf 7785480252) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 1008892084880637976) (lf 14698111123) (lf 14698111123)) (node (lf 113812943986823) (lf 900822184887844922) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258149) (lf 9933062164) (lf 7047258149) (lf 7047258149)) (node (lf 3506473) (lf 15838576744) (lf 3506473) (lf 3506473))) (node (node (lf 1400995) (lf 1134992876326158364) (lf 1400995) (lf 1400995)) (node (lf 129757137707148) (lf 14496292952) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057823949) (lf 93469628776486) (lf 132507057823949) (lf 132507057823949)) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p33692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14b423744718a5a11c22a2c5290a89136629584d889ab14ac26a44d38a56134a26bc52b09ad3e7e1b58f9e8a8714a42a145418a5215022a3c5290a8d42b61b490aca17b1634808506383fe418a7eac52d1fa942ee0339024a173059485bc7f30eaf20c43ab422b8b4608aa85ac4c103a51dee418877a8fbf1fe43ef4d2d82f206aa694cd291a5942ce13380af04a942c603390ab204942be2fb85fd0ae942b603785a3072542ae07c80f5005d429e29087110a6d40a6388849309ea04d48489029214936066c084310896111c6af4f25866e429a6c0cd81087e10ec6b04d819b02114c79250a98d5e143436b442986da10a2694d0a91a52114c70c50a9887e10ec69250a789ea4222852c1db066e428e0b78198a14310fc793509f88a610fc794509d830603b40e9509b8e12149484c84190fc61f9442388410fde1f6c82781b908b91d863d98760a11307a4844509982e61aa420c84b8a12f1ac4196453b8a4214ea84ac499092211fc4ef461b8c3618642ba50938fe620be418882ea12314840ee84f50a6d423e031908d80920222219cd691e6610cc7964e2d9b2a3ce421e8f888853194c2144afb95f6285a696cd2d1c5a10f470f508b9ab23bcc21e8ed2885304b421450898a421c4429b901306b5421e1b585e10ae92bee586833715f542160268092a107012c03180888f131e943c45081824610aa83fc01b0046022283ec049028641ee00f80888b4316842ce86fa851307e41445079967610645a1507786da048c21450758d620cba839c36d0851202e2c682168e73202c3f68738a0e30124047506f85e241b60aa808ea0d7039c131506983d6145483250678d620cc2832c1790361418e2f080b704ad418604d85cb017e416e82d8f4aa0bf15f42de505d8c4e188c2ba4f4b83ee026c12545498e3a1522782cf4b1e620e7c7824f4b874a0e6c7a54bc389422f0a5e6c48d090e122c5e6505b9f821cf264cc1f7014a092a3ddc7ed0f751d463f687508427013c10947538f4a1d4a646cc8d193210ec63850598ac6159435e50578ab6157435e505582720662829c6f50de6089c179905183a209ca827c4910a6d104629480f3082141363828358a09714843868538a093160401b8fe8a08f160436185f2a08b16142e581f701363fb412490439f821da2820d0270e261bea81fc0a504911e4641c8790843307ec1658051043140f607981169ba7374c2c08dd4a07340e4790903b8b0e3e0a81cc5810b063c8a81bc12d08591cde39b87b6a01f0d3c807503580720dc2819c36900d203f41c9422b83fa01bc136822aa0633c6c1f48cfea05f05ec0bb83cea05b14b4307802f02ea074a815c7a70f17211c3c541978a4214e40cb90298fe21d76420875ca04f1ab4355857481c7176431540df81be0054071502583fa08aa811c0ad07a140768108f21203a3c32810d02107ba0f6c68250219eae0fa467d501f8d5e143436c501d87c60f6c67546dd8a5e03f436e501b815a0f4a80ccc6b19120fa460d43eb87d63c841f38d0487d70f941f58ceaa02f38a41f48cc69ef734047bd83e91e39405629081e9201e14e4809c7af0fef1fe43fb5011809e085a807c1e906b940360268fcb005d402e35c86190df506d629586bb0df506ce0d981c503693fbe2ab8fef0be540262bf820ca00f166402e8378a00b02cc2b485670ac609640be802ea00708bc800c20b1fff020441dc76b0e6f20ec39b4ffd8222022234fc6b10df51a6e34f86ef0d353fee408876c9ff305947fbc7d9108e1d527fac23d04151b0636083eb0be53fce39187b49fe3155c7f7c80f10721ff27f6c1f3007a083a7f5c047022203727f4c1f31fcf0afc1074fe58b9617ba7f1c6c30be13f861b885f31fbb1ee4408c82b10211e067ee87809fbf19dc0ac82ee8f8f1f1c7eec8390f693f6e00e801501193f6632886bb05353f5e2c482c3041d3f5633b815908e51d3e3b788190e9d3f4e0a7866502d21a3c0a5c75b0ff220d20a2c14b002e0512049c0ab01b10246049801301213f1e29485488beb0dac7e345f18bea15342f84fd19f9605027e7c5c907be17ca7e3c5e1016e0f42003c6b90659001600380051f8d3f36055826504a93f2e08f811d03a500062ca80011f8716f43bacfc30ee91b7631484108db71b6c37686dc9f9301b40174fc78c8a0a223bcc52f08211cbe39787789f773eec3c04fc58dd618dc422884710351efe41c87c68e471c8c3df4001800e00042ca82209f8720e44034fc190721e02404c0070006172c12447958b96172472247278e4e2022394c7290f291f0639387c09f7f07ec16582129f7b17cc3e38fbb9072203a3bbc83b0eed3ee60fd8212829304840a4421783f6085a7dbc8390ee93ed63c9878390561e0a10dc1fb04353ece2ca85bc9f631fd43a4c8210e91183e0a98157005d182e307855b0c153ebe0aa8151005d3eb6357817b09a91cce3ce884710790d6e1a7835a8e631854386852301ce079c29c87ef0fea1ccc39887e30e92207c25d810707c618d27d5c493092211ec4f04fa1838e072c0d84f9f82ee05ec1e94e75839207340d84db1889a10d475d4c7987320e941d08c78841707cc105429f9f3e0a7c7d08dc9054239d214fc2b5053e0acc6d84fa992223e9e20c890e9f4b1bb47d1c179065d3e8615282b91b513e7e7378db5054e3a427cec1e906b1) (ReplayFast.packedGroup 6 0x468a8d3c58d0c0d46960ac8474a347124c8d0c53721621b328cfc36d06d6134a8cec179035d466e0e08108a3330f240c184d6a32b0f0c8ca519782fe074a8cac6ed0de2135c0e68778a327013406c519182e212e28c7c03f06e2030c8c6c7430f79461e39387b69ceb06cc73a81b1230e045a8c5c493214d46260f69138a30f01240429158a30b03cc30e837b08254486890835ca3073f2c0a35181809241340174ecd9df235542298ecca2ff01248bed04d011145ee8588536a2f31d5c3d5835ca2ef17843bc51698e2a18048b4515383ba124c09a9153212145d6300863ea2e701240a3517198b6370411e8ee6a2df0dfc209516d87e6182a8b5cc87186208c461e51698db21bd431f51678472377a8b2c7e50fe1458e0f685112271458620c84b683370d6c0cd915f8ebe1eba8aec0e9020d09fe316827ea1af1c5c86b515b8fb21fbc29d502d81a240b2190c16f064145660ba8177005d0c8619f8320a2af074c17182728f9b1f943e6515582f2419a8a9d0b702d51cc60b986a90e61205e3a18816a2a319bc37d514f8776453630b84008c9b193437d514b8c2e09828a4c5bd228f1c9c3b551458f5e450e3fb853aa28300fc0635105868a441289fc6f704e544f627d913b8e0614e2190c6a5064144e638e8546a26f175c12951358e0a44ce1ad91318d9e44be41487a8a1cb07a487250d9a1b218d2896c53b216e05a2889c70f222544ae38b850f21b544a63b987bca24f3ec429d51258d520eec25d512386b2448686a8168a23f3ebc178511d81d6100a88dc1db09f6439288cc6bb09b1445e09a8164a22b013406d5113a1e2444641286348ec31d84421510f82e61aa4190510d82e612ea885c29705d544260319024a20f053c0b451058e0a0d6a881c58d042944060bd84d6a1ff01ec08450fd8b460e4287dc1cd022d43e611e8c88a1ef3fec2f950f587861b72879c1ed0a22151a371c1850d76135a31cc135033118ce31c86e30c6543c60ed90ef8e1e0d6a876c5070a8d43ae30f863ea1d31d2c3d750d78a26435a873c71106b54396388835b21c7404c29c50e1903e18da86fc0ad01c143761ad88258f62209286dc1ef0a8d4366866853aa1af07b42a350d58eb61eba869c419097143463098636a19f14e4866c7f71045432e30b82628e9b04243a68636a1931a8c25c50c787ba372a862c53721871b3c858c8290fe1427606a81aca1370eec25b509983da3f1a3c4c7890ecd41ae1ff83fb0786146a827c72d0fdd413602f806103a540fe0e188048e9b1d3441250358c3a104a80ac01d0111402630e863ea0070dec23a4fe981d204227f0c04b1f713f5e27d85369fa704b4329829a9f9b0d847f0473189be1cc27cec6652135065e0ee81969ef700dc801484f891a3f4a426c1fd216110ce6c0843290971c2482746c18b021b02424c34f20290fae1f58f7a908f14ac84e48418a46426241fc35320d520e61a7904c90630d8481a482b8b9e40fa410c0411fad1fe62c48fe88fdb07cc80447eb83fe3f32142c1f90509081e0f9820686bb0d3c1ae426186a60982123c1f7048d092e0fb824a849307dc12445398a4214e21bcc36306f1088e0fa8222843f07d410f422183ea0882131c35304c50efe1b283be841b07cc106420983e60822107c1f3041d0a2e0fc828a850f07e414347b3869e3e721acc34f06b10d5e1a7835686ab0d3c1aa437186c20dc21bbc36306ed12ee29184ba8803149c20044b78a4612da3b1c7b30ec51ec63d987b08e9b1ecc3a641c38ff2070a3afc7f90ebd1f263fc87c88fa71fe43e947a58ff21faa3a5c7f90e951d6e3fc875a80231e9400847738f4a1dca3a1c7a50e851cee3d2873a8f331e943cc472b8fda1caa3a0c7ed0e81207e410881e8fa320843e8477d90421df23ebc8310fad1f7641887dc8f8b20c43e24829908220fa3f2c8410fc91f5642087d49003211c400472d908e1cb23f1c8470fc51f6642387d88f97211c3e5479d908e1e7240cc81910511e8e40c87a28f3720643cd47a190561e8239fc82b0e7d1ff641c87fc8e4320e439046eb909a1baa422c8490dd5201642786ea9007212c3754801908a1baa2abc8010aad1ffe3ff85568ffb1ff42ab4767900a155a3b2c8030aad070e3b281c28ec71d9c0e1472d8ec6070a008c72d00211cae39580108e4b1c9400847218e420042860c3ff07a53f9e0f985811fcd0c7e1a8831e86430d4419044b98a4612e222ec52508b9116e292845a88bf149422f44058a4e1012201c52708050ef61b283bc87830d941e045378a4214da299c5210a6514d62908534a16707fc85950a783d2429a2a4c5290a91421e0ff9086a0d30354834508186da4202109c1fb0425412e0f3904aa01f1c448074c998b9e3262817c36b205d40de3299036a0370dac80d50bf8b0a3fb27ecc2011fb1408e1b59022a00f0d8c8034fad8a1a3eb27dfc0511f7d08560fd8214882b14bc20a425183fe094212ac1ff04a9094e0ff825289a314ac26843d586d60f521e7c36b079d0f361b583cc881f14bc207440d8a5e1032209c52f082510961b6842484af07fc12b442d86da10b2213c36d084d0e461b4839088ef14b423b44758a5a11d2239c52d08e50a6e100829a84b307fc12c439386d20e4a1c7c369071d0e2e1b4838a871b0da41c643d186d60f421e9c36b07a510ae1b6842a88df)) (q (ReplayFast.packedGroup 6 0xda42d1902690db21b44378574928f076c0f281e1128d287624293089367287409c8135136528764bd81371439289619a83371449279e7d589e71f5612045f053198c4215d28cac503078646542a381c50392135c37a8778a36b039c8da904a90931c44424531781d2184c2015315816a13141e953138156095a988c7130d2d465e2959196a61f07ac06a903ca61b11ec42091650a694c2e0ee8198a6131c248e853078c8a0a228adc70903c6456c8f253058fb220b2821c2b7041920860f98821208620aa981c3b309554c0601283d4a5ff012c10b52fd808e044404652fb847a083297cc7b9102217aa97bc23b04194bd616392b88e6b3edc39a52f3858e04840268146a5e302ac12a47c38bae1faa39dc73b0f853ff603180471ff948ee0fb85792475086e09082c90536157410d52ef80a2085a976c025002a050a975c0511f713dee02c8f7aa5d3012483d81468b5316a43fe52e7874a20c2972c59500b208dc1104ff58afe3fd2971c57f04154b862eb8256a5bf014440552dd94c64b6e0f4871106ba404c853518da31a0dc2893c0e903ce449c08452d98b1a086296bc04925ab018c04752d382420a6a968c5d70c0d4b3e86686349fdb15fc7f652cd862a32627dec58b1f794b2e38485372593424c34752c7829e078c2438703217214da962c309109d4b0e2ad8256a49b156492652c18ad610b295fc0b70bc20f5295ec01d01b14aee417868ea57304840a352b7935213844d8514b81d6452a870d0e106b94ad6386904b2567433431b50e1a1c21eb2958c52d0a564abe0918426a06f0db481b52ad8096202a955c06507194aa638b851323d54a9e332814f0e160c1c1ae87ab0eae1f74417816908be0e7c34752a58d76061419849bd868a0cfc4de51338e0a1a8c89946478c8e1a9414550fd80de43f2951c52109e6195c42590930d154a8638c869c8d3f1c5434f5187a30e16ea87dc1c521f54a7e38d90daa53b47ec1ea529b8e321a5c94cc6f70c7d4a5e35784d0a52b175c30452938baa0f42948c1f310414a3e2f083d2a51b12cc94487190df54a2e28b817b0a3d4a26259866b09554a1e1578d3c86ef164c1cf805b06ed4a162ca91b0a507164c1cf85bc8e4b1ddc392528188b219e4257527f87d20dc293ec6f30dde1b528eac67723a949ee1c5839300ca0eda7dec045041d0efe04e85c907c63ef41df5279841e0d2c3d0876ca4ef00940705275897a4202939c7910ed1066e0ed819aa4e3070c402526f87b617242f9526d801a0a2a935c33915b920de3d888368f330a2c3cc8766a4d31e443cf52678e160d72932c34515f9498e25e83cea4c3013492fc1230285497600b802501b9496e00e80dca4b3005c01280daa4af172c2f9833f193149562ae856b0c1948ce1f992328d83172c3604ffb9ff617ba929c5930b75494640a874124851e1e90a87870e82485a7e7c6c71f9d44a6106912906e1493e15c820c8f13173c3c48c98a49b158c306524b8026085a924c5590ac61822923c5d52045417e022905f041949168a385b8a0bf1dac393905ea487026c0615241862a2bc291fc5e1016e096291ed1470b7548ee2e587fca47315fc8a487eca46f1c4426f8848907720ec10541c38a4e03ac0e152358f821c92919c5d520353f3e2c2820f1ff63f3a918c01d01b548be032808ea45b457c0cc522b813a1dc43a080c6a4531184913c06507210f0605285cf0781489619f8aeea4471dbc40c865ca44320442f6521f840e487639f80c29037206c31b521b84a609442ad8015042d486613c90bd0c7d2d6619b8b58a42f026c0635215862a28a62e58f4a8e7f1cfc3b64a1b943a286c19c8a28a4271a0c5754379873e164c02d8378a0bf0e642c9905ea423118483b520f8246051a13fc10104fd483630a8634a3cb12348f2520b86a21a944004b7f96fe2d6c19c8b5296ff0cf41a18b7ea41344a4105520788320eec2728f5a8c9b194432646cf8d4a1b3a902cd471d6e0b0c6da52038e3a436a900c1ef0a914536075914ca35b079c07491ad0a7547fe06a81eb03613f260e991cf1f9147f61b983b2a3f7061435d84d4a3431c0c8d051f981da03bc01751f78e3647aa8fad0e906b947ce0b786a5063d47c633a82f2a3df137c8f6c3bb1ea547ae0f68544a3d307bc7e3515d83ce45728f3c1e70a7547960a7866508b9478e3b98766a3c33ebc017828f05dd40363098634979b02ac0ff900c978716cc76149df9786279c4e9848913bd2f0e5e68bc317c1477e5a48b17094226aa8eec491091e27524f0c7f30a7527464f089d0a3b7476c5a284e31431476e27084fb1421476683181ff09b202cc0bf82570ada00ba8ebc5b1159943462d990d093c312744f051d582b211da896c1e322592f160f1816893a347545e2849f13a14756242848713a9474e0f1910693c3126c24189e0a3a3199434551cf8256049c0e951cd8bd22d421d5c5b50755472e4d885e9135947260d8906502ee095a8e3c70903c6127c89651c582f2074a8b7c0fb0c3a45ba8e1c179066147062798493211145de12a862122ed46fe31480fd082546f606783c707f146ee05591b98bae0952873c1e921cd46de0bc9074a0ab05c42749054a36b3ec408351b3808e0362827c521090e053c827853aa363016411151af80f205a28d6c40123571f443fa51a9829e070a8d1c4f303c6) (ReplayFast.packedGroup 6 0x9523aec703026613ec3ae54258dea1bdc14c942505e51d8628087608d231a444d78493169150ae09a836f1ab950a62b6862aa84f12a48f450b7a16e14daa12c1cb0665508e2e88606a84305e4a0fc28d065d50760fe820105d9424e849868c8ebb075c29b87f30fe21d5c3ae9387a70e05923eac49923ca115c3ea87daa8371f9442254198ba2182298cc6252631505e50a8345169d505637f86570d1550360ac940d23a9504e28890daa8231be47e58142a81f0d1c5035401a8022c5423f8b1a892b125458d8497135d125624c84951341503632982f2a81701340a1446f88e611bc0ab838ea8130db41b4846e91b308041b686530ae9218642f88610ae9235e46b88d90ae9233e46688cf0ae9501e009801d280b06840704dad856236b285cc49303c604d485c9090a8071aa40b984b8a80311f424a8b3aa7ff16c42db8a70a7fb4f544cd813912ed4fee30784748d23126424889aa8d1b1a44370868ca7f305ec21553f38e064fca9fbc3390d4a4fd632b86cca7e713dc29953bf88ea4efc23753f1815e09527a1cf731e360e647a147cda24a1f348a747618d9a1d840cc5123829e448a8fec07323f945ee8bd86cea7df053c381912ca7db3acc75383991d354fae9f5830705f6266a9f5c99f06022b720b5c1350cae05aa9f4cc6714c94f9e20c8f6ea12b078c8d186570dca42529f2c50d22014f8e384853aa7c302f450440ff804a007c07f53df894615229eec28d1fbd4f6e72f83a51c8d4f660ac82f29f5b04cc1a38fad09f61fcc3f887570eba058c0de930aa7af04d409b8a26a7931bc437b93c8a7ab04d409b8a02a50f4a1c6f28d19056236aa39dc05b06f21cec04053d39a061a1468353d19836340c1d28ceaa79f1c0c2798536a79b106422e53cba63e37829e4c4a90d2d4f1e0a793b1278b3fdc0b453c389f60d149b353c189464692318c7070c614efe0a9842a9cab39541cc8e469e933d24791531fa63e372a9d8c4a1029e4ec29dec28d20e94eee14690752773072c17953b793d60cdc53053b589ae13440bf907297bf13e45ef50e38e22438c3d953b3a1aa2f829d8c375275f199422f53ad8e1a14ea782c70d0a6531be7828c6ea75730c46e583a51bc14ea62c99238a74f04a40e953a581e64e920a5c14b02d14e9605480ad1f564e1420753a3830a05f421553a1806e3fd41cf805b1ffd4e7e24f870902d2052c345539d82b20bc29cdc4a50d394e661ba8f428117007c0455397892a195c348539599123dfc1cf8f469cb310ec72c5209808a4822910d2210ed94e4e0e38474a723071c7e3538f83b60d1441c538d8fca1ea29c5d1cf0855482690488f88e7f00f439f9242a71300f4062873f8e7e082a0b0c13302c106e637a86f10da905ae34888350eb6059e0b581b902cd4e1e0de8198a7031c2c89149cb8612272a891c1e122454b267e982f2993b1c2496449e593ca27a42498be298f301bc812477580b21cda2ddc59525ca1dd42dd49e5a70212444f24c6f992231e46374c7b98f632741cc8c74a70b01b42348390a3bb124c8ee53839aca36446cb5381893e2d1a9bfc01526fb0074047537b80c6018417953798e12078c24f853aa57b004c95e537785f2298a9bac3db10614dce1f18400a6cb07a49b2537196360c1c57f536f95da17a4570536da17214ea9b5c5e9161d4da61ba845e9ff33fe422f5367a14e404c3d953658e2245143d953638e7202029b0c02501b14d7e8e7842ca593126c964853a819329bc4c1848714d50316064800301891cde01c8736a6bb12744cf473781021cdc418535ba12614ea318c6310d1e20bc40e5359a6b20d0c19a8afca6b32bbc19e8b0ea6af298c53a833914c14d5605580dca6a72ca4579935186722c029a7c039074a016497287358e6a02029a6c04701b94d2e0f581aaa693096c972534780ca0e3a9a2c64502320a2a8c3d18706e14d0e162832ea6830464983533f94ea27ac1a28a62a637409400e8254a61b02cc12a52a78272065a03fc03700fd1e261b28788a09f078c8274fcd8b063f32951c4dd2619122624492a6a3471bfc951505f8afa417a84ac70323453e762428f9c98ef4c6c63b49e7a12a279a8dac1e723694bee2bf92faa2b712148ad5285807a082a821c041208549be2c1926e83870d4c0e1514f81d6453a892c1732249212e290884a91f3162c47c4ff5806e3fd28f9c237250944f619f91f2a1db07b4876510583b644127d6c1dd227920ae0fb882a8f671c443d9490381e640d2295c52b1f5923e602283709107240c44188f9066e2262441c339068a220a481c8f112060cfc442533d8032006c30d52e78afa4b9a99dc09b0b96092299cc4bd07a5462e26e918a9ceb07ac73a533780ca0eb483852f78afa011497b51a58cee4692951c49125454cd62839188a66714e48d58402a66307b42a1532f8dee1bd432a861aa65b01b41c6532b8bb20f52994c50b08554c9e2cd838ea64b1bdc296815708ea4c8e03481d2880b03ac30b8404835b051c0d6532183d603bc0e94d91889a114c6c84c6798ce4c8498d839f1e3d4c8663b8c6a98cf4c8463b8c66a6434c6c781531f8732375a7a4cf4907323e0298ec59504414a1e94382ad05863a12943d2871afd4c6e1d2839b1e8931de643839918ed01fe117883b00fd4c26326829a9f5714bc07981d297c307840b2486f83fa))) (q (q (ReplayFast.packedGroup 6 0x8f47084c5d9a5208dc6fb909f1a3d316668a8c6518c630bc62e8c59187631143f6859503e60d9c32185cf23c53456a808d151b92114c6df55019ffe016469454ff9b9a345c21f8dd4a9fb106409a8d7493a7274c42489c0a9f7061483a54f98b6620da86ed4a921ba2e6a5e5cbcb26ca2e72554d16b1551437638794b721ba526a554ca911552444c4f946f98dea1bc436b85610abe1be406880cb03423ebc0e954998afe3deaa40c6f928220b4c16a9481051a0b64a4c543f98ce50faa7bc6f50da953d6641823d1bb953ce5ce8849179553c66418ddd045e388aa74d16b14c95396a7294e8a9df29bc8448a62a9db53b411f82331c4d53b675982371c0953ae5cc8303139d5396a7594e5186153ae11982391b3553a67028db5045e313aa73ceb31c0a08dc62754e5845a30f2992d3250371536674d8c4f074a3acaa5fcab3132650ac4fd4bdf8c22436457f94bf17be2f2c2d98f72958b2b1424d849d13292b164c884a1158943665558aa9154e262438490d8a64b510c992863b29c6501e85e916aa64b1bc437a86d70c76174430481130ab2538ca03855d29be18a499293e8a9772aac2488aa6a64b0e2c99394bb29b2130499254e384da09e2a03c63b0ba218242ac90bd0226043413c862922d61bd437886d727d21be49c29327280e074a8b5d16b29c3538411b823d1b3553866f0822f1c4d537e31d8278a7b74f6c62454dd98b63b9c1d28ec8a9b701647ff427184e2176a7ffc0371ffe0832071c40701c5536699394bb003e10aaa6bc6430cb95356329945aa43f026c90f54d38b0a0832a66c33711e92726a668afe92ff25fc4e454d18e1a4acaa67c78b22955336504833715e12e260b8816f1711532e593849f134543660f190d8a8e3078418394b0939351c44e454c9866e2bca85ac6f91faa056485a54c78df2056485a91d4a93f527ca4b8307109120de385883706b9531637c94c3a39e109aa50d4a11429530600c802701c152fea5c8711214e1fec3d8937106b952f69d685b1256552ee37b859b08de51aaa5cc1e903c2274a439c1e110e54e2e37c938aa6e34dc44d054b783c2076c4be54b582860b52a59c6f50de21b5a8efc6f50dee19528eed1dd23bd52c6387835ca413162c90454afa28a403aa56c121028552ae3c58262a85b50b4a558201263152ae14a942ca9531c3486c501381aa145487d91fe97c707a4388853b2026439a5efc97f0c221bdc5ef8be2a94f527c50954a587ea045aa51c6f10dee1a62a50c33715f1527e19b8af6a93b03340698faea933061c0e9542da12e50b483a545d838e074408b4bdf8f5a207ca4f949d0e2218d45ef8a5697c725fca4c82f528ba2bec87390ef17c5527e3d787ad0fee207ca4e87110a7152765f1949b8e1e18d2a4cc35d0e1e2d32a4bc33713393dc6a0882d4972f04d44d043b186d20ec24bfd47103c2076c4bf4b9397260ce41a28a2e97272e4c19b8a5494b711e47b84a3394b60ce41a28a3294b7296c19b8b96a6b7196c7a44a1d87ba3aaa22ac3db08a91216384848526b628728d0c657092213cc8d04837906e1a327ebc05d0445052e0a7814b23a118e628086388ebb1bfc24f8fd68e670c0424f875c86431ccc1904a3f86760cf451f51018a0e44027b8cf7113a1525602380daa8371394a0d482d900220b2a49c2bd1afd254e0f081d712a5524675986831d6d523e7578f770d0a3dcaa46c5d10c09522e41486c888af04dc32d8456a913136428c545b825a10aa9c9c28d28b60cba41dd3931f8d020e41d8082a463004c918548785221952a42c4af24013aa67548ebd07323a7a8bdc4fb22f5520e14882cea9031be409293a6a8ff12cc757547d8e160d625b1c36916c52e4651c8b83067e2ec2516cb9114a20ce45164b91a7860cdc5c8547b9d0a0a9c6f254799b8239c41578eeaa8ef17a47cc547588c20ecaa39c59b072550a61bd84ac970b0f746b34b6386d650a451dc0f3081d289e5138b63170a0cec51d47d58cb21f52800c037200151c60f481dd03c625eaa37cc831e360e947b9546da34a2742a35c59b071515160f78544a7f703bc0aa80708c57156431549df976a28ec19f8b8493a327444ef4f71a8124fea51ac33506820d0c51a49c99392075c51c4b579e363d9c21a8f708c57156c3154a27a8d6289c19b8b56a8d70d0419a8a30a853159ca1454698bb20f42a33c6f928cb02a405381d2a8c701a41c745db8bb60952a30c19d01c1517e2b9842aa8bb0a3483a945b83960bbaa2cc41723f5515e009801d01c1515602680e1004a050aa29c6ff093e13dc29b5451892614d2a27c51324055136183944ca86f50dc3aa47338e661b3aa26c49910711f5620c87d4a897176c12954498fbe1eba7abc3bb1ead20b64169414a88f04d44f65445809e024aa21c6f50de21b541fa86d69f470a547d15441a4f60eba247c493091e2682a1fc8bf117a15d2a1ed15514c1058e1ba814f092e44743e787570f8a1f740b183a9087a116a8d5c3750a7646ac88e543b80420e3a210c4210ca950e69528518a86f05c4396413382660d049c3541b8a4e4494354941aa70f075c9c38358a86b2c0c58083bb160d20e609a81e1068a140441c93878f561ebc3ab875f270d50ce17c8aeaa863071c2395269a4d20d2aa17d42f14060cdc56d542f86820cd4502530d865a4c34197542d8302) (ReplayFast.packedGroup 6 0x14da7b8c63b073a528c7b854b582f647fa7b8c1d5255a021c1ce94b503de435c13c80f11ee152d60ea92ad0ba2021c1ce86f50de2544c16786d705aa0484a8a86090a2a52d2a8ac39d0dee1564a718279075e18a49ce927aaa270e7437b94e3273a12b2a88ce27045a3782a25c3e719a950b618189daa553005c00f808e873b06e431d839ca1bf11ec24989a6a16b15d443088cf090e231a7a2c3f121bd2a2e4fa8a8b066e2a4a692c927083224ca5efc5d907992d8e58094c91415274e1188d02873b274c0dc4397872e3c0c1ce8f1e872f0e841cb8f4493a71bdc69290b5262217440ea810117be0f5c895860313a618a49db8b63285a512c954550f8032008404754198462365a954c111255a4774a8749d3a16a2f7c89586f71a4a4c440ea9277234a27442f282f50c2252cc26d89d2a4ef01949934e239bba388c1188f7297bf506437b8d25216a4c442f281d50dea1bc45ef92a90dae136c93b855905ea18449a391dd13a73d0c4e94bdfa4ee1bd437894190dae136c85a81d50ab24d1c69285e5234a47a437b931113a23d0c5ef550f9bba388c67f8e5b1ee615fc118873eaa1b0dec8d2545b88663604224842f1b0d42d6a5994e31a4a09e407886290c4e1bdc0ea8115075e49ec7ea8159216a0bcc148945aa9ff3bdc70782311b8553ce22184411e4552fe83183f89a4b07549568d2504f14e2e70694f31b81349669281d50c4e18a49a380f10dea1bc436b85d10bca0bd430894ff03de44ac289850504da18242ae938b282254347a48d29297e346c96754bfa97e298c78289eaaa1b0bd43088a0915fe3c1458c541180925042a7fcd25061e12caa79c2311dcd53160b494bba1aa0d52a40c59b080e4d1a9dbc0630b3944a61ec8cfa9d8f02d42658186817f1dc43a080be9b93162c02291289aa710fc6764d2583aa4ab40ea8087075a34940f7912b0de212a425190d70a8e141404292390dee4eec6a98f4d01e6103ca089481016a0b4c16c8faa9aa717440ea825b0c5203c41e694c528224ab41348d531a523724a798d1b15f6365c2d9950a9b2f3e2c21e8d969aa7354c9db8a629aa7422c6a9908b29fe38ec76388211a9d34960ea8115021e0eb4a7194b32976349268dc43b08a6346c1188d84a9e734a4a7f94c79a2e08c4a44d09f1e79408e7de8d219a36408c6904d1b8876114c68d4dc99b9234a4a448d538876114c6a95489a91253faa5dc30f0522531a6e4ceff1c2608c46e454b99c1636fca44c2311da1349637b830f2911345e68b8d2504623592967cdcb1c2e08c478f4cbd998a32f41188cf2958b2b14a5d41d583aa18ec0dc4f0583b6526a718c1ef2079367e38692cf1e0931066208d9f047a08bc71849d393a653cca868b9b2972526aa86c1e3219f1c348678634a98f1bdca449503095a531ca2d549ba93652c2a84c28d212d540e8ea84aca9134f64256538795fe212458b50dd952221245534d498afe0e7c02d8ffe993704d49c34c3794c6260c1838a7283ab07540dc46f98df238cc6fa822f19351be637c8c370462310a37cc23d1a9107560ea86f70df2538c86e41d583aa1bc48f486f703aa4c44a4454a7a94e2c22a44c2f52a06179437c86f50de2184437b945d29c60bcc16286d709b645aca338ac52a11519ea5d90d883ab1be40ea81ef04f2477e0788116a1bb51741784ac995922a74183899283ab540c0ea94a309653d363159418955301f40b441d584f209a407886290c4e2aa4301912b29c611e4a8185d10df21bd487d8117066207ac0ea8c6728ce3d34162916a83ab09e407886f9022e07ac37a826921f60cc4554912b05ea11e4a8185e513920752554d4e32a06179437c86f50de21844a0c85590b1a1b5c13c862901e209a487d8117066207bc0f58aa918ce4c9c1c5801d08c24a4ca444aa993922aa27a6c369264e0e2c010846123be15d25e5c3a507363d320eac1d5179512260f084889797184486e8bcaa9372094a4d5503aa060edaa85d4a11615323e2268435191d542653192db14dd31066208c350462325aa83c15909595416660822f1991540e37c94e328ba1bdca8182f08e6b016439a55038df2538ca2e86f72a06307e16282f29827304c1188c1e9be3330411b8cb89b3f37c411b8d9e98bb34a41178c5caa0709e437c94e321f61bd40788269022e0cc40f781eb08f245aca3355018b0e37da37cc6f9037135364c58ab5060e2a4a6a4cda1046e37d26a2cd451a9a10ec6a446f98c761be2a6fc2d5295a0b3aa6dc2d5293f0b5c169546794c627ac5378f2514c13ef647c87bd0ee63ef2a21c5830afa37d29a7c57f0b0a162c79d459d8b3a4092992cde307b6376237cc6f9037149de3148278a473167413690248df31be4a2194189d77165411892388df31be40dc4c2d846e4d3a614cc2908a610f475d4c299d4a10fc74e4c25a4ee3094614843b185949de93b8453087a323a93bcc75087e31b2811c43d1bd1345611794da98b3005c93b46f98c064c940868113076e0ecc62c84a704f218a4a3986f928ad316608994e3021a4c9408094df04d218a437c8603076e0ecc68a90bd072a515ca39846908c2519c070803122d61bdc85e860327761bd437886d709b651542ad90230aee0a7462c8afb14c6527c4f54d15a1ae128ca2b9472987734546318c2f046230ea68acd151b8e08dc6cc4d15845e)) (q (ReplayFast.packedGroup 6 0x2f448e68b4c97a311fc24c89a693b7044480e49d793ae2f4424089da93af11fc24c89d6ab87043c0e9537d82224df25e9c56d0abe181235bcbd308321ada9bed3310a22557c0f68fc70de255ccae1928f2b924df41e755c9a40203cc20990fd2b8b09cc13c55c3a4024cc428890d70c1607b47e386f1285a104480e92ab2b9154c60ff9530aabf07b47e386f1266214449009573285a435c0098015002e034404380492b8a03c4305955f2b8646fc1e7901d2b9350047a18b10aabf07b47e386ef2abe11d4ae3c1cb0355557e0f68fc70de24cc428895732b8e1b74aaf934704e6158c6968256ab8f0f4c2b5842b1fa957169008278ab870e341c884110ac60f4aae0d1a518f238baadfc71d0c3e1bea9d3c151274e56f633682ee8e4b45640d542218e4a0882addc03b031e031aadcc5851ff643624a7c1e103ca253aadbc5cb0be5201e2ca82350b7a201c7db87910446002c14455b5902e485aad9d2ad022d56c60fb809b0e4155fe00e957eab5f05ec0f68507035d21062738840a32313a48c846df8dc21b7c20c845d09721f943ed5437a86e0592313c6270df555ce283933082ff060c0bf4843808e55ca365c8430d95446625984ad06f64462a3ec1ef0a8544be366912f28f9569e20695a70ef1446688c8412830b061435d832e9087210c3d8835aab5b0ecc25955ab838e06aaad4c625070e104a801c6f10dde400a0bfc17f005d569e0e6840909b156960f5903ca86350b43359430a26344c41ac55a3a2be0d62aa2d5450ae95686206840f0dee44660e8847697b31abc26c4bd7830a44625e9cbd10cae2f4a35bcbd70cae2f62359c6b30d6e15d2acfc61d0ef1567635786d6ab3703cc2095599872a12caacbc461097a4ce42b58424ab2b099463c47c78246142421343bd807e0ef43e38370ab2718ec37d5229875a48a2ac8c2c92571563e305958d8e2e47a2917c04b245d562e30e95898e3218faac3c7192b0b19ac34b5583803e050a927c23b249d56060258065075a023aabfc015011155f6056804d01b955ee2308424877b149c29183bcaaf301941d75577a552050aabac06525f955ce056802eaae3029c0568778877b02741de556f8096023aab6c71d0a8155ae3248288aad31b0c2c085eca88703aca2150e383d2438aab3c66d0df54b160ef807725894a3e05b928eaacb01bcaaf55638cd61a62ab0c71d0c3a151c0e48412aabf168c1c749bf951201dc4df4d939b26359c1ec8d729bcf193c32586fa9b9b10dc6e649cf8876379a4b8c9cf12e201dc550555d8d46139c36450ff83ca43faaadc13d027e42aaaacc32f025e1aec35a8424a19703ac86554af8e2252ba7fbc135090205947fb845caaaf1c3ca57c1e9295d555633486670ae9554e1ae81c10f561d5c8d755518bae4c4aaa7c37308bd47d60f291f4aa9b1994246868ea0070dec80181d10825552e0f2807723eb47d40845549829e1994385835d0f561d5c3ee882f17c2479421f868aa75f053c24693aea35f077c8d750d5a1aa52c2aa3c6e106b9479e38691e6aa870dec8df46378dd218daaa0c307201d14be38a861d22ea03ccaa189032a820194297861d0ef21c5431f85f71f3e41c49a55545804e0f4aaa1c1112a8303cc30e877903d6045c30e87150c7e48cca9fc715215114be30e87150c7e1c5430e85fd0bee240c1be83690a5e54fc2ba90270ce21beaa9fc61d1206180407987790bee0dec01383d30a5615cc0159072aa7b1c5431f553b8cd611d29dfc71b09521502237c5590aba11bc9df842b003e0e3aa9cc5d507a954de1c5946b2a6b167c37d4b8d96fe2e32a99c435089a3e2a541c5b1150554c60fe8272a27f44fc179552f8a224cc2a96c5b31d2d01a6034838caa5707941ad4b8d97420cd45c65529a2c609eaa21c617229a510c1314f8989ce10647c45527a3ea041aa13d4271af51d3e020820d0e9e04eaa92c36b0ada157c30383f6aa47195c5874d979b2e3cf2a1dc5692875548656f8aff06862c72a8fc613222122f645e88bf005d54762ac85630c0d546e12b8272a4d70e2c1c880690ef12b6e56d926b15d90236032808ca9f30c14a7c54e38bba0f32a68c6f50dda18faa5ec70729794b260ac91a51faa31e4964546786223f7a8a2c70b03d2403c24d9144a8871f4c3c7542d8e363f1a888c70f22220d5a4f7c33913dd4a2e945934b0a3d509e6ae83991ad52e4e1b4942c950f27c454f833f150d296619c8a5897232e4c5c84bb58e1a1c0c5da540d9d360e847594f9d89ba3e729f2c58b288549860d4926092a7077c4a9539d8cee503288ec61722394bee01b92faa1b316149424fc98e36509a7d1c6b51f453dc635793e49c5f19dc9ce4c798b4631e2703c3691f911e660fc87989b6f18a430e8278958b0c0c58041d583aa06e252dd4d127590e762e1825683ab1bc471791e91c5e0e747b881d50c7609e4a7186290c4e4d1ca5192ad0bca184437b8a5b273a27447a18d9d21b1296ea51950f26fe18a43139347255a179430886f7158a3aa452d8ebd1b6e08c47034ea980920b52562cac51d52519a717c1d51ee20e74a5192ad021e045425990d728220b526cece2f047608d46ce4e2f9bd608b4717542d8b3615d26a6d01d174f3534a8d942d174d546e1828309138554667598e05046236d2a8bceb52a2b33541f48e9a9ee33dc40dc55138e12) (q (ReplayFast.packedGroup 6 0x3b7ab30c8930a2a244aa95c5710abe15b42b388cea813120443c447b88f6120443a5391892621b2916d22d2a5511c623c94090dde0da41b6939108e1597e35187050d99073e0e786faacbb3424677565b8cda0bb208dc11b1f6b0c541458fb5193159660bc832aacaf58e430251e383e616142e491e3041d591eb2b83950762008c00d808e946b006c1eb9646921b0dac4868f329437286c51a5657805200b4011801b117a4dd61b483ae9ff700dc2c28ffb04150ec61b48c6f076122fe14682ed05d61bccaf143b1876222fa7afc58326e934462c5820a921b34441ee8f5e91c3185430988e1082a2432b2ac1e1060652c27ebc5991fad594e1b696519b023ccc6c7cd8f087a3e12b27c4df0f9959361b4836b14752f661b5836d17b1516e23c945aaa4b1444a92563986d20dacb1c564b8a0a4a5ab24c4ab251211dab23c02901b91d3638380e90c2616cc3a655058ae2157c2b6856710c144b6304901c90e3121c896486390e22f5c4314df1aa0a37c2b22d1d51249571e1b595c690ab475442a507fa0fe0ec2959d2b30a652506b22893d0e1a2502b22c7070e1224eab21d1d511154b162d992c4a52f0dac1b69296a953184ca5456418cd65022b1fc55f0ada183431f47618272196c3b04ef19de23bec21a8ed0ac7b141c8cf54bd893652f2af8c4a92be11056314836906d603f420a519f82f6467ab1dc4fd09ca24dab1cc61d081954968b19524ac6f0a34ade417582ea04f40d756358c9e1092b19c4a72b0d587e0a787570fba2f8421c845a96b3587c5584a1b868a286a51aca1b146a2d62b18c501149d58be0d98186ac5b0ce48d0562b9d6e37941598eeaac530c3c9ee56278df61324a2c56258da61b4437d5623ac46128424d89b8ac472dac24f89b4ac430fbc3bc4321867e0c82b0fc9f527862adab0ec28d0621586e2cf8677244d586678d8f7708a635dab0bcd7f2c2b10f47b746cf86721b3ab09c0b507a958462cf866b244d583e25f86bc87530dbc1d4560d8c3a49dab05c1ef285917462e885d30df54cce0758617266558262798ab68e670d1c3994d3f81d24cca68ecd8f1a3a0abc69f4981a7ae260409c89baac071bb432a4b959dca3b241f38ce094b312f428d4a31930629bc53189eb14e629d424f93c288371b7420d49df93be296451883451729296619b8a58a99706a4998452da9962c8a0a9c1530a5a473cb018fc6ac0f0f3c80e5605a7b204b47ea53e587b63aaa9a7c71b2131374e9a793e51ba5580e3778472ac033b346acd6011a9e111c6ac56018892112c76955ff81ea02d40e94ab59562262c24f8ab4888735a42218d629a1310bc684843b1a2157f605b83faabf7167c3358392abf355cc681524787e6491aafbc04306e157d607980ed07a157ce322828aabe31c5c2878540a4db0c54936824aabdf00fc04d80c30e7a1d0c7e087bd049215341b853c5891a053c9e293aeabdb3f2404453ad8c3a51ca7f9c0f32b3d23e674d90071fe623e21d5d3ad0fe61f141d553e38e3612948f4495d83ce4f8a403c645054a201a4a4c95d2bda255403e8948abdb01ec03c898292bb29944ae807713414f6633b93d88ecb12f4a6a472b86f6566a20dcfd5215900ce02d859306ce00cc2bc81f70136172c3ff87650f821cac20d8378abd70fa473c53e1a7c22572af4c5dd09860f4aaf3c0b70bc20952a2ccde708554e8625e842aa1e3516422e50e9a1d2041251fc33721e117ce2f98fbb193128ae11e93a09437286c51a8a3f1455454690a82a71f821da485f47e98ad610aa3e8c52d22a106ee1dd86a902e6449429c87e903761f4420055e584d64092236c46d07254e960f780ad08221bc431293a523d1042e0f581ae820b04140dd810a8c6f1c1c3d587ad105e207c31b868eabc7072c19755e18e0a05c4277819aabbf137c1dd8538a2cb19c417882f305220c4229cc53922ca12eaaeec3ef0db908ce11982370d1d541611e9504abb74a6434c557d87e655f2aecc5150db50a1e3228315050d575e336869c8a77127429d55d58c2a1c3495991e6aba712fc2124d4598523512ae1d5c31a0d5746a6a91d490d30b1c188486790d2219c01755cf8b66090aae6c41923c9572e0b3917983c245e2ae4c677095d571e1eb8bd3203955ae08d956aa18f15fc1044dd9a18e3762ae1cf2307d23e0aab9cf1f07d23dfaaafc5d507a554060f09548a8bf15bc2b0860ca077335450eca1d1d351ade1fc953907fd11d60f6852926623f1cab986ef2abe1adc23a819f02b240ea9becb2924f70ce45794475aae607b47e386ef2abe1adc29484750222571a23ad40908e611d403295c30256517c8ac503b88e640ec2b99080a077502423981d3024647e25e8c58320752ece2be950093b70fa46f146b7a662144490090d70c161ada217c42f088e343205fc03d017e083a35bd37d266214440f6942d2abe57244ed8bb3174e02140888eaf06d207b47e386ef285a0c4435b81d101e203cc63c927b05e615a416387248d6f07b429495732662530c288942d21ae1ada5d9cf75022240c24edc1ed26621444900942d21ae275c5e889da93970c144e549e993d20c0c5d949db8a5207b4ab993310a2257244ed95cb01e6530c7b6842f1e41572e93d85630799276e998851103da50b44ed89d6ab930ebc9be46b79eee1adc7b351cd9eea3d441f18cfe97a3) (ReplayFast.packedGroup 6 0xda41b5836d11f62f5c28e89372b8e06a41a88921147603721a8c36b06da0eec7ac8d6d087e3d3a0e0c3d72cd21b245e981c106a2237a0e0c3d7038213f4353889a8d930f5c2af856d0c121b6a2d7c033116d13b61b5836d1eb63c9c1ee8d0a86bf3b3c21d8eee86b31bcc36b43518cae51da0ddc6cf2162429a019c1bb0b5e13f4b348657005a006c1b683590066467c0a18e2c80671b241ac836906da47540dd85af09fa59a432b83d70dfe1a94276803306a211c4014801b0e6258f444585250dce20041af80e112190d7e30883d70a7a0d7cb1f88968e630da41b691d5037616bcb34865707ae00cc28f84ad08e224340d496528d930d641b4836d23aa59a42768471125258f43754359837616bcb34865700660d6433289071e460dac7ac83d70abe15b41dd83db127a595c7c14359837616bc27e96690cae0f5c2af80330ada0dac1ac8f611e720f6c3068f9886b30da41b691d50b5e59a432b81bb07ae00cc28e83592b8e06a4845833911750d6649184fd0dfe1a941a896390d92246c37388010c2e239445d82750672215c0f28359060a22aa373c6ff0dcd1b2627e86570dfe1b2448c91250fc61b9e41e88508d9313f4352836b06da10644208f2d1eba1f8c1ed883d0d9106eeb3485af0dfe1a941a8847106d20db437387312c7a211448886570a46139c8ea890f0cca3e2420c88411f0a1f8c3d2853d107a06ec40286c9122a18442f2863e90a34fdc45d484580661b9ca92873086b3195c37f847106b244bc3d584e7105e241ca0a473189da2202373d52b2cd21b9c2d746eb895a591a373c8bb0d4a07a4b1646a789b6467cb1d45af8066237a276c03309da237a299c1c50dda151a276c33f2cd20624016801b06da195c0a1908a838313fc2808916806700ccb25929709b6070423885710abe15b42b388bb066e422446741c180664a5c26d8bd906da14acb2583512cd2224c43e870908e214cc3f9882f0e1224a40b6847110ba078c276830903821a2c9b6843f2ccd13b61b4836d209e590a084c1e1296100ce46580330e2e0da41b590d701ce04242a388bb0392103c2d784ed111213948f644ed91760cdc276966908e215c42af856d0ace107429c886d240e21aa29cc70b0a7116beb34870b08e200b401180290036221c43384e9066e14e61838c9a88f734947a7410989b600cc86b88cb110259a445d870b03b60cdc08487af06b510761b4836d23a90d7e1b4836b0c22184c206888884c333aca668cfc83771c1c1b4836d11c22014332966c82130cdc354836d0ebe1e948529191026210fc84540e786d6143ca4583f88067232c01980e72a56042445d4173ac722312084c4dd08e2429c3f787e302e64494b1c810882e759a41b4836d2cdd0426b35966881cf00ccb3480e70c020f5c0b9831306d60fdc1fd84db2cc2145405d88bb0e1621e40cd40e78c020dac073851507ed039eb348f9d06d20db4b2184711e4900ce46a8033119654ac4a0966901ce0424b2681bb0c2659aa0ddc9412cd23e7426e81bb0b66229a0ddc47125650426b348f9d10a9039e0b986a906a2079c951966908e2479c3f787e303ce148c1eb86bf09ba14e425c841d01ce214423891e70fea207c3f7835f0376200431a92b50cc617242d78fee81cf11c48f387fb0fde079c1b4836d0376200432f8477029a1d8c07380e9021106ee3098615021324f420a88e2806759a41b4836d2836244cb34836906d60db40dd891d006624ec4998f9d2b42249a019c1bb123a10544a083512cd200cc29186a9021249c4473847b10b21bac42284e501ce1d2440f87e50c6a44341f1810703be21d2084c6a90a4610544a083512cd211c41b4836b09be14cc3fb810910ca2012084c66511c61cc442a403386a259a4238836906d60db449788e5120e215c27885210a66039caea861503ce46d43f787f5219e1e2c400874907c60fa413086a702123c040198f0e837722ec4a084710dce06ec497893310ae13c429981e9235a1fd4867874922b93c9679288ba920f0da41b68665120d506eb34836906da506c489c913122259be7ce966da3aa243aa0dc8bb2c9a24744a086e7119606eea0d84df0375506e1a8966924e2506a373c6e70c2624ec49981e902e6577a48ed669123a246cb35cf9d127945761f1915cacd315c42af856d0ace235ab33c36d1e32114c7b75665828604d4b2296639aba10ec6bf564586da35d2b20c1431afd533621d8d06a91700a400d90d722560362903c36b06da481aa29c305228950260f1936c82cb0c043ab882f02ca0b043455391829e2f829bac1e328a546ae30b91aaa4e30da41b686652c89248e29285231245218e1b5836d10c544762d9954ca1470a34168507f867e428a49ec36906da475448c485586d20db442a48e386d20db48ea88e2914f0da41b691d5114d24a61b4836d0cca590a485c61724e1241e8ea89228fe3522c3f84905868a578243cd4cd1125046e324811a90cb1844206447d86ea447223dc6130c2a247420a88e688e311c423d847110f2120423e886490f311fca04847920fd11c648284792c8211c443c892926ea241c24f890a92530da41d7886490f311e4b208879093a128449e487988f2590443a849b10f124169c8892508f215c42af856d0ace21b424c84971252241483fcfc920fd4e462b8855f0ada159c9c84edf87ba))))) (q (q (q (ReplayFast.packedGroup 6 0x6445c81fd03fe187c139871101ca215c2b985610ade15a44304855998e274c65f48539162006413a88528db31c548ba4019916215bc42a802700320f440fd856103fa216c304916b0222407446042a3854607ec0fe951903f607f4a8842a383f607f4a8c82350476366a0d6cdab1b6a0a8c68c401990b606b400c88b110da159c36c88b910fe236c88d88cc90db21b436cc50b296914267048ec3046236f200cc1ad116203c4a9886f50de2142436c85e5003222e445880f12a621bdc10081fd11a221f417a82ec90fb22c443680f12a62184488840198a1222c4078953103aa03540f5817b003106b645c88b110fa220406a802710aa221c26d86b6803300ac00c81ac910f22c407895310c2221f44688567119a22160f490ce910322c407895310c22159c4368881110a221c0ed8889127224c487391330f5e250c3af81d520aa23b2444c8b101e254c43089112910f159c8728890910b159c44348818ace240444288fd11fe138c0ee90ce90fb159c0fd81fd10fa02ec08880d511023104443c887125a13a4448488789ea13744464881916221b407895310ace136c28d81d5110223442b3870f21ca24b444388909103159c480888511fa23fc47581710e1a4a9a43ec5e5004e15bc458885507aa0fea435c3391169219685a94fe8acf22c442a8561004e15bc2b3886510d644ac0f780f10c0e54c437890db21e6136c281886d07aa21f408b80bb1172220444a89432bc224c2440c70f1102226449a888782e2066a440c87f2bc2232243ec11107f521b6436887b917221e643f8337116921de0f294b090eb4f64257486d840207fc195832d039a1bd4a98486b9162219414048678a060f52432c8550ae615842b781fd0ad207fc13a861f04e607244318865287650fa432c0210ad24f7c1c983b290c7008400c80888acf22c4460856710bb227442dc02103f607f400c808922d521666f88c1318211be638d85468acf15bc42a802707a2158413a80f12a62182437a88592982044488090d70ace1be446885e911b51be60fd81fd0df1159e2b7802707a2229445485671ead21662b785612259215e181954a90ab03f4314953090a308c4720484b80ee059a422cefd1b8a0abc73946238c4609ca420c70b23e920f62d986c8900b19b4011473186ea1f2c3ec84030dd24da2375c62928d11b9e23090fc8d9f0cbc19585df25e11b260f4861306d11a9eaa69305275d1a2e24393908cb3099413c45af835202b488a45718a9e4be22b6cbcf148a13bc5e34567914622b42f488ae8abf1bdc37886968a4719a42d244339b0210cca2d8d8e89db2dac4248b5a88f70d0c5284471846e34a220ecf6f0c923a121cdcce11dca06446a843698e1e4382019c03318aa0e7c768403387360e646314029a1f606aa00dc01b006600a445d403388e2591c01984a92a5507060f090d517c100b662e8c248053070423894ae80471c6434b401b8036008c047802d004600a400d83691179105603b8c248763502c6a2436d8cda0daa0e0c1c12a090da61b48c6686d71c4c34c43518e3209f20e0c8bb060622820cbc66d05e105ce381853681b7360c6b1843b1c5900ceb34803301b60c1c45d40db86da0dac2d78bd706a200cc0e081e32cd21c2406d8471005a006c1b48173028624a40cb884b0fe620bc34595031b0105ce2d781730d62508406d8471005a006c1b4836d028e540cb294351acd200cc45d83072cd20704384803301b611c41b4915300e656b41d840e78a46039a0e0c0db2a55065e0cb84dd09ea223a0cbc89309d224ba019c1c1032e00cc20c8862838315c42af856d0ace0da41b681c0832f15c42af856d0ace0da41b6819703834754436419788b2036c256847106da3d9a06dc36906da475406d40e7826a50da06dc17301ce435c0cb80db110e00b401180290036219c0a181352c89065e06d8fa7038105ce0b98197113600b400d966510f5065e0cb8173127e036ca92891682e70d441b4836d23aa05ca1a8c36906da4754b348657032e00cc1b588f5124a2f5c9f3892e832f14c40cb41c181b600cc1b5836d11e62f5c488417381b600ccb34802d00360dac1b681730cae23ec48b892b10f62f5ca928937028653f444d417381b600b400d836d1e463dbc21e84352cc63df40a181730a223ea20b9c0db00660dac1b6850b17ae23ca06dc0db06d63d641b5836d1e1a10ec7a740db806659a4016801b06d60db40cb80db17ae592cb1e88fb0cae3c8c7b7843d2c81036e06d83bb1195036e0b980da832f11c41b4836d23aa1baa06dc03306d60db40e088f717ae036c20e8d2481b759a40e0803311ee036c0cb86570cb2251447786b12841065e1b68f6e81b707041b6836b006623dc5eb893301b6247c1dd8197127611c4b23847b112e00b400d84a3028621dca15890881b707041b6836b006623dc5eb964d112e0f5c014801b06da036c42d80bd06a2349467e435186d20dac1b695a0832f07041b6836b006623dc5eb8933112e05c427283d72cd211c4014801b0a621c2484885190fde1f2c1a888e9229e247cb2680db10b613b405e8cf1087a065a1a8c36d06d62f5c499841523de247a0e0c1c107ae157c2b6836b225907061eb80290036038423881c106a228d408883b106d2144cad6435187ae59a45e983510cae17a47c1435183820f5c01980290036) (ReplayFast.packedGroup 6 0x1240a04913a5820f52488cae515ce1384576490f8b6216d44fe490d802a00940a3490989e613745a24907956e13845574901829e502247fc4f509ba293247ec56b0aba182247dc01324b523de248909091eb10ac35586d68a5314a438b86b1108523ce28891f691e313dc42448ef8a0a436a476c9bd12f20ce44bd48eb8c7a564a474c5f90bfe15d2473c5fb0c0622ba472c04722f9238e63c91a491c30e4463348df89ee439246dc48d2245235e38d90f291ab17a4a4d48b989de22e2468c1352b95233e9ec8392918b142c0bd88c4919b437c4d58481166d232e28580cf07920fe2464c06d264500aea10828d111e00aa463c179021523160f5909c9187435c25648c1a1122a5a45ec7fb0f62550245dc0fb005d0cce0f391a084df0ccc0e9826f21751d863528760917305c4864938d271d22de63c86dd2ac922d635786d48b8302a4a3045bf826e0be4240814f27660d52066c0cd022d152e2e0854b0b7d210e2cd95348037006c42146b380361aca0bfc01b02fd1c9600d87249167006c81648b180364562457c01b2aa922b600d955a9157006c88f48a980365272453c01b2631229600d932e9147006c73a48a1803647e244ec01b23c1226e00d8bcc9133006c82e489780364602426c01b1099225600d90ae8c37006c30d489380364102448c01b204d223e00d8fae8c1f006c307402f803600ba2bac01b0ae921c60a7871110e1223632784bf0859222e04d80be91130f8c1f48e14910f08c47bf4799823219143cc488383aa1b62440c1e12989009e01383fa8f9b330c1188cda83771c140dd41dd83ba1f3241ec305107921fe07996208a77078c29d428785560a1a1dec3dd077921f62bf924e90f703a487f465f83c6197a43cc0451a2121ce187963688db167c236486b8c9e574a432c03d0ff1218e2c58bb290bf07a44a7485d8a5256fa42dc4a52861214e3888bb490a3006c12d80192155058e30b81628f9b1c0c8bd478983ba3eb23aec48b278d1cee01e921e8c73075c31c46cd890646aa32fc4f128a104ce17c81328ae70e7c39d45698e0a4fda25cc6ff272d0c761839380854707dc3c4425d847a352203fc1d70eb900ae37982f2804f0ffc28583d48043227432f80210056009c28a807f0bca1b6a03fc02110ba00ac013851523fe0354151817b119244ac466870d0032185431a88230f4a08040ff802b212e22d435480210a2a0fe41dc84dd2219009e460856f0ac20a8c3168609040207fc0159097116a2174080802100320d4c0fd802703fa435c466870d063a0c6418a8e011d0636ac12e85852bd6333c7f58c4b00b201fc82793d9118d0c76460856f0ac20a8c316860903fe398418e8ccd07d2391a18ec1ff03f6369c0fe8dff004e3fac624822f11390a8e010802b21ae217415180d5040207fc84b8019004e15bc45a88d11182233429783d111863dc418e42a38546227218ed64f11910a8e151885d004200ac013856f11a21c5429788c10c0214541fe901f07a90a8e46880210056435c1eb885d004e15bc29783d11ee20a8c17a88b9119a48dc464420581e61de2010c87f0036008410081ff0056425c00c85730ac215bc2b48205225622d4460887d2406136c282954511923fcc3e688c2840b214c10283371171081610081ff0056425c43c88f08333151c0e382f28043008410081ff0056425c43d4021919a21fc0ee820103fe00ac84b88b502de00840cc81fd1c19066645c90e711021eba010c20103fe00ac84b801904b607f445c88cd113a09dc13c88790e2221cc42d87a7188a1e2c9ec914b0042240c461402b913a217418e88630056062444188db10fa22e445a88870e0a44140ed86a502de480c3d787a909b6140c3af87a510521b340cc88c9087e12e2015c8db10c6214418e885d00560ee4431801904b622e445a827910fe1c147f9916310e6230c46687ab0f5e1e9c30b80eb03d21d5c10294aa90a321ac45c431d863a22e232fc1fb03fa4e2a18ec02b10c6006412d88db113a22d413b945f11820ce40fd81fd1dd238346e083e3045e33840888c5a84bf566c35b402b84be222443188b911b621fc45a8339040207f400c93d9118e096c13c801b0ae600ac2b0856f0ad21c748b190ed0856551446484191db9097e431801904b608040fe88b911b6227445a88cd0e0a0ce40f490e70f561ebc3d387570f1621f413b82052196230c48193d903f607f461d8021803600842b483910ae607ec2b0856f03fa0eb44324205820207ec0ff8851003608040fe801927b2231c46685210ae607ec2b0856f0ad2097c905865f0cca0bcc17688d7029a0bd4440830f10be42d418e88b302d236a4102807d1ef521ce1ad90e710e5222643181891106236c4448887840207ec45c88b5119a1c1488286a502de13ec3d787a70f521d7c3ce88292616221c89e488991b6218c0c488830032096c10081fb117222d438291050d4a1ebc3d387a90ebe1e74414913d10fa09dc90184db214a221e366813105620b4c459488180320d4c10081fd04ba4f64463885f0a4a46a243ec01904b609e2436c03f242d21464288da490c708040fe81ff065a0cac37993b88ec305bc3b04861829e1c0c1848665273e2f1436290b690b707ec0fe81ff1bf608bc6d2485390c622740fd81fd1875159e9ec84ac81cb03a442b4019913a159c46688531162)) (q (ReplayFast.packedGroup 6 0x13d45255321a75a55c298dc5db003a51ccb199326a5331bbc94c531985e20bcc1628310a6170bc4b0e82f2a60b01142ca9304a6130754188530584623d6a97ccec91aa24b2e2298eeaa59324fca05506fa5aa41ba48bc2151f72156448b52c187aa13141ff52b5816a05fc1ea52b39e8e3c841cc8f7ea5630b8479252a7911e3c92951c1131e4a2324236529786120c0c5cf528d87220e2ca2b927187e23fca92dce2f095d493ea758aa0a4972dd496d8b5ca48719dc256523b8bbe1bea91bca91295e2a9a90fca9111022622905c0b3005d481e5588be315253d764648f5d03a547e6188905aa3ef19dc0ac91f6a05f40bc9a551e7a4363efc02888bf042e15648f351f785e20b149ec51ed87160e342ac924aa3cf156c98d51e182b219dc0e983290df535260ac8d491fbd473e0ac8677051a0bca8e2c7150da946d632682d2a35b17dc2fe889122353e165cc94af17750aee7c282bb23570ae46bf51a9a1760bba8d0c3ff0a064afa8cfd0bb05e511ae23586fa8bc7178c2ba468f8e0e1a3a6cad0bf1b29170602685c09b5b057c6be49438df6250c6d651919d361a147915187915e1a5a8c1cd471d6e114c74d51818ba2181a8bfc0cb116545f62e886bca2f705640e95177976603822b7c6030bf642ea2b0c56f0ac2181a8bac8c9072519be42183910cde22528aecb4520e54566464839084df0a341375157861e1a628a9c0d11f59451e336830f06d544b63898a4ca24b0c3c16e871f03de074a891c4fb258d447e23c946ca23742ec37d511785be1bea889c44f01b5444606d84531c5937be2e98dad8d6a15d268ec7d10ce615d2156cd1d055a36b46f7510d8966558c255510187021692199c1e706661b948d150ff809e4d52211c4230959439e30f825b003243862fe8f66a1bf1af437d4d739f061a147bf44218d661082686c4bd257d32de21e84531a1932d64de9072995f32a465b843b195d2e165c28d72995732a465a83db195543568df92be94b3147c52c83faa19f114c2288f2ea17f112422584451e7142ee33a86710ae9135e0bf84d6a16b119c85650b18bba1bea857c55b262542ae67c8ceb0732340a853d0570df5429634986950df54276978855b202141760ea9422a0b738bc258505590862252827cec91dce0e6476a4ec58c1e4cb272ace551cbd315e4578698806700cc62b8ec4a09b4f4c66a50418ef25594633502d827a2282403c6850af6201a813c5d117b2183280fc3b308d20eda80ac5f52039402e7d98fed8de60daa128c0ab0d9e0942054c0a901b13fae33686989eaf16349684ce39eae338a7e8cf670c0d3f2e32682e50ba215d2765c0a92809353e7678d4f08723b2a1ecc3d91d913ece38986d49f5f05f40e94fad91623ea644781d2835f07340e481ae9f4f1bcc37686989f3b069c0d081d29f131a7c0da85169f0b0aec68c4ed9a93e0c4262bced9074a315a7b8c87d228e152a76dc4b32c01278e4f18eea87b33b941ec8eda9ecf22bc4494f5d88d20e327adc57d230d3d5e3428ce49e9f2ecc06e4f439162074a793c121005d3c96089810d03a53c3e82d92429ddf1acc72d4eddac462baa745c60f08ed3a0e05a81d2885b007c2164e7f8ac6096215dc2b70576379273ac5c30ffd39ce92195b10e79278e1618d5091db23b44f14e5b8bba0f52266c4cd039d17ce2e585f282373d9c73f8e5b1dc6046c7a84e61899e0f52720c6b309ad382604e89229c0f05fc1e480b8855b347416182ad1d150a8670382b7054234f2703cd47055a39ba521c4fb09c2290a700c1811bf705f40174df1816a0f4a1cbc3971e85379e5229456825f05440974dbd9142045a45ec8bd26f10eae0f1807d075536a684385d707f536961c083ae9b1f21441394d8784ca579a6c1c06b00ce074a6c0c1cd205e3e7c31084129ad315ec7d94d5f822a074a6a4c32303a534968f881510859344671784289a170ac49a04cfd833a074a4a0c0491281036e06d8cfd1b0e11346af4cfd886a10dc6b44cdb8932445a661c0b303a5326e2d983090d1905860ed82f902c1311658c8b110bd22c72609c1d31162250234ec66b094e1a72608c67702b24b24b02802f114206040e9492b8b0a0822137c92b04dd232649588c8981724ac8be48e592562392421c92b108523ae49588ea97fb24acaff45d1925617425fac92b2c4d2fa6495945897b324acb124bd39256460a313c92b0c4d2f3649593a6978f24aca614bb592564c225d9c92b28c92d164958de6955f24aca9b4a4d9256559a522c92b26411a7e495869e946b24ac946464d925619324fec92b1c0d274e49591c4913724ac44d49bd9256473a44bc92b112d25e6495917e929f24ac8ab4945925641322d0c92b0b41224e4958892928724ac805494192563f4249fc92b1f951bee49586fa83a724ac0e9493d8dfe4fd249dc1db066e568c85249399256379c9af4937860a124496d4935925606747e849338dba45da498c92b11920e3a497c71b094a5612325c5650c964424179492d8bae094caf386e292572fd4496892b17f924b6605843b17e924ae9588c0b08a62fa2494d21d1fd902fe0c780be924f011c0888925a02a0372491d0bf007a4872490cadd26ce2b9a48fc1e30cca4b2a48ec76b0e4e494a48dc643247524661f49208922f004c8124915922a0bf417b89c0922b262417c8a908283) (ReplayFast.packedGroup 6 0xc7653181e106aa1eac1d983b706e611e425394ef2c3e29aa0dec183130606f418e8a72837b06f4039818314c60c1c385905511b61e9c535878b298a38ba18ece03037b01cc440818314c60bd44c181e106aa1e9c3c594c50f3a29cca83870b063a236c0a681bd14d619dc9ec930b0506298418f86a10d4a23ac8e28a749103060c53182f5130607841aa87a70f165314087811500e61c6460892a914ca413ca8896112c1a22040a682f3061e29346d9d3c7176930460c18a6305ea260c0f083550f4e1e2ca6287ab0eae0454039802104ea3f2404280871b66129c1878c109b6729bc4c18a6b0192474a631d2511fc9060e0c18e1129563a42626cc4d1b66371c11c8c629b6708ec11f8c2e989b3a5c6d9823d189938460c18e038e323faa611cc231b66366411a8dc69847380c11d822d1c212e5623c920123b9060e611818305ea2e5282ac70b06ad40ae58689af142e20e45a84c238306308a60fc27518f20c448fb902b183e0554a2e83930ab2404260fc311058a09d463c91f7183e47c494c83930026202a815c27518f2008430e837d22de40aca2e8151009e55c4017502b9fe60c440108c1f22ca1bcc94c905511d217542c6860c9d8b4c2c35e4e618136248a0c1c18304ea398448183111d8a40ac9c592ad058a55bc94c937aa0570bd410e904f16362bfc5688b130e16432c81583569d8b3b14768cfbf25f13b160438085021e045401082751d8a480c38e938b276e442416f82dd0df618fc2b181d30da24e9a762cec5010e02140c18e61021e045401082752716442416e856503a605fc25693c523a93b16730818324023b148d289d11dc53b161d78e61821e044408a818304ea31e476883ad06224dfc954960d2c36506c901871d0df650dc31f85d30da24aac9a38f5d237249349ec8e61098e3b141468186a86f3fcca3295e8a8370eb42594ed183060c44768922f1da2480413a8c7903064774a7f53c5937a10aa768c06504ea31e40878111022a01cc0c182f50042021ca0d92ad25fe0b1477491f725321564179943b24960e4c0a690311da24f12a0dc183240209d463c869129fd3afe4d08b17090e2c520c1c2f503063afc5cacb9504ea087463c890300662c4c4d08aff29fa2b429cbcadd15da4f0c5014ebf8306308e13a8b9518f20eca5cacc3b1f7e308a0c1c71904ea0c3c7f0952503060c3c13a863b172a31e488489032a052e567f0938a899f133c75f924c83070c3c7f0871904ea54947e48805094e0c3ca1b83ad1206021c0428fe10cda043c08881152a561c6417a802104ea18ec47585d1172a17fc36c939722120b740c181d3274e0fe29cbc66d2496148c01293970d6645cc9a5941a972b01cc17a9405271644242ac90271729506e484941aaa6319b434b552b88f22012a81d04f0a460874a8155258c7e4edc9c554c584ea531452e550788f2127ca83551188f21274a83d20114dd541623c9201254219ac064550395fe2b4456f89a116260bdca7ec1e1219640ac1aa54cd9f922332a62c21d18f2432c4818a689643199459054c1a40207bc9ef8a7314c611e4a6054c394c629cca60c983296b0c1ca4e54aba9562c3418189aea9570c14184899ea93f2b648658b30a93b298c53989832a0229aa572c0492aed2486910820e89c72b9c5728a0309c6248282ac71512064154804548b95ce52bc56e5271a40649c4718547790864562a36cb1d13422bfc41c8a08a8cb187443f9008a8c32bfc96d8b16a3c70d948f1545f933e01f4531545b93462ca458091c11645516631f900926555146032960d0722512e926863ea87f2d2c4d58b49289a284a471c8e327b150ee23c920113cd42565848b0d133e42545875437961226ac59b8ae7286307842df541ba6ce506c4cf8135140d50ae2738b3ea8374d9c582899f28134b1c587491f93ce2c245828b0d123e267aa02c9a31642053c9e2c9a311022c0294bc9a316022c8459381e12789275694b89c1060a27529fbc71523594fd6681823d18354f9e5568aa709f627ca9e9c1ef022d380e70182311d2d4f1e19381d29df700840d881b3009222c2762d3470aca008428586bd02f2274c05c934b00923b12630c17f09a50f266e28c61047a3bea0c1c5650042579c9e381830792074c82c82e306554f1e4478e6103a54ee66e48dc0a767458c25653a78aca060c263802f02fa41629cfc1cb0172223a9cbc1cb03061944179539181960344925538d851a0caa9c0d57107254db62e082d2a6d30b4c21484329a9f17f42fb863d18ad0f661ec8bd52222353a0c1c18303021af2925c88f005e074c09482f29d7f18f4949955f099e240c3578842899f043c08a92932abe240c913938508ce074c26788ea9b7340ec4f3924a98a7314c75f823d1b714d7e1be8902a18b1c0c8625341870e240a8bad0fb207a45d2997c93f02852f5647f8bd509d2293a47fc4f111fd47be96d8a93152a47bc54c532789ea13c44fa532388f20ed488f48a99152517290fcacd132e2a7c55f83072a01440680f84ac9da30f1c7f94e13aa0e074a339c6730b49376633991009aaf376465f4cbba8963ac23e6c7cd19752a8e4c4921f029e2a8a5accb591525348e28d86b69847308c6ab82371c16348c2298e129aaf3b4477f84531aad308e6328c5508a6308a557c715149753dc31f4a43a0122aba2b6c56d1486))) (q (q (ReplayFast.packedGroup 6 0x50ec0c180730a4a14aa298c71d2406075431f91ad0cea2f62295cad103c2133c1ae87ab0eae05a40a78b3b141e513459e4525a4020eb44818087010a044403981ef2876008413a944f266a1c9409884012b96133e385870516a110061a789a7133226bc4d289b113521494332870b0c2e1a8c4164355804650ec17a94af031b50ec13a8b4915aa26ac59b818d0e160784332835d0f561e9c3ee882f0f164ebc11983732196240c59641bda92e25da0c6cb4913562cdc38581e1029e4482011c18d037a1c640118b0915fe4804252835518ce09d463c88810a6214d21aac023031a2c2490084a5160a06f457f871926fe4aa4200890316060dd47a48355161e23bc89583cf160e50d421384191e810d5632d86a4804706341aa81bd05ea060c01184cf0e5a14ac2528b17135601f434594d1272a47145a586c319151cb6267866b004606341aa871905ea060c0108073022a0444ac384a51356197c5a58a4b0c7623ac2fe869f17b22244a538efb00c6148a32fc3450e0a0ce450995cb14862bda267c023031a0d540de8183099e14ac34984ab0e5a53448e28c670cbd1cb690181830c76319c32f85130d3e272232fcb1d06860c3c56f452ba40231bc58b44cf8046240c0c681bd0e32060c13a811126fe133c25592030a56534431f91c50bb6197c281932b07f5039e075814f01cd197ea34901d26fa4a948e1851c8a5709d40c181bd06aa0634011890300e6133c25592030d26044408a871905ea008431d92ad0a563d249e582bf1436197c2ff916315ca2b4439689430a46536c501883915d92b464d8834512ed286e31d8bd92405197e9bf91b92552197c28e92a50e5b0c3c50d465fa4aa43b40e788970355073e0e7817922f914ae1a78ad113422c5458981e10a4a053c07581690eaa1d5c3c5872d0f56452c18c835d15e21c1434f8b1c899f48041cb8b16804706341aa81bd0e320bd40c18275004614ac2678461094a2c5c4d5807d0cbe1a2ca68863f238a4c6c5a583450672284c8e18af68d17060c31d868b0db22d2c1a287050672284cae58af703d60354521c1311a591a2e58b8a431645197e252871905ea00847f9861d20124d042ea8c250262572c38290e1169514ae011827518f206f438c8115021e4aa4b06868b2b0d008e13a8c79031a0d540de87191102008c26786930a5614d68f6916a8a5718ec38c852b0a6349c4298452b830614ac5a5869f0a5e529a298cff3240638c491988ef21da493494644cfa4022c5c4d5807d1905008e38c81bd110218ec0c6818326fe58449558ff30046100429584cf0db22d2a200d2270ac64aac7f9920328ca514447783d2831b06f42988aff031a319c0de853115fe06344818b0304ea2b3c0758617133e078ca2f835502222f143aa87570f961fcc20093cf0cbe14d41dc8b0f1602136c30083fc978b0bd40b381370d4b0c3c56e418d837a14c457f945f031a0d5413a8c790d4a320c2308c8b22d6320421f8fbf2cc5290e1b78c6a8d4b09d463c81bd031a0d5438c8115021e4aa4032960d2ade388c345c469061e29346d993d88a630d54352448383d6035408b41e9963a0d14504418d837a063429884aa831b14c41aa81bd05ea060c13a84831486240c6378b1328c22bfc56889a1162a136c80781e9029e1eac3d7875703861a2c0b6818d0262042c5044a4385ea06f41aa84830e3209d463c88810d4a2bfca2f8c91187e08c4187910318652206a688a428b7f0d0c1a08a188907120c48194af15fe2c149cc8b0289071c64b08869686ab06f423c920106aa117658b849713550d560de8354870b4d7457f435588f24804ac3831f9d7e120c24e89a6837b06f418f96331f9226ac17a8b3706aa0ecc17a845d0d263f245848719030614ac5a58a4b04ea31e40c180210c7623ac34f85fd17b22244a5388a3070a07ac08693908a570d0c1878ae688bb3f244d58b37076e0d560a78fc9161207840c1802104ea01cc042808702d21d543ab87d90f560d74370870508ba2d2c20b8419167e05fc35784d90a56579c83394a6863f58cc18f81bd0e320bd41aa86931102267c0f18b0504ea2b3c1d983730b7e281c5e294d1201247145818b0f0e0613cc9994bc584ea0ecc63c80210c76501c87d88a32696136c5ec8131281122060de86a585ea52ba2dfc14f03c642e409a86e11ff10d561db831fac660214088811500e614840de871905ea060c13a8805075a240c18f899f159e2c1458181e306a6053c0758bc50eaa1d5c3c5872d0fe6452c0b68319279e09145779067161d0c7e388900f03d24b6c3d784db0fee3bec18f86db0dae1abc30088fe863f42449e78a18837b11e4ac394cc8307060c0de8982863b035445141bd8306298c0de8a73063a0c1c74841bd837a060c18f818314c6260c18e95051f9229bca7784f12382299c53a94a30db10c760de8183063a0c7ea6e8a64863b0bd40c18983063a0c44539950714c607841aa87a70f1653143d587dd037a5304a77831f09b60ecc1b993af14d611849ec82c701b61144845431f872a060c4c182f5063a29cca838a6303c20d543d3878b298a06f408083b5183e0c7a18ec18314c6260c0f082f5063a2994a888ee3061e297c3528a6f094a16fc53546a58306298c0f083550f5e1fdc388853a863b060c17a8983037a3f2418e431f98be3bdc70794991b85) (ReplayFast.packedGroup 6 0x3faa0c5c715004218749a09009112a1aac3e8416f805a039c5ca94ab004652bc5a48b1702d716dc7594165a95e26aa073c7190046558c016802309561a6a016c02d2406480438e8fc908f2128ca5580e7161a267c582814f0cca059441a9415161e23bc2898b07140e10640eb8ff682cb053c0de40e7805a3f24a559201094611e438e8183004209d41a7816502d623bc0b781e10316039ca808a0f068214c457140e795b22cec5988a1701ce2d0a0c5d12b0e3a23bc9008903075a1a2a0b7c183004225dc1a08531133505ae0b2802d1f9252ac90084a308f2008c0c182750a6a2b44267852b133207840a7835d0f561e9c3ab882f0f162f8409893d502de40ac0b5818b0cca08cc865416f8e3a09d430e8e3124320b520b2c02d1f9252ac90084a308f2480c26d8275289e458c99a8525099e1a2c20081e106ba1eac3d787a70eae20bc3d287d30f1605940b5818b02de552459e418b83c25524569416fa956432c1d98373080a08dc32b868c82d70784aa48b2a82cb2d445988b27168641e4351909a805b008c13a802d295605ac586899f159e2c2424f81e302ca281c0c58b0f02de544c0e787ef230a05d43c590cb160505be26d84f902dd073e582899f1612078c586849f04ea2b3ca8981cf0fe62c0c3ee890306e64eba0c5c1830e660cfc0c58add15de06369ee8b0482cb05ac4cf8b0903c600b45868709093e09d45678023031a2c3c2978b0302ca05d486591430f1d05be8b48b0082cb05ac011802d031a2c3c2978b03133e2c240f18b0d0e12127c13a8acf03060084582814f0cca073c26d88a302de2b740b289e0839f267c582814f1612078c586849f2956544c48f87f30fde1d5c3c58169046e432a0c6c99f1612078c5868709093e09d45678021031a4614581817521961e3c3fb853726ea136c18e8b00831b267c58481e3161a52ac5828665234505ae01694ab004605aca5794ab04ea2d2456a89ab031a1c2c0f0918506ba2cb43d380eb8c2e03ac3c5826302eb0874717416f8e2a0344065811103d6008c010827503aa05d431f9219005e539411493f682d709d423c95c113cd01fe6a7900a805b380c011c02306220bd4010802d161a267c0b78b9515fe01f42db807f0a622c3c37f81cf02d6281a0e7c1cf290901fe011802d161a05bc57f85b7133e01f45ca831105ea2c2438481e3109e2c1433b81590486281c03f8b0f0e2a0754441863f16022f6427c8f7884872c240f18b0d0e122bfc17a802106a605b40bd817904862c1c5778b0f0d52220c2978b012bbe2c0a1a9c1eb1e4a074c0d8810f1059090e0f185b702f62c1c27081730fe620bc25c416f805a267c0118b0d06220bd4010816f16124804298847909462c3c58286ff0cae053c8e88835037b1f7c3ad91e508322c1c99a8a0703ae336a0b7c275005a2b3c4cf8023161a0c4417a81bd140e05bc582867702b201fc587871503aa220c34f872b0df62c045778b030d5e593c583407f84ea2b3c4cf8b0d030601fc19f87ef15de1e2c985821d18f2432c121416f83c61c242908275159e0d4c010814f0cca062c587871503aa18fc8d6867526be1a7c37d8b0315de1a840b7890a8317053c0f1852104ea2b3c1a9818300fe448c3f987fb03161f743b193af01d60dcc121c903160506f6016899f03c6008c586849f0e120bd44598b0522b6240421f8484805b008c18882f50306008413a83550cee05640168b95037a14c426781cf28da2b4403e81e12b960d743d587a70ef620bc3c5864b2616087463c8243120616dca4f464b95f616dc09a84b91431073e01083110a621c740f7920302b219dc13a90ed105a043c95481d3039e4754a6a864b0855073e63c960d22ca073c31f465f93620ce44ce41bd804600b45ca83550cee0c4417a818304ea197c0de81d50d3e52bca5341bd92fe0bd40de88e3062106f656884cf00e6045408895cb037a4b6c0c98a17143228242db86c5106d197e011802d172a0d5433b831105ea197c38a81d5110614bc37d86af29c652bc5a48b23167e2cb458b85b707763d5232fc023005a2e541aa815906220bd40c18275099e197c471c4b311c5286e19c8af691c746944718c79058a53c232fc1eb00e6044408781d302f606f496d84db256e06cc09895ca837b26ac32f8b4a805b0d5401681ef27bd00b60118355116619dc18882f5030600b438a81d511061a7c37d94a715f606f4357849f11fe4b6a016c02306aa22cc188818304ea2b4450d8a430766008c188827518f2307c9ec94f1058e11840164a4384ea060c1888ad11436056417a8021022a043c042808703a605fca1f91db25b5286e23c88e3051a529c4d3c49f15f522ce0ac8311004207ac440882d1146043406588b307060eca440c1eb021e02140438f4286ab008c1aa888129092666507834516792206010802306220d5429881ef240650ec17a81830a6a20b429583b300460084188920303de20b4440871d0a6209d463c8c1f133204344d3850307ea22a406692991e4a4c2c179828f030d269ea2b93ad28960e4a4ccc31128ba45d442191f110d60b1c62e48818e3a480c7f98e3124e2402434584c3098a4ac4475482d8d4a517487d811703562914076872d827a04fc01746a5819603440d092a6880b4a5c0b4814f15a62cd41dd84048d171c747f9861d1c624024ab8955e8a6b)) (q (ReplayFast.packedGroup 6 0x1bb434b4b2b964e268c58088bd1645296652c83fe8ec32c2c5a689ad0ec22ce258bc3fb1a1a0ffa58ad2731a15219e43383fe94af0ce4546488da452210c230888c93f7157430341dd83ba27aa487c90f14ae16dc4fd41dd94de29d40ee8a6096273b2467095ef1c7d2c1e26484bf07f12b6eab784b10cee4dea56ccf3d08a23cd256ac28d065e1bcc98547618e161d82569c01720f52b4677c8d5508a23bd2567c0b70db9269e5c889a706a921a6847886890e32d745b88b7510e226da547cae715c6121c4cd4a87857e3ef246dc1d122ca23a2434d57f009202243c7886926f502fe15e80be8ec30c1c46d433d867a1d82392c0210e49290e0f08a4294ab112c8674a518bee439a1d5c49d075503b6011905c819b03b4066421b80a2086a14ac6b5052923de0a8910a91df1c5c47747098e1223da474c02111d116be1f885ae88db01b42364a4f8bfa17dc01085749497008c13b4a4583b248b2110c1f50441290e23f9548947305f4aac48858c262212517c70721a114e624c85388b7708dc2dd48a38042228a44ed41d113928b636e8c78944b2c8ca578b0093e3069c0d088e493df55fc010804b2106223c98c49e189fe13f452a499993322c12156c2ad066927761eb9014937340c47ba491fa95630da072c0210aea421c6d4901d12be2c7c53389a301ca2c02485d3e51d69240e22089028887242c85f844292173cbc79984511ac1219e43383fa8bc700842f14903888e365215dc2bb2409240696083fa91c74dec92548b3857e0aac6d748ab860626d2450cbb109fa2e9244ac2ef283a223a441d1a903fa0baa430cf531a020f7478e484f8872444c7964837974e2d62416c305060627723fbc91514f11f4632993a31fa51f1637f912e8f1f5074455478d9d6a3a6c1f28eb08f132ac49b28a92825304a40e9477ba7ce2a9c8718a908a6314c45c84295852a0cb23aec02111411cce4f98aad068a2a42366c7190d3114c651685308d731b3435c47118e221ccc5b0833b17051cce512834116a91c4651c8a25145d1b365438345066e2a3a35cc9ff13de27c214cc2990659192e0ed864a8d532d844dc8b7d16aa078419c864a8d172b1c4c88a9b107227e232fcbdd1072293a325c7052261186e77b8dc318be097476b4617864a0b4a2f1c61b0bc516fe1f18e088a77144c9b344f989ee13e229bc53718320f6c610453787d20f7463f453581660962298cb81146e0cfc5d4452f9c5a444485080da8a2713c428940718c1e11840384525937a2fa2289c4f309ea294227cc70321864fca267cc851e3a0e947bc44b9868629d2247d3eb135e50cc586445d8bfa1c5444a88910fa110164d58b49060e2c22200cd1d0df50ea61a9833482c72bb40b18adc870b4d6456d43558cbe267a1a9c5bf281e2c3a0eec33f03b90cd69cb8ae6863f268c5918ae116521e24505431d94122c7458b93c315fd0c66028959084eb2c5ca578afe848702d41e742338026360c76586da8453032c068802e839f42549b3943e8387050ca6d41bd95a2267a0c6c479031746940164183897e145a0bac15722fd00b675f831f005a26aa03fc48f08b9008e0118a630306260c0c68a750e2a01fc4f583370682298452f95090d624ef40ea81c5039a44b48f08a73287652d203fc023031a29d4531827514ba060ca27852f14de29a403f8a5f066a0be4530900f22aa05d43d3407f8046298c0c68a75289e29bc38881e10042062c1ae954105ea01fc539418b8046063453a81d5289e29bc38a8a6303c21ebc3d387f70f16062c0a78a6b0cee1bec357918b14d906360118a6304ea29740c18343068a0ce452f89eb14c207ac0bc9421051a1bb437a86b906561b3c85982452bce478469689d31fe629ac09891e7029a29a4240914b0f1a1d5c5f082f5059d062e13a802314ba060c2978a692296070c1228319287905d612294ce82df0bdc1828aea82d70cdc9324163868a280a075c303295d039ea578b48805b0c7c2458b368047008c0108275005a05bc5678aff01ce480438e80eb140e05ac5818163161e23bc895807f286a12bc0ba944282c7267c0eb945f03060d1c19f8add15de058ca558b0d0eba06320b1c1d7240209d456784a502c62c120b5c0e70e3a480c0168ff3063a4024a3288ef039d03ae073920108f21c740b7802d15fe517c13a8acf0046458c8768229160250d4581914d28861f3c0ba87c5160a0dd41d440e782de00b457f80230042039c03f94ab02d62c32073c16f133e2c240f1802d070a2bfca2f8275159e008c0c18b0f0e0603ac581890301ce31e458688611c5e2c12075c1e30d9a14ec58280eb0fdd05be016802302de480c900871d037a52ac12188ef0a2644ac257818b04660d4c03e8c4f030604449bf83cf27da40ecb06846714161a7ca644353a406144c0c1802114120d042988ade848706f4a55816f240211e401680230306133c1218ad103c20d743d58757105e07a403e95cb02d2053c4cc93d527ba192a18ec71d03de48049018ff312064024a3285d5249a4c549c28faa848706f426794ab02de480423c81ef005a008c0c19163290a08a411981e106ba1eac3ab824300fa572c0b48131029a313c088810f205e274c81d937c84872c741a1833915be4f745784233935e05ac4d042298e3a43b48b18ff32012073e345937f2abd06f60b7871d0046) (q (ReplayFast.packedGroup 6 0x4be45138d9f0e211d8601083ef0a3605fc05c8fa88a5f09dc8758280868f0d1c5ae8a21068a2dda23dc02304f1039629780e5075a4a6c140847b00ca044408a808700421d8444081511223051c3924761875a039459a855f08f644b4010852f253609e40438115021e044468e806505ea01cc4a0876105ba0b5c0e9928702fe244456e884915cd1d8617a876104e638b41c0837d08ba02dc4ee928707f621c2467d28710e11cee49f812505a514be072847b0cda1cec0438115021e008c01083ad00ca157c59a931104f254743b082dd05ae19642978881065a4a1c56e942f2c011d867168273016e117436e88ce88f70c3c07241c39f7a070a218c43119d90d1e23d8ba9068e28da23dc34108f51cee07283ad100a0a0220dc58f05a60a4484341c3a97238ec39d8cde82a728cc51e40e5883603941d68065072a09e4140825b0222043c08a808708ea47a400c86ef038628c41fd815304ca02dc9254153850204441fd83d700ca09e4087811508ea47a437686f10e2e1bf412d801902020dcc17a807304e60b7416b8bfd065a00bc0a9876116262bec4cc83550d7216cc3534a3180ca039413c8281021e0454043841b075a11d48f486ef0de2070c12d801902220dcc17a80731462492c13980b708ba40749ec92969463019407282790502043c043841b075a11d4a3e91e90e2e096c00c8311224a05fc28e41c3a3d21c5c37886ef28fa0c44704887f2a3a140ca20815302b23f5421581c322c9178e38f85d0883703941d6806504f20a0412d8111021e045404380190bc6106c51883fb159e09cc05b9063111e3842567c25b00321bdc410924b02b22ff2518c27904b600641408311159e5474518893f058e00bc9ec9441078e1b72567c25b003215bc0ea8bc5277652fc1394a3184f2096c00c8281062228c413986f728462084925855d2c0a05647ea8847085528c622e82d293734cbc16946d98e3e46022f1c0e504f2096c00c8281010e04540878111062201941b982f500e61b6420d85e3127e0b1c01793d9104209cc05b901d252d178e20d86d901ca09e41408087022a043c0888311075a01941b980730e4a2cac12d801905ea0754139845d27b2178a4d3d28f0db920866db94728db3039413c825b00320a040438115021e0c441d680650c16075420d8273252a156422e82d327b224fca208acf005d117616c81252416074a20dc0e504f20a0408781150622096c00c808705ba536c440932e81cb0c441d6806500460084abf8ad30112423402380e508ba55b42a4871d0a06072420d445d81ca01940118089008e423418883ad05ea09dc30f86d908ba0fec94c94d11df2208414695e32615208601182770c3e418c13981cd039206ac5188e23134e4e2a22ec0e5004609dc30f8065211a0c441d6863d236a23a46d28f0e81cb3b5c01182770c3e117431f871501ca01940448047165511761d68311004655fc032908d01ca4da401182770c3e096c0108da506f619dc22e851f252623ac30b8e5d1041039603280230112011c846957f075a06cc76280e500ca0224023837305ea01cc2f1d29713ce26e2072c02304ee187c31f86fd062236941bd81591faa536c8b2858f24c6534401180e50bc53b1603280230112011c84681b306220eb47628f0fa6d20c4277cc02300ca423476c4ec5804609dc30f863d236a00846d281591faa19dc22e88eb0ba212fca6d8ec49657147c1f58b2a87cf0f9c8944e5da9e65862410cddf1af23d4c72e88211ef9106e77c863b0bfe17e41f78a4b17d2446c20d861704e53be6a2c83fa9daf008c76b929929a2217413b4ed7875a15240e481c500ca008c846957f062218ec01182771dae1bcc16f82db065e3bde97082729daf18ec42e861729b609ca75fc1850a353ac60e595aa9d2f1b748564e5ba5c244fa310c40f2b36188498a4e3f82fe1362492c047124938b6336924a8837106c63c4e119f5e00ba094c02f024b04940944e0f9faa0eb48ea4e0980462f14305484f9bb22242297c1fd05ba304a06dc52f01b611444274dc78e36575a6e1c3110e3654c2571cae715c62bb49f7899a9957299458d85b316312e166558b8507c60fa46ad4db3844e148a4dbc57f2292082a3f4c7e9136d2db62ec83cc899b13342924a8395ba266c1818a5e936f26dc1818b5c8b6f2bac2db8a790b662db22dbc5b7150536be2ec83d285ef0bf417b899e9923372c4ed8cbe95b3140c94f49c3a706324456c47e985fa0bdc4e145d98bb242c21eac7e907a936ae72d932b149917762ec85dd2149109e25e84269b53172c78743e199d60f847864d95a6ee260a610c2ab057e36aa48ac16703c642da455cf1f18423d523fbc7f7122a22ac5ad4d91a556489c31282049ac337942298dca9a3b4f2438d8b3514993436161921299b74c443054b7196e2579a444c889198932469c18d91089e3e5a63fc71318ad07a60f48afe98bb1c4c36b4c3f9dca34040c78d78986f46fc4ee4c33851a53ea610c3dd1a05307e0c2928e98330754a464c11a4be47525e2c1d517b11d86a858760976351a45cad5e90df52e46260842a958b268c5628a66970719b444e4b81935a2df61818a70959312b44f4cfdf0eca47524e5cac9139627a25b8d1bf0be92d8602595790111185e2ef861704ad2d66b058a5896ab05e429a4b43935a120459c4b358de6) (ReplayFast.packedGroup 6 0x2962434c61f004217e447490bb044e1692430c021049a00bc4478a388d532c9458089a314161c3c4684617a3420fea1fec3fd146611fc24c88ec8bb31ae44ef85b3146508c61fd83ff2c2614f42ec4143a56a384a072c14304620c4407288710e3214ba29dc8cb1a5228dc49143d9910e38a2072c0e504620c4439d866d028655fc0108871100a18ec475847909520f6413b91bf1b664a4c2ff8eee87b30c441ec863b0e3219b40238ffd124a022429188e90c9a4dea1ecd2e9062219b447586a10c761c6456982f500e609dc6d98a510a7649545719073250e0a6c7ec8f8903660d4c1ec453b8bca00842ff83f911d2250c26d864d250e1aa496d8adc8a630afca4943e793c63702118c14315a655fc01080e5046225ac9e08e0f0c2e0a0413b861f07ce09dc8df957f0a620f5c80e926307d514c68d28277237e11e4569957f05ea14c41ea84bd07fe2892298d1a50a5e1c5437e8277237e534433b886908f2056417a807307f6218442f835d0f5220a446d94db03664c2c298853b0cbf197c4ec48db89b6147c96d942117ba2e3c2b48bda8c2f25ac0a182310cee21a4569957f10e218ec47582770c2e236c0238ffd1b1d236e118896b0cee21c44758e0f02862b4c31e80e5234a18ec5f48bf5097e11e49e082f511b60f84512496b8462050cb1982808463050c1188276922325cc19c896a90c325b45d2912717450f9e0238ffd124a46cc4288273005627c483183f6846321c411894d125322174488423190e2050c569957f004218ec13b8231008e3ff48d9885104e600acaa84231828609dc07283af08f2050c187887111b62b4cabf89110abe0f9c8df92930c7a18ec17a94db236a41cc6ab8d29115608c4a4e455fa0fa211c8c443e781ca0ebc438847902860c3c46d80210c7a18ec17a807329b60b4c16d828d0b4a46b42af43e190c20f9c1f048db8c7a18ecabf80210bfe17e452590bb223621a430b94db04e6169446d4941913209ca491d4c71a51244618780e5095a0eba451c4a9075d2206300828090e3050c1404847809206940cf8c0a90673e546c68ded1d122c54948473b894e469236bc08500464694251867702b2383c9ec871f03a648e4266468fab9e16cc3be88330d1d11765d78a97175a195c2d98f9287fb0ff423f848113990ff65d68499138d0ab624c898e83871e9c3ce8b3f221e2bda0a1c087010a0454087802102860ab4188866d08ba0ff40e9888f016e0ab40438021022a043c0428143062219b422e83fd03a60544088891103850ff60e582f304ca401488441c3810a050c0878115010e0084156845d12824a1c1888fc90386044417a807303a605641fd901d10e10ab60a180210386021c0428115021e0444011810101ca0bd4039829d0e7600bc04a80b3016e074c1fe88a3061e056413c824d055a11d428890d708f230dc2afcb29160249eca0242ad895a279c8e682ac89c72bcc594935128b50ff608a810f0286021c042830f0dad0ab67ba8ddd124633fa0a1c087010a0454087811102861c9449f81470222070c0878021010a021c0a188b1022a1c9449f802f01722204451802304f20b1c170815905ba109c13986f50caa163c44c41438046070c13c802101ca050c188866d055a1c4c36a86f50b1e224a156c14306223f2408781151282008c08881c304f20084043808505ea0ab423c84a709c600bc1fe855f17fa0b644cc455f8a3e00849cf80b9203a211c0c08531178e0f621fec3ff1c0e146a156c14306223f2408781151282008c08881c304f20084043808501ca0bd403991a509c600bc1fe82ad119a47341d49404855b0bd45fe82d9250e0ab2271cfc9128204944de8151250e04bc8cb8add02fa50bc54784e287fb0c44010802f1c0e146c1fe8bfd0abe26e2156ca8f0559050e0438021021e045439d8023038609e42c7814329b60b4c1398291113128f621480da946f346ca0c48cb9a42372a0e1c1c3010e021408a810f0222008c01087251146220449f802f146e09e4134824d147a0c441708e09178a232c28892d10e3e429a51ec93f061e45ca51bc087010a008408a810f0222070c392893f005e228c458888101720fbc8b982e11c110a1e3c88286944f376c21d8de493730b7413941c3810e021408a810f0046039401081c30cb2175c13c82690dae3f241d78523094e1a4c8528fd10aba32d44dc860b17b21ac49708a21a5da036a4dcc10f022a1b5c23c802105ea0c3c301814508ba266694383348daf0084188845d1371070e0108087010a045408780e50dae0c4439d802f038605647078c11108e1c46a6a82d28387021c08781150dae0c4439d80230286536c0e187110ec3008c30541c3810e043c08a86d706221cec0a182d308520a34a6d829d022204041ca83d70ec226640e18dc09333044401186b913be408c68b8cbd031e054c2d994888ec3008c388c1d52b891b5e7e48021010e021408a810f0046039423d87110c1623f438983af094e1a4c4cc8cb50dae1bd413982dd061e304c06d471188f603947e48021010e021408a810f0222008c17a8073144211e425386950d260c3c0a287610c06224c37a92391132509436b84db25f250bc5138711133e26cc3868914912736cc4494761a3021d842ae8a31996a036a510c0e5075d266623c85e50046136c28f8bc50a322f640a292a50c22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11cc97c4485830a218428e832d0dda436a13cc45d022a043c1fe80272b023f8416292ff0aba4ab456d82790db612b40ac8e0f03a626f45c8447baa120ea632c93ba84f3045413c414388ba0454087811102020ff40139581031a46fc23c825b1fc20b1497f855d0ab63efc95682f507ae0fec1ff81430c2e44ac281853d2826219cb09802526fe0cac1d48427072a2c4c239c02300e62bec0a98d970a56548a0a1c027255a117408883fb022a043c1fe9581031a46fc7f082c525fe156c02581fb15b602140a1445d87fa009c9568281253227ba1fec027061e3f820a9c6b913be17642d98152866b32d4219423180e6277c35c83fd04821df43d6823102a60cd422e423193be1764a588d0f1d0e362c7338f9103b608c220dc17f1c0e3ea21eacbc708650cd6332868e82a7054c5c3833f176d09e608786d7095909de04e8e56846300ec3c3418d88f609da072c485160900ae4818442804f009c18880e50122045408792a926fe00ac0ea82312b1a47740c6961901220454954937f2a1e225c572819f0db506360728091062207540118279021e4dfc0c694db05a609cc14692e0831b0c44048802304f2043c9bf950f031908c625984af0e2e23bc86b867702b21bec0e986b1030d00ae0138311053a0394048802304f20454087811102024aa417a802b00ca586c4cc808f009208c41ea815908e6074c19a84cd0dba1c7c265847528fa147421594d507de0f5c8b28659092a51b4815883327fe343c6f58e611ccd0f56032808f00922664048802304f2043c6c890fd04e6418c1d5c28d05a508c6072802b00ca023c0248999004e0c44048802304f2043c257846904620cd436e95a929b6106c13943359332586c048802304f2043c9bf93472aca158c985951a8463019404780491332586c048802304f2043c9bf94db26163bda015c02701ca024417a802b046246941cb8475280251b2118c027062203940488115021e4dfca8784af0cee08c402482c725ae238a118c0e5012204440118279237e00ac0138335095e19dc087811502b2074c11891d508f20c4417a807307560f5461b86a887ab03940488023021e009c1888279066a12bc2c7950f29b64e744a043ab83a605ec388423187fe0fec2628230866b02440118115021e0444954860b12e60ea42578334875305648ea81d308560d1e26084cb07f100ae07280910046009c188811525524dfca8782f500e612cc8ee91a5072e4da40988049112e4b5c572802b11da05ec4434335862202440118279021e4aa49bf950f12e641cc219818d80920b1c96b8ae5111e00ac72d402781ca0244011827926fe543c33680272c161c6c25290db031a163c19a912b29ee44b444995e91b210cd601380e501221c6c86d84db2c1611e4252830f255245cc0118279021e0444080937f05ea01cc19a80651332489c87e8d91111a023c5268273077200c435084c320b257a419283d721e64a1c25d88b8866b03940488027031a1c6c86d830f0cda008c13c811126fe46fc19a8bb1203a2c44570935b16510cd638d831f95b20c7a0c6c02701ca024438d90db2c1611e4252830f0cda4aa48b9802304f20454087811126fe0bd448a91bf031a44ac47790d717b24a4c5e3826d066a355c97c853b0a62297a19ac091004601cc354418d81221c6cb058479094a4aa4011860b12e62b64879842b255245cc17a88d1209e0d4c57681bd15ba20e4501402781ca4aa418791730122008c13c811126fe543c17a80730fa2009c0c68999225a1aac35686b10536095c829858f1ecd06368df818c863f36ac1fd418d8e261b5445a86f50d561ac46d58be905360fec80e91d5119d009e3e880e525520c3c8b98091004609e408a810f02224dfc0138999031a0c7c94581b307d60d1ca2d431f87fe0fec83185e1063e43d428d817926950c7e955890122f506361b9802304e60b5c9438adf15d2297c4cd83ab15cd009e8b98073237e009c61b8335251606cc0c6831e866b0ffc1fd8b17257e475428584ab1245009e8df818d004e4a2c0d983eb063d009e17a83d50c46009c19a83a907cd0f561ff83fb05ba074c48084c50bba0f54b2847d1861e19b407292a922e602440118279022a043c088937f1302263c3e88999225a2f6413986af0d620b74b1781d2933336dc93b47d18e2619b498884ab02b247540e987d1099a09b4179498fa5c209a4358912c93030394048802312e6182ca8e92a9061e45cc13c8981268e18a487a887f0856036a4c0c0e50122008c4b9860b25520c3c8b9827902224dfc17a91bf131e348c4cc898125c12666952829b250e063419a498fa55245cc048811103664ca48ea84ab08652606305827905ea46fc69186bb254a09a48528397063b01fc18e49738ad627ea4b6cbc117320d145204929955a2a4419c8a88924b4e8c0e9492396b210ca25dc96b1246249465784bb013224a4465496b9b2e427c6b2843b1b0924964918167130a16d44dd44bb8eaa1d5c3f187ab0976288c5af938f16f5248e4d989810b6a2614542883913d9245603290db094a36441c883ef2bd2210a476d4ff246d236e5bf8b8d16dd234617a807311724a1c16b853b155a2a441a18aa291732da45b78b5b16ce287c20c88b8910f221c4e08b9d17422e6c38084f31229221e44392db09ba13cc5e4488797160ce45e74871804e) (ReplayFast.packedGroup 6 0x2e9618884a91b852e2e5c58ed284b3274c12c45358362419429a4b958a7a2e525d1ce9707652e862b290371a492e7e5e286d315111a0e341865c959b2b1c54f8acd117a265a529c429163e0b4a47fcb7b0e99167647f8a5281f7103c20680fb0b392e7683b92af0aca39025cdc46108512e4623090ac971f0aa469e82c11d090aa615482ab1afd06ae0e681c9035522ee4868147111e048417943a7a8de0e8c1d083a718d50e8e78f83a3190d03de07b88ba971b3e0479183a5191519ce1f392d311650d663778358870f0e1c3394b8b9dbe3392459c8b328f12e1e13582dd16f52dfe252831096f706940cf81d296f31b44327960e88d7420425f846b163d2dde16e89d296eb02e43074b738b12488c10744c7898e074a5b3cf1f1ed610ec7c04b618d063aea5afc2c727b12d76115911a864f074c19382f6962b223c179492588c2249231bc6370211273e43185890afe3cf2427c6f5109d20964e7882516292d6611e8af0952f310457889ff047a2a5a599cc8d139e08f45824b2b895212941c64b1f968a41da589d449275d2ade8eb8aca93ff54cc58949f593ea140427f8ab693eb27fc27e89f4962b37346ea4b139e5210dc79e4533865a14cc19549cf9be6273c6e74b059f2e3cd421d8f8686bf0d7c77e4af39b8a3ef47674af1991e31b421b8c74908b21145b984dd16e918ce31994b095c73f544f34a57958e295c54d4adfa54a5354196832b0c9e4e8a529cbd509ca13fc5294adb9ed23df421d8f1c959f078ca544aab82f6134a422c4f109ca2de2153c2a710892a5e4128dcd152d2a8e0958ec6952f30e46fb82371b45209622684351bd118ce4128632951f00fc65f48b3984251ea153c8b31be60a9c7464a898de61bdc20045318baa37c21f3c3e70a6237941608d1892472ccc581833915e920b64168bab0612248a4e3c1a31e9d17be4e385ee950729dc5f18a8094ff31ec5e58f0b073e3cf253cc017004a4b0c10b46b38d66136252cc85103192906b048ab0946f32bc519ccb71aa633da3bdce9b08763ab2399c7330ef528be289963117b928b62e585c91c79288e44886d493f7391c72c8e6293db29dc54289ed120a29fa4f8c4f525b502be0578cc28e07005c9b0445d88ba1c747f5870293df4f8458849e38cd64e6a381c91f0e05277e83389c919a126662318bf491a33eec7f244b994be12e4531445d9c0611723f8cb0f295e2d2a365c7050d951c0e31694d9133105ce38187f102e50c9619288d092df061428b433f94120cfc5784911922225ba4ecc1a92229273691d9312938b256ca57896088bb2714259845c938f3f741b849c5876e270671784ac937742f4a7249b9a8524a4a4d9c0b103a5077695281dc9333063412d8eb31d363814627857d0b75250e2d28942931f298c5f18a6e8ae30dc42b88f5a9303008c297495f94c652bc53749419d3637246da4925968a1092491c82d13890bee037878e82df05bc5488a7905f62aaa48ad2210415242e4858e9a91db40ec588488d844e05649c0888e8bb323b42ec82812c1623b41db8495123e2232481c5b5169923b62ec8dc700460edc476490194e229d42f48a6691db252448f849518a1238e4af8a6700ee268a468c5df0d79233e0f791de8f5b55943d648b98ba219dc1c948a787ea037a449c71d21d521865378a7314c6299424d8be285ff08940c6416f82de2e7c17f8b5a849f093c13945d98d361764430488d98a23af474f83a51955221e6dd8fbd1d45117634d845d10c3247c757445d8d2211749504833963e4de48668a2e8fa342ec17847ad9c5e0e2c996859f05e11e1e31480fd04e51df6132818c8e9b004cac1471f831a0a040788272823f15f42c18ec2823b502c976811f023a3c948c946d783d6045a356c323030d1aa605580e08c4701dc0ef874c8bb728b485645d98d361a42295ceb3189e08f46da44e3857e3a42266d2d3053d12ee5758a81130a22f453b44858b2a1ff223dc0ab08e709a42ed445d8cd6233220dc8a704090ff607893f087ab1c6414043359dba16dc75e42f7824a0a6a13cca8305ee3652118ccbb1d35009e013814380963efc97f8fe10aba050c118809125aa043c08a91f7066908c60a1818d004e3f8416292ff0ab6012c7df92ad03f611cc088810f022a021439282792b1a47a4a3e86ed07aa08c41fe901d16c658021fec6f100464c54831912504e508c601381fb009606347f082c508e602140a1827923d21bb41ea86f12b1a04547df81110e4a043c01183fd25fe156c956820305ea0f5c1fd906304e6087416e912517fa2404aa182312c010f5622e832c84f3009c0258473022a3efc08880850e4a050c0878023031a3f8416292ff0aba4ab40fd827907aa1b6c93e81b908f614640bf86af03a605440ac82dd20e6476413943d5822a043c08883d525160fac27143d5830a0f540ac89251c1d09e6013804b08e604547df8111010a1c940a1810f004606347f082c5255a07ec1fd827924fa06e423d906304e60b745fe802f137a10ca13cc3ff04f2106c28d447382862d84013445d865e09346fd427987f60ffc75f90628287009c7f082c500963efc17a958107fa11740a1827908e64b548fb84ae88e704540878111004606348df847925fe15742ad804b255a01cc04284a30e4a32d423988ef079a40743544473822a0444392818d090a)) (q (ReplayFast.packedGroup 6 0x11c426382810c762c7c17a818d04b60a0431684b92206218c210835508fe3bc42dd84d31c19108625c813109b61084775865b153e265ca188abe898f06942388199076e1a5425382810c762c7c0c69103098e2cca269c2d71165131e0a28b8722d511c60d28199076e1a5434984a7076611c425c92f888e3440c14088eb0c7611c42638a97168a10a4839815105e5131e2ed8b33168a1324212447190d631ea210ca85130a2a049638a7c86ab218c412847f006e27fc10641a5861e066614083110332009c1db4199804e0ecc31d81a50bfa17dc38a80212176446c9fb8bd90d5e21bc4278ba101b60b1c0cc41ab8a76297a0d2c02706220edc23c83b305ea06941aa918903563efc25684611666257a0d5c1a506aa46241db83b3004212b433b838106f611840d585ff08e223a416b8655114a1bb40d990bd236906ae33b9255036606ac92382d315560a3431e841591d62f3c35e4355834a0edc1d9802106aa3efc16392ed0e9a464c20a871d09464eb452984791666530a20ad2ed076e0ecc2568677070210842ff841511d110861db83b3095a11844dc83e1166620da1aac1a5076e0ecc01083550bf217fc85d842108e21c742518547033207140e48291051a10a44748b931086292c35e827320c6134a238c4ad0ace0e0414888e8884300841aa85ff0bf242ec0d283b3076e0b5c63c85a329b6187c474880b217a005420a84ad0e3a2d1406d441586f6108435b4355834a0edc1d982f506aa105438e84a30a8e07242388a3d05a511c62c686750c1a1754acf441588f2197c25691cf23ee3104450435585be536c2c682198c1a174c47541a589b60edc23c83b305ea179401081a50bf217fc85d8219276614441c0901f08c223a48b282911f46195463c86a1170e4be41aa92dd14ad0d561aa909510be4d9c89a8b4a86ab10541aa8c2500ee256c49b8910843300840d285ff0bf242ec1f783f5076e0ecc10c8471058e0a44146805317261acc256871d0a06437a238c1a5043200841f783b708f20ecc26384a30bb645aca614219804206942ff83ef076e11e41d9880b058a086400980171172131c38e84a322ba176c23894c2898f17fc2fc90bb0ace12b428d85a3084223a20d2c3b707660bd492684c70356069416994db05b60a344269335108d21361db847922d6257a423c63d0c7623ac82b9026834b04f409f81a516be213442341a5834a067c46484ad07264cd40c68b87134d06ae2c690bd043218340d585d52b3e18f433a44c7a49a0edc1d98d25172a0b6c16c851f0a3a128c29f818d11d640cc2634b95a49a0b4c28f84a30a3a4bb43a693ad07260614970818d0dba1e1c16f8b949a4b49541db83b31016163400b933d0c1a17542e9851f0a3a1c74251867522ba569a691c70328151ace2518381070611843594471984a11c44b548b9914a11849d64675a49a202c2c6801311721832313c6750c4d25ee1b083631e01251e4a3897a91431ae4772465f8a2622844f0865e8d0f1a1c2718aea8d671acc28d4b05915e1b320ccc1990acd27fe3b587270a9627fc5824d21846a3782295c52b1a42321c11d8c309a4308fc11c8de0992f40ec6ab823b115530d68b38c97047630d23f6c7ed0afe48f221ccef51dda10e46aa4d1d8f360c32266c4cd057530666f388fa982708d4609402b88f200aa00dd23100352e0e0118c1896f30c3c5c14a43860e290a1c3c625070d278e2e98b78849f1c6c4f140f581ea093a68dc2011e4d2ad60f59152906f2ad441b466f8dde19ba68bc1fd1f5901c600980709a1f07ac9c84ced872a410214cc6b5053133963369156967f08047e54935838a24d20a5c48d02951e66158879889df2d2c59f84ef14251b8e37186af23324b825cecb9d0aba41da671c2bb25720a7a66fc2bb02920a7a661cd4512d608d4694484b8612212a5bac1cb03a22dd2652c191032a064c652441594e626bc20a896484ef026c13b4bab97562baa65ecce319a132ee9dc8ec8996f22c40d8437f86fe0fe2657caed140613ec573437fa0c602dcaf391fb2a7200bc1bf91be987f0dec1d9439b873630fa0c8cd431d2a06446684c8f9b623a92423c847203e2dea5accb0114162d8c5938539134526e697689b8966720945998b5913fd05960b2899e817b02f453349a7934e1e1a646c015237131ee4b588cb047a309263ad4d5084a10ac9ec826b13792eae52f8bab15d13146a178adc98731c5c282959c936714c44d9955e9843266c57388bd15b9304e3428d688ef71dec75b4c11aa8612b2544c6ef1511138e271962b056a0ae46e04bfd875e0edc032908c8d0f523c343949089c758ac2718db48d0f1a1c3448f8097bb37bc1984bdb856e46aa55ed1911e3d11fe5788c8c855b0ab455e848113290ab623f82ac8c6316cc318493b89524d3a206c4e912750df61be862508192f560bb80b8979f0b6c2e84bcba38650e25d6c779081e18941c840fb8dba31e407d439b975a0e6a5ced2af02f62e724e7c453284d022e00b808a90c7273c4318dd50af637425c5cb8b1d9210ec77046b382fe1aca5e4c645055e2eee9118208977307247e3483d97762ef45df8b99154220f45dc401b8042496400d4bc18e2e436a5dbc8c916552ebe6ae8d7b074a309a5d6c193032a32b25d5c5b312d52e3e5c78d511dd60ac4738446b968a11aa5d4c2c70309) (ReplayFast.packedGroup 6 0x27ac01381bf8b6a01f4643414b8772284c0838a090c22008c30e861f12a2283450080e912ee01e40ef8fe90e8a1f2c23e8403141e0dcc252953b038e50b2083c6f10c2225dc207827d141a149c24b814b142a1c1c24c81071432195c1dd895123d2128c3148a0f09b606fc5088503141617a431a881d105e326c4f541bf8cca1a8c20c91e50fb61f743f28803037e43221ddc977081e09f450684970296285431189ea820f25dc20783bb12a2041c505850f0c510eee24b8977081e1bc48f481d5094623bc3148a0327aa283c50884db0fa9041e4bb840f0c2209f450684970296285450380e903be0c1ca38949b0f5e1d2c3e99373020d052e4bb840f092e126431483bb0a0a286432b814b141e128c7bb414b8cae1bfc011895103be27ac184807702950eee4bb840f04fa283430c8a0b092e126430f8a0114222f7c1dd914f1ea21f3c25187dd2b9a283a30cc977081e18a42818a110a1e25dc31484db092e286432b86a3140e2864011895103be187c30c86f5060e1f1419c8163140a0a349864629892e25dc20786f10a82281c2518a43141d125e50b89772792103a13ec49704f9103e3f38a1284fb09f450983b98fce25da13ec6f112ee187450a8a0f0c2209f450b87070cca1234314895121b603cc4f585b30612553431886a7106a0dcc3ef840f23ca0ee420c8a0b142217a42828a188c531c1c41d427d8c3a18a413e483ba58a27aa24bc37b092d1f9e4f587e70606281a3f3c493295e281a1dcc3b9142e101c4bb8497141e290c50344978de21bdc251883a877318a430e83b9141209f67e4827c877318a430e86f10772436c13e43b98a1e28641e18a1109b625dc24b84070de20ee41cb87e7094a1f5c507841908ae339450143b98a1e0e5c50c84a5141e0ee41e18a110d464582657d20f1fa929ee0d4811c9067008c5938b251346299c4198b228fd31fa4549898b05f229ea655c5cb04953276b2d848e98a700fc8c69140977716245dd4ad5853a338a394c66b1d1517ae5ec8bc08aaf16043c987290f2220442ab88270bd62a262d3865c92873ec408249398122176245ec50723d5213632b9093279d020e01b80828cdf0ac49a24329a2060c3c2c685d725b242f49569103058a202c00a92e1117a008c0cc861f030a004c010863d2166099456a83290c021a7c83a86b1151219bc0e2893918ce27bc51b4329a5b2440c85e880b002a4b8445e85d704ca2b5431e858d0046066430f80210c1a21344a183292235250e30f82c50b1a4d0c3798def128647c48e781c7265a57742a34ad59d6205e456a484d8bae1634405801525c222f4132863d255a440c16280230332187c0c285e505ea314c350884d074e15b4325c1e914122c743258afe98a7008488d48bd8502440c405801525c20b142c692d120ea07340e581c50d624a5495694a504ca0d6462e9318909b47dc258443180f20592217c42f086233da39cca6314e6260c45e8a6e8b9f213479f8f151ace39f472883650b9e0c543cc408181021ce49414c358dde580a45cd50b294e52a445c4c2f81aa04720d8c1eb036204f409f875c9447008438b8a22979f1ba464e4ba180424c4459a88e71f652b9e30485d508352b764318ba1179e37246cc8059185d266e56e8aed133647045734c219c52322468a8de297bb0e14a6e4bcfa9ba2e8439b8dc9185d2e865d08dbe93ff03540144913aa3a4b4448941cf93fe073a5d0ce0b1a2a3152014c1eb0051166e2cd8d02972b0e3c2518392972724f42dfc6e52829166e6f085bf1efd038e2cd80e280e301c40174b5f9d62274a581cc2115d5039e0738b0c95eb505c585433ba85e0cec6284aef895a51d42594ac388ca32d2192c64d064a1bea55fd225161d2ae60c78cf4885b10b41c94a978b2a088a545d3630b792a169c488ca94af489c1cb496fa36e25ba3aec75d16f5292628d8e070a3d1b5638b86d4886334242184a39a7b247c41c94537a64a372a210c53708411e26545878885270a4c51c4a478d623eca2dfc5bf1ea9243e48789f3149216cc5234a53aba23f7a4ffc9ff09ea13cc50c49c782c64a1c4e34a4b9d263a6421d8e8e947b07f4037802e93ff2d2c2808a12938f425c62849b99d6a24de644823f1efd244e0108bdc9223163494a4903986a314a45ccb03141a0cdc57a48a582c62b9c657908915b922861cd83e7140521ae1369116909f2a2423b484d909a3cf42c08f3a909b15e42bd8f3e852b001c14a416386a6058a19fc9c920ea07a2150c33f163906b615081ac8ceb19d465593ff1205090e262824286772bbc19d8a06908f43f4139878728d5132e09580b50996244a41bc57f0af615e46fc46b39572547c56146ad81661ab214ac2950ae91aae08b80f1031919d653993ff14c919ce5398a6f0936263a27dc4fb13d513be8ed84ee8cbf1d5c3ee910723fa4eba27dca7509f629ba32ac1b505b606122ddc563044e47c412b90508a7708dc70f44d3807e303a263c3e507b635ba210cc7318d20f8c60b435581be069c7a741a581be01344e34199804e06642108713034a440c33c8395076e0ecc253869309a60a04440862d0bfa23ac31d90270d5e58d4263835489a7440c14088810bfa23ac31d90270d5e21bcb1a8a96898f440c47586ab0d6219ca210c027084111c62539584884306940cc8679072a0edc25384a90d2a))) (q (q (ReplayFast.packedGroup 6 0x54c443417f83fa04040bf8efb04620b341208b630bf6180c2ba948315aa31420bfc1fd09b62f6433b856f05d20b940e982cf053e05fc2988db88437021408a92390192043c043821b21ae1c5c477932f0a4a351210dc21b255a06340b380c9022204540878085010e008c4b9860b050e3bec2a1932f29be128c15d8cb517550a1e281851118ea4cbc6a2421b850e0444064818d04b6059c08a8085004604041ca9517059a086c77d83ff0522041a10dc1670192044408a810f010a021c011837f0e4a086c288813116f6275c58089a3164a05340e0437f820e4cbc0de81351a8d0b366688e372bde3a3a148cb2914ce2c045928b27068a54b2143c1110192059c0fe8085010e435c5e0912b09b6545c5ac82419c02419a10dc4a308e9059e0888115021e021404381670aba2f3414392ff0eb9059e04380852bda045491c821d0192043c039873b050e0a44101869b1f4e19b423c84a7272632d443682410efe1d6c10d82d10262059c0b2421b850e19b47d393930192086c6a24291850e021ca6f8287022204540878085010e1c9449f875c850f021491c80872bda0a1c39d8111022a043c0438bd30e8e058c4cd4287822a043c043829d1fc22f4c15d40f5992208ecafc40c9923e0bd41b6818d107e09a414380c9010e0214af6829101ea376429183ad119a3672148c087010a043c08a811100420324143818d107e09a417a92ad042e1a6c2ae83ad094e32d461b8291100602dc1fd935310690a4617a802f127e330a07ac087010a043c08a811100420324143885705ea03d4017893f024a0b3207ac087010a0454088802101920a1c0c6883f10ae57b417a8023072a025401280b70d363e9c25388632cb610a41488e3f01ea163c305837f07ae146c0c492cf18a6215242bc02105ea3f8433688bb0e4a058c611483f850e0bd401194a30e3d0a1e17a8021004619640c68279053a021c0428115021e2f340178111247257b41ca869b094e215c42d883f11622f544a784270eba043c088883f03120254101828690b70fac1ff8ac490af0bd40888115255a1d72064c02105ea04540878085010e03245e6802e8193215c0c68085022a48e442d80230cb2043c0648181129e0caa42dc2f50e771c4c7f68a4c81930bd442d8087010a57b439d80c910db4d5c4c7485785ea596c42d8857052209e242dc3ad0d35215e17a8021031a0db47178087010a04540878e2d179a19b4af68111004646fc7d394a30d3241cc064871f10061bf405b91d9038630dc1fd9353240d070e1228111010e008c2f2860b06fe136c0e18993130e2644442898c838721040f093572112070c1ad4841953a2a6c5678a9481eb15d444c80f4907f2924afe851e850f0a1c41acee11d9210ec77542878222040481c82872b8609844fd883f08760fa441a483f9cf23c8441dc6c30f090a1e13089fb018a314c39e8f23050e39e2302cc7f0c091d7616782d529be0b8c3ae8efa906b3db49568dda80ab002402a824904b6409240ec2cf009a06a4a56442f8e3a008424a842f0bfa17dc8c3442f892a10bc92692550e3a3f1c0e490990a3a12f4acf83b903d2561c83b8d58885f4934011871d2132229c42d842f14ae0e9a217c9ef085d0ee61dc83969007009400a824d1b1d1f9e16282128fcb063c08347df80c64bf23edc57f047a3fd41cf891c8fab15fc11e839f00b6020a3e9c25b03191f3e23085da8653005419447cb8052041a194c32923711f160878d5e8f0b485418a87850f460d2a269c3711062134a3accdaf004a2fa23a3c1eb010e021439247458b06314a398d3bd06211bfe18a9060845f016411780828def024422e46e1891e1a9e8ee947e8ccb559422e463780f2255a318c5851229131e233947687bf364c2638d6307be356a314cd3b07b634e2311cac303a5186640b886c82eb00840ba8fa08a0b00f49159284892f485c40b95b6885f10bcb2e447daa620c4222bc04b01190d9e1b3891a886b3a4c74a84351d1d105e0b890d2881f06a49644403897e14921dcd347074d09be0118090820f25dc2078107031905a634c863f0cce19a4474410784de254450381e1020e283c0a789eb060605a4504848b235e1d543ac87570fb21d243d5887b06ba2834370954f237d05a6137895113d601dc503830303c2041c507814f077205a43aa87570fb21eac1ae86e10e16117c50b837311450ee60838481141d09be50381e1020e283c0118a150e1e27ac18181090f561d5c417816d14123f2488e8a1682db053c2458aa8820f041c4978a16820f05b450a871d0772282425191e912a2041c1378a0d140e1c2c074885713d509be251837b20062ee4209416d940e0c1c08487a910521ebc3e987a50f561f5c0f083b91412128c9e0950d02b23f541b983810706283420b931712a247a40f786ed0e2e51f450c84db0806282c2818a1129aa126422b8569219228e45018a0502da09ba201c61311a90ee620183b912a1100e2508023142a16c450383bb860e18da1dcca070297077c03c84a10e160c1caa991f4820f18440838a090296285c1dc8a150046187430f8951141a2804074897700f2077c7f487470e8a1f743c593b1107e283c10e8e2f05ea210450343b98296285c0838a090b6218444bb8a0703c20c1c1b4427d81d23fa43988744829725dc0a58a15020e282437886f70d32) (ReplayFast.packedGroup 6 0x22c7ab818d04ca03240d5916b09f506ae038818d04ca096c0808e251ef23c746168c8480e3022c30583d712e63d5c0c6826504d203c406485e507ea0fbc43f81ab0a3601c40a292ed25c22f5c5d4921129ca0ecc9f4407184ca014c078847903fe09641268bd7030a04b4038842884b325fc08088b929ba30ec1f38adc835701749bf92e1022a01740138d490955022e4b9860b1eae0634132826901e203240f78259294a14f4281805d004e022c57282bb05aa06aa12cc60b03de25cc0c6826501e2032486d929f04aa1bbc1268259119e034c08e82eb094628c2175c1ff095e183c9854259a53e07bc02e80271a9212ba12ad551297d0646230842c81df32940c88cd9031e352a064c5d701de03248dd8b5504aa44dc9a591b7051a2432064c0ef21ae0324368826917b244b492140c981e203bc86b81eb0bae07fc8e480d52aa202ac06886b1118e274c3078c5d019212c20abc0f10dad03be07781eb0bae182c4b9951d01aa472406a80f103d607fc28894a507de017436e937f255212cc255934725c24ca4394804916bd03be0f585d7237603bc29a860b0bae42cca5240ef81de055c30591b90a2246f417541578a0e24b2077c05d191a175c255854503d60074077815704b1151602e808e8a87511c4c2452d8fee1cca292c7e9228e2e9a291c2b31b9110063018891080105860f0834129760582275caa527ce2ab48998a90886310c44e2437d8c4a08141be809089c31c5c5ec854689bf1c7431f90270a8d11b602e83b2883f0fa42c18c6288270a74188439b80b648d41bc437f82c653721a9c5950fd90d2660d8c6b07ba31f2176c39b020d0bae95f80ab07f10b3635184e121890abe7ef8b3f1c5d01a687e878700d2211a148d0ad05d90a1e6918213059606740d1828711ca1762143c287031905560aa82ea850f084c09e81a3033a0084143889705210a7e14f8c8f1d810a7e14f8eb908763a8214fcdb1086e3a72148c02104260b2c0ce81a3009a04f4143802f1b06117414042878042084c0d1819d115a074c0d482c9015602b4b2c8287202242f42ad855d0db61af45618aaa850f02ac01082130346067445681d305920b2c14382731fbe0ba414086cd10ba12b2143c0ab0042084c456826d0439094e0d486da848306a4453421d8502063430f827284372424a158b4a84031c04387834883eb08dc7e191f28383236c5b78b5b16d6237c5b241ad83de100c2a2408b8a4a10ac08a808a82ff05fc56384eb156105fe26f890682cf3cac79f843f1acd054e011814d17c61014359414d804621044c341299d223b9c3428eea81930434089889b00ba0ecc2e088c88173008c5734087a6121c7a02ec02700b9021655c8d6680bb021c04280b9255a01740648111072a33547598e6f1d4e36d41d6803d1d5e3adc1578b60810f054c0648e04810b01740648e6f06e602e4956805d02a603240888115021e021404383950252053481d9519053e25020a6c5d703fe02dcaf3906316e200bc8df83ef137a4a72094c0c91c72032474880b9255a054c06483152a3201740a9802302ce0cb453040b98192044405c8cd4823f172c7f88fe48173032402e8085010e0e540948115021e044408f81ff01720254017893f2a2e05341688fe0829b36d40d68fbc8253032474d40b9aa2e040405c411faa2e040408f80b981723a6a08fc09b1c7101760648111022a043c042808702020e54100805d023e0254094411faa2e3a6c66a80b9823e463a057c6dd031901760bf805d0402054c0888115021e02140438125005e02bc70080b9049a0632057c201021e0454092802f0222008c0a685d7015e094c36e826908da07d45ec83f9249207020bfc05d02a604540878085010e05fc0a641f5aa3a07067178392829b008c38f8e2f104101760648111022a043c042808700ba05fc81d805d02a603240888085010e053466a8eb5021e04540bf81011d5602740e083192305070e2298d46838336d4a8c803d243a43620bfc201016e04a20a6c15301924ab4a8c83af022a01740648087040202140878125005e02bc011817f11fa262c0118ab308f2053408a810f158630a40e08a9282ff0ebc23c805d010e0804042810f022a049401780b7147602bc0bf81f5094e10a41738087010a00bc05b815306d63e9ca518699031a38fc37e8803038507d602e80c9010e0804042810f022a049401780b714760ebc0bf92ad02a60e5425684591b6a381447c8ea682ff021c1008085021e0454092802f016e04441fc80af0bae008c895853d0a06181c173832504d218aa02ec1110192054c02e92ad1b6a3814a8c8ea719aa3acc2bf803d04161da47db8fd680bb0324088951702a603240888115021e04041ca8eb51c0a3a9c66a8eb31c7215e40fa859506c6017404d85cb02fe030c739873d0e461ff48038641083e116465a8eac82ff00fc74d41678dea1c7a0a9c0230cb2059c0888085022a48e4064810f010e086c0a9817f07fe0fec1208fdf13ce08748568ac9075d09060fe812505c63a0c017421d88260eb4757417f822203240a9821b02ce021491c821d00e6008ca8b883314ce2c94593852d0e562c8434741538436059c0648085010e0e540118115031a089c088825b255a48e40fe810f020205fc30583d7059a054c65b8d1707de2f520a9c35302c6054c700938c82a7)) (q (ReplayFast.packedGroup 6 0x6148314005859635b415182cb1afe179428f86c3048a2e142c0926f102a1eec1ed8005175e134a002c2cb1afe147c36185c90bca09145c2829d2b02273c2b78fcd000a00fc65943db9afe111cb0c42a385963572122c50d009e0b2c6bf851f0d861604162829d048a0f7c1dc862903f2191415180ab21fe404407080230ab606249898313236e0d2c53a88dd169e1e7c2f385a8854719143618581053a0f6c6ad8d310f2a0c5429a82a3101e209c544956887b70f6c6b643df848a0f7c28682cb1afe147c3618581058a0a742d5858f0b5a17042b745ad9a5e34cc0028d308b57013c16290111d962ca42ad9075262509161658d7b0596357414e82cb1afe147c1eb850d0ade35b4002c3610c8a07e436185810b9249bc2ab8fef1026206432e85ad0b4e16ac00282448b831b0c2c085cb2b6e203c29acfc10f2214d22c7cd411ae234dc2b8c3150be514d6322926c87bf0f7c28685e507ed0f7e28682cb0a3e179436d8d7f0d860f7c594450d8a6a1434085c0ad009e0b2c80880dd01c2156c7cf810a8a5b013c7a2450d858a14d429680ad2bd20cb42b7804f059635fc28f86c31a6a0c5480880e115fa156c286901a8adf0b2c1628d3c8a6b0b2c6ae82cb07e235fc2268d788a5b178460f93128a3f0b2c6a8446f9856327c2298c72851757cc14586491f1510e650f8135136910b64a2956e882f013c07043d186122f0a016d1dd0cd600b207bc0cb033a4a9a058c0b101ee0f421dccf5507b63c7a035c06b005d0eae16081190c8a3ed21d4c51f0a3212cc38988b4866b069c5618f9c8653008c8e5432789d2105a191c671290d0c8602e83b6839b073449a406780ce5792066c05d01990bce2eb90b285d70d944bd4071804601c2173c1a319f90b364338870855b07f44464259855a487a126c1fd156909162bc857083b307f45ae41ab933245720aac5830bdd054e2ff8868828307ac8bf413f8b122f22092c57b0d05045e3288326819307343104007804601c400390970c0d02f603b919b238d02ce08380bd12a9022e0eb81d903b6252a038c5d700e2022c0f780c907fa02cca52947c819301740458071016644acb0592d12a3a47a4a3e84750dde1bc4281887f08de0ee4a0081e91dc502ce04580712b1d022e03880b3027e1a6c09292d100ba03249bf92a9255a04549709069022e022c24782bb066904fe01380b2824b01c40598125004e017434d86e0824b1634059805d0bae0ff4064812503d603548e4802705aa04fc8368b7a824b02cc2c6811780ba009c9bf92a9022a0b5404592e08167175c1fe80c907ae01c40808117053a02cc2c68603076e0e9c24181e90cb230ec56e40b3822e175c0ff92d101da02cc36886d3223502ce96880c906b2050405991ff01924b441ac8141016e1b8c0388ba1024a02cc398811701da081409985e512fe4bb43888ae3117210e20a0d2d1022e0ea497041338652202a092c0710bb1045e06481ff022e180c2b788a9031a175c0ff826904ca1f4417983110e2644b435892e1004a2ed208bc0c900e2175c7ab83b7074e42cc24181e9031a099461d852c81930324013807101921a6c94a858d024a045c19182cf0d0d049602e937f25c1045e03880c90d364a542c6805d03fe04549bf92a9112e0b5437040c980e24a541d3858d076e1964a7440718bca11e4064818d04d201c409981410356244409281170622009c0a98731051a4db487d415392fe418c10288b902a5045e0c68141024a009c0d5924900e2099413480f10192091408b85eb05b621d208bc1ef0766045ca2b8b94824b06ac038818d04d203c40648155049a07bc122812504b201742f588ef0766045c35692a284b30504257818d04ca38ba126c18d028209944e04155828206341328e2f095a063413281551c5e06ac924814100e209a4122839308da12ba122c41111de4a3a0d5c071225606ac0a084b2835701c40a0818d04ca09a402e86032256175c0ff88a922ca06ac2ba414182820db40384141826601c40c6826901920bd485286b10da25544831825508f22f041f08788826709140c68479019205042f2897f04d20994831820511724b8400a880b026630ea122c18d0282554409988ce828304cc038818d04ca09a407886b1048a0504895891129ca0c44398828d05a617049e94141831a09a4132807102661ac40a082458bae07fc85294e50b1a31fa0a0c18d00e204cc0a090fb0e621ac413294e5283e440a0d5cdd9095905060c680710d6204cc132826903fe42f40a081ab1e4a0c8c4dd831105e615bc9b641ab826644040ac84b0828342944dd413380ba06349bf92e125524ab408a802700e2099413480c901160b5409987c520ea05041b691f882830b9c2704133a55a01740c6937f25c2009c06481152552022c16a826506463274a8c408b83fe09340a04071831a099406481ff1eae06ac02e802726fe045495492e100e2308c0b1824d05a901c60c681ab00ba4aa408a937f00e2022c3058f5704ca032423c82450bca096427d813314e10966970802703fe058c166824d859e0c8c44b413392fe0934175825921121c3c56389f913220c840998a8d239e2a02175c8c115750b360b183ab0d7109364bf824d04b3053454f8a9b059a43d454c424da1121c3c8778ac713f226443d59133064244d40a787dd15822a3437290f08357) (q (ReplayFast.packedGroup 6 0x1d0c3a98361006a009c1db83b31a0e063c008813b087a025c04c815b02ba0dcc23c8c09018a301c7b780770ec611843f0845b14d502860508005089e3c8a050c0b92072021403a839507ae02843da88311e4502860508075004e0ecc1db8085058a3a147e08fb701463b4c79e8f3907e23c5c0768e53014a3cb423085db0b1d02963c882c51d0a0a74ab540a38f2201d401383b3076e013c0028085006a0b14742811903f20a741b080a50e4202547c0817318f228f414482852ad619041898a7901463bcc18a8e6482e70d840508075004e0ecc1db80b920720b1474281f91efa0fc40938f591c5610742e48484824f1184808855d084a41cc28584c1024e3c9438140a58f22021402c8e2b000a0b147428119053a0a24ab5864100ea009c1d98c79076e3dbc051c461172243d421240a180ea009c1d983b7181202e481c8085000a0b147428395053a3e6c79f844f1f320fc405080591c6a03ec5c8843d1f1902861eb8119089e3e641f88f652bee1ef43a987b50f220d8401a81f90e42028c05280a11cda05cc0c4944502021cdc11b877d1c6905ce7cc8c0d06e611e401a8119027610f40ad815d1f1a1d8c23087e108b6041caec8511167a2cdc3238172810b009c645407580ea05f4791407582fa3b24002828b030a15ec0be83d7058a0a7436180851cf207e432284511e3a0fc478683650b9215c42ab80751c8d0216145800505d606140be808501720b14675810387f600d42bd829d0d862fcc1eb849717e239e472381190c8a0cfc3cb87930f221d443a087a11022209c09d80c5018e0d2c1a685f10cba056c0ae810301320c5c387862f0cf640fa19fc66f0626418a175c17d08010a2e0be819181723c820c2cf1f02fb001422980b917a202140138b8d07ae05f4645810701aa25220bec0052bee1ef43a180271a0e322c0628101129103b618a80a5195502161eb802701720014162829d031240e4042819101da0bac7428b8d1dfe3e6c08c95f703261ed43dc8f971f821e4440883f11ec6495c73590110ab61574989833f062606140be842b05150bae0028453010903b60028027010a03b404282eb0aa7114c00242eb810a0f5c97387b910221ed47e080050172064481c81891dd63e0c0c98f7d07e23d6492b8e63288a1df484e81011c56096c6164191a596063c060c4531a0d021679182c51cf200140608ec9032602e416282cb03220bac79b8f3b010a38741f888b71e12164c3be85ce85d703047648191000a064c05c903907ae1b0c1758f3519e6386c1f88f130ae21df472742eb9d921b0c00281f90c8a0f5c14e82eb0a9e154c2ab8d0a85d7030476486c3000a19140c88445000a3b240c980b920720f5c175859987e23c72175c5a90b320d9417588b71c2916a62e487950efa38522ccc1f91fdd10060138c6a832302e47908005032602e481c83d7058a1b0c2008f3519e60fc478983650b9215c472780ab202206342ac855b0aba1b7412b8313030a1e6422585991e623c1c21f81911e511006361864503f2064c1eb8595088a3c741f88f0d06ca17247f740c18802001203ac66f06260912008c7530e8604ec00880750181163e70f9349213915be55b8aac808700ec021450d98be32543618c92808700d40218c1689a73c24721883b19cd11166758401831e3b221cfc44314aa00ac2278f8e85472b4422584451df90a5673d8f331e220eac725429380960194917813380ba022205cc0b9000a4ab463580ed88a6322a05cc293217a02e403982cb005102e61518199217a04cc01180ed0b1a07ec1628295170601cc38f82df1c12008c2c686090baa07ec47e80b907660edc1f08b9116c620d2151c2a300462522076c0ed00460a4a076d0bd1016004c09980730b1a0b140fd829301da0a8c38f818d05be233c19083b30b460c3c1cf8b91072610042ba85fb0bc510062b58973186a10021cfc0730642233c60842a38b1a0a4c07681fb058a42f409982951016005403982cb05461c7c0c689c9119e0e7c36e91bf0baa0c3c2dd8d590c0e15d4437832315de3b321cfc18d119e03b438f9565061e4c8c2598ecc8547163414981fb058a42f4099829500e60bd4355945f03de53741d3950b294e11e4aab4005861e0012149c199129102061cf805b0101001e7658f2506a900161658007000a35f2003c2930b1a42f409980070332008c076871f031a0a8c16f88cf178a1b62151c00703320b2c14990bd076e0ecc2c680ed004604cc0fd871f031a089c46782a307f21754303857510de2bbc19142a38b1a008c0fd88fd01722e4406d4007859604cc1628293175e001c6a896591a7a490469a400785960b14149858d217a04cc5d781fb0546001c2694295a12e547414a44d3910207a46a840078046001c076871f031a272413593d31db50a8e151850d09a6008c0768e090a3f0b7c38f44d393de303c6538ca319420c54269450da12e493414a44d3937e25a2151cd7f054627bc654844d19610a8e01180ed0c1618245e085d5040a0f8441e429385960014025880b1af909168579010800b0b2c6bf82a3088e35dc26982a3059635fc28f8245087611341f48005058a0a746bc8d751a7a11842e084271a6a049c149906289a70a8c12283e9000a147c1658d7f058a0a7469e85c107be34d2122c245059632b21efd0632bce061486a43dba51e) (ReplayFast.packedGroup 6 0x7ac02e80d50d5505b60f0814f02da122c3aa87570fb21eacaa3845e8513161487b820a82df05bc5758a1f16d22d4c5ad89b50e1604d42064283a55a0a0a104c2090f990a0e0138245aa320886110822d0476389a110cd211b350846108822d047638ca104c209045a08ec66442119bea08d46d04209998208d465c40f581ea545a103c1cb1815081613693b683f321bc0ec41f5833a1cb40d188c88217113c08541b9820e05ae0b58abe82ff24240bf8ac0835b43745568aa109ee2a9a0c8d4bd0b622f3a0c2c283027505f60a28d5082e7111c2248d7e82cf1e7c3d18fc10ede0824103854d0006092a0aec2bd008249e20adc39511c104ee169800505a1049e1bb881a82331a7c4e6410b889a35fa081c05d033103b6002910281c316540fa40a5800a084a051c9750272261204cd17917c1022e2188274810b022c4a9894680ef160c30c8fe480b3016401c857d0b2a0e94545407580c64b5c02e908c804b1c64875401192e201ec03e894c800b01d403b80a5000a0a7404c80ed00221b0c2c08645062a172c33785350f26203c41387830bda197465585a7001e1e62008c0a3000a01dc04280ed08a6114472680e1026a0624012804f00223b2c06f8983046e37f416e8f2481c3028c0028077087e040c14e8075014a02642298451004a013c008810b1c92393408c8ecb01be038405390110aba3c940898ac28233028c0028077087e114c7248025009e004408c81d1000d04660128103009e0cd42ae821682171b0c09340a3800a01dc21f8103010a02640768453004a004416282cb014643fc122802303d605e48db8fa30d9e24048ce80f1046e3e7419a82dd1c31040e14e800500ee01d405280990d86114c2258451004a004416282cb1e5e10cc08181890342042c87f824512de3e94367934301e21bd40d6410b824e392a081c0a30a5a0a52076c103000a01dc22880ed08963cc2081c55300ed03b603b8025009e00440028f35087e3ca480880070aba02e60e381d11585026603b800508a60642012c0b9004a001403b84531e41009603a8077014a004400282cb053a009404c8453089633ba04cc6c3031e1e1404b845308960e7c2198f11013a392a012c0a500ee1b0c03a8011000a0b2c14e80250132063c3c2809708a6427c4e18e4f013a3c4a04cc45319e5009605280770d8602e481c8075010a0044002829d01da00942298ccb062a111404c40258d8600d408c818f087e1e1422984511c9239340128e45012f0f8c04b40258c8a07e425e804309a6040c22c8427084a00942b583d28207164c1b1839b06f202543e08e7507a5010e230804281db02e481c80ed053a001403b80a50d8601d40c780990626114c3228085006a04640fc8011058a0f6c3be921b04b6040c02c8595046e4c7444f877704421ffc04a839c8207222404b8e1481db01dc05c903900ea191400281f900220b2c2288453146e33c404e8ce906ca172407687670f321cbc18980850efa486c9a48cc481db164c2ca8ce70f9e331203bc0b91f0603b40428011017201dcae188e280ef03b408180a5010a001403a8011058a013c87f90110aba037406f80a72cb201dc729844f1cd210f419a8e6480ef0c544ac899d00ee2982076cf2302b6013c09d800503f6113c07680cb03d63df40d0810d13fa5852076c00500ea0294227815b010a0044051815d02163e5c7348f61074a03b20aec15b0276040c02780112022044c2ac945722ee3d1423483931b6e08120adc0a5000a056c0c78d0682b7001405c801100ea02140528101004e056c81c8d0702020fa406287430f7a2e34418415b806a3cf467b818f0dfe394c3be95c30a76299a09dc15b004e040c23c80a5002202e4165813a82b7056c108802714fe02e40118011058a0ecc62281b90db6001c76582dd20ea091438f415b804e040c23c80a5002202e41659011027704ec53f83b32b8600a44b68a4716c504ee53f80230766570c0148bbf15422ef45cc94b729f103b67af878101d9040e791800508923dda052ceeb0aa63b22050c0271911021605c8027010a0b2c2374085804e0214632800508a63152042c0750022009c05c8005053a028404286c308a6029460b818f0f0a11446238c71013a108404b8c68814b0014042807508a6004401380a50312064c63880a3188e0eac2968c68814b021436180a100ea009c002829d08a602940818c47024f0c5404c4103809e0044162901121fe0914051855b1d960cbc0d38fa507fa1bd420140a5804e00142288c708147013c35440a1804e0b2c612409d897a4a3a03ac2c51cf20b142a98e848087109c01295968023010c00284530021010e008800508a23b2478e804300ea009c05c82cb076e0ecc04e812702cd027600886c300860fc404e83d7000a0b1414e80a1014639e4361857b0ae2391a051ce450b8239da050d0110ab64c4c1898e791e1a17241b281f90c8a155c337409d808601d401382cb1e6a0edc1d9812712d5010e0218ec9000a063c6754099a4d219ba021cec919d602e479080431e3d025e2e4809d208e205cadd4043817240e41eb8005004e010c00886c3092e10fc03a82c507f60edc1d983ff020631b46238b17097a11842048407178e58d421284270a7e429421140119e463bac14e800501720b1474281f90232021481c80a107ae01d41ca95f70f7a))))) (q (q (q (ReplayFast.packedGroup 6 0x12feacc839506d64fb4b0894d8892f528c38986d1149912461b6860a890b18f4157446f894a23ca008c971002218dc4c5417da7ae05f2235c11111c9118e1b6848e825f0b5c097412b82564fe222fc52b09750b6616a82d9027511661268ee888a32904227c4f109fa2b1a221d12d0621109e19083b7004e4ab45fe84268867354461d854288630c84140442785aa0a04402848f1a8e3abc7598db51a1a3ada211d51719aa38e475a8e9b01361d12210d5b51fc910762c28504800f183c003440d87aa29321b2c8d911050bbe248884c84ef15f4040413984ee04e44be428f809a24fc51e427381de041a103c20705ea09cc7f0845d05ca1b342474273840e0b241398eb105ea0a3c22e82f1255a4a62147c2f505de081a139c207051e0bd40279011031a156c30f8851262609cc177c2e50d9a247a103c2f5040e0b46011828705a2084a103c2f51fbe0bbc7588051038e008c10382e10d9a12b438e840c85df0bd417786ef06ca0b44206c18d25be43aa148cfdf0726167c14841bb933e26c40dd899c8813151c2554407829e4f32201c91f05ea0db21fec6a50d550bfe009801d05fe1e3a13ec61f0e2a54f431393f683bf053c0ef807904f90efe1df8e0287bb13243ac43db83aa566a1e6c05d0bb10efe01181992b150ef653b92db150104e609a8139136909de09a8137143d017e02f806111fd030e080827701850eae5a38be316150bee00e82fa873f250c4ae439b844a2de21ccc3e51bbd0e2605591b286ff1c4c85443798e3e21ac0c641c1908a13b20d7c3791f8906b61bc88008217346c44a402b8056110c1cf810b1b11069623c869b23b9035e61d8aa0810b1c6401180210c7642f40d283f507e617e40b485ff033222bc47581ad010a23a46f7864f2aa2008c048818d043a1b74a318c67035d02160d68023004206942fc85ff115e18ec38c816903320fcc04285a5031a1b7406b92bd27b20e3206bc0d7019e2c520d6c0230c761c640d28169033202441f98085116e319c01181990bf200842ff8091115e23ac1fa90bd035a23a432781af966629920d6c18d0f8600842fc85ff115e414c47541a5a17a18ec38c802301be49741c482f50332249c0d68a4d05be2cd423c81a50ab249342d1902721ae42a4633923711ea2cca0d2c389004606b40c6826b0f86249c0cc80df010a42f452882dd061e06947ce9287231259645ee81c0835b008c92e80850c7606b40c6813b009a4d546c741ad835a0e244938023010a18ec38c818d035e29440cc88fb217a4f640ad837e835f1bcc011925d01be156492690270d3e55446c78273009a06ba0d6c389124e008c0cc82f501be42f431d88eb214a199c334934f074e293c8b581ac871318ec38c82da810b18ec38c808505b73e9c52640858046021492e88fb0c761c6432690bd0332249c18782d705360b6c32a869f031a269c926838f18ce0dfea90829798762992042c63b0e3205a418780230c761c640b481990bf200842ff9187012222bc475864d11d2180485e85e5052e4af438182d71fb216941928085031a058c1bf878718762cac2754297804600842fc85ff115e23ac38c91870c7605a40cc864d11d218041f983f501ae458c06782d70b4a12ac230838918c200bc14b905885cf018402f82e686f30e6c604837918120eac6048399180a0ef45fd83cd17fe16042938be702462fbc36183bf17f21d942138bf317da11841f482ab0b820f7c5f543cd888e2fca1dec43b17e50ee62608622873b2d1458f908108c612fc37d439997e630242268c0107722f9c1ce839b1812161c21d83bd079a2fec1ee83db0732484423087c712e50f766048587073a0e6c21d8bfb077a0f7429083db0c1623f48408c3916450f6e31e863b08d60e66601839917ed0e6e1cd8be4879b30245f9844717fd0e761ce8bf8877330241d5c45317e50e766048bf30baa0eac2268c0107de1b4c21d839d17f623f425e8b450c3a0f321d5c44d18020fbc92a839d88a610ec5f3927517f50e6e5f98c09089a10ec2298c0117f649845f3437997e611346004377807e160c93f41178de6045c17742e9861e0b520a0c0f302825692170c2e905c211721b2d5bd091d08ce80b8e16844308cc02e937f2552044401081eb05ea0d9411092ad06ee325c2ea8f9f112e4d2a1bbc0230a4a182a110c37706ca08cc02e811103d60bd4110956f052610b40308d81032e3532110c22106ef0d94119805d022207ac080818905ea01d4031956f01ea1fa4927829d1a5a0bd407a837704764c7c2da8de3197e372caca80771b4d0dde2cd837904ca48fa1b2c23300ba008c17a8365139627542da83771c5e0e6c25889d11ee50e6e02e84af2a5d0dde119805d06ca275401189cb0b6a123c14e811102020624031956f06ee01c41bcc8631a06397c4458de086ef0ffc28884b323ba3dca1b2c23305ea09e402e866d20de012c75443638e36504a1a6c36b0c150a562858294846708cc0f586aa8467008417a80d1019608cc4478197123d09369b78ae8846703540f5834d049a01bc01182f518ce14ac85e8233188a24da126c0cb021a09321a6c10d069a0d86065824c869b01bc1d942a38546354219fc3b91efd0cd652c81d2865f1a14922887c862f1bd4af4877885d70fac4d983e085a70794a9342cb86560e12162c8c907190a5652984aa8517) (ReplayFast.packedGroup 6 0x6a4026811b0baa491c058903482372e745ab410da996043494d89e6821b094c14e8021035204340fa80ad01562e7408d410d804631bc09140cf827a06740d1804d019e0432091c3b5163a2524286410d8042223c19a408983520224091810d231212b434a8980821b04341408021033a068c065811106221cb40fa8d8327f50436140810d05020084065811103521a5404481a3009a134c0fa85472605048e04481a9033a068c091869504360664204421b8042013407b412381f212bc256819921ae47fc30540f9804602140cc84ae811306a407c81230112063410d84b30d2a0a0404290ea8437008402681230c1e02b40d484651556022407c819904a6086a091c19d034601340e982ab0246296210dc21b15b50aae155867708ed0aae026819d25ea068c0e993d904d631e207cc04d094a4bd4a3381a901f2032c154d189050103e6010819d03460134307872d03a63c9460c80f92a51081e3448a7281bb0aa41588d50814f0aac2e040938046084c17c8093217a013c06e80a726aa0a1c10e86db02760b8c1aa4093a17a008c02782f901ba029c05693550426001417d809329a2470c4c0871d031a0874abf85d9068205641aa820712164d4c7478e95089a3a621a0cba309610bee38c80852bb50be610990bd0126033c002804f25320b4617f889c83e309ac6c18d168127013c01180d9014e02a40498213000a0b440c690bd0c3e253c44981f082331c5408c42ad8682041a152c6851bc9002e152800a852b0f8c20e42838902101a0efc48b03bd01de1f4807680b308dc02c426f807e107a0b4c6f302d102260e380888423004c17d41cd809a073207fc02301fd073e34881ce83ef01cc3e541d1891a197a08fc1f7023d06c634d868680db01b41564175842214220b0c2f902c105a637784c6811307440ba406383624d2a02fc29500ea0a0c031826f052a12ec03a863b031a012402e8ad31b1e175cabf82570112017c31e8021004e0d1c34e81691a9e2c7c2afc45115b50d1e02e8346897701742af434795a6009c8b993dd09590a56137863d0c76009c16d891f230509be031805d0501018e137828102220454087937f052a12ec0318075247215f45e0860b12e6036c373959b0d6e0d1c311457d8976018c91c8075052a4aa401392ad000e14f4305850317d20b547f5857c89770a0403880270e3e528c92d4295804e4ab425d82450502009c956847900c601d491c82bb0b1e167c003887f2aca0a5416a88a48b3f163c140811100c648e403a937f031a0fe406d802700ea044495682272452566ca9c88c505aa22822c7c027092212ca25dc28100e2163c03a8027255a11e415d84bb06da0b5425c8a8289770aec16a84ba8b1f009c38f94a320b5160e6a2896b0476232a1e1cd19047635ea07dc3c301f516066a38581047608d468945819a3e08b4695457d9a8a25ac4658bdb0b6d15ee9e58f49284e08ec2298f1e8ae3017c8384557a44e43f422e4553aa7e0a022a6c993132a16c44c44545a20a0d148af86388a8712a42134527885e55b2176c4a3084d0b9e0d982ec84a3011c1c482e704a114860038bc08a2b1454022803d19d514565478dca8a0b1c6c62b44ed8e26239c37d44eb87f20fec003851a89a705140f58bd2897f005400e890d0e49125e253831087270e3c253839288ff19b43c740ff8c3e187407f4431896a0f02205cb0b0046256a1e6c7132ac643f21d8c70b0e0e2c2a133c02314de29944c18a7314e2078c0c8425180424214055819d0346346c017825104ce24fa16cc593136d070e031808e8377009c611400b8f223edc11a930700162a5a099c051026505be15c8685275104ce002920e811f04cc04741578096420c031854480af0664011860b185e01740388023072a17943b0897306420ecc23c921105161aac0f78fbf10c643ec011810105ea051423f8b33104a0a741638fff0d1613ec195805710a606ec85c8106800f100c260828102ae1b4c00385fb0042180c62b85150a1e017419084ad173e05142a141578da6001c2fd80210c06315c28786a6800f102c0ab816f000e27bc4538cd4800f05bc0038eaf2b1a06920b7c00709820f341404157800e1a6c75784c10862435c8ee40078da605bc86b910d02de008427684971186055c06880cb000d055e26084ed02de125c461853b00ba435c36981570a0905be0b783b119ba334c25f83b102de334c16c84c10da6070c14084d3094613aa0e1ccdd29460e740e144eb8a3212f40b783b119a201c456f903b16c50ec616c84c111fa1b4c06f8c5900ba0ec4839956309462bba1d8cc5907610b660b786d3221a130447e840b18720b644768c5908560ec216ccc390816175480d9315251e277a0b7c4c108161b4c05d84eb2ac6148414080710a4e12cc61c853f162228742ea95f5262a0f4c4d995b320ce4bb416c82bb02dd149e26086d309d6558c29082810a4e0174251854395de351229dc05d187d149e0a286771789148636984eb0176130486b84ed03d6443402e8157207a14161d98f4d08ce2f620abd10d00ba055a276c4c1050113ae1b680bb09820a04269c4c1249212bc256805d0a7e45d41d944c18bee17f401086d1217623aa25fc43b19ad102e1ca84bf21ae1b4c36893ed29b213044219229244e4d1c29f846709c2102ca088d44897f12fc260d40d1d5d)) (q (ReplayFast.packedGroup 6 0x1b445e086af0dea1bb437980fb01da01c4256872b16da021ca2a83e1106503ee02b818d01e2008c07588fd00e245540f590d701da0bd407d810d010e1c4c174837f08fa0bdc23c9287108a0ef2043c023010d043602e81eb021903ee02e81eb01f6043604486aa81f7015c0768071004603ec043ced9010d03ee02e8057031a008c07588fd03d603b41bf8c7518f503ae02e901280af008c305828b01f603ac011805712e601741db83b32af6036a07dc0eb0046182c28d83f5016103ae08680230c16547402e80ed05ea01c42f283b3076e11e407d850307de063495286dd037203ac61d806f0726073a075c0eb0d1503ee02e80230c160ecc08f8057076e11e4a8e80ed00e2179407d81dc821b01741d9810d0046182c02e80ed09b6015ca8e8071023e13ec07dd2a5037230ec76c806f01f60e4c151411f8046182c03882ed21b6465485686f10e3d043601184db00ae25cc27782ed084a036a075d367029902f608e80da81330d64003927c80f30a0405e8b39135a02640c48b0b021a2ba403c80eb09023f2458c8a71060605b441c837306ea2d3c1ed8b2e821b0ab4a18407980f22c9404c84ff031204345a340eb935a02f40758b3881332c2c5c089ad03c2041c03c8b25017a2ce40a78147169e1c140a5811f06ba2d1c3d587af0f521f5c3d28829168613f404c81312b5e2d0435184192aba115425b4147820e01e459290d7168e13c410d411f935a07840a38b4d020e02f459c814f0e0a0d743d787a502962d1c08f8b4309b6141c32d809916822ba4098843f28062be418790a2829701e459284f70435047e0a38b4d020e07b437c4079828e2d345858079168e26b408f8b7d0435047e08f8079168e05845a0837f0295058603c84dd168d052e2798b4e823f01e45a3810709ea043658580bd167226b4243908903ea086a03cc0791632047c5a78147169a235c9df810715ea2c2c281810d1681051e58580bd1672290c4d6411f80f22c644d680bd167257c4075cb4d14862c2a03cc0bd167226b40a7848b023e041c075912b0e2e143c4b18b0b03be01e45978161232a2ba42a38b41038e05c409a84e90dbe026452281f12a15047e4d680bd1672235c5a68489161503ae5a789ad017a2ce40838b0b15ea12245a6810d1682465456c80ea821b1c144d681d706b61ebc3d287ab0fba02f40868b3881d7258c0ef8b2e817b26b40a3896301d62d3408f8b4703c64de43fa874914e20c2405e4147823e03ac0a389e516162d1c5388221295d03ae08f8b4702962c6424e8a7101d62c2a0a5c66b023e2d1c24984710dda1c4c5a78b0b075652bc1a1833905ea094a08fcb0b028e435c5a7811f06860ce45748af9051a473c32c9658823f051c86b8b4f0e0a07841ad87ab0f5220bc414811f029605f45a6871b117a2d04b2f865b049e0c3c574417d860e24f424c85be8297047c0a390d7169e1c140f0835b0f5220a43d5882f08f212945a683071725047e0a390d7169e1c140f0835b0f4e1e2c3d5882f03da234c27384fd16822c940bd919508de2cbc5a683070932195ca0a868d0dca198433186cb02b215e40e9811f22962b5c07889632a5e128c0a58b18828f076c5a68147169e041c58591050f4e1e743d7875f15ea0614b14817c83b7051c5a78107289a2c2a0a3c10703b6051c5858ae904b22d1c24989f120520bd49ee8af884b34f8c140414784b22d1c38b8b4d0cee076c574810703ae09c458583b12a160a0c1ad84e90f562d043ab81468507528429c42718d624ef49dd95090df606041384147969a1264083813504b22d1c38b867703b62ba435786fb03aa051a12ccb4d020e1c243fd87b12a822c2a0a3c14712c5076e0ed82ad1615076e14e817c830b041c5a7850116161c140ed8af920fe0cf489e8131030a2ba2129cae927262be210dd2db092626b20facb0b055a2ba4a858af5277a072c4d681f1860e21cc5a64147909629c209ec3af00be0eca091c51313c228ba068c58d2301032e26d8bc1024501ae01184db296623f4010818d02261c7c5e0812301a2032c03581f10256036a091c59d254a2d8c27894a680d706340d1804d033a0a04078807101963c9449f806b0e3d046e08d812321ae136c27884e515821abc0bd855303d6063407881d318ba264454d8a731486056455d41238236113c09184db0551048e1eb84510236136c091813d09fa008c2b7933109460962091c4db023607ac09186f914e504f608d81eb09b61be2091c4fd00462b2c4cb8a9f09320eea08dc3d713ea13fc08d89f909ca30e44fb411b87ae4c9a07fc0ff020e29bc26d8a6321ca212419b933f04f230cc53040ff820e29b407f8955130629bc0118a710e1a124c84887f30fde1fec3ee87e30f620434535802314e2298c4af8a3f04f2247cb148a6081ff146c0838a6f09b6146407f8a710e1a412c3fa87fb103e1ec408d8a6310ee28fc53086b11f66247a08dc5e507de48348068a5d0dba29a2086c3270dca0a0a07fc51b0a32180455740f7971e1f9c1f340cf884e149c67f40b180ba07bc3554089809a008407b8281011201340588caf011202c401081a3234a05645d981f48163068c02680b117a6051c07f80cf2b1202c418840cf810a0c42058c023033a068c4bc804d25ea0224010813d019e04340cc80b103ea2324990838c8163532c04289e70042) (q (ReplayFast.packedGroup 6 0xac04884c109b603b407d916b05ea0c4486e83a729ba12c48e7935681f703b476c406b80d621640ca8c3a81d706ac264930081a702240a24087a54a14c4195406b8efa3102015c02700e2008c0c680f101d61c7c015806b03de529430582df17b101ae01584db004601c402b80eb0e3e0bd40358bd90c1621fcab2803b270d01ae011807101d6147a015c057010e009c075802300e21c7c07d82df031a034cab2811f12fe0b5c01580ed05ea01aca84810d22e2099a08fc02303de104471884e122d9034e011807100ae03ac38f80fb05ba06340788101004e03b4043802b053a0894069811f03de074c76c811d21f5047e17a897f223e0434259861a821b542ca5389c903222bea069c2d7004201c401192a5065654240c08e010c16034c12f40fb861e00ae07d802b01f6015c076802300e203ac38f82d7010e271c6a89287004e036c3738033806610e207dc087028903de19d86b102c5021e0c680f1004e120c0f58057031a03c4011807101d61c7c16e81d302ee05ecaaf860b21ae03b401382f50d5622dc044803b010e03dc17481c081d706340788021004e008c07581eb0906182c1fe94b281d703b40c6826d004e45ac308802305ea179407d80eb12fe01e4a4d8a6281d7015c378818d01e2009c038802301d6182c0ea8dc316fe01a463340fb804601e402b85e515223c144f940eb83de529486d408b87922992035d1bf00e21e1c037825b003201a40a086dd0c160f5c87a83f321f601aca6e856d054e2bca016c02d0116320a068c2d7250d02f602b92888173458c05c80ad097d02e61e985dd0a9102d60f08b1324cd00ee1ca801f0122319a00fc101072e319c1ca8111004e03349f680eb003e02d41eb83fb07fe00ec05c87c502b212aa05ccc67072a131495f80d10ae215ea05acc67004e007c05c80b5017a03d60ab804b08fd032e1f58243203902f605a80eb18ce009c06692b302224f2c6e98515017a0facafc901d13ba03d41e78e55097a082c7a48769019610ec1b385931e05032e1b78f18817b319c01380cd02224fb408080bd0bea03442bd8075048902f64d193cb18ce009c07593ed02220404533823b05fa166a05acc67072a4dfa00fc0eb072a319c066811126fe02d438d831f003e02d438d90db18ce0e5401393ed04422b949bf80eb019a044405e901d020e268c09a803b078502d663380270195007e075839518ce009c0668023003e4acc9bf93ed022202d448040bd8cda2ec205ac8ef2c0e149201dc39518ce009c08a8157017a10b40e58196803f319c08880eb07fe14442818395004e033430b83fb07ae0454087810125663954068804b017a10b4ab7932f049e02d4265801f284e061c5198313007636a2075cc6700be0e5a068d3cb10c6395439f90aa819b46fc0c640cb98ce0e5c02f8c6702224fb41cb8395095e032c5d383fb13d20ffa065c397072a12bc633811107d627a480e40bd872e319c1ca815724b502e61ca84b3072d028e02b819880d706e49c6816280af028c01180b92a3a01ac02b805d0bca176423c80eb0de61bb437a80d1076602f426d83ef07ea21fc0658aef019a142c35d81b91496313420290890299033614584ea817b03ac37986ed0dea017402b85d9017201ac86d8aef223203ec06680bc81f701740358023014603ac02b85d901721bb486d8aef0de6034435d828b0372313427d835e81d7017402b85d90172008c051856112e6547403583b301d603ec08683f301a64ed41c184d6821b01741d990fb01962bbc26a40fb81d6017403583b300ae17640518023017225cca8e957b017a0fcc06584ad06f60336a9c80cd03d62882075c05d00d60ecc02b85d90146008c05c951d07de0fd487d80cb15de1364145851a8197017417681ef22e902f61fc80d5017902e602e806b0766015c7d394a30bb2129c2a18023014625cc038828b01d602e485e80ca81d701ac038802307de176c38f40cb80d6015c145805d07663e9ca5185d9094e150c01180a312e601c405c80bb07e6034c2ed93b529be337ca7289ec8173008c87d83310e3e06340dc90ad21ea1094277835e8147028c010806b0bf6180c02b8c7e8147028c075806a8147015c02e85d900ae001c5e084ad00d617ec3018021014611b41c0857511220c8c0a280da81470174577406b80ae01742ec80570046182c003806b0e260d6434c406b8046182c02b8007178212b429d87390046182c02b80a308f2001c5e088fd00ba01c407d8903189a01ac59980cb025602e403140fb804617942c690bd25de06cc4bf80fb13961014a54882c81f706cc13940a3a206008c3058057000e2f0447e805d00e2117c26682bb22aa051202bc0fb00ae017407680710046043430185fb023e1b4c1fa83b321f607e4833871f03aa0cec0a284331aa230ec09b80a2823f015c08685fb0c0644ac010805d00e2008ca5983210766047c276844315de12b419183810ae9047e437871e821b01741db805700e203ec086811f228e03b4043805700e203ec086811f03aa451c0a38bc1095a1cac23c805d01da0bd4a2a92ed25262bbc1f084d116662ac42ce91ee828f015c03880fb021a047c0ea80230da60de208fcba5062231740a28bcb06764ff46a8410d804623f407d805700ba1b4435886af17820edc086833b092e10942ce835e821b015c8a3805d076e) (ReplayFast.packedGroup 6 0xb5208fcf23087e357204bc09719d6013406e8e9b002e372c08f8239045a31ac0e18e16823f005c6e58f2301ba3a6c15c892b0eda204404b8ceb0b96047c76490470236207478e411f802e372c79180dd1d360ae452f40dd817e025c67592f31e46005c6e58d5d252203743b48791002e047c96740dd9aba3c8c05f8313087e3c647e9830f14e6005c6e58f2325221db440885cb1d9255a4383831b0ed21e4408f8e17004e31ac7db8bf101ba46c42cb8663035d037600b8dcb1e464a443b487911f6e047c70b91f30801028e7fe80a2817f39e418a8ec8812f3c8c18980171b96025c6ae80dd1cf2048405f82c7053615942ae86511d92179415f86c315da3ecc5118b02817f037473c80171b9600f405d85cb0b0a17945f88e9b0572083c82287690ede1db43df881910221b0478e8ec906361b0cab486150256535c05f8f18825719f43408685035d037600b8dcb22a23b2205fc76529aa3c3480e8430812f005c6e585cb01360b0c822825b1d924a443b688110b0a02fc13f9568802f005c74d809719d63c7c0958d5d050e0444635823f157a3b2406e92df14e63c84805890101aa4cfa095c09719d6037409b8c6b02220a0204bc0971e4204ac96f8d5c8257025c79092ad18d602ec06e8131088a07dc14040979d92005c74d812b012e357497783191e3e2af42bb8e791e461914361865d104e3f0400592151c2e1df47234097802e3a6c764812b025e02ec09882e71e4604ec04b843f1e1a1d9478c4137802e3a6c0af8983047e3c7a097c0171d363f8452f8f1f047e31aa00bc02b000a3efc79082131f7208546ae8f2319d6005400b855b0aba3b241738097087e1f947868f1926524ce206ec12f1e46050c6358fbf1aba3c7c06e8e17046e001452f82c11d91037609780051f7e3574791802b05ea0b5c48b8e7911260374225948a825f3a6c097863b0c7a4ab478f8abd18d608fc16d8a72825f3b247908f230d864a643668aaf157a2d42095c2b51e45047e16b8d0b1cf104367818f1f00760b62081c329134503ee02b828081f34a6436682a514e503b6024874d011d00ceb0c80331e46112c6ae40e38dd6038a075c01d002a023a072c42319aa063c74840db81ca2c3206bc585124103460028310819f48246da40b99b5a3222051cc6b02be3572045c2390a4501fe07981ef081e4cbc0248e3080fb00ac2ec406b972e041a019c1732c3100b678f8e1725ca31aa015c07f00d600cc016871d0c76063488b826b0ba600ac0f690d721da49545bb86bc805700cc01580df00fa00b438e806b0c76028c02f91170ba60634135877d020e252404582d70a6602e44f789c9182902e6a6e803b02d617f40fc408b8d42017c051802d05ea179426d853f0da2192c16e8ced098626ca03ec033005a1c74051802b004e150484c842f114e252460e83a713dd01ae076806b006600b438e80a30056009c2a09099085e229ca7880b3019d01ae03e80a3005a01ac01990d724aa1c74876808b095e21d433b91cf0829022e187807d80d600cc01690d724aa028c38e90ed249a03b40f6805f16fe0c4421280f9017202bc1c5803b2a422e2c06b406b80be01f401691390392028c019802b01be03b4045803b29ba18ec10e80d1267e01ac08340d1806600b401093f7187214a494783e116c501f6051805f01da00cc016871d0056008403e86d1011600ec421863b27ed022e06f89ef10b2299203ec0a3006600ac06f807d03d227bc670407d806600ac06f80ed00be53740dc8163267e2164083818f175e2ea428e4033805a1c74051860122c603b401983ef0a06022c01380af01a20e9c01d94dd02c606f499f863b00fa2494612874d058e2cac43a40d183d20a5a045c77d0c0200b48b1803307de140c38e80a3011622dc01d84db05ea179414c88e90b421a84325408b814622dc01d89a1020e2bfc58e8b890a8900ce01691390392071c2ff85f90c021c7401580210c7600cc10e8255217606d485d8325233d00ce016871d0c76445c3be802701da458c30080a3005600cc16b811d0a660fe40dc94dd0116193c26490808117022c4a48af0806700b4ab6871d0c76445c89c81c50bf2028c01980d101f6558407580da81f71b9c09740d1805a1c7431d91170de600cc5fa80da806700b438e863b222e063401380ed22c6028c45b860102a61ad40dc94db01a200cc6a8407f80560a02016c02b050200b407d80ed0056028c048807f025500b608180a3005a1804086802b1292009c23c82f50fe21b14645410381f6009c0769170805b028c08182f5005a11e401d8274805b03ec0768103004e45ac01686e71665040e07680fb020604ac08f83b7031504aea7a8f72823f18f408180fb01da45ac1db863b18f243f445b8fd505be0f7443541038056040a086c0fb005a03b40158ddf1ef208f464281038206024207dc2f512be028c03f402d805618ec01680a3012218f44a480fb00fe320a07dc09109b60bd41ce938712922e34635843b190100b601580a3012203b4016916b0122136c17a90dd074e014e23c895e805b00ac051809101f60214260863d01da00843be802d0cd623ac2e88053021a409c1f788b716ea213c58389e329aa596428d410d8cd623ac26085ff05ba060c28b8477098622da016c0a301f618f401684ab0d2d00b6015809105ea1a4c01640fb8146)))) (q (q (ReplayFast.packedGroup 6 0x60008f21002e372c0168ceb21b21dc43a087691f6e007403c88631e3e000c7238ec9001a357422282951e1a579c6c3906304b6385c189931d02ba00242f495ba801b0034764808500023c8400b8dcb005a33ac86c876f103214544318f23157a1b0c00d810d29ae04fc34d8f19173639e2006cec9010a000479080171b9600b467590d90ede20643b48fb7003a01e428a8f1f0006391c04b82c71cf23c8c3618645027e04942d38f1b23c63c34af383df266e003204bca5f010b005c6e58ec9057e3c8a006c003001a391a016c02d1d920a7400b8dcb05660af474d80d31ab900b60018e471e3e005c6e5808518d64bec3b48fb7005a178400b8dcb00023c84764808518d600dc78680971f9e3c7204bcec900023c8478685c9012e0f5c04f80171b96000c72380851e3e31ac97d87691f6e00b42ef8f231f661b540518a7b1aba10fc5778f1881473c6c1db91dc813f0004790801d1201025e00b8dcb00023c840428f1f18d64bec3b68811208e3c8a016c0031c8e4bc43f5802c810b000c72380ab000207fc088804707124d3412881891aba3b2404283f70342069c4a28ad3005d021600b8dcb00023c8443180031c8e0fc48318f1d06261b1c0ae402d84b600b200ec18d002e372c78f801d18d608f401b80011e42000c723825b004a0994016845d1f6e1da420994d2803b000494c80230c5a000c723808520c6025c00e847b02324d5c76440978006391c00b92cf04ca4424abf8e7e810b000494c80031c8e005c0c6825b04ca09a44018e17259e021402380270f1d021678f859500023c8400b8dcb19d643643b48fb7043d00760008f211e1a172400b8dcb19d64074adc400d84b60994016400180023c7c00b8dcb00563a6c11d800c800300ac00e8fa70001007601594a280033c7c00b8dcb00563a6c11d80031c8e0bcc038800106a246ec8dc95e70df6145400e87792bf63c0c01d816f1e45000679180031c8e099470b825b0cf200ac74d80711e3e005c6e582b900025544970851510fa3aec3b483951f6e3f6c016400180561a6c74d80171b960ae478f80031c8e099470b859504b619e411d88631006025c04f8f1d0002145443e8ebb065e1da401d862d1f6e5474016843724523c62000c02b1d36005c6e582b90006391c1328e1704b619e478f823b05e60214a8e860b07e624cc000887d1d761da41ca803b1f6e4d1c01640018006391c1328e1704b6005c4318f1f1b9600dc0008c6b072a4d1c01d409f8006391c03880171b96027c02085150482357204fc02b1d36005c6e582b91e3e000c72382651c2e165412d823b05e6218c43e8ebb065e1da41ca803b0c5a3edca8e860b005a0fbc4999346812f00ac2018e9a80373c8c7908ec90d86005c6e582bf0b122bac5b994d7059e155478c828929aa407425e83ea801f528cab18b1e8007000c764400d957a29ca001c0031e4200ac74d80171b960acc7918589001a1afc78f8abd0476431c5dd813f0ed615443218e790e4e16f478c8395007653546888c3905ca1b9c1b591dd1e3500360018f21001e33ac791802b1d36005c6e582b3157a00341eb860b004602145a88aeb0d8a0b541208f1c801b005c6e580031e4200ac74d82b31e3e08ec86387690f7e3f0455e800f19d63c8c00d83f307ea3c3478e92cd078210dc73c84b50019006e3058085164d003e00b8dcb1e4616240018f2100563a6c159803d013621943b487710ede1dac7e0874110321e6c393800f1e9632642a785550b9a3c7c55e823b0cba16e438086c50c6a208c3e483ed018e0d14185400f8626003c00b8dcb1e4621943b88741013600f40018f210c160f5c0b580c6801f005c6e58f2310ca1dac393876f10321da47e0803d0b12000c790802b1d360acc316863d1e3e2af411d810d0b72152c2a785910aa20e547a585570cba558c19c8b0c801b535478c4003802e372c2e58097003600346358ec9001e044404f8e9b05663c7c11d90c702ce1da47e0824b1932000c04a8f0d0b5e3c74363828906960f5c0c49494813f0034635800f00360224076400f9d92025c00b8dcb19d614545148fc10ed23f9c791400d9d92005c6e58097006e161408f8e9b0472082c3b48fc11932028c2e582470c2a092c04f8095001e00243b787a30f223edc391801b01ba33ac02682b30402003473c8121025615441118e172886098c51e878b024e3c0a095ce9b002e372c01b85850472082c3b48fb7009a07cc3fe8f1f152e164c70b8a3d1e050036159824b001a0a1208fc0171b9600dc00d85cb0b0a3b2408f829d058e083c73c8f230a6a1da208fcf23003603746758ec90112013400b8dcb006e172c3fc82bf0ed214d40a48e7881bb005c6e5809714523f043b48ff51e3d028e00b8dcb014608f478f40a3802e372c01b801b012e172c2c2820b0c623fec3b483d71f8228a41258ceb012a028c05fc02300f1028e4ec8ec90d8e3c7200dcd5d1e3e006c63580171b9608f47fa80970b961da47e08c991e1a1db440887911d923c8c337843f208e39e478c811b0ca604b49d08f1c8037009c00b8dcb1aba010404b85cb0b0a3a6c15b820f0ed23f04514824b193233ac004800d1e1a3c7c76481111aba028c0c481930b32006a051c0171b9608ec6ae8041056e083c3b48fb70e9e028c54b8e16812f0c4c05f80dd012e047c78c8fd3002e) (ReplayFast.packedGroup 6 0x340c0458cbf001e4fd42a6400980f203ec0458cbf075a4fd460d8d03072a33ac2c5800f1a0a3fd4117808324121da466380090bce3f04aca82491999025e04b83950766009c681808b0a2a32fc66a823b015d025e33a8d028117003c4c180ab19aa340c04b823502ae331a007c08b001e02ae7df80aa801f413400740ab995a0304675408b801e413401393d11a0e009c60d802b1a0a32fc6758ce120920afc543876907ae0fac80e82610eca027466780ab1999003e00780271a0633ac683800f016633fc66a800b197e055c663808b100e333c2298cad02420b248b9408b872a48bc01d400b99d6341c02282b910fa08ec82f876919f20eb413086e708c2331c0058429199d003e0598cff1836003c0858cd502be32b4675808b1a021134683408b9a0633ac9e88c1b197e335411c8ce105664bdc3b587270a9618b482f8cf9011609841eb80211736484402182cf0ad61574810860515d5042e00780cd997e33ac60d803927a24fd46818d070056341465f8ce1057e1b0c4db855116e5003e683800f019a32b40998260819b114c675400f816633fc60d8cd502be32b49e88097019a29cc028880b04c2483c92f800f0592402c7d2892919c103366838cd51a064f440668cc7012e01441d985a300de29cc1b6866d094e12a41c9810b0bb60f2c1e3851702fe3402066c051100e564466740b39a0e111c675407d857e3382008c01100fa0332008c01100fa0ebc011812d0023017c00840af99aa33e46818cbf02de341a008c01100fa00ea008c07d076600ac01180af0a5616340498217002a02cc94981190256493c0088c4e82570d2411f903a823322aca758eb2812f025c68140b3805601f41d986010c7a18ec16d80b321e607a405140b38056176423c937104e902be03e83b314c901f6057807d005602cc14e8119072a04ac1d6845d216a2e4409b80010c7618f4813858d0a561dec0978dc9144d04be015812f015e046403e83ad08ba04ac926806f172a0e4c09b90b50c7618f4813858d0a563e2447586a108f21794566840526ae13e209bc12f023204ac015807d015e49341d6845d00de2e545c890b504321634295855e823300ac0579565026e1172059c07d016600640a240b380fa02bc015805f01661174097812b249a01bc1c98b91091e3512059c0af00561992057c07d00be02bc30e813b21fa168c015863d055e16342ff8023116e01bc8128119016504ee015845c815f0efc057812b025e1754306858d00561174059c52b025e1754306858d00fa008c0158a730166536c25c8128816700ac00c957d01664cfc65e412f804200ac2fe87150bee04bc30e813708ba21bc88d413780be01f2097c07d005604bc02f845c825f01f42fe90b510de23aa03ec12f255a01f2097c12f005604dc16a802317f904de01581b0825718f431d85f90bfe0084015813d026e04ac09d85a300de07642ba8067167e193c148959f091e0fbc14f413b827a00ac22e83ad084d04de01185ff026e00ac22e813d075a4bfc5fe82d4826f04f431e863b0bfe00ac2d18b3f059e4bbc09d4131891e3a42097c023025b00ac49c412b80562c12093c453087635d206bc6c301ad049695584ab095e0f1428240cf8002545c067411fa49e3e1207bc0f71f65045e0b18179070903f650d8b4a81bb0ee421540878e1e0ec458640698b6216d45394019a66e00640f5818d0d5603c40344019810e02240d1801905024cdc08b818c810f4cdc14080fd010e11740c6822701ba045c5bd861f08f20464256811f07fe17fc242411f923e08c451241198c3e0f5416d411784d6117207ec087031a0a0407e82c70232159c5c38116823300ac012411780560bd423c810d87fe0fac51240fd805600b200cc18d266e01a406e828104b6006430f80fd021a119c0e98177010e28d417f872d022d043623081d302f605dc4e98b7b04b60064253838306f61cb435b8117091e0bac13e812a81fb074c0bb8087266e1174037872d022e103425640dd810e11a4255933728ba0a04234845d215a4cdca2e8281010e0efc06e406984b600640d1819d009a24fc46481d3005e08a444d8469015a08745d1806881bb11a42564087a66e063412d801901fa24ec04380f1115a09ac140831108b9021e0f6810d1192063412d8019127e021c0d4822901b9021e0f6810d03a6232408c80fd1042063486b9337024e02c4288853d0a0e0a0429782e10056409c37d845d20ae56545d182e3010d03f60f6810d11920464410818d266e0b140b4806922b203f444d85591c620a048b184de823304340c6825b003207b499b84a3094a11a40e988ad0622047a086c18d04b600640f68177033e05e40ce8127024a04345bf82c70e5a08949ec410d82ee05e40f6819f033a049c09284a502320432095d3530869049e05880dc824b0634034906308e6095c2b1926a821b07b499b84a308d2047c08681d2823f063407880fd0cca0a02086c1ed033e07340864119831a096c00c81ed266e22b4257846903a62dec0ce810da1f6037689c8280818f044412840ab8b9614d2051c00d1d21027e6138d7b047e351a04bccd5047e306a00bc0171c7102162c2820e805b0094188401d8786351a00dd0f91efd005e72f823f1891003662d823f1dcd000ea7694e7187a08d46434001802e372c78f8001047a08ec63580271d35)) (q (ReplayFast.packedGroup 6 0x11e438d898e806b0c44098402d80023bac2c38ee718b6537470680e10cf20c44094402581ee058a00dc10118410046598849f1349003e0939616800b00b40078005031a004430f953d004a18b400d82f51092102c5878b0d03ce0bba016c005000211347c0401b802206340128005002f247c759400f801e0044557400f831a006c00780bb000a004401194d11ef2009487588930dfa2d245848a6f12c2217c18282d306ba03a43d78b2d0e961b7408283f129c23b9c06f8265238603f2002c011004618b4a68801b000a063430f800f21d6224ca9e80bb0dfa00b400b8035007a2c24537896110be0d7411e90e8807b21240254035847609e499f942126ad005e016801b031a003c05d80110c3e54f44498025000a005c01186c716a229d45a58967000208f4220839e805b00440c6861f2a7a224c002802d047a00d2016c62d000a00440c6861f2a7a006c00780bb0046009444990eb0dfa011c029802d1aa2010400b8001006a08ec01e404796922c245378305047a011a029d0e50097298c2058b0f047a04140f38fb12275011e584896121d20d5a01ec3e50c5a00f4586840b06662c3a01ec0230c5a0d3c3d98be30f5e1e9c1d0874b02aa04142e385c512ca19fc0d6403594c629bc53a84f321c900b6008818d0c3e54f400d800f000a005ca688023000201140168035007a068c0ce808908d614aa01ec04d004618b484280df01b202a41eb80ad066205540dc8a2c806b06340088893004a1ce2016c02d18ee0e9c00c811c805b011c1ca808d0075001600280170022006c41b862d006a00f468c804b018e369c2e58001005a05547f2880f1f821f4c404404b803600f468c804b0a56006c01e8d19009636d400880f88097022408e403d8036358201ac01b275600ec1ca9574805b005c00d8011004614dc2d78398802f006c00880171bc5006e0498004802f00040089299002e0bd411d801b2542081c7ba401b8406005c01a82f5000a006c22e8065075a4bf200dc0050022006c1ca83a50fbe322200dc01704760114008862d1f0635cc7b84017800a080c008862d1d6a006c01e802d002e3d1c7fe87db1911006e0028045002218b47ba83a1003638a41ec8353053a11240698d7c803700147fe80111eea0e8400d83b714c900b60088eb51bc6001401e802d002d00f61d280a0802f00441ec8e29000a0114316930506a60f5c14e892701a6322400b8d7c806b00447a38de3007620dc316823b24a620343b98878805b00446f184791ffa31e400d889312bd005e0088073003600d43168353057a3ba2002c18d0022003c00b80050059005e00880010016005c1f495171ae6004400780172a2e002c00083e9007a00945398235126e055c1194017807a003c008800117a2002c01f802504b6014c1ca83710f6a3f04025877d00ee4cec71c8e630d0a29cc0ab801680ef012c0088eb51ae60044007802514e6055c49b404b801e00440008bd1001600fc01e8053072a0dc43db872700963e0c75a8c131c51012e007801108ba00045e8800b007e00f4029839506e21ee440887b70e4e1ed47e080252532096c316933b00ee2e9c1fd804b1cc6304c6ff404b9fc2012c05b82d080ef3adc7f18e9080a70044000861f2a7a224c01280230c5a014c9b8831d1d6a062403b8e390efa1bda029c01100022f4412d80230c5a0e9401d845708ba32243be93db11a24cea01ec011001e00044498025004618b40058f7f2bf200f40298eb326e200ec22b8c8708ba1df472f826f00f61ce2029cfbf1af6114c7c0403d80223dfc3168001072a0ddc3dc88111f023f8c773400f801e009c029400f8022003c1ca862d001601f475a8db5007a0004067951502aa09142e582651c7101f603e891e80a7004403e889300a614ac39c40538022224c007808304ca45ac17a8053076d020e17a801121d61bf430f953d11265344007807d00460edc1d9847906e6039c3f889c512be45ac16b810d09b6020c58483330cae079c8d180db065a1ba41bd8d3f1245020e17a83b708f2039c01189c503ca499c3d48829295e1fc400894d109b615a41968af680fb0044012400f80220094449800f14e601f417a8a6514c64514537407d802200940078a730c3e54f4449929929a229945318a6f10c2126c04594ae801f008c00780910a55003e008800f004a224c03e83fb0046025c6c38082812f00440078025112601f41ff84db05ea4e1c30f953d0016025c013916a812f0044a6882d7065a009c008800117a200fc316917127b64eac00d816b0841020e048916a80fb2c445808b2728a62c8a007c61f0022003c012953d00224a64a68808314ca01f433982f5011709e49c993568107002c00089db07d255cc00d823b004e3ad203eca6314de23c453a400f8022224a005cd07011632fc03e8009002234143168ceb0116145465f8ce11fce1b0c06b876d0b92172c2268261102233ec6668d010be20f5c04e4009801209ec03c800b001e01744d08d030b6a260a005c00919d64f446818c1b011632fc2c5800f0faa08bc67c8c79198d002600480b319fd002604580090cf2002c066800919aa19e40058c1b011632fc04182b319c1020e0458cbf047233ac2c58515001e083468e876e8017009c66a808b197e002c6814009811632fc6818009004e335411d904d14e5002612d80970012) (q (ReplayFast.packedGroup 6 0x4047bd8020804f00ac00e80571d6a3acc2bc8395000e17646278101004e00041d98e050eea0f5c485878d00861dea015c007005614aa00ec01d000e536200ec00714ca0074015c0270005007600e8a64804f0044336800729b2176423c8027076609d438d8698804f00043be8e39000e176462785a300de31e41c9866d04b61b74759836b004e1ed47e0802b0492025404d800b009e0e6c109402b8046170c2e591a71d69009e33681fd00464b9c1b583d70c161e34a8b86a50a59008670280110cf2001c62781010a5636d4515803725c615fc8008ea7136e1da42d1854f1f82008c32c80551c7100460118079123e00ac00880270b662c34a57803e802300840c6891f004601e40438479006600bc4cf803d0022477201ec99f004601e400388cf28fa563401e80bb09b61a940de8633020e06dc0cd4011804601e44f389ab2a861b24008403d800e233ca3e958d01761a944d88103020e241428189a8805f00cc0038499005e0e8c58d402b923e008c03c8a730e72298c4c1803d03de07841dd836908f2128424686131f8e2994535900314d1009e0118079004e29cc53183bb1305009e48f802300f2021c01580e702ca0eec0138b08805700040c680f104b6247c0038023119e3acc643802b01a20c44a7080391efe378414e82d705ba196411280851d023c9472f83610ed2172c7e087911056091cab58f5506262a8c7b5403f804601e40038675006600f400085b3169226bc1db83b32caa128c1b987ab16761d5c3ee814f08b610f45f0403d804619d403c8a730e72260c0f081090f56260c00383b703a200f2019c0230cea00be0038479076d009e586899f0b66127c9bc81e314b61fcc37492ba802f0e540038023074e007c3d680170cda50741088491004e43f41278141079a0ea409184ce804f005c0118395000e007c248866d0422507433c87ad01e65364717819702b62eb4a2e81510ab2158c2c88625015a343c0178417009a4eaca728dd3175e410c15b87690ede3edc3cd830d02be063438f825b20c6087c63f88bf049a310a00bc395000e0e9c2598395000e0e9cae48395003e1eb4079800727a64e94a6c80170442105c00ec0070a55005e00f83950f5a03cc00393d3274a53641d3802300f201a45d3811b099e14f418b80350df6038c19f4007804e001c0328293011e012400e801705aa0aec570401780ba001ca87803f02220fec0208017245211842ac8124802f001c02e803f02220a4c6e9801d00ca023c02480172c2200cc08080472aca0dac83581890b062a1451b4047800e0444032808f00920a4c02382092a32160411087e50375011e088803f07fe001c02e83fb290201940478049022a00cc011871f20c634b407f40418d36005a01fc01700be1a6a00ec0070526005c02e961100460f5c00e805f19b5007608880732a2e57e4648823b00020dbc0164007822a044402e807300760104003801d2a2e57e401f842d192208ec016403f87ae0324065401d80820454087805d255200cc00b801d25fe55bc2ae869b00c20374b24401d800e00ec0008bd100460444004803f06e21ef43a18073005a0174080804700ea268406281350039011e03982450059001e020803b0222008c0388007255a182c1eb83ef00020024431851506e21ef43a180c2808300cc00b803b0222017434d81a500be0ffc1f5811e806700cc01d80170e360174b088698806700cc00b836303de1be402e8571008204e43fb8d468083005c0f7942d0df201742b8805f29460b54075811125fe0a4c2ad959b10cd00ce00b80352016017401a8111008200cca8b8b108083005c07580f48067005c01a805d00463114039803302ea00b2019c0eb022201740f786f90e36081452695e9203a493a00bc05d00e601040198035002e00b49b88046806b008c0354017817e01a400b40338222010401984750a22012a019c03300ba044401180ed26e200d475980ef121d00ce02e810f008207bc00f806500f60e440198049265d00ce00f800100661184007407b808201ec8ca801f2256017408880230ac6168c1be83872a3a0f1c86084af00fe5004b0c407b803e0104895805d0222043c0f78023268e158ca8e83ff07f6219c281961325da3d7424a961880d71484305404b80be0ffa01ac05d00824dc428880ed0069011e088805d0046545c5de89a3177e0f44622805d26e22c4411880072a2d010648f805d0d4d00d60358d46805b00b401a804718b60104627804b00a62b1203bc02113fe40b4241405394ca0a2c99f404b8082313c48f8a6500ae402a023c021006a0104627891f14ca046c7e48057190a406435280fe80830c3c539873914ca260c53184991486320c01ec4a314d500d6012802d80ba2992014c73523e500960118029004a45c4a6e802d006a138c0948cbb15d60f5c1b6849108b100d68b882d71166297a012c029004600d401e82d7004a196408b82ca807b00a429584e314bd00d6080916b097200942718e2f08c60db44c28aeb14fa29dc6da8c4f1d66097405a4025804200ac18880250db607ac1fe4029806a010401e8213004251741788099070a058c47b81eb005201446de4041806a00f402082130efa440c975848f1a8e53640724041807a3e9c1b68117070a1df4198403d805603440528fbf0052009201aced1006a19b434d80a30d32) (ReplayFast.packedGroup 5 0x282810006000418780108007001c01240018006004c007800d000e176400080090016015c1d98019002a005c90480ff07d5005e63c80f10456044c026828f00da2eca00ac11d0161002e004800f14c9002600480030002004c2c5800f001a04041ca83a5003e01bcaca90fd116e559400b8e5f1fbe0f5c1e3873f1a36013400540098006003c00680070bb202fc0168395003e321c00c90fd00d20f340a293dd0065000e003800d0bb2000c0048c8514f643ec007802d017e007c643801900d203fc0f7801c8013000c007801b0059000e00a803b0012003400385d90032051400385d900060b3c5cd8b66803b01fc5db401b8002001c2268b8c802b002471380010026162c0808f7a80130004009858b008a003c00680070bb204041d2801514e6020402c8e2100320004009858b001e003400385d90006008c08e814500120a7448c8dc900360f5c01a80bd0699005600083a50026162c017801d02020c043428d151c55004e00780030002001c0808c3100724eac6f080130052366a009c0070bb2003400980190b460054908856b0aba0474a2e8364802b000c51380008027000c6f088630002001c6188039001e176408083b31bae02049408572801f001c001852a801b000c00e82d504f1000e017801d017e008c001800d0056182c0098026801b000c017801d017e008c006836d001e004e480830326d62b12007c00d06da19e400385d900024b7c5e8810119123dfc4dc8ee90072020499f80191e8d003648f801c80070034015800f07ae00bc000801d000e04045e8800302be004c04f87370eea016c6938d6b0b46019c241933f1aa1004e00e8003000e00ac007805125d601dc92f80131f023bac11f933e8027007400980010876014c7704013847e2d9a001c007001a003c1eb802d1912000c3be8c4900260c6462d8c8b014e312a009c00d000e32242e5800f00022f441eb8c272bee1ee44088c5b208e322a006c0230056547402b897303f6163430385d50836003c000801d000e040410b90112206004c018945d21f6018c1c7891305423b9c0068c5b025209dc76a400f801e007435f802f007a0082007c02f072a00f4003801f001e005401b403d817e001c0df4037a67e5372019c0070372537200ac00703d6035498790fb1261003e0118007003e168c0018559074e11e480892ef00122ebc007930f1c621f944c7400f8002156497785632022085c00a80232a3a0b34007402f805600744c18221000e06f4006402b803a0db448f4027800e02e2010c91f06da29d200ec0271b6a007402b8eb51d6615e41ca8007189e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33692 : (runProg 6 (evenMask 217) (s33692,get4 s33692 0) p33692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h42 h76 h84 h86 h88 h91 h94 h96 h98 h104 h106 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have good : Claims4 f s33692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3771,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5073 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R (R Z6639 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2793,(R (R Z7325 u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨Z164,(R (R Z4128 u22 22) u86 86),Z164,Z164⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5231 u84 84),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u42 Z2246 42),(R (R Z6863 u40 40) u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3084,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3084,Z3084⟩⟩,⟨⟨Z353,(R Z4542 u96 96),Z353,Z353⟩,⟨Z1410,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1410,Z1410⟩,⟨(R u42 Z2367 42),(R (R Z7018 u40 40) u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3266 63),(R Z7733 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4918 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1799,(R Z5654 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2546 49),Z7158,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z5106,Z940,Z940⟩,⟨Z2121,Z6729,Z2121,Z2121⟩,⟨(R u127 Z2846 127),(R (R Z7363 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4192 u22 22) u84 84) u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1290,(R Z5268 u84 84),Z1290,Z1290⟩,⟨Z2262,Z6886,Z2262,Z2262⟩,⟨Z3124,(R Z7648 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4648,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R (R Z5384 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7052 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R (R (R Z7752 u40 40) u98 98) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z706,(R (R (R Z4942 u22 22) u76 76) u86 86),Z706,Z706⟩,⟨Z1832,(R Z5716 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2635 113),Z7186,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z991 u24 24),Z5148,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R u42 Z2147 42),Z6775,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2912,(R (R Z7441 u94 94) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z269,(R (R Z4278 u22 22) u86 86),Z269,Z269⟩,⟨Z1307,(R Z5303 u84 84),Z1307,Z1307⟩,⟨Z2328,(R Z6914 u116 116),Z2328,Z2328⟩,⟨Z3194,(R Z7684 u122 122),Z3194,Z3194⟩⟩,⟨⟨(R Z506 u76 76),Z4724,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1512,(R (R Z5409 u22 22) u86 86),Z1512,Z1512⟩,⟨(R Z2501 u104 104),(R Z7104 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3378,Z7770,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5002 u76 76) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,Z5760,Z1896,Z1896⟩,⟨Z2673,(R (R (R Z7241 u40 40) u94 94) u104 104),Z2673,Z2673⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2217,(R Z6835 u94 94),Z2217,Z2217⟩,⟨(R u63 Z3019 63),(R (R Z7472 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z298 u86 86),Z4336,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u91 Z1377 91),(R (R Z5331 u22 22) u86 86),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2351,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z586,(R (R Z4795 u22 22) u86 86),Z586,Z586⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5538 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R Z7132 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z7814 u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z764 15),(R Z5045 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1933,Z5858,Z1933,Z1933⟩,⟨(R u113 Z2745 113),(R (R (R Z7275 u40 40) u104 104) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z886 u22 22),(R (R Z5078 u22 22) u86 86),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2016,(R (R (R Z6651 u40 40) u104 104) u122 122),Z2016,Z2016⟩,⟨(R Z2802 u86 86),Z7341,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4160,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1259 u27 27),(R Z5248 u84 84),(R Z1259 u27 27),(R Z1259 u27 27)⟩,⟨Z2250,(R (R Z6867 u40 40) u104 104),Z2250,Z2250⟩,⟨Z3091,Z7625,Z3091,Z3091⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4580,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1414,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1414,Z1414⟩,⟨Z2382,Z7022,Z2382,Z2382⟩,⟨(R u63 Z3270 63),(R Z7739 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,(R (R Z4927 u76 76) u84 84),Z671,Z671⟩,⟨Z1811,Z5667,Z1811,Z1811⟩,⟨(R u49 Z2550 49),Z7163,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3525,(R Z7839 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z963 91),Z5114,(R u91 Z963 91),(R u91 Z963 91)⟩,⟨(R Z2133 u106 106),Z6742,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z2852 127),(R (R Z7381 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4234 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1294,(R Z5274 u84 84),Z1294,Z1294⟩,⟨Z2285,(R Z6891 u98 98),Z2285,Z2285⟩,⟨(R u63 Z3140 63),Z7655,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4688,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,(R (R Z5389 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7062,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R (R Z7756 u98 98) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z715,(R (R (R Z4947 u22 22) u76 76) u86 86),Z715,Z715⟩,⟨(R Z1840 u40 40),(R Z5724 u96 96),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2654,(R Z7216 u94 94),Z2654,Z2654⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u22 22),Z5155,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2151 42),(R (R Z6786 u40 40) u104 104),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u49 Z2932 49),(R Z7447 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4294 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1322,(R Z5310 u84 84),Z1322,Z1322⟩,⟨Z2338,(R Z6929 u116 116),Z2338,Z2338⟩,⟨Z3198,(R (R (R (R Z7690 u40 40) u94 94) u98 98) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1522 u22 22),(R (R Z5413 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2505 u104 104),Z7112,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,(R (R (R Z7781 u40 40) u104 104) u122 122),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5008 u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1906,Z5782,Z1906,Z1906⟩,⟨(R u49 Z2706 49),(R (R Z7247 u94 94) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4088 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2224,(R Z6840 u98 98),Z2224,Z2224⟩,⟨(R u127 Z3049 127),(R Z7485 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4360,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u91 Z1387 91),(R (R Z5337 u22 22) u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u42 Z2355 42),(R Z6993 u98 98),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3241 63),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z590,Z4839,Z590,Z590⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5546,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z7136 u98 98) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,(R (R Z7819 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z768 15),(R Z5054 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1943,(R (R Z6144 u40 40) u104 104),Z1943,Z1943⟩,⟨Z2767,(R Z7282 u122 122),Z2767,Z2767⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z910,(R (R Z5083 u22 22) u86 86),Z910,Z910⟩,⟨(R Z2027 u104 104),Z6714,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2806,(R (R Z7350 u94 94) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4174,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u91 Z1265 91),(R (R Z5258 u84 84) u96 96),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨(R u42 Z2254 42),(R Z6875 u116 116),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3097,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u88 Z391 88),Z4604,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5373 u22 22) u86 86),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2389,(R Z7030 u122 122),Z2389,Z2389⟩,⟨(R u63 Z3274 63),(R Z7743 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,(R (R Z4933 u76 76) u84 84),Z689,Z689⟩,⟨Z1815,Z5679,Z1815,Z1815⟩,⟨Z2594,(R Z7167 u116 116),Z2594,Z2594⟩,⟨Z3553,(R Z7846 u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z974,Z5135,Z974,Z974⟩,⟨(R u42 Z2139 42),(R (R Z6757 u40 40) u104 104),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z2880 u40 40),(R Z7392 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4254 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1298,(R Z5281 u84 84),Z1298,Z1298⟩,⟨(R Z2293 u76 76),Z6897,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3154 127),(R (R Z7669 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,Z4698,Z459,Z459⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5395 u22 22) u86 86),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2454,(R Z7072 u98 98),Z2454,Z2454⟩,⟨Z3335,(R (R Z7760 u98 98) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5749 u96 96),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2664,(R Z7226 u122 122),Z2664,Z2664⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3950,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u86 86),Z5164,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u42 Z2155 42),Z6824,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u113 Z2956 113),(R Z7451 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z284,(R (R Z4302 u22 22) u86 86),Z284,Z284⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5317 u22 22) u86 86),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2342,(R Z6971 u94 94),Z2342,Z2342⟩,⟨Z3211,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R (R Z4752 u22 22) u86 86),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5417 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R (R Z7798 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z751 79),(R Z5015 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1920,Z5805,Z1920,Z1920⟩,⟨(R u113 Z2727 113),(R (R Z7254 u98 98) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩⟩,⟨⟨⟨Z139,(R Z4104 u76 76),Z139,Z139⟩,⟨Z1168,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1168,Z1168⟩,⟨Z2237,(R Z6844 u98 98),Z2237,Z2237⟩,⟨(R u127 (R u91 Z3057 91) 127),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u127 (R u91 Z3057 91) 127),(R u127 (R u91 Z3057 91) 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4470 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R Z5353 u22 22) u86 86),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u42 Z2359 42),(R Z6997 u98 98),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3250 127),(R (R Z7720 u94 94) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4859,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨(R u113 Z2537 113),(R Z7149 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R (R Z7823 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5062 u84 84) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1959,(R (R (R Z6541 u40 40) u98 98) u104 104),Z1959,Z1959⟩,⟨(R Z2777 u22 22),(R Z7287 u116 116),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z914 u84 84),(R (R Z5087 u22 22) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u42 Z2084 42),Z6723,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z2834 127),(R Z7356 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z199 1),Z4186,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u91 Z1274 91),(R (R Z5263 u84 84) u96 96),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨(R u42 Z2258 42),(R Z6880 u122 122),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7642 u94 94) u122 122),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z4628,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1455,(R (R Z5379 u22 22) u86 86),Z1455,Z1455⟩,⟨(R Z2396 u106 106),(R (R Z7046 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3295 127),(R (R (R Z7748 u40 40) u98 98) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z694,(R (R (R Z4937 u22 22) u76 76) u86 86),Z694,Z694⟩,⟨Z1821,(R Z5708 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2610 49),(R Z7177 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3561,(R Z7851 u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,(R Z5144 u96 96),Z984,Z984⟩,⟨(R u42 Z2143 42),(R Z6763 u122 122),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7427 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z244,(R (R (R Z4270 u22 22) u86 86) u96 96),Z244,Z244⟩,⟨Z1303,(R Z5288 u84 84),Z1303,Z1303⟩,⟨Z2318,Z6901,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z7674,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u42 Z478 42),Z4710,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1504,(R (R Z5405 u22 22) u86 86),Z1504,Z1504⟩,⟨(R Z2478 u40 40),(R Z7097 u98 98),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3357,(R (R Z7765 u98 98) u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R Z4975 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z5753,Z1871,Z1871⟩,⟨Z2669,Z7234,Z2669,Z2669⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,Z5191,Z1075,Z1075⟩,⟨Z2189,(R Z6831 u94 94),Z2189,Z2189⟩,⟨(R u42 Z2981 42),(R (R Z7468 u40 40) u104 104),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4308 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u91 Z1370 91),(R (R Z5325 u22 22) u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2347,Z6978,Z2347,Z2347⟩,⟨(R Z3227 u94 94),(R (R Z7702 u94 94) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),(R (R Z4787 u22 22) u86 86),(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨Z1629,Z5531,Z1629,Z1629⟩,⟨(R u113 Z2525 113),(R (R Z7127 u94 94) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3436,(R (R (R Z7802 u40 40) u104 104) u122 122),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z760 15),(R Z5025 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1929,Z5810,Z1929,Z1929⟩,⟨(R u113 Z2738 113),(R (R Z7265 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3716⟩⟩,⟨⟨⟨Z159,(R Z4116 u76 76),Z159,Z159⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5225 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2242,Z6851,Z2242,Z2242⟩,⟨Z3071,(R (R (R Z7590 u40 40) u98 98) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z343 79),Z4510,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1406,(R (R Z5360 u22 22) u86 86),Z1406,Z1406⟩,⟨Z2363,(R (R Z7002 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3260 127),(R (R Z7726 u94 94) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4909 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1789,Z5577,Z1789,Z1789⟩,⟨(R u49 Z2542 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3506,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5069 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6603 u40 40) u104 104),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2782,(R Z7292 u122 122),Z2782,Z2782⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5074 u22 22) u86 86),Z864,Z864⟩,⟨(R Z2002 u40 40),(R (R (R Z6643 u40 40) u104 104) u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2796,(R Z7332 u94 94),Z2796,Z2796⟩⟩,⟨⟨Z165,Z4142,Z165,Z165⟩,⟨Z1235,(R Z5232 u84 84),Z1235,Z1235⟩,⟨Z2247,(R (R Z6864 u40 40) u104 104),Z2247,Z2247⟩,⟨Z3085,(R (R Z7616 u40 40) u104 104),Z3085,Z3085⟩⟩,⟨⟨Z354,(R Z4550 u96 96),Z354,Z354⟩,⟨Z1411,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1411,Z1411⟩,⟨Z2376,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2376,Z2376⟩,⟨(R u63 Z3267 63),(R (R (R Z7734 u40 40) u98 98) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1800,(R Z5659 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2547 49),Z7159,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3521,(R (R (R Z7832 u40 40) u104 104) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z941 u27 27),Z5110,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2125,(R Z6737 u94 94),Z2125,Z2125⟩,⟨(R u127 Z2847 127),(R (R Z7378 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4218 u84 84),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1291,(R Z5271 u84 84),Z1291,Z1291⟩,⟨Z2273,Z6888,Z2273,Z2273⟩,⟨(R u63 Z3127 63),(R (R Z7649 u98 98) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4676,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,(R (R Z5386 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7057 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R (R (R (R Z7753 u40 40) u98 98) u104 104) u122 122),Z3318,Z3318⟩⟩,⟨⟨Z708,(R (R (R Z4943 u22 22) u76 76) u86 86),Z708,Z708⟩,⟨Z1833,(R Z5717 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2636 113),(R Z7187 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z995 u24 24),Z5152,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u42 Z2148 42),Z6777,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u49 Z2920 49),(R Z7444 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4282 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1308,(R Z5307 u84 84),Z1308,Z1308⟩,⟨Z2329,Z6920,Z2329,Z2329⟩,⟨Z3195,(R Z7685 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4726,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1513,(R (R Z5410 u22 22) u86 86),Z1513,Z1513⟩,⟨(R Z2502 u104 104),(R Z7107 u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3380,(R (R Z7777 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5003 u76 76) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1899,Z5775,Z1899,Z1899⟩,⟨Z2700,(R Z7243 u94 94),Z2700,Z2700⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4076 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2218,(R (R Z6836 u94 94) u116 116),Z2218,Z2218⟩,⟨(R u63 Z3023 63),(R (R (R Z7473 u40 40) u104 104) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z299 u86 86),Z4348,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u91 Z1381 91),(R (R Z5334 u22 22) u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2352,(R (R Z6989 u94 94) u116 116),Z2352,Z2352⟩,⟨(R u63 Z3234 63),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z587,(R (R Z4796 u22 22) u86 86),Z587,Z587⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5539 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R Z7133 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R (R Z7816 u116 116) u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z765 15),(R Z5046 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1934,Z5869,Z1934,Z1934⟩,⟨Z2750,(R (R Z7276 u40 40) u104 104),Z2750,Z2750⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z887 u22 22),(R (R Z5079 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2022,(R (R (R Z6652 u40 40) u104 104) u122 122),Z2022,Z2022⟩,⟨(R Z2803 u86 86),(R (R Z7343 u94 94) u98 98),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z189 u76 76),Z4168,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1260,(R Z5249 u84 84),Z1260,Z1260⟩,⟨Z2251,(R (R (R Z6868 u40 40) u104 104) u122 122),Z2251,Z2251⟩,⟨Z3094,(R Z7626 u122 122),Z3094,Z3094⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4584,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1416 u27 27),(R (R (R Z5370 u22 22) u86 86) u96 96),(R Z1416 u27 27),(R Z1416 u27 27)⟩,⟨Z2383,Z7023,Z2383,Z2383⟩,⟨(R u63 Z3271 63),(R (R Z7740 u98 98) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z677,(R (R Z4928 u76 76) u84 84),Z677,Z677⟩,⟨Z1812,Z5668,Z1812,Z1812⟩,⟨(R u49 Z2551 49),(R Z7164 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3536,(R (R Z7841 u116 116) u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R Z5127 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2134 u106 106),Z6746,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2855,(R (R (R Z7382 u40 40) u104 104) u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),(R Z4236 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1295,(R Z5275 u84 84),Z1295,Z1295⟩,⟨(R (R Z2290 u76 76) u106 106),Z6893,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z7660 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4692,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5391 u22 22) u86 86),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7065 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R Z7757 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4948 u22 22) u76 76) u86 86),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1843 u40 40),(R Z5730 u96 96),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2655,(R (R Z7220 u40 40) u104 104),Z2655,Z2655⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1048 u22 22),Z5156,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2152 42),(R (R Z6811 u40 40) u104 104),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u113 Z2952 113),(R Z7448 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z275,(R (R Z4296 u22 22) u86 86),Z275,Z275⟩,⟨Z1328,(R Z5311 u84 84),Z1328,Z1328⟩,⟨Z2339,(R Z6936 u98 98),Z2339,Z2339⟩,⟨Z3199,(R (R Z7691 u94 94) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4740 u76 76) u96 96),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1525 u22 22),(R (R Z5414 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2509 49),Z7114,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z7788 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5009 u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,Z5783,Z1912,Z1912⟩,⟨(R u49 Z2707 49),(R (R (R Z7250 u40 40) u98 98) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4092 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2229,(R (R (R Z6841 u40 40) u98 98) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3050 127),(R (R Z7487 u116 116) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4378 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z5338 u22 22) u86 86),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2356,(R (R (R Z6994 u40 40) u98 98) u104 104),Z2356,Z2356⟩,⟨(R u63 Z3247 63),(R (R (R (R Z7717 u40 40) u94 94) u104 104) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z591,Z4845,Z591,Z591⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5547,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z7138 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1944,(R (R Z6323 u40 40) u104 104),Z1944,Z1944⟩,⟨Z2774,(R Z7284 u116 116),Z2774,Z2774⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3814,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5084 u22 22) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2028 u104 104),Z6715,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z7352 u94 94) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4176,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1267,(R (R Z5259 u84 84) u96 96),Z1267,Z1267⟩,⟨(R u42 Z2255 42),Z6876,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3107,(R Z7637 u94 94),Z3107,Z3107⟩⟩,⟨⟨(R u88 Z393 88),Z4608,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1447,(R (R Z5374 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2390,Z7037,Z2390,Z2390⟩,⟨(R u127 Z3291 127),(R (R Z7745 u98 98) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,(R (R Z4934 u76 76) u84 84),Z690,Z690⟩,⟨Z1817,Z5704,Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z7168,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3557,(R (R Z7847 u116 116) u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,Z5136,Z978,Z978⟩,⟨(R u42 Z2140 42),Z6759,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7395 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4258 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1299,(R Z5282 u84 84),Z1299,Z1299⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6898 u116 116),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z471,Z4700,Z471,Z471⟩,⟨(R Z1499 u95 95),(R (R Z5396 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2475 u40 40),Z7074,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3341,(R (R Z7762 u98 98) u122 122),Z3341,Z3341⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4968 u76 76) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z5750 u96 96),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2665,(R Z7227 u94 94),Z2665,Z2665⟩,Z3620⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z3986 u22 22) u86 86),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1071 u86 86),Z5183,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u42 Z2156 42),Z6825,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u113 Z2958 113),(R (R Z7452 u98 98) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z286,(R (R Z4303 u22 22) u86 86),Z286,Z286⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5321 u22 22) u86 86),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2343,(R Z6972 u98 98),Z2343,Z2343⟩,⟨Z3217,(R (R (R Z7696 u94 94) u98 98) u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z551 79),(R Z4757 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5522,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2516 49),(R Z7122 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3420,(R (R Z7799 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5017 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1922,Z5806,Z1922,Z1922⟩,⟨(R u113 Z2731 113),(R Z7255 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩⟩,⟨⟨⟨Z141,(R Z4106 u76 76),Z141,Z141⟩,⟨(R Z1181 u95 95),(R (R (R Z5206 u22 22) u84 84) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2238,(R Z6846 u98 98),Z2238,Z2238⟩,⟨(R u127 Z3061 127),(R Z7584 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4480,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R Z5354 u22 22) u86 86),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u42 Z2360 42),(R (R Z6998 u98 98) u116 116),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3253 127),(R (R Z7722 u94 94) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4900,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z5554,Z1765,Z1765⟩,⟨(R u113 Z2538 113),Z7150,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5063 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1960,(R (R (R Z6543 u40 40) u98 98) u104 104),Z1960,Z1960⟩,⟨(R Z2778 u22 22),(R Z7289 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u86 86),Z5103,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u42 Z2087 42),(R (R Z6724 u40 40) u104 104),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u127 Z2837 127),(R (R Z7359 u98 98) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4188,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1286,(R (R Z5264 u84 84) u96 96),Z1286,Z1286⟩,⟨Z2259,(R Z6881 u116 116),Z2259,Z2259⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R (R Z7645 u40 40) u98 98) u104 104),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z426 1),Z4632,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1456,(R (R Z5380 u22 22) u86 86),Z1456,Z1456⟩,⟨(R Z2397 u106 106),Z7047,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3296 127),(R (R (R Z7749 u40 40) u98 98) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z695,(R (R (R Z4938 u22 22) u76 76) u86 86),Z695,Z695⟩,⟨Z1822,(R Z5713 u96 96),Z1822,Z1822⟩,⟨(R u113 Z2632 113),(R (R Z7181 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3585,(R (R Z7852 u116 116) u122 122),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z985,(R Z5145 u96 96),Z985,Z985⟩,⟨(R u42 Z2144 42),(R Z6768 u94 94),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u88 Z2889 88),(R (R Z7434 u94 94) u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z247,(R (R (R Z4272 u22 22) u86 86) u96 96),Z247,Z247⟩,⟨Z1304,(R Z5299 u84 84),Z1304,Z1304⟩,⟨Z2319,Z6905,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z7677 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z480,Z4712,Z480,Z480⟩,⟨Z1506,(R (R Z5406 u22 22) u86 86),Z1506,Z1506⟩,⟨(R Z2479 u40 40),Z7099,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3359,(R (R Z7766 u98 98) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R Z4976 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,Z5757,Z1873,Z1873⟩,⟨Z2670,(R Z7235 u116 116),Z2670,Z2670⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4040,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,Z5192,Z1129,Z1129⟩,⟨Z2211,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2211,Z2211⟩,⟨(R u42 Z2984 42),(R (R Z7469 u40 40) u104 104),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z295,(R (R Z4310 u22 22) u86 86),Z295,Z295⟩,⟨(R u91 Z1371 91),(R (R Z5328 u22 22) u86 86),(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨Z2348,(R Z6979 u116 116),Z2348,Z2348⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R (R Z7705 u40 40) u94 94) u104 104),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z567,(R (R (R Z4788 u22 22) u86 86) u96 96),Z567,Z567⟩,⟨(R Z1630 u24 24),(R Z5532 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),(R Z7129 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,Z7804,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z761 15),(R Z5027 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1930,Z5812,Z1930,Z1930⟩,⟨(R u113 Z2739 113),(R (R Z7272 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3718⟩⟩,⟨⟨⟨Z160,(R Z4120 u76 76),Z160,Z160⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5226 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u42 Z2243 42),(R Z6855 u122 122),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3073,(R Z7592 u98 98),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),Z4512,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1407,(R (R Z5361 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2364,(R (R Z7009 u40 40) u104 104),Z2364,Z2364⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7727 u94 94) u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4910 u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1796,Z5580,Z1796,Z1796⟩,⟨(R u49 Z2543 49),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3510,(R (R Z7828 u40 40) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5070 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z6631 u40 40) u104 104),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2787,(R Z7296 u94 94),Z2787,Z2787⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z879,(R (R Z5076 u22 22) u86 86),Z879,Z879⟩,⟨Z2003,(R (R Z6647 u40 40) u104 104),Z2003,Z2003⟩,⟨Z2800,(R (R Z7336 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z174,(R Z4146 u96 96),Z174,Z174⟩,⟨(R Z1256 u27 27),(R Z5234 u84 84),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2248,(R (R Z6865 u40 40) u104 104),Z2248,Z2248⟩,⟨Z3086,(R (R (R Z7617 u40 40) u104 104) u122 122),Z3086,Z3086⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4568,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1412,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1412,Z1412⟩,⟨Z2377,(R (R Z7020 u40 40) u104 104),Z2377,Z2377⟩,⟨(R u63 Z3268 63),(R Z7736 u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4923 u76 76) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1801,(R Z5660 u96 96),Z1801,Z1801⟩,⟨(R u49 Z2548 49),(R Z7160 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3522,(R Z7836 u122 122),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z960 91),Z5111,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R Z2130 u106 106),(R Z6738 u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2849 127),(R (R Z7379 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4222 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1292,(R Z5272 u84 84),Z1292,Z1292⟩,⟨Z2274,Z6889,Z2274,Z2274⟩,⟨(R u63 Z3128 63),(R (R Z7651 u98 98) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4680,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,(R (R Z5387 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7058 u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,(R Z7754 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z710,(R (R (R Z4944 u22 22) u76 76) u86 86),Z710,Z710⟩,⟨Z1834,(R Z5721 u96 96),Z1834,Z1834⟩,⟨(R Z2645 u116 116),(R Z7191 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z5153,Z1023,Z1023⟩,⟨(R u42 Z2149 42),(R Z6782 u94 94),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u49 Z2921 49),(R Z7445 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4284 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1316,(R Z5308 u84 84),Z1316,Z1316⟩,⟨Z2330,(R Z6922 u98 98),Z2330,Z2330⟩,⟨Z3196,(R (R Z7688 u94 94) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4728,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1516,(R (R Z5411 u22 22) u86 86),Z1516,Z1516⟩,⟨Z2503,(R Z7108 u98 98),Z2503,Z2503⟩,⟨Z3392,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5004 u76 76) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1900,Z5777,Z1900,Z1900⟩,⟨(R u49 Z2701 49),(R Z7244 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4084 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1156 88),(R (R (R Z5198 u22 22) u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2219,(R (R Z6838 u94 94) u122 122),Z2219,Z2219⟩,⟨(R u63 Z3024 63),(R Z7478 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨(R u91 Z1382 91),(R (R Z5335 u22 22) u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u42 Z2353 42),(R (R Z6991 u94 94) u122 122),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3237 63),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z588,(R (R Z4797 u22 22) u86 86),Z588,Z588⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5542,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z7134 u98 98) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R Z7817 u122 122),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z766 15),(R Z5051 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1941,(R (R Z6075 u40 40) u104 104),Z1941,Z1941⟩,⟨Z2753,(R (R (R Z7277 u40 40) u104 104) u122 122),Z2753,Z2753⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z888,(R (R Z5080 u22 22) u86 86),Z888,Z888⟩,⟨(R Z2024 u104 104),(R Z6709 u122 122),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2804 u86 86),(R (R (R Z7346 u40 40) u94 94) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z190 u84 84),Z4170,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u91 Z1262 91),(R Z5254 u84 84),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨Z2252,Z6870,Z2252,Z2252⟩,⟨Z3095,(R Z7629 u122 122),Z3095,Z3095⟩⟩,⟨⟨(R u88 Z382 88),Z4592,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1418 u27 27),(R (R (R Z5371 u22 22) u86 86) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2384,(R Z7026 u122 122),Z2384,Z2384⟩,⟨(R u63 Z3272 63),(R (R (R Z7741 u40 40) u98 98) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z681,(R (R Z4929 u76 76) u84 84),Z681,Z681⟩,⟨Z1813,Z5671,Z1813,Z1813⟩,⟨(R u113 Z2574 113),Z7165,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3539,(R Z7842 u122 122),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z972,Z5129,Z972,Z972⟩,⟨Z2135,(R Z6747 u122 122),Z2135,Z2135⟩,⟨Z2859,(R Z7387 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),(R Z4242 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1296,(R Z5276 u84 84),Z1296,Z1296⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z6894 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z7667 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4694,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5393 u22 22) u86 86),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7067 u122 122),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R (R Z7758 u98 98) u122 122),Z3327,Z3327⟩⟩,⟨⟨Z719,(R (R (R Z4949 u22 22) u76 76) u86 86),Z719,Z719⟩,⟨Z1853,(R Z5741 u96 96),Z1853,Z1853⟩,⟨Z2656,Z7222,Z2656,Z2656⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,Z5160,Z1063,Z1063⟩,⟨(R u42 Z2153 42),(R Z6818 u94 94),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u113 Z2953 113),(R Z7449 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z277,(R (R Z4298 u22 22) u86 86),Z277,Z277⟩,⟨(R Z1335 u94 94),(R Z5312 u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2340,(R (R Z6939 u40 40) u104 104),Z2340,Z2340⟩,⟨Z3200,(R (R Z7692 u94 94) u98 98),Z3200,Z3200⟩⟩,⟨⟨Z512,(R Z4742 u76 76),Z512,Z512⟩,⟨(R Z1526 u22 22),(R (R Z5415 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2510 49),(R Z7117 u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R (R Z7795 u116 116) u122 122),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5010 u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1918,Z5784,Z1918,Z1918⟩,⟨(R u49 Z2713 49),(R Z7251 u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4098 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2235,(R Z6842 u98 98),Z2235,Z2235⟩,⟨(R u127 (R u91 Z3051 91) 127),(R Z7488 u122 122),(R u127 (R u91 Z3051 91) 127),(R u127 (R u91 Z3051 91) 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4410,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z5339 u22 22) u86 86),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2357,(R Z6995 u98 98),Z2357,Z2357⟩,⟨(R u127 Z3248 127),(R Z7718 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R Z4850 u96 96),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5548,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,(R (R Z7821 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z788 79),(R Z5059 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1945 u40 40),(R (R Z6423 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2775 u22 22),Z7285,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5085 u22 22) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z2029,(R Z6720 u94 94),Z2029,Z2029⟩,⟨(R u63 Z2815 63),(R Z7354 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z4178,Z194,Z194⟩,⟨Z1268,(R (R Z5260 u84 84) u96 96),Z1268,Z1268⟩,⟨(R u42 Z2256 42),(R Z6877 u122 122),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3116,(R Z7639 u94 94),Z3116,Z3116⟩⟩,⟨⟨(R u88 Z396 88),Z4612,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1452,(R (R Z5376 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2394,(R Z7042 u94 94),Z2394,Z2394⟩,⟨(R u127 Z3292 127),(R Z7746 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,(R (R Z4935 u76 76) u84 84),Z691,Z691⟩,⟨Z1818,Z5706,Z1818,Z1818⟩,⟨(R u49 Z2598 49),(R Z7169 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3559,(R Z7848 u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,Z5137,Z979,Z979⟩,⟨(R u42 Z2141 42),Z6760,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7397 u122 122),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4266 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1301,(R Z5283 u84 84),Z1301,Z1301⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7671 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4706,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1501,(R (R Z5403 u22 22) u86 86),Z1501,Z1501⟩,⟨(R Z2476 u40 40),(R (R Z7075 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3351,(R (R Z7763 u98 98) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z723 u94 94),(R Z4969 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5751 u96 96),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2666,(R (R Z7231 u40 40) u104 104),Z2666,Z2666⟩,Z3632⟩⟩,⟨⟨⟨Z88,Z4028,Z88,Z88⟩,⟨(R Z1072 u86 86),Z5189,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u42 Z2157 42),(R (R Z6829 u94 94) u98 98),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z2961 u122 122),(R (R Z7454 u40 40) u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z288,(R (R Z4304 u22 22) u86 86),Z288,Z288⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z5323 u22 22) u86 86),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2344,(R (R Z6975 u40 40) u104 104),Z2344,Z2344⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R (R Z7698 u40 40) u94 94) u104 104),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨(R Z1627 u24 24),Z5528,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),(R Z7123 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3432,Z3432⟩⟩,⟨⟨Z758,(R Z5019 u76 76),Z758,Z758⟩,⟨Z1923,Z5807,Z1923,Z1923⟩,⟨(R u113 Z2732 113),(R (R Z7256 u98 98) u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3708⟩⟩,⟨⟨⟨Z146,(R Z4108 u76 76),Z146,Z146⟩,⟨(R u88 Z1218 88),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2240,(R (R Z6847 u98 98) u122 122),Z2240,Z2240⟩,⟨(R u127 (R u91 Z3062 91) 127),(R (R Z7587 u94 94) u122 122),(R u127 (R u91 Z3062 91) 127),(R u127 (R u91 Z3062 91) 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4500,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R (R Z5355 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u42 Z2361 42),(R Z6999 u98 98),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3254 127),(R Z7723 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4904 u76 76) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1770,Z5555,Z1770,Z1770⟩,⟨(R u113 Z2540 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R (R Z7825 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5064 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1970,(R (R (R Z6544 u40 40) u98 98) u104 104),Z1970,Z1970⟩,⟨(R Z2779 u22 22),(R Z7290 u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z5104 u96 96),Z917,Z917⟩,⟨(R u42 Z2089 42),Z6726,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z2840 127),(R Z7360 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,(R (R Z5265 u84 84) u96 96),Z1288,Z1288⟩,⟨Z2260,(R (R Z6882 u116 116) u122 122),Z2260,Z2260⟩,⟨(R Z3122 u116 116),(R Z7646 u98 98),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4636,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1464,(R (R Z5381 u22 22) u86 86),Z1464,Z1464⟩,⟨(R Z2399 u106 106),Z7048,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3298 127),(R (R (R Z7750 u40 40) u98 98) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z702,(R (R (R Z4940 u22 22) u76 76) u86 86),Z702,Z702⟩,⟨Z1826,(R Z5714 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2633 113),Z7183,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,(R Z5146 u96 96),Z986,Z986⟩,⟨(R u42 Z2145 42),(R (R Z6772 u40 40) u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u88 Z2900 88),(R Z7436 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z262,(R (R Z4274 u22 22) u86 86),Z262,Z262⟩,⟨Z1305,(R Z5301 u84 84),Z1305,Z1305⟩,⟨Z2326,(R Z6907 u98 98),Z2326,Z2326⟩,⟨Z3175,(R Z7679 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z491,Z4716,Z491,Z491⟩,⟨Z1507,(R (R Z5407 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2492,(R (R Z7100 u40 40) u104 104),Z2492,Z2492⟩,⟨Z3372,(R (R (R Z7767 u98 98) u116 116) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4991 u76 76) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1893,Z5758,Z1893,Z1893⟩,⟨Z2671,Z7236,Z2671,Z2671⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4052 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1141,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1141,Z1141⟩,⟨Z2212,(R Z6833 u94 94),Z2212,Z2212⟩,⟨Z2987,(R (R Z7470 u40 40) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4311 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u91 Z1375 91),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u42 Z2349 42),(R Z6981 u122 122),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z7706 u94 94),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z576,(R (R Z4789 u22 22) u86 86),Z576,Z576⟩,⟨(R Z1631 u24 24),(R Z5533 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),(R (R (R Z7130 u40 40) u98 98) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R Z7807 u122 122),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),(R Z5034 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1931,Z5813,Z1931,Z1931⟩,⟨(R u113 Z2743 113),(R (R Z7273 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3719⟩⟩,⟨⟨⟨Z161,(R Z4124 u84 84),Z161,Z161⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5229 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u42 Z2244 42),(R (R Z6856 u40 40) u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3075,(R Z7595 u98 98),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z346 79),(R Z4534 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1408,(R (R Z5362 u22 22) u86 86),Z1408,Z1408⟩,⟨(R u42 Z2365 42),(R (R Z7016 u40 40) u104 104),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3264,(R (R Z7729 u94 94) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),(R Z4911 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1797,Z5583,Z1797,Z1797⟩,⟨(R u49 Z2544 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3512,(R (R (R Z7829 u40 40) u104 104) u122 122),Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5071 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1974 u104 104),(R (R Z6632 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2790,(R Z7297 u98 98),Z2790,Z2790⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u22 22),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2015,(R (R (R Z6649 u40 40) u104 104) u122 122),Z2015,Z2015⟩,⟨(R Z2801 u86 86),Z7338,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z180,Z4156,Z180,Z180⟩,⟨(R Z1257 u27 27),(R (R Z5247 u84 84) u96 96),(R Z1257 u27 27),(R Z1257 u27 27)⟩,⟨Z2249,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2249,Z2249⟩,⟨Z3087,(R Z7624 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4576,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1413,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1413,Z1413⟩,⟨Z2378,(R (R (R Z7021 u40 40) u104 104) u122 122),Z2378,Z2378⟩,⟨(R u63 Z3269 63),(R (R Z7738 u98 98) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R (R (R Z4926 u76 76) u84 84) u96 96),Z669,Z669⟩,⟨Z1808,(R Z5661 u96 96),Z1808,Z1808⟩,⟨(R u49 Z2549 49),(R Z7162 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z7837 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),Z5112,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2131 u106 106),(R (R Z6741 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z2850 127),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4232 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1293,(R Z5273 u84 84),Z1293,Z1293⟩,⟨Z2276,(R Z6890 u94 94),Z2276,Z2276⟩,⟨(R u63 Z3137 63),(R (R Z7653 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4684,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1492,(R (R Z5388 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7061 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7755 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z712,(R (R (R Z4946 u22 22) u76 76) u86 86),Z712,Z712⟩,⟨Z1838,(R Z5723 u96 96),Z1838,Z1838⟩,⟨Z2652,(R (R Z7195 u40 40) u104 104),Z2652,Z2652⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1045 u22 22),Z5154,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2150 42),(R Z6783 u98 98),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u49 Z2930 49),(R (R (R Z7446 u40 40) u98 98) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4290 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1317,(R Z5309 u84 84),Z1317,Z1317⟩,⟨Z2331,(R (R Z6925 u40 40) u104 104),Z2331,Z2331⟩,⟨Z3197,(R (R Z7689 u94 94) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4733 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1519,(R (R Z5412 u22 22) u86 86),Z1519,Z1519⟩,⟨(R Z2504 u104 104),(R (R Z7111 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3394,(R (R Z7780 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5006 u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1901,Z5779,Z1901,Z1901⟩,⟨(R u49 Z2705 49),(R (R Z7245 u94 94) u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4086 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2223,(R Z6839 u98 98),Z2223,Z2223⟩,⟨(R u127 Z3045 127),(R Z7480 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4356,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u91 Z1383 91),(R (R Z5336 u22 22) u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u42 Z2354 42),(R Z6992 u98 98),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3238 63),(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z589,(R (R Z4798 u22 22) u86 86),Z589,Z589⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5545,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R Z7135 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R (R Z7818 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z767 15),(R Z5052 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R (R Z6143 u40 40) u104 104),Z1942,Z1942⟩,⟨Z2756,Z7279,Z2756,Z2756⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3810,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z889 u22 22),(R (R Z5082 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2025 u104 104),Z6713,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2805 u86 86),(R Z7348 u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4172,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u91 Z1264 91),(R Z5257 u84 84),(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨(R u42 Z2253 42),(R Z6873 u122 122),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3096,(R (R Z7633 u94 94) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u88 Z385 88),Z4600,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u91 Z1424 91),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,(R Z7028 u116 116),Z2388,Z2388⟩,⟨(R u63 Z3273 63),(R Z7742 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,(R (R Z4931 u76 76) u84 84),Z688,Z688⟩,⟨Z1814,Z5676,Z1814,Z1814⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R Z7166 u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,⟨Z3542,(R Z7845 u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,Z5134,Z973,Z973⟩,⟨(R u42 Z2138 42),(R Z6753 u94 94),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z2860,(R Z7389 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z232 65),(R Z4250 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1297,(R Z5280 u84 84),Z1297,Z1297⟩,⟨(R (R Z2292 u76 76) u106 106),Z6895,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z7668 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,Z4696,Z455,Z455⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5394 u22 22) u86 86),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7069,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,(R Z7759 u98 98),Z3328,Z3328⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4950 u22 22) u76 76) u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5742 u96 96),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2658,Z7223,Z2658,Z2658⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1065,Z5161,Z1065,Z1065⟩,⟨(R u42 Z2154 42),(R (R Z6822 u40 40) u104 104),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u113 Z2955 113),(R (R Z7450 u98 98) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z282,(R (R Z4300 u22 22) u86 86),Z282,Z282⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R (R Z5316 u22 22) u86 86) u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2341,(R (R Z6964 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3201,(R (R Z7693 u94 94) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z519 15),(R Z4747 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5416 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z7118 u94 94) u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R (R Z7797 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),(R Z5012 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1919,Z5785,Z1919,Z1919⟩,⟨(R u49 Z2719 49),(R Z7253 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4100 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1167,Z1167⟩,⟨Z2236,(R Z6843 u98 98),Z2236,Z2236⟩,⟨(R u127 Z3056 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4412,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R (R Z5352 u22 22) u86 86) u96 96),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2358,(R Z6996 u98 98),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7719 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4855 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u42 Z1723 42),Z5550,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2536 113),Z7148,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R (R (R Z7822 u40 40) u104 104) u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z793 79),(R Z5061 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1958,(R (R (R Z6507 u40 40) u94 94) u104 104),Z1958,Z1958⟩,⟨(R Z2776 u22 22),(R Z7286 u122 122),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5086 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2083,(R Z6721 u98 98),Z2083,Z2083⟩,⟨(R u63 Z2826 63),(R (R (R Z7355 u40 40) u98 98) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z195 1),Z4180,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1273 91),(R (R Z5262 u84 84) u96 96),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R u42 Z2257 42),(R Z6878 u116 116),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7640 u94 94) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z401 u104 104),Z4620,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1454,(R (R Z5378 u22 22) u86 86),Z1454,Z1454⟩,⟨(R Z2395 u106 106),(R Z7043 u98 98),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3293 127),(R (R Z7747 u98 98) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z693,(R (R Z4936 u76 76) u84 84),Z693,Z693⟩,⟨Z1820,Z5707,Z1820,Z1820⟩,⟨(R u49 Z2607 49),(R (R Z7171 u116 116) u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3560,(R (R Z7850 u116 116) u122 122),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5139 u96 96),Z980,Z980⟩,⟨(R u42 Z2142 42),Z6762,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7423 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4268 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1302,(R Z5284 u84 84),Z1302,Z1302⟩,⟨Z2316,(R Z6900 u122 122),Z2316,Z2316⟩,⟨(R u127 Z3164 127),(R (R (R Z7672 u40 40) u104 104) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u42 Z475 42),Z4708,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1503,(R (R Z5404 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2477,(R Z7079 u116 116),Z2477,Z2477⟩,⟨Z3352,(R Z7764 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z726 15),(R Z4970 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R Z5752 u96 96),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨Z2667,Z7233,Z2667,Z2667⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1074 u86 86),Z5190,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u42 Z2159 42),(R Z6830 u94 94),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u42 Z2977 42),(R (R Z7461 u40 40) u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z291,(R (R Z4306 u22 22) u86 86),Z291,Z291⟩,⟨(R u91 Z1369 91),(R (R Z5324 u22 22) u86 86),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2345,Z6976,Z2345,Z2345⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z7700 u94 94),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4775 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1628 u24 24),Z5529,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),(R (R Z7125 u94 94) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R Z7801 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),(R Z5023 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨(R u113 Z2733 113),(R (R Z7258 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3710⟩⟩,⟨⟨⟨Z158,(R Z4112 u76 76),Z158,Z158⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5224 u84 84) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2241,(R (R Z6849 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 (R u91 Z3063 91) 127),(R Z7589 u98 98),(R u127 (R u91 Z3063 91) 127),(R u127 (R u91 Z3063 91) 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4504,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1405,(R (R Z5359 u22 22) u86 86),Z1405,Z1405⟩,⟨Z2362,(R (R Z7000 u98 98) u122 122),Z2362,Z2362⟩,⟨(R u127 Z3257 127),(R (R Z7724 u94 94) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1788,Z5558,Z1788,Z1788⟩,⟨Z2541,(R (R Z7153 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3500,(R (R (R Z7826 u40 40) u104 104) u122 122),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5068 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z6575 u40 40) u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2781,(R (R Z7291 u116 116) u122 122),Z2781,Z2781⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z939 u27 27),Z5105,(R Z939 u27 27),(R Z939 u27 27)⟩,⟨Z2099,(R Z6728 u116 116),Z2099,Z2099⟩,⟨(R u127 Z2841 127),(R (R Z7361 u98 98) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1289,(R (R Z5267 u84 84) u96 96),Z1289,Z1289⟩,⟨Z2261,(R Z6883 u122 122),Z2261,Z2261⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7647 u98 98),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4640,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R (R Z5382 u22 22) u86 86),Z1470,Z1470⟩,⟨(R Z2400 u106 106),(R Z7050 u116 116),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R Z3316 u96 96),(R (R (R (R Z7751 u40 40) u98 98) u104 104) u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z704,(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),Z704,Z704⟩,⟨Z1828,(R Z5715 u96 96),Z1828,Z1828⟩,⟨(R u113 Z2634 113),Z7184,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R Z5147 u96 96),Z990,Z990⟩,⟨(R u42 Z2146 42),Z6774,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R (R Z7437 u40 40) u94 94) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4276 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1306,(R Z5302 u84 84),Z1306,Z1306⟩,⟨Z2327,(R (R Z6910 u40 40) u104 104),Z2327,Z2327⟩,⟨Z3177,(R Z7682 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z502,Z4720,Z502,Z502⟩,⟨Z1510,(R (R Z5408 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2493,Z7102,Z2493,Z2493⟩,⟨Z3375,(R (R Z7768 u98 98) u122 122),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z733 15),(R Z4992 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,⟨Z2672,(R (R Z7238 u94 94) u98 98),Z2672,Z2672⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1142,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1142,Z1142⟩,⟨Z2214,(R Z6834 u94 94),Z2214,Z2214⟩,⟨Z3018,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4312 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u91 Z1376 91),(R (R Z5330 u22 22) u86 86),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2350,(R (R Z6982 u94 94) u98 98),Z2350,Z2350⟩,⟨(R u63 Z3232 63),(R (R Z7711 u94 94) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z579,(R (R Z4790 u22 22) u86 86),Z579,Z579⟩,⟨Z1659,(R Z5537 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R Z7131 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R Z7811 u122 122),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z763 15),(R Z5043 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1932,Z5814,Z1932,Z1932⟩,⟨(R u113 Z2744 113),(R (R Z7274 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3722⟩⟩,⟨⟨⟨Z162,(R (R Z4126 u22 22) u86 86),Z162,Z162⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5230 u84 84),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u42 Z2245 42),Z6861,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3079,(R (R Z7613 u40 40) u104 104),Z3079,Z3079⟩⟩,⟨⟨Z349,(R Z4538 u96 96),Z349,Z349⟩,⟨Z1409,(R (R (R Z5363 u22 22) u86 86) u96 96),Z1409,Z1409⟩,⟨(R u42 Z2366 42),(R (R Z7017 u40 40) u104 104),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3265 63),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4917 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1798,(R Z5653 u96 96),Z1798,Z1798⟩,⟨(R u49 Z2545 49),(R (R (R Z7157 u40 40) u104 104) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3514,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3514,Z3514⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z6635 u40 40) u104 104),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2791,(R (R Z7300 u40 40) u104 104),Z2791,Z2791⟩,Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33692 ok33692)
