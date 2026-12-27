import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 882798992701292586) (lf 57349)) (node (lf 221199) (lf 1008913531129298998) (lf 221199) (lf 221199)) (node (lf 1053955576127045770) (lf 14630469676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355080093924) (lf 9002749773083725561864) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9740061023700435124228) (lf 3408215) (lf 1044938474623041596) (lf 9740061023700435124228)) (node (lf 8486322024707295297670) (lf 927820693310341136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123159329751184) (lf 131956025983066) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577896691) (lf 6125057699778824273932) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907356971112272592904) (lf 3473791) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 2007205) (lf 9298140881439586730008) (lf 2007205) (lf 2007205)) (node (lf 136353804877976) (lf 105013293449236) (lf 136353804877976) (lf 136353804877976)) (node (lf 8389615731) (lf 93468420816916) (lf 8389615731) (lf 8389615731))) (node (node (lf 7896026202252887867526) (lf 927848736091652124) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1135012671898730652) (lf 138546786959400) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 107764958199876) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 846766896073637924) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1204363) (lf 3326259) (lf 127555966140476) (lf 1204363)) (node (lf 2214830097) (lf 1008911880586788928) (lf 2214830097) (lf 2214830097)) (node (lf 7315628113) (lf 131953073193006) (lf 7315628113) (lf 7315628113)) (node (lf 8389501035) (lf 111059801817096) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033517067) (lf 3408225) (lf 107759388033092) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 117657408552976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361361107) (lf 9298167936022699835476) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250566740) (lf 107761535320076) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 936836693155233928) (lf 107212047745040) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 2039991) (lf 1080949679992406044) (lf 2039991) (lf 2039991)) (node (lf 9224371956382669815962) (lf 12819152934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 846758099980615700) (lf 2072701) (lf 2072701))) (node (node (lf 1319065) (lf 119857706909736) (lf 1319065) (lf 1319065)) (node (lf 12953559201) (lf 12885426216) (lf 12953559201) (lf 12953559201)) (node (lf 7047258181) (lf 114355585384528) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1044925280483508260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 114362765934666) (lf 10000343173)) (node (lf 15100813457) (lf 1080977173353726030) (lf 15100813457) (lf 15100813457)) (node (lf 43435743043599) (lf 131953878499386) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 882780299929878536) (lf 16175194319) (lf 16175194319))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 9003056054142271029322) (lf 80999653353768227677749252)) (node (lf 11142328850567594852366) (lf 9297861658262689251352) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 891817738707189768) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 8560172032700990390284) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 1080953530431176720) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393243) (lf 8855301932278463594524) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369941) (lf 14966931530) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975676) (lf 81371108966420) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698373275) (lf 1335340) (lf 14698373275) (lf 14698373275)) (node (lf 116561454579844) (lf 963886874261880872) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449944167) (lf 6051162634893771505672) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 11140825126) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 16375513180) (lf 10134560903)) (node (lf 88255274378863047984037892) (lf 1080987066810892384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1712209) (lf 9298276011418640646208) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 9002956938666584981512) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5301723143) (lf 3424633) (lf 1099005860212736104) (lf 5301723143)) (node (lf 12282388627) (lf 1080947480969183256) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 122604942622732) (lf 14430134423) (lf 14430134423)) (node (lf 1693423836756623476) (lf 8560235083095773691916) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 7822122132367603810436) (lf 954870333587488792) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738221912093) (lf 9150593952646429409308) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450695200) (lf 105015306584114) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 107763145932836) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 927848737299611694) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 963883583311200390) (lf 12214255660) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 6936642379230459625480) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 91266713616422) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3391789) (lf 103366038880306) (lf 155659)) (node (lf 1319063) (lf 13087752250) (lf 1319063) (lf 1319063)) (node (lf 6241787979) (lf 16912449580) (lf 6241787979) (lf 6241787979)) (node (lf 7449976939) (lf 747672311108517896) (lf 7449976939) (lf 7449976939))) (node (node (lf 684626317392527492) (lf 3539287) (lf 1098981670956924988) (lf 684626317392527492)) (node (lf 57727112224777) (lf 1116971880478474256) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 7674584201973245181964) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512712200) (lf 13086556195) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1499191) (lf 9150666008041444212760) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 882795693293994020) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 107762072190996) (lf 8255332411) (lf 8255332411))) (node (node (lf 1261025489527685140) (lf 1008913529384468508) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 516151) (lf 837769590141796392) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 945864779774967878) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 882795693092667428) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 111063828348996) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 14362894422) (lf 4362346521) (lf 4362346521)) (node (lf 6241689613) (lf 123157516910646) (lf 6241689613) (lf 6241689613)) (node (lf 7584194605) (lf 9127690248) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 3514795) (lf 1098986069003436100) (lf 13624254603)) (node (lf 33538124898317) (lf 136349106503696) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206032956583854226) (lf 9298276037806919712880) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16980549875) (lf 115458116829196) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 837759150552727568) (lf 3422724115) (lf 3422724115)) (node (lf 16711688345) (lf 954848888547016732) (lf 16711688345) (lf 16711688345)) (node (lf 53332555816989) (lf 91266713640998) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889558077) (lf 891794096254402580) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6107144219) (lf 123158389325864) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 1116998268757737512) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 115455097012306) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 9003056033251550101540) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 13556875338) (lf 11074117765)) (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 114912858300615) (lf 9298239979323086733370) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 891787499184635912) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 3285391) (lf 945870278205522000) (lf 702640716170477700)) (node (lf 131403384971407) (lf 837753097467265048) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416773) (lf 105012488011784) (lf 16443416773) (lf 16443416773)) (node (lf 7986667575) (lf 7674755338759085572108) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 878287699444989976) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 119857237147676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 105181121531399715726983196) (lf 14094426194) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 140754468896956) (lf 6272640672762163413028) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 33537051025429) (lf 117658683621420) (lf 33537051025429) (lf 33537051025429)) (node (lf 1630279) (lf 1135023662652096552) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 6936606350433440595976) (lf 7449927719) (lf 7449927719)) (node (lf 3195157) (lf 8560136018197622521894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3490125) (lf 7748569357542543196210) (lf 13355835527)) (node (lf 1368103) (lf 1117024662070427760) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 123159127523406) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124957392) (lf 1044909887589253128) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11745239183) (lf 3187075) (lf 11745239183) (lf 11745239183)) (node (lf 1466533) (lf 8855274908481676066840) (lf 1466533) (lf 1466533)) (node (lf 15101255893) (lf 12819005460) (lf 15101255893) (lf 15101255893)) (node (lf 16712130805) (lf 1098955282677727244) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691175955) (lf 1135014318682636312) (lf 3691175955) (lf 3691175955)) (node (lf 11658900734477227884572) (lf 95660598984744) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15101206689) (lf 103360469106748) (lf 15101206689) (lf 15101206689)) (node (lf 2023663) (lf 115459727441956) (lf 2023663) (lf 2023663))) (node (node (lf 103914654638221) (lf 1008913530592428078) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663051) (lf 12482723884) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 7674512142180183867400) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 97867943788586) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3440943) (lf 11946131506) (lf 1138821)) (node (lf 1269903) (lf 963877535123947578) (lf 1269903) (lf 1269903)) (node (lf 7315480645) (lf 1135023662652096556) (lf 7315480645) (lf 7315480645)) (node (lf 7181262891) (lf 7453250292487068925960) (lf 7181262891) (lf 7181262891))) (node (node (lf 83572548509830) (lf 3490139) (lf 7674755369545411149892) (lf 83572548509830)) (node (lf 58827026571307) (lf 1008885487811002384) (lf 58827026571307) (lf 58827026571307)) (node (lf 63227757748243) (lf 138555109113976) (lf 63227757748243) (lf 63227757748243)) (node (lf 2007157) (lf 9002749775282748817420) (lf 2007157) (lf 2007157))) (node (node (lf 88520417976457) (lf 119857706909763) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282388631) (lf 819740897712603164) (lf 12282388631) (lf 12282388631)) (node (lf 138003407855819) (lf 945846088077295652) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 115458653700116) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893321) (lf 107214061027368) (lf 10268893321) (lf 10268893321)) (node (lf 1564855) (lf 981884780365135912) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1098987173548294214) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 7453376408669798318116) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 127556503011396) (lf 2483101701)) (node (lf 6510092321) (lf 16644595832) (lf 6510092321) (lf 6510092321)) (node (lf 12249124497688330010636) (lf 8855446061760190873654) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7584211023) (lf 7231970428395444469768) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3228003) (lf 936859779342139466) (lf 13624369291)) (node (lf 59927477723173) (lf 9150666003643397701648) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045651) (lf 666607515869544456) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114405) (lf 134149814779916) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 927831143100301328) (lf 10134659219) (lf 10134659219)) (node (lf 67624059232307) (lf 1134992876326191132) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241869853) (lf 1098983323848310826) (lf 6241869853) (lf 6241869853)) (node (lf 68726792364093) (lf 909808495837659156) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 136347495456808) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 14362001448) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 127556167467100) (lf 16443580645) (lf 16443580645)) (node (lf 3457287) (lf 8560054953404329705510) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1105927) (lf 3178821) (lf 127557308317776) (lf 1105927)) (node (lf 1351843) (lf 981902379597906006) (lf 1351843) (lf 1351843)) (node (lf 114912858267791) (lf 119859653066816) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 909801898767892488) (lf 1974385) (lf 1974385))) (node (node (lf 85771571798148) (lf 3506545) (lf 1098992666073071696) (lf 85771571798148)) (node (lf 1071961176664260750) (lf 981868287690604568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098995421161226388) (lf 74774039224328) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 909804097791148044) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046450943836164) (lf 89620398571544) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227823600260169882) (lf 138548935098396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 1826908) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 747687704271306788) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 131954482479148) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736546106338197510) (lf 1135026961187029032) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 630578720796672008) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 7748542329347709157414) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 882808888305942588) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 7084234350616960499728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510223377) (lf 119860995244116) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 3416479) (lf 11745222791) (lf 11745222791)) (node (lf 12685041813) (lf 116558433779736) (lf 12685041813) (lf 12685041813)) (node (lf 15101255833) (lf 882786897200971796) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 90169885884436) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893319) (lf 107212853051420) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472891) (lf 360488) (lf 139101174472891) (lf 139101174472891)) (node (lf 942181) (lf 909834883244310596) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 134151425392676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 846764701413228692) (lf 878304194132918326) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7181393995) (lf 954868679756480556) (lf 7181393995) (lf 7181393995)) (node (lf 13282196222757368004648) (lf 9002677715489687502856) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227941) (lf 111062083518506) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 108864268189756) (lf 1138823)) (node (lf 1564815) (lf 1116999922454822970) (lf 1564815) (lf 1564815)) (node (lf 7315480589) (lf 1117024657037197356) (lf 7315480589) (lf 7315480589)) (node (lf 16846250155) (lf 97865662087176) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3293533) (lf 936856480807256132) (lf 5033271307)) (node (lf 837765199679471754) (lf 7600923328666862616592) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102158438020455122562727954) (lf 8265123246295321624660) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681444) (lf 8560036924712169029644) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 720655664502898824) (lf 878287698908119056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16577388695) (lf 954848888546983964) (lf 16577388695) (lf 16577388695)) (node (lf 1126021967331868874) (lf 1044925280483532836) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250203) (lf 134150351650836) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876937) (lf 107214866432040) (lf 10268876937) (lf 10268876937)) (node (lf 1441222253865320508) (lf 12482723880) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 8929278100447367282850) (lf 111057922941002) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 8560199067492894195748) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 13288308806) (lf 2483200005)) (node (lf 15100813469) (lf 981897981551394894) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 9150449853951027707962) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 846751503984590856) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 3178857) (lf 945866979670638666) (lf 24740957921293)) (node (lf 11068532865973856010252) (lf 85772107743256) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327135158293) (lf 860280996443275272) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 9002857861673805905932) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013723795) (lf 981874338628845584) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 8855274910680699322396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 13154115652) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 8560226080294565445652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627475) (lf 100066497314860) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 16643981352) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 134148203970623) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 107763280150566) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 14093746258) (lf 4764852231)) (node (lf 1351717) (lf 1008926176385433690) (lf 1351717) (lf 1351717)) (node (lf 8191291231262545068174) (lf 138551351017536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992464) (lf 936823496532164616) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301739535) (lf 3309941) (lf 115455969427538) (lf 5301739535)) (node (lf 32439284424723) (lf 1134990677302902808) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248672278) (lf 1004410478438940684) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 8560226075896518934540) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525703317) (lf 837759151089598488) (lf 117108525703317) (lf 117108525703317)) (node (lf 68723839311931) (lf 9298113862040845713436) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827023) (lf 884831) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 765702102780821540) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 878301994572759086) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 1135043453861691432) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 6051198663690790535176) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 936839988132839462) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3277139) (lf 7748569363040101335100) (lf 13745036271621)) (node (lf 819750800901554310) (lf 7084252365015470014480) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085573265) (lf 138552693194836) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986896979) (lf 666609716838957068) (lf 7986896979) (lf 7986896979))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 1548453) (lf 136349643374616) (lf 1548453) (lf 1548453)) (node (lf 16711950489) (lf 945837291984273428) (lf 16711950489) (lf 16711950489)) (node (lf 17249018089) (lf 8560027921910960783380) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429642899) (lf 837759151358033948) (lf 14429642899) (lf 14429642899)) (node (lf 12953559197) (lf 119852807585832) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 801730899799851044) (lf 8658067553) (lf 8658067553))) (node (node (lf 270363) (lf 954870335600754742) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 1135012667535654956) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 7453223270889304653832) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 127554758180906) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 891806191956049962) (lf 90117)) (node (lf 188431) (lf 1135007172595253302) (lf 188431) (lf 188431)) (node (lf 1053962173196812426) (lf 15033172012) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136355549880550) (lf 6272640657369000624136) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9740061028098481635332) (lf 3424599) (lf 103361341521980) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 954842291477217296) (lf 22542605918217) (lf 22542605918217)) (node (lf 131955422773392) (lf 136354072559706) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846332147) (lf 90169349013516) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389073414974177288) (lf 3506559) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2007189) (lf 8855446045267516456984) (lf 2007189) (lf 2007189)) (node (lf 136354475983000) (lf 81371108990996) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615723) (lf 765693306687799316) (lf 8389615723) (lf 8389615723))) (node (node (lf 1253401) (lf 954870333855924252) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 11677319208) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 107759388057668) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 8560136017098110894116) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335435) (lf 3359031) (lf 12617351228) (lf 1335435)) (node (lf 4362346525) (lf 13826023502) (lf 4362346525) (lf 4362346525)) (node (lf 6241787917) (lf 8855274924974350483510) (lf 6241787917) (lf 6241787917)) (node (lf 68726792478765) (lf 114358336749576) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9597722763) (lf 3440993) (lf 1098986069003305028) (lf 9597722763)) (node (lf 33538124898341) (lf 119856431841296) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056162730178) (lf 9150666047623862812768) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028083) (lf 108861046964236) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155217544) (lf 878297594512916496) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1581209) (lf 1134992876326158364) (lf 1581209) (lf 1581209)) (node (lf 53332555817045) (lf 882796792805621798) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084845) (lf 882786896999645204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1253513) (lf 123151745089571) (lf 1253513) (lf 1253513)) (node (lf 17248559293) (lf 954868679756480552) (lf 17248559293) (lf 17248559293)) (node (lf 7047258149) (lf 1044949469739343952) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 90167201988644) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 115462277578826) (lf 11074084997)) (node (lf 15101075617) (lf 1135020368882270286) (lf 15101075617) (lf 15101075617)) (node (lf 61028197523471) (lf 138550948364346) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175194287) (lf 882780301003620360) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720907) (lf 3178861) (lf 1098989367538319434) (lf 86321394720907)) (node (lf 11142328850567594819598) (lf 83565836828696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295916741) (lf 909832137216704520) (lf 14295916741) (lf 14295916741)) (node (lf 8121147447) (lf 882782500026875916) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1080971122617221136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 9150449837458353291292) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 13959299135) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606975676) (lf 1044916484659019796) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8043618171440365453450) (lf 1597484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125357547602052) (lf 1008922871206674472) (lf 125357547602052) (lf 125357547602052)) (node (lf 7986815079) (lf 6124949611188743929864) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 127554489745446) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 15570141288) (lf 11208302727)) (node (lf 10773348921001831055364) (lf 1080987068958376032) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 6510223439) (lf 116562057658446) (lf 6510223439) (lf 6510223439)) (node (lf 141303419314385) (lf 1044909887320719368) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5301985295) (lf 3449251) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 1116976278525018136) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 1098983321835044876) (lf 16577650887) (lf 16577650887)) (node (lf 1693419988264583272) (lf 945832894810177548) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 981891931351760920) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 9298167905236374257692) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095471648) (lf 97862910967858) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2056439) (lf 108862657576996) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 954870335063883822) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 954863182198259756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 7231790284410349322248) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 1098969576328888358) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 548875) (lf 3440941) (lf 107764085456946) (lf 548875)) (node (lf 1319055) (lf 927843788759089210) (lf 1319055) (lf 1319055)) (node (lf 7315529803) (lf 1008919572671741996) (lf 7315529803) (lf 7315529803)) (node (lf 7315742795) (lf 747672312182259720) (lf 7315742795) (lf 7315742795))) (node (node (lf 684626317392527492) (lf 3359067) (lf 7453376426261984362564) (lf 684626317392527492)) (node (lf 1333122667058085896) (lf 864770297587662864) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 50033618231379) (lf 138553498501216) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 738667310877016076) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 102265520676922) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512784544503578646) (lf 9298239960631389061144) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 67626072629275) (lf 891802892548751396) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255135803) (lf 108861583835156) (lf 8255135803) (lf 8255135803))) (node (node (lf 1261025489527685128) (lf 1116999920441557020) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 516143) (lf 12214255656) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 108858027245638) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 8560172045895129923620) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3506487) (lf 114362363281476) (lf 1089541)) (node (lf 6509830169) (lf 14631329882) (lf 6509830169) (lf 6509830169)) (node (lf 7315431437) (lf 138550679928886) (lf 7315431437) (lf 7315431437)) (node (lf 8389500973) (lf 134149546344456) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476787339) (lf 3539297) (lf 936857580318883910) (lf 11476787339)) (node (lf 59927477723179) (lf 138548129792016) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056095482002) (lf 1564767) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028069) (lf 9395994636) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 864780748316999696) (lf 5570207763) (lf 5570207763)) (node (lf 136352328237208) (lf 1008892084880769052) (lf 136352328237208) (lf 136352328237208)) (node (lf 6241869909) (lf 12819185706) (lf 6241869909) (lf 6241869909)) (node (lf 68727329366109) (lf 891794097328144404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644171) (lf 131952334995496) (lf 3959644171) (lf 3959644171)) (node (lf 581699) (lf 1135012667535654952) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1044950569250971730) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 1098968476817391652) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 134153975529546) (lf 13221601413)) (node (lf 319523) (lf 1080980471888609364) (lf 319523) (lf 319523)) (node (lf 131405666967755) (lf 9298276008120105762874) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911023) (lf 891787500258377736) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 3375473) (lf 9002956978249003581520) (lf 79174300680324)) (node (lf 131403384938639) (lf 864774695634141208) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 74773166784520) (lf 14295802005) (lf 14295802005)) (node (lf 16712130791) (lf 7748542315054057996300) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182728842672787832836) (lf 83565568352280) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9224227824150620029098) (lf 123155772080156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 14093639762) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 91270471270436) (lf 1056891) (lf 1056891))) (node (node (lf 18143888187405) (lf 117660831105068) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883271) (lf 1008923970718318632) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 7231754255613330292744) (lf 6912794663) (lf 6912794663)) (node (lf 3227925) (lf 8560172046994641551398) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3359055) (lf 9002947954557074407474) (lf 11208417415)) (node (lf 30239724216359) (lf 1135043458626453624) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412305) (lf 131955220676686) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541456) (lf 1098953083654602760) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13892722831) (lf 3219847) (lf 13892722831) (lf 13892722831)) (node (lf 1466517) (lf 9150422813661565763608) (lf 1466517) (lf 1466517)) (node (lf 16711868629) (lf 9932890132) (lf 16711868629) (lf 16711868629)) (node (lf 16712130793) (lf 1044912086612508684) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838659591) (lf 89620666974236) (lf 5838659591) (lf 5838659591)) (node (lf 11658900736126696652828) (lf 100059182366760) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1153045214564843680) (lf 103361341284412) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023615) (lf 11006607396) (lf 2023615) (lf 2023615))) (node (node (lf 103914386137229) (lf 1080971124630487086) (lf 103914386137229) (lf 103914386137229)) (node (lf 6107553867) (lf 954865381221548076) (lf 6107553867) (lf 6107553867)) (node (lf 13282196226605860044900) (lf 7748299118475156291592) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 103365502009386) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 127555295051826) (lf 1204357)) (node (lf 1564827) (lf 981891933633462330) (lf 1564827) (lf 1564827)) (node (lf 5033730061) (lf 1080987063388209196) (lf 5033730061) (lf 5033730061)) (node (lf 16040943819) (lf 765686709618032648) (lf 16040943819) (lf 16040943819))) (node (node (lf 83572548509828) (lf 3539291) (lf 7748542345840383574084) (lf 83572548509828)) (node (lf 90068884478223274941366282) (lf 95667175669776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 8265105228598277226574) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 6272640659568023879692) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 114908697043081) (lf 138549404860483) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577388723) (lf 837755296490520604) (lf 16577388723) (lf 16577388723)) (node (lf 120410684874907) (lf 105014367060004) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 9932865556) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 100059182333987) (lf 10268893321) (lf 10268893321)) (node (lf 1564847) (lf 1008906378532012072) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1004417079669555274) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 891802892347424804) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 13154222148) (lf 4630585349)) (node (lf 10805813401) (lf 16913031292) (lf 10805813401) (lf 10805813401)) (node (lf 12249124504285802479628) (lf 9298167919530025418806) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7584210991) (lf 7453331357280361742344) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3260771) (lf 936859780415881290) (lf 13624500363)) (node (lf 59926403915789) (lf 702645107438092312) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995624981) (lf 666607518017028104) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 9002812825677532119052) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10403094675) (lf 927848735286345744) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232299) (lf 6863008536317934354460) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605853) (lf 12819251250) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 9002920916466635718676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 136352529055784) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 14630469672) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 127550328922204) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 765703203366191142) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 13959528528) (lf 1006706695)) (node (lf 1368227) (lf 1008923977362178134) (lf 1368227) (lf 1368227)) (node (lf 131405666967695) (lf 123158187999296) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 9002920909869565952008) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3539313) (lf 1044949470007853136) (lf 1171471)) (node (lf 1071961176664227982) (lf 1008889885857480728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 12818939916) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 9002920912068589207564) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046451145187332) (lf 107212584615960) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1548349) (lf 9298086840443081441308) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 15570821224) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 747687705345048612) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 136350381572140) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504384708614) (lf 1080987063388209192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 8559919828922833928200) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 909818390368567334) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3162451) (lf 909830484996472892) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 83572547584016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965201) (lf 123159530176596) (lf 7583965201) (lf 7583965201)) (node (lf 8255348851) (lf 7305577262904345001996) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892706439) (lf 3441021) (lf 13892706439) (lf 13892706439)) (node (lf 12013838485) (lf 119856968712216) (lf 12013838485) (lf 12013838485)) (node (lf 16711950549) (lf 891794096455729172) (lf 16711950549) (lf 16711950549)) (node (lf 16712114409) (lf 7453223277486374420500) (lf 16712114409) (lf 16712114409))) (node (node (lf 12282175639) (lf 878297595318222876) (lf 12282175639) (lf 12282175639)) (node (lf 12685107357) (lf 113254932512808) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 1004413780731969604) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 7305712384087305895972) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413228684) (lf 864791194952532022) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 6107521035) (lf 1008911876090232876) (lf 6107521035) (lf 6107521035)) (node (lf 13282196226605860044840) (lf 6272631650169745866760) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260709) (lf 114360618450986) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 114361826410556) (lf 1204359)) (node (lf 8191210140627507527822) (lf 1135014320964337722) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6241787973) (lf 105564793733166) (lf 6241787973) (lf 6241787973)) (node (lf 15772246187) (lf 103363220307976) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 3342685) (lf 936856481880997956) (lf 2885804043)) (node (lf 1053944579064422562) (lf 8265006115321614434320) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222074355730) (lf 8855419056655101018196) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681428) (lf 93467883945996) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7674566190327676371080) (lf 89619861667856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 963856087935942684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999919527894007962) (lf 105014367191076) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846250171) (lf 7305757411287486660628) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876937) (lf 105564055535656) (lf 10268876937) (lf 10268876937)) (node (lf 11806492703664705601568) (lf 954865381221548072) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 122609103372362) (lf 1876069) (lf 1876069)) (node (lf 17248821441) (lf 909817291930681380) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3178813) (lf 127556637229126) (lf 4630683653)) (node (lf 10805780625) (lf 1008919577168183374) (lf 10805780625) (lf 10805780625)) (node (lf 61028331806791) (lf 116560715481146) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 9002857859474782650376) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1946296333) (lf 3211625) (lf 111057922916426) (lf 1946296333)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 12818907144) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 7453367388276404027404) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 981891930814890000) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 9150422815860589019164) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 13289119814) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792886373586534460) (lf 936830093601931284) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 107214597963820) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910645915652) (lf 16912449576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 127550597431391) (lf 15369543845) (lf 15369543845)) (node (lf 3293453) (lf 108862791794726) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 134154512400466) (lf 4765048839)) (node (lf 24741763391493) (lf 1080983770423492698) (lf 24741763391493) (lf 24741763391493)) (node (lf 8781650092566125297806) (lf 8265069192104676802624) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323242064) (lf 9002947931467330224136) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154239499) (lf 3342709) (lf 127550597431388) (lf 3154239499)) (node (lf 11289920813158002606098) (lf 864774695634173976) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12618104422856248573974) (lf 1004413776973873164) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 936825695555420172) (lf 2039929) (lf 2039929))) (node (node (lf 14295441557) (lf 878304192119652376) (lf 14295441557) (lf 14295441557)) (node (lf 33539064438813) (lf 8265123215508996046876) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 16376127604) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 8560054952304818077732) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 878304193596047406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486173319) (lf 864786790262095916) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 6272559592575707807752) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 8560235097389424853030) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541666164741) (lf 3293523) (lf 936852082760745020) (lf 22541666164741)) (node (lf 1035927981531652258) (lf 85771570872336) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 132505178595473) (lf 131955757547606) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986896947) (lf 8559955859918876213260) (lf 7986896947) (lf 7986896947))) (node (node (lf 44531361898509) (lf 3383707) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548437) (lf 138548666662936) (lf 1548437) (lf 1548437)) (node (lf 136354475983060) (lf 105013293318164) (lf 136354475983060) (lf 136354475983060)) (node (lf 2105593) (lf 738671709997269012) (lf 2105593) (lf 2105593))) (node (node (lf 12282159239) (lf 878304192388087836) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 123151745122344) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 107758515617860) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 7231970443788607258660) (lf 8658067521) (lf 8658067521))) (node (node (lf 270359) (lf 963877534855512118) (lf 270359) (lf 270359)) (node (lf 129207314768011) (lf 13825065004) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117024664621465828) (lf 7674584199774221926408) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227943) (lf 11409391658) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 909820590465564714) (lf 155653)) (node (lf 86441664369572614215221262) (lf 1135014320695902262) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 16107044908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549880548) (lf 91268592222216) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 84122371432583) (lf 3473751) (lf 1098981670956793916) (lf 84122371432583)) (node (lf 57727112241189) (lf 1008885487810969616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080987069898670224) (lf 138553095848026) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389081661512728588) (lf 3539327) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443023509) (lf 9150593950447406153752) (lf 16443023509) (lf 16443023509)) (node (lf 136354475966616) (lf 12819136548) (lf 136354475966616) (lf 136354475966616)) (node (lf 8389615707) (lf 97866467393556) (lf 8389615707) (lf 8389615707))) (node (node (lf 13745439023113) (lf 963877533110681628) (lf 13745439023113) (lf 13745439023113)) (node (lf 532543) (lf 954858784151683112) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 122608700719172) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 846766897147379748) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597579) (lf 3408183) (lf 134153036005436) (lf 1597579)) (node (lf 6509830173) (lf 14227767331) (lf 6509830173) (lf 6509830173)) (node (lf 7315529741) (lf 116560447045686) (lf 7315529741) (lf 7315529741)) (node (lf 8389533805) (lf 9127559176) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 3473761) (lf 1044942872938086468) (lf 10403029131)) (node (lf 24741897609229) (lf 123154966773776) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 9298240000213807661152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114419) (lf 111060070252556) (lf 16712114419) (lf 16712114419))) (node (node (lf 1543675923) (lf 819744752043212816) (lf 1543675923) (lf 1543675923)) (node (lf 2040001) (lf 819740897712635932) (lf 2040001) (lf 2040001)) (node (lf 6510321755) (lf 91265841201190) (lf 6510321755) (lf 6510321755)) (node (lf 68727732084797) (lf 8560172037099036901396) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1269787) (lf 123156241842216) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151776) (lf 1008911876090232872) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852630117) (lf 114356457824336) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 1098968476817260580) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13556744266) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 963886881576763476) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 100949364644900102929465358) (lf 8855446063959214129210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 9002893888271801679880) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720901) (lf 3244397) (lf 945870277131780176) (lf 86321394720901)) (node (lf 96218744414351) (lf 783709901133512728) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416787) (lf 945830694914506760) (lf 16443416787) (lf 16443416787)) (node (lf 7986896951) (lf 8560181039900245147660) (lf 7986896951) (lf 7986896951))) (node (node (lf 1220629) (lf 1116999919636250640) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 113260167282716) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556701) (lf 13960208464) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754468946108) (lf 9003056024455457079316) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1286173) (lf 113262784528428) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 1080980466318344232) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274567) (lf 6272523563778688778248) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 11140956198) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3195211) (lf 134155988795496) (lf 13355786375)) (node (lf 10773348923200854310916) (lf 1117015865977405536) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583965263) (lf 117661569302606) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731804368) (lf 74774039199752) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9731956875) (lf 3506553) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1134990677302935576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430036119) (lf 738671709124853780) (lf 14430036119) (lf 14430036119)) (node (lf 1693423836756623464) (lf 1044912086343974924) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 3691192343) (lf 1080971123154092056) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311901) (lf 9298239962830412316700) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450596896) (lf 882808887433527356) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056431) (lf 111061680865316) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 963877534318641198) (lf 103914386186381) (lf 103914386186381)) (node (lf 1035945575395639430) (lf 1008906378532012076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500754985) (lf 7305577260705321746440) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440927) (lf 1044926380263669798) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 114361155321906) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 927848738104918074) (lf 1564833) (lf 1564833)) (node (lf 5436432397) (lf 1008922871206674476) (lf 5436432397) (lf 5436432397)) (node (lf 7315742763) (lf 93467615510536) (lf 7315742763) (lf 7315742763))) (node (node (lf 79174032212100) (lf 3391835) (lf 891820484533469252) (lf 79174032212100)) (node (lf 1400875) (lf 9664036880) (lf 1400875) (lf 1400875)) (node (lf 47834460741651) (lf 136355548954736) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315699) (lf 8560027917512914272268) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 105564055560256) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437512784544503480342) (lf 9298275989428408090648) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357961242) (lf 909817291058266148) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 111060607123476) (lf 16980599027) (lf 16980599027))) (node (node (lf 1261025489527668744) (lf 1135014318951071772) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1581247) (lf 927841584031383592) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1044943972181205062) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 882795694166409252) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 872488965) (lf 3522871) (lf 115461874925636) (lf 872488965)) (node (lf 4362346513) (lf 15033983072) (lf 4362346513) (lf 4362346513)) (node (lf 7315628045) (lf 8855364996966898057270) (lf 7315628045) (lf 7315628045)) (node (lf 110016824881924623630630956) (lf 6936777487219280986120) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3162467) (lf 1044943972181180486) (lf 13624270987)) (node (lf 59926403964941) (lf 9150512881256066826256) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 107764958093380) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 127552744914956) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570256915) (lf 10939924496) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 1080949679992438812) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 882810541734133802) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 9002902902068126203924) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107127819) (lf 131948912074792) (lf 6107127819) (lf 6107127819)) (node (lf 614467) (lf 13825065000) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 115461539594322) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 93469628776486) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 115462680232016) (lf 13221666949)) (node (lf 352291) (lf 1117009268907638868) (lf 352291) (lf 352291)) (node (lf 114912858300559) (lf 113262583201856) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 7748542312855034740744) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571798154) (lf 3457393) (lf 1044949469739319376) (lf 85771571798154)) (node (lf 855780147877691534) (lf 10200875032) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416725) (lf 1044909887320743944) (lf 16443416725) (lf 16443416725)) (node (lf 16712130775) (lf 909804096717406220) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046451145187346) (lf 83567380332568) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9224227824150620029082) (lf 131951865233436) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 1564764) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 6936723459416915230756) (lf 1056887) (lf 1056887))) (node (node (lf 33537319477269) (lf 119857706909740) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027736550504854511682) (lf 1135024762163740712) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 7453115184498247565320) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 882796793678037030) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3408207) (lf 7453367414664683094076) (lf 13355901063)) (node (lf 56628003282983) (lf 5756068777307456864272) (lf 56628003282983) (lf 56628003282983)) (node (lf 62127843434513) (lf 136353267253326) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731804368) (lf 6051198665889813790732) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 11745222795) (lf 3375485) (lf 11745222795) (lf 11745222795)) (node (lf 2007219) (lf 105563317338136) (lf 2007219) (lf 2007219)) (node (lf 14430150809) (lf 801722103908155412) (lf 14430150809) (lf 14430150809)) (node (lf 16712130793) (lf 9003056020057410568204) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838921751) (lf 107212853018652) (lf 5838921751) (lf 5838921751)) (node (lf 12953559227) (lf 102258474057768) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 103361341546556) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 127554355527716) (lf 1958111) (lf 1958111))) (node (node (lf 6936696433977169445004) (lf 1135014320159031342) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7181295691) (lf 1116994970222805036) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205487820840) (lf 666607517815701512) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 107763548586026) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 11946262578) (lf 1335429)) (node (lf 1826971) (lf 1080966176089964602) (lf 1826971) (lf 1826971)) (node (lf 7315628107) (lf 1117015860944044076) (lf 7315628107) (lf 7315628107)) (node (lf 16040943787) (lf 8560054936911655288840) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3178845) (lf 909834883042984004) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 102264245534736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 9150593980134220103758) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306159701) (lf 91268860657676) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114909770817677) (lf 878285499884830736) (lf 114909770817677) (lf 114909770817677)) (node (lf 12282290327) (lf 864776894657396764) (lf 12282290327) (lf 12282290327)) (node (lf 138003407855771) (lf 90166329573412) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 127553281785876) (lf 16846315739) (lf 16846315739))) (node (node (lf 1253527) (lf 100060054863912) (lf 1253527) (lf 1253527)) (node (lf 1581121) (lf 1080963973643681832) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 945866978798223434) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 891802893421166628) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 134153572876356) (lf 1409392645)) (node (lf 10805813393) (lf 954876383787122766) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285802430476) (lf 105565599039546) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7449960527) (lf 846751502910849032) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 3309923) (lf 9002947967751213940810) (lf 1155085)) (node (lf 59927477723149) (lf 702645107706527768) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158341) (lf 738665112055087112) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549861) (lf 846753701934104588) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 954870333050617872) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 8855256896282189807644) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321749) (lf 12819333180) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419772) (lf 7748569341049868779540) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550643867) (lf 138549404860456) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 15033172008) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 12818677852) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 97867675353126) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 134154378182736) (lf 2617319431)) (node (lf 1400995) (lf 1080981571400237142) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 131954281152576) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 7748569334452799012872) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973579) (lf 3178869) (lf 9003056057440805912656) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 1080947480969150488) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 9396019212) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 7748569336651822268428) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 878297595049787416) (lf 10537312403) (lf 10537312403)) (node (lf 35738222026797) (lf 8043735265026314502172) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 15570108511) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 93469494558756) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 136352529055788) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821735768159698950) (lf 1135030259721961512) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 630578721870413832) (lf 16040911047) (lf 16040911047)) (node (lf 3408153) (lf 8560199068592405823526) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271623) (lf 3195219) (lf 909830486070214716) (lf 13745036271623)) (node (lf 100617059360903) (lf 8264825971336519286800) (lf 100617059360903) (lf 100617059360903)) (node (lf 62128917192721) (lf 131955623329876) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679251) (lf 7453151215494289850380) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 3506557) (lf 13892968591) (lf 13892968591)) (node (lf 16443138213) (lf 123155503644696) (lf 16443138213) (lf 16443138213)) (node (lf 15101239449) (lf 909808494965243924) (lf 15101239449) (lf 15101239449)) (node (lf 16712114409) (lf 7674584206371291693076) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429659287) (lf 819744752848519196) (lf 14429659287) (lf 14429659287)) (node (lf 16980091067) (lf 116553870049320) (lf 16980091067) (lf 16980091067)) (node (lf 942183) (lf 936856487451033668) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 7453286336677250744356) (lf 8658067577) (lf 8658067577))) (node (node (lf 846763051944411276) (lf 13087719478) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 58829174300683) (lf 1080969471201902636) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196226605860028456) (lf 90169080578056) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309861) (lf 115460130095146) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 115461338054716) (lf 1335431)) (node (lf 1318945) (lf 13087801408) (lf 1318945) (lf 1318945)) (node (lf 7315529797) (lf 116559910174766) (lf 7315529797) (lf 7315529797)) (node (lf 1126030764498567338) (lf 107761266884616) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5033287691) (lf 3318163) (lf 945863680062013508) (lf 5033287691)) (node (lf 1053937981793255562) (lf 113259361976336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410953392339) (lf 9150566961834990714964) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 7231889365801174908940) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 936828446616682632) (lf 107212047712272) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1581239) (lf 981870486713860124) (lf 1581239) (lf 1581239)) (node (lf 1126021967331868826) (lf 90167202013220) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846119099) (lf 7453331363877431509012) (lf 16846119099) (lf 16846119099))) (node (node (lf 1253525) (lf 1335336) (lf 1253525) (lf 1253525)) (node (lf 11806492703664705601568) (lf 1008908577555300392) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 1098989372571549770) (lf 7315726437) (lf 7315726437)) (node (lf 9482761497348356702400) (lf 936838888621211684) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3244349) (lf 13288439878) (lf 4630814725)) (node (lf 15100813465) (lf 1008919579315667022) (lf 15100813465) (lf 15100813465)) (node (lf 61028331806735) (lf 119859250413626) (lf 61028331806735) (lf 61028331806735)) (node (lf 16175194347) (lf 7674728314962298044424) (lf 16175194347) (lf 16175194347))) (node (node (lf 3020038157) (lf 3260777) (lf 1098989367538188362) (lf 3020038157)) (node (lf 25841409253391) (lf 8855139800492854706200) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 9127583752) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147507) (lf 7674728317161321299980) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 1008895936393117712) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 105563585773596) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321693) (lf 13288333382) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719037) (lf 9002947938064399990804) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627467) (lf 102265520603180) (lf 12550627467) (lf 12550627467)) (node (lf 125908377182341) (lf 954876376337989672) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099005867796758692) (lf 134153237332076) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3375377) (lf 111061815083046) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79187223900077411688054791) (lf 3211591) (lf 15570108508) (lf 79187223900077411688054791)) (node (lf 55528357437477) (lf 1117012567442522202) (lf 55528357437477) (lf 55528357437477)) (node (lf 8781650092566125265038) (lf 9298113881832055013440) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323209296) (lf 945830694713180168) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301723147) (lf 3252619) (lf 1099005860212703324) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 10200907800) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14430134471) (lf 76972190040076) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 9002947933666353479692) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312389) (lf 10939990040) (lf 10537312389) (lf 10537312389)) (node (lf 68723570860077) (lf 9298140883638609985564) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695248) (lf 16375513183) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105583) (lf 97867541135396) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 11678277678) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023044231) (lf 11677319212) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 9002956955159259398182) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666230281) (lf 3342675) (lf 9002947960054632546364) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 9297861653864642740240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132506252353681) (lf 138552827412566) (lf 132506252353681) (lf 132506252353681)) (node (lf 8255332403) (lf 666609717912698892) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361882121) (lf 3408255) (lf 44531361882121) (lf 44531361882121)) (node (lf 2007229) (lf 8855364980474223640600) (lf 2007229) (lf 2007229)) (node (lf 123159665344664) (lf 81370236551188) (lf 123159665344664) (lf 123159665344664)) (node (lf 2040041) (lf 91269397528596) (lf 2040041) (lf 2040041))) (node (node (lf 14429642887) (lf 864780749122306076) (lf 14429642887) (lf 14429642887)) (node (lf 139101174472861) (lf 131948911886376) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925349) (lf 1044942878508122180) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 7453331372673524531236) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 981884785264377910) (lf 270351) (lf 270351)) (node (lf 1053962173398212802) (lf 14227767340) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621465828) (lf 738665111853760520) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424553) (lf 134151828045866) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155655) (lf 3375405) (lf 93465736871978) (lf 155655)) (node (lf 1319067) (lf 864793393975787578) (lf 1319067) (lf 1319067)) (node (lf 5436432453) (lf 16643981356) (lf 5436432453) (lf 5436432453)) (node (lf 1925227) (lf 6936723444023752441864) (lf 1925227) (lf 1925227))) (node (node (lf 84122371432581) (lf 3490135) (lf 1044938474891575356) (lf 84122371432581)) (node (lf 57727112241161) (lf 1080943082922639376) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429430928) (lf 131956428636256) (lf 131956429430928) (lf 131956429430928)) (node (lf 16577880275) (lf 7453223273088327909388) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728584) (lf 89620667195420) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1098981675118133396) (lf 9298167903037351002136) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1794139) (lf 882810541331480612) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 103364025614356) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 981891931620196380) (lf 18143619751945) (lf 18143619751945)) (node (lf 516155) (lf 1008901980485435432) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1098986074036666436) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 7453367401470543560740) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3424567) (lf 108864805060676) (lf 1597587)) (node (lf 2214797329) (lf 14228676692) (lf 2214797329) (lf 2214797329)) (node (lf 7315628101) (lf 117659958689846) (lf 7315628101) (lf 7315628101)) (node (lf 68727060930605) (lf 127552476479496) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3490145) (lf 9003056050843736145988) (lf 11476770955)) (node (lf 59926403964965) (lf 131951059927056) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929188018558074372242) (lf 9298276029010826690656) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664576213) (lf 114358605185036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1812111379) (lf 878301992559493136) (lf 1812111379) (lf 1812111379)) (node (lf 2039961) (lf 10469343260) (lf 2039961) (lf 2039961)) (node (lf 68725987057755) (lf 1044926379995160614) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558125) (lf 882786898073387028) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959660571) (lf 123151745310760) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 1080969471201902632) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 122609506025552) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 1044925280752042020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 127556905664586) (lf 10000375941)) (node (lf 1335331) (lf 981901280086278228) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929432590) (lf 9150593969139103825978) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 7453376393276635529224) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 3211631) (lf 8560235120479169036368) (lf 702640716170477700)) (node (lf 131403384971431) (lf 819738698689347608) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 74772965220360) (lf 14295916693) (lf 14295916693)) (node (lf 7986798679) (lf 9002902897670079692812) (lf 7986798679) (lf 7986798679))) (node (node (lf 46730922074131) (lf 1134996725959720976) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260044443) (lf 116558702215196) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369885) (lf 13959422032) (lf 8389369885) (lf 8389369885)) (node (lf 139105000128700) (lf 1098959680724369428) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 15944730714125) (lf 116561319460908) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 1117009263874179112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 76974940848136) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 134151559610406) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 16375513196) (lf 11208351879)) (node (lf 125355399856260) (lf 1135030264486920288) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465169) (lf 119860592590926) (lf 5436465169) (lf 5436465169)) (node (lf 140753663541480) (lf 1098953083654471688) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956871) (lf 3539321) (lf 9731956871) (lf 9731956871)) (node (lf 1548467) (lf 102264782405656) (lf 1548467) (lf 1548467)) (node (lf 9076798001593970114710) (lf 747678908379611156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693423836756607080) (lf 76973062455308) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5838675991) (lf 1116999920173121560) (lf 5838675991) (lf 5838675991)) (node (lf 68723570745373) (lf 9298275991627431346204) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821457) (lf 103360267542588) (lf 17248821457) (lf 17248821457)) (node (lf 2056383) (lf 114360215797796) (lf 2056383) (lf 2056383))) (node (node (lf 88521223348365) (lf 981891932828155950) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 1080963973643681836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 7453151213295266594824) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 9003056034351061729318) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 115460666966066) (lf 1106053)) (node (lf 1269911) (lf 954870335869190202) (lf 1269911) (lf 1269911)) (node (lf 6241738821) (lf 1117009263874179116) (lf 6241738821) (lf 6241738821)) (node (lf 8255266891) (lf 7231889363602151653384) (lf 8255266891) (lf 8255266891))) (node (node (lf 83572078723204) (lf 3473755) (lf 891820485607211076) (lf 83572078723204)) (node (lf 32438747504683) (lf 927820693310373904) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026216531) (lf 138554572243056) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 738667311950757900) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059465) (lf 1597475) (lf 114908697059465) (lf 114908697059465)) (node (lf 12282388647) (lf 85764860084252) (lf 12282388647) (lf 12282388647)) (node (lf 104576584825608357357895706) (lf 936838888822538276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 114359142055956) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893333) (lf 10939105320) (lf 10268893333) (lf 10268893333)) (node (lf 1564859) (lf 963870381587218472) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 108858899685446) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 9002893903664964468772) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 13154091076) (lf 1409359877)) (node (lf 6509830161) (lf 16107724912) (lf 6509830161) (lf 6509830161)) (node (lf 12249052440094292082700) (lf 8855419040162426601526) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1957999) (lf 801715506637062152) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 3195235) (lf 1044943972449714246) (lf 11476885643)) (node (lf 33538124849165) (lf 9150593946049359642640) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995625029) (lf 134153237332063) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 9396125708) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 13087408144) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 1116978477548273692) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369947) (lf 93465736896554) (lf 8389369947) (lf 8389369947)) (node (lf 68727329235005) (lf 909808494763917332) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 131954482479144) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 14227767336) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 115455969452114) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 6936741474914936373286) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13959397456) (lf 13221798021)) (node (lf 417827) (lf 1135023667417153620) (lf 417827) (lf 417827)) (node (lf 131405666967751) (lf 116561118134336) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855513644349823500462) (lf 909801897694150664) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771370446980) (lf 3482023) (lf 114356457799760) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 927825091356852248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 105012488142856) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130743) (lf 8560199054298754662412) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981044251920580612) (lf 107212584583192) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150619963546) (lf 136349911810076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 778332) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 7453232293481722200100) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 119859854393388) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027664488512300269574) (lf 1008926169741606952) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 7674476113383164837896) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 9002893904764476096550) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3457359) (lf 882808887232200764) (lf 13356032135)) (node (lf 56628003266567) (lf 684626310882066448) (lf 56628003266567) (lf 56628003266567)) (node (lf 7584096337) (lf 138552290541646) (lf 7584096337) (lf 7584096337)) (node (lf 140753663492304) (lf 81373255860236) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 13892706443) (lf 3391869) (lf 13892706443) (lf 13892706443)) (node (lf 12685041829) (lf 113259898847256) (lf 12685041829) (lf 12685041829)) (node (lf 16711950551) (lf 846758098034458644) (lf 16711950551) (lf 16711950551)) (node (lf 2040055) (lf 1098955282677858316) (lf 2040055) (lf 2040055))) (node (node (lf 10268893331) (lf 89620667007004) (lf 10268893331) (lf 10268893331)) (node (lf 106115557187741) (lf 105557411594280) (lf 106115557187741) (lf 106115557187741)) (node (lf 876645) (lf 891820484734795844) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 11006738468) (lf 1958079) (lf 1958079))) (node (node (lf 720662262378037388) (lf 837769597188259894) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5302214667) (lf 12885426220) (lf 5302214667) (lf 5302214667)) (node (lf 13282160193960349040680) (lf 666607518889443336) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 108863060230186) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 107764756545596) (lf 1597573)) (node (lf 1237135) (lf 1080971125435793466) (lf 1237135) (lf 1237135)) (node (lf 6241738765) (lf 1135030259721961516) (lf 6241738765) (lf 6241738765)) (node (lf 16846250187) (lf 765686710691774472) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3244381) (lf 909834884116725828) (lf 2885787659)) (node (lf 102816082649227) (lf 105562780467216) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 9150666037728258162766) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867093) (lf 747674510131773452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114909770817673) (lf 734172510832263184) (lf 114909770817673) (lf 114909770817673)) (node (lf 16577388711) (lf 10469310492) (lf 16577388711) (lf 16577388711)) (node (lf 138003407790235) (lf 1044940127917113380) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 9932996628) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805780629) (lf 102265520603176) (lf 10805780629) (lf 10805780629)) (node (lf 1441187619047702560) (lf 864793387331960872) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1597603) (lf 111057050501194) (lf 1597603) (lf 1597603)) (node (lf 17248952545) (lf 909817290856939556) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 114362497499206) (lf 2483134469)) (node (lf 12953329821) (lf 963883583041880142) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 8855301948771138011194) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 8560136001704948105224) (lf 7449927727) (lf 7449927727))) (node (node (lf 1946263563) (lf 3342691) (lf 945866978596896842) (lf 1946263563)) (node (lf 11068532865973856059404) (lf 7084252369413516525592) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 46734814781461) (lf 747672311309844488) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 846753703007846412) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161191059) (lf 963877532305375248) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 102265050841116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 13154902084) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 936830092528189460) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 107214061027372) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 16107044904) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 7248535644) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 103365233573926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 14093615186) (lf 4764803079)) (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125297862) (lf 136352327729216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184976) (lf 936823495458422792) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3154255887) (lf 3277173) (lf 1098992666073202768) (lf 3154255887)) (node (lf 1466419) (lf 1116976278524985368) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 882782499154460684) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 936825694481678348) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537345173) (lf 878301993096364056) (lf 10537345173) (lf 10537345173)) (node (lf 35738222026781) (lf 8265096193911231774748) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 1564780) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 7674611236765148987428) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 138549404860460) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 1135039055815114792) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 9002641686692668473352) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 9002920926362240368678) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666164743) (lf 3227987) (lf 9002920938456868274236) (lf 22541666164743)) (node (lf 127005875364007) (lf 702640709391581200) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353743) (lf 136353669906516) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679219) (lf 7674512144379207122956) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 3539325) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443138197) (lf 131951596797976) (lf 16443138197) (lf 16443138197)) (node (lf 16711852185) (lf 936830092729516052) (lf 16711852185) (lf 16711852185)) (node (lf 2040053) (lf 738671708923527188) (lf 2040053) (lf 2040053))) (node (node (lf 12282159251) (lf 878301993364799516) (lf 12282159251) (lf 12282159251)) (node (lf 139100906021021) (lf 117653515894824) (lf 139100906021021) (lf 139100906021021)) (node (lf 942187) (lf 936856481008582724) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 7674647265562168016932) (lf 8658067569) (lf 8658067569))) (node (node (lf 846764701413179532) (lf 927848737836482614) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 99740291233317385788735498) (lf 1116998268757737516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 6936714436824497684488) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 11409260586) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3309875) (lf 12617220156) (lf 1597575)) (node (lf 2214830105) (lf 954870336271843392) (lf 2214830105) (lf 2214830105)) (node (lf 5436383245) (lf 123156980039726) (lf 5436383245) (lf 5436383245)) (node (lf 7584194667) (lf 108860778528776) (lf 7584194667) (lf 7584194667))) (node (node (lf 5033385995) (lf 3375457) (lf 1044942872669552708) (lf 5033385995)) (node (lf 1053944578863022218) (lf 116557896908816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 118211795902611) (lf 9298140914424935563348) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936101522781798484) (lf 103363488743436) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936836693155233932) (lf 89619861700624) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1499289) (lf 1008892084880736284) (lf 1499289) (lf 1499289)) (node (lf 1126021967331803290) (lf 1098983323445657636) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9298289549712696230074) (lf 7748479269057321205780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805780617) (lf 1597480) (lf 10805780617) (lf 10805780617)) (node (lf 1441222253865320480) (lf 1135009369000722472) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852597349) (lf 945870276460675135) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 936838889694953508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 134153707094086) (lf 9463472261)) (node (lf 12953329809) (lf 1080977171206242382) (lf 12953329809) (lf 12953329809)) (node (lf 61028197556295) (lf 123157785346106) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 7748515291257270468616) (lf 16175194343) (lf 16175194343))) (node (node (lf 3020136461) (lf 3309929) (lf 1044946171472969802) (lf 3020136461)) (node (lf 61026049777679) (lf 9150287705672744402968) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045589) (lf 882780300131205128) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147495) (lf 882782498953134092) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1008913528579162128) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 7822284264148849655836) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 13557555274) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946164) (lf 1044916484390486036) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698111115) (lf 105564055535660) (lf 14698111115) (lf 14698111115)) (node (lf 125358554259650) (lf 1008919572671741992) (lf 125358554259650) (lf 125358554259650)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 114360350015526) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3260743) (lf 884828) (lf 9597689991)) (node (lf 10773096719422698307588) (lf 1135026965952036954) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8781650092016033906830) (lf 9298239982621621616704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188991568) (lf 945830695786921992) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3154239495) (lf 3375481) (lf 134148204101724) (lf 3154239495)) (node (lf 12550856883) (lf 1008889885857513496) (lf 12550856883) (lf 12550856883)) (node (lf 16577650899) (lf 76973062479884) (lf 16577650899) (lf 16577650899)) (node (lf 70926621122665) (lf 945832893736435724) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14295474325) (lf 13087473688) (lf 14295474325) (lf 14295474325)) (node (lf 68723570860061) (lf 8855446047466539712540) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600452128) (lf 882803389875388466) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2105567) (lf 103365099356196) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663780156267462668) (lf 13087653934) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1035945575865442498) (lf 1008901980485435436) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 6567707497755597504520) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 1044926379995136038) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 945859283089244220) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 9664004112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131956429430990) (lf 123159932829786) (lf 131956429430990) (lf 131956429430990)) (node (lf 7718199347) (lf 9002677717688710758412) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 3441023) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1351829) (lf 8855419023669752184856) (lf 1351829) (lf 1351829)) (node (lf 1117015867253227672) (lf 1044916484390510612) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056315) (lf 747678908178284564) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 13087506460) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 136347495268392) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 1044942872669577284) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 7674692301558441803812) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 981891933365026870) (lf 221207) (lf 221207)) (node (lf 981897982089117834) (lf 14362001452) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957033582820) (lf 738665112927502344) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162411) (lf 882798991627550762) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p28680 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c3c38560a41b3c4c80f81cf1d5514e61ab8538a4171c443a144a7876e129a29cc53923b948261c980e9226d481e128804323c248162bd80d0a40709442e991a3001e09fa900c1a703b547fe0df80e5043507ee3bf854f23fa122c445888d11f623c444f88810ac207ec26c47e1909e1f828eec23123b947f60d7870b091614328fdc713069515962a58564878b01141e251f98ba618028fbc63f0c7a16628fac8a311c3238c47051f1a3e247d40e981d51b7d47d66f681cf1ba147ce2e985fca3e337846e481d11c69203e2dd880ea3df206442851ed8eb61d8c39f51eb875200ec0a788b10775129e34784a697db2fb45a18b3b06aa2cba8f4d0351e3212dc82d44a78282129a57ccaf900fa2aa28eec54b0f0e15848bf839c97db47745fb835717d9479e2c4801f04fd0d361c7834ca3cb005c00f8088a3c70b940148297037a0d3a8f0c06304fd477e2aa85570945176e2ed85d70ee10b6e12782daa3bb0d6c1b08c38a3b70ad474151d9876e04dc25351d78e260d328eac3b7094d22fe45f87b7913a1eda8e9c3b30ba20f8a8e8c2530ba609ea1a7c38f069d473e0da81f2a39b186c059829e85a70e4c16951cb9d363a7c1558eaea39316842f851c7859e471632586470b3147061268097052946fe8df91c11d7e104477351c1a37e47042078ec2a38716841dd51c1882a46fe7688ecd084e3aea848c24d01420a5242bc89d10ad397609580390972451c89f814e8f9f22743e748b190b21f4642087d0901f013c0684801900212fc2598e609003397425c8e668ff716142c3871e8f8315f42bf871e8d8b1774848416988ea08bc3c1854b0c660e2c06b832d113e229447d88cf0fc6203c47c87c1119a46ec1618105020e196c32e828d0b8e015404b802d0c1a167414a88051002227446e87a911621fec006857904e605a436282050eae069437f834ea37b1e6c12183a4a37718cc1c580d7058146e6074811ea36f0df48dac78f074946ce31986270cb50e6e3bd839aa363152c3c184750ac546be11f83a4a2d316940189168a35b16a4306824d012e454c14987ff0fd946ae3e3881991d22062091c6290c4a305a08ec123041604728d4c0eb02353ee67b082831f71469e0a084aa86170e2418551a58f6a214a8d1c5b501a145ee1c2917aa3430c3c848519f8b6a467602480d0a33702a41ff5199836e06cc1ff51978aae05e401481b104354656421919391f6203a8c8cef105063bf28c7c8a10fb723c43ed518d8e1e1c342cc518b847e4416074812084cf3d9c7df82831c4503461288266819b033400880d084fb094c13e50b381521002848c25322093b6e829841120813b26764909b1d7a4242764cec90826104476d4ec9a16610ac76451898b621bd42fe5187840204128c2c7110e893af620c84111d79116e2ac80f508b53966054840289431c54250851c9c7b38f472c842b1b9d460e8c1909b08523b6a8c1c427085a3af284cced7219e10ac84c51818a9608c48bd856322ff212c453c8a9114d45f61c4917b84620e7a8bcc047224e00a21e1c04d078507de074823f023107d60fa820703ed45de260812902a145d62d18262a2e7172c02d83d2a2e309848b7c08122db1fbc3dac8eb0f6945ae321866aa2d309248b3c2b104c9459612487ed04c5458e3898770a2c31e2c39f515f8e221cfa8aec87f11f61f4a8adc28904c145663d08850a2af16042bd83e2a2ab1cac25f869ea2a7092401b82b304c9454606381e303ce086a8a7c33d0435231646e88c4a29b1cb434f47a78f4e235c34f514b804a00441e15149897204ac0a851478b5a09928a2c225040a15843f188fb113d450e1d78675025612628a0c151227f1fcc3e6c8c90f9944f60b386c103161b9489dc7d91152239289cc6410cd544de32182d2a26b0e240b286c3061a1b94899c82311f6237a898c7110a39024e05380c68123024c00780908df31bac37c8770a25f0ed4897466f8ba60c54035827e8cd319a43ae866ea25f186c0598400a24f04cc098821a8ff3449c3fc445b8c9a116a896c39305a13d662ac864d08bd1d261558f588e8f1d1c3ac8748a257156422d4861913a218242dd12520511e863d0885aa253216c893c8e91171133e1d884ce8fff23a43ff486590ba2192892c415205d21e63d38878917717141e847a38f4622ea40ec7a7103921763d1885ca2470ec426583c0a2430ec42dd83c2899f16dc267511f876216cc1e144cf899e0f12166c393059944763be86e0a237132c888c3b107893a168888e850b663a3288cc8e90ff1445e1d883c2a22b206c889c8dd100144462da85bb1d81443e084910d914a442e46787c082f305e40be802882ef05ec0bb802882e305c40b78028874b0e341d251098e2206dc28e510781ae041a882c06f04fd1ebe41788fb11d90e761c2839c8f5b18cc23787830a9a035c1178563113e22943d787ad11161f04466850f020a106432d5103817203fa880ce9b05663fea87fce831ede0ab47aa50fd85663ac287dc209041e07ca87cc1b3036e100a87bc20b042207ca130c24904c143d63b08759036a0d32879d0ef21e3321c2388aa6a1df11bc2328c68a1db1d843af90eb80ce01ac10d43c780960f1a874d0e921d600b40188e6ca1d743a46ec80371b7d43a6017803500723702873c2b505563a6a872c2ab05623d52871c2310735) (q (ReplayFast.packedGroup 6 0x46294dc04701914a661ce926d02094a5e0738120a52b49cc949c8d30cb523de31287770a8e06a438283eb0e7249e428747e18e721f8447b5291835e1c2c19c528f850603fa946c1af0a1d4a2e031827ca5130a9c7d652878ef214ec3159285a486158a8c3d18703b94a0e2e9827ca50308e42b5527f836e147a93ec5dd07c949ee0d485330e0a143a93cc84111e9499e1129266a4ef08cc0ac81eea4b3496432d52558e0e3af4319828f1196464c4179255058149d60e0871d0a3d197e19c828d2259196632f874f0cb149ce111926ea4d349a4938c84b114e1592937c785073949b63e1884aa4d703a489642b9873a0ae44068848a4d31e1c1ce5267a362463e8c781dca4cb03a492752638f0e0e748bf8562a4c316c4300525f8152033a92ec41d1d41496e388851e8e971d2c1ce48d3909a234a3eac7db0fa949664688564a4af1f64425525584020ce2929d1db0119234645388d0a4a321ac3de524f8c8644b2926c64d2259492e31c82c2a493174430052478b660efa8d6c107235a1972922c87910a9490e39c924191ae228291fd10d020d48f61438f6ca43f11842b151ff8cea3da28fec84b114e483a8f1c8570fcd443e1178471017a443c2b151db80be018410d51c78f521f9a8e1c205116946ce082865b235b1f1446951838c8211728c0c019011145f62d5921ea2ef1904332517581b2041a8b2cf610b563dc28aac53f2475454625a8f08a28f190c1674839907222aa0b4c38f02d1451612b91e2a20f16ac8b242cb87260b2a881c04722a1438e2a591448f5b14943d642d184a60b420fdc6c103f542661c991c68ac31dfc2b04ebd8eee46ca72ec5a522a924162d6914c92070e148c04901a306426247fc221220523f62aa91fe91f715348fe48f98066470a478c2b123b50e6e1c2839a91df092472e48eb856646b2474c7990cd522ee1d588ba91c700e48a348dd849245d2467c78722f922a62058ebc913b00ec8bb425f8492097a1cfc385073d0b061c582c0852b093414a4293849a0a4a1fbc3ad07ed224611691068ac7152c2b143cd87560f321e9c3ab07a50c361c4830c84e7092c1394271849609c2161c38b0585098e124826284cb092413242dd849e0b72427c38521c50e661c28398872f0e141cb4497875e125a1e7c3ab079d0f461d583d087ab0eac1ea4493875e124a24dc3af093512561d784948a1f153428744458aa211123f1c84f0fc52136427884c9073213c41c482d909e20b240bc84f102d1f1642787c4840b22a410247df91521f7a434c8a910d121c64548870908322a444847c391521f0a3ecc8a90fb10036420800c8fef21043fb47b990821ee2410c84110411ea644e87a89133227444c47bb913a1eea43dc89d10f50176467805c919b233c466486f919e21ba409c8cf10252036467880c9107238c44148d791e223ba446c8f11119219e4788866906323c4418480991e22022457c8fb115d1eae47d87aa911723ec445487f91f621fa435c8fb10d520be47d882e904723ec41148c99192235a41fc8c9107d225e46e8896907b237441e463b91d618ea3f5c8e90fd51e7e474879e90e723a4439475792021d5a463c9050ead22de47e8756916b240c3ab48b391fe1d5a457c8f90ead18ee463863a8af322cc2bc48ad915e15e23f5c8ad0af11fa645b85788fcf22d42bc42058fd208123f2c7e704091f8e3f582048f631f9410247ab8fc6081202ec7b100b900363d5800c8f531ea400647a58f4a00323cfc79f0019459e12485a522cd0cde1c3833686730e1c19c450d8a9a143226cc54f09b1136e2a784da888f15442234499875e126291dc54b0ac115762a5855c8abf152c2af520f8462483a8fdc38f23f50f161d883c4a263155489851e184a647821e3c3b1078d475e1c791d6a34317748d051b1845e46c28bdc78722f542463089090a37308fc8dc5199876a46628cdc3b52335469e34791a69cb30ed472c51538b52454a859c3b5216545ce1d5917287870ec41e144a18aaa128289bc393226d48e60259116a23716cc88d5123809a448a167c393059d0b561c982d488bf156422f429984aa0a6214ec25505390a6e12a829aa3cf0ed41e345198aaa14621e0c3b107810efe1d883be880b0ed420243ff876a0ffa1fec3b507f911662ac845888af156422b445d8ab2117218dc3910635128e1db84a286a30e3c1a8434b871e0d2a1a4c38f069109fe129827e84f7094c13d428184a60a0214fc255053d12ae1db84aa894b0edc252427984a609e21f2c3b307c9139e2ab84e685cb095c17242a184aa0a821f3c3b307cd0f8e1d983e287bf0ecc1ef43e187660f82200c3b50801100e1da840289530edc25445218aaa148228ec5550a39146e2aa851a8a3f155428f50f9876a43e22b5c5530ad5477e1db91dea39b09548e645978b2e479a8dbc237236d48de025911e8cdf094c33744cf809a133a91ac12905b646ac0a852338242019c13e5231831248be45187d791c61f5a916c28f1ea90b4613c827f0bae0b42915c2cd01e203a4044522980760eea913c151244b22c41dd47fd91c61ff2443c8a9110d209e4718826a447190c33352218476048290fc69d0776487642b88d8a43704a48f55219846e0e9290bc7cf11b10b2e3b882cb0435485607880ed00510eee1d483baa427005c2c080d0a423162400f827ca41f) (ReplayFast.packedGroup 6 0x48ea4c9c23f25a203a40fb80a726ae0c7421987950ef208ac13480b5171a003c01f804904fe462c2df85d308c215944518827269e264c59a8be706ce18ac811499384561de42b288a5119a228443387db114623845c8899516d62c444c986290a760d9c0f084351f0a421c71c9287029223e42d787010e06478a5c8c5e90dca1d5432e4b8d83ee029c21980ce8caf1d5432b44338f2a1de4115823f01d207dc0539357058e09a412a80b5071a03141bc83a525a20c743ac875f0b2e1b149ad918b08c21594451889f1142209c470888b10ce4d3c2198b0d034a06c40db81b503c6473414f845f0afa16348ce82e5060e1a4437385e917222e245c6852725492c362cb875f0eb243b410d827f25f22c32219c75f0eb22f9c315853b08660fa422f8c2d07d630bc0db852121da04ec0144795847e03a40fb80a726ae09a441a838d26b21e540628379074a0c7419287590ebe4d6c615482d8aca4d3c41688aaa6b7165c12a806323c200a42c281b1053e4be410d4c2b9856462a9acc1f7014e20d43c1877f064a2abc6544795847e03a40fb80a726ae09a418e8794a6af0b4c3ae83a506da191a3cac1f7014e0954074823f26ae0e943ac875d05a6165c3ca918b007e018c8f080290b0a0a7c0dc82e306991e5611f9357074a1e5441a8c2b88c230aa9abc1f7014e03a41b6864726ab0a7c9a9c58526a309fc00780ce9857324411585651146209c9a78c2aa2f3029c12a9178a697029c0674c33a26a30ca091d34b0246304a8c7d18f24754d3e0b286c306194d3675682b31ed94d2e091862b19494be612a829725f20d329a1c17f09cd4c6e115818aa1fb3dc487e9066a58f1b0437051b982ca4ce2586c585053d04ee09f813b043507de0fb80e9258e1d7416980630f361e6498d91b926862c341b691cd269611fc22f85dd09da0f929a5d1cd01d20b4c0319347237d4d2624e850296bb14ec29e852516b94d1e022808ea28b18945704b0da68607dc07492c70eba1e6c3cc875f0eb208fc98d91b9071a0c8c18e80e905a647842c385850d8a165c0318b0d01d20a5c9a3821b069a04e417582ed228a060402284e109a14d1e0e0840316112c368e68b0988be11fa575c5e920c52b8e5848b0d15c62bac313934586ba408a9a1d2c70f361e541918504a68314ec29e853516b14b1e11f80e903ee4c6c1d2836d06460c749a082d300c647842c2829f0022023a8dfd2c7237d4d0607482c70c8e4cfe0088019011d4ce63bf922f845648ba98dd12d059a192c18e91e0955b2ab441a8ca706da311c383837916c2069c60a8353051a029c19c8aaf105e328c47686270eee4c6c39c4aaf8f324b9c1b6829f0b0a15f499c483586f646d2406cc15047e02d41b3880d06da4b4465186272045203660a8367051a311c0d38707067220d4406862b056d2ab61c68aad155e08fc074933da25a0b343ae83a506f20c7499dc2d1192b003c00c80ce955b493464a80b5182a03e406c933b236e08dc1bc8ca7074a4b443b98ca3155a0c8c3188627160a089c8d9533b81f2033299cc60124454cde1c781b50435325e0da834e95631e0c31387050a4e1ce2556caad19462ac42358c96955b2ab423a846d19292ab6557846915594cd632680f508b94cce7af8e9f054a3faa948c355051e4a42998c8311089201e3198355051e0adc403880d2326212416081fd24dd4cbe2318471153946ee11691bb0f0a464c421839e919702e47414605915e232a301c6030af618128c3c2210f861f7c8c3532da21a0412995c3e508bd4bb63c1822f25d91f963f28104a54f08bc9538106a65300fc063532780aa09ca992c7650a394c2e326930aa647186414f5321890615aa98fc7050e714c7631287e0a63714ec2a38b60a63301040455317888a21bc452531582ce0812989c53704564c4691d92410e6d4c3e25584d0a50b1de4942530d876e0ed428d530b81ea0b4a984c1b503e14c1e3cd856aa60b147c108912a8fc3069c38387e103b9024e0238092a607084428f524d81ea4932980c23925714bfe950839ea5fb490491d52fb842204823eac045078107663eb8847073d063610f8149031a1f540ec52638462498a97cc13900513b6e76d902aa5ef15f414e52f581a61eaa960d2c108894bce44688a0a5e30e740ee87df10954bbe06c8104a5534aa41dd52ed8c6203648d952eba0a60ac47b352e98f1a4a02973c799235d465e0629196a5cb05140c452bb834e4aea971c1b1036600a295dc35f257546d611f91b4a5c306dc0f951d98d0a47623f2d10b0fc921b6446886c9197232c32d52df8eb61d8c3a252dd8ef60d8c95852db8f1a1c4c3a252d9882640ca368c6d10ee14b5e1f592d58c721112344c6890ee14b4e11b92d18f320e92967c63905814b362f892cb8f461fba964c06501154b1e9638429082e40a2963d02f08264112962c79f0fda0992961c36507354b069288104a57f035c08252bd834e4aee3838338a5731e5c2b552b78ef64ad61ce87392567235c42252b1845a02f494c52af851e0ce2956c0d30402197a917c565245e062a921c783248646c2955c04b07814a563c292948c8f0b341698647053d4aa63fb8858a54f44342b252a58e160fac28752a3873a4a8692b818a888f038c22352678a7e499a94fc71d0a41499e1128475017246c493388a50402442c082529d8476))) (q (q (ReplayFast.packedGroup 6 0x1fbc3d087eb0f6e1e8c45d83d30cfe19f433d80830bde17c431884330efa221c45a52cd80622372858cd2121620e4c1c8857b04f54a665708e5ca50f161420050b19a4242c488b5285825619d424b521f90f2217a8f9c5a3259a23723d6c1af0e161eb28c5c5ad04c5460e3c38525120545168b68260a26b0cdc848511b8aa2038c1024b0782522c1a858c3910726003c13c4ca78f521fd2634d32f18d2119c5524ca38ece084c261851c988f0e441c985dd00de0a02622c58500320a02619c08b186300640644c2f89ba0f92616c449225d0f362e283cc985701941f24c238b6e0efa60cc6850d7130563ba913497cf0e3c1c88b9582821a3c1724b918b662b5a5c6c5b3078d2e26026911a96c3000c0028295222a0b7240bc817118d2d7e23d8120966b0e3c1c98b0a9667013c2dd911096230cbc30691c0961b186c1504b0b814e0a62583c14f227e2372582c5c500ae0f4a581c039029e44fc1314b018b8a472257fc4dd15d717441f24ae58cfe04bc24b43c58b6e13241e24ae384ca1a74570c8c90fe52b5e0229116959f19dc34e4ac787220e4c55fc06304f12af623d918295770e1c38388ae955f1e1411692988d1b095412982ce8d131a343444aad8e0e1ce24d3c5b72471268e3cb824108fa15aa4cac0e325a925363ad87690ccd252e360816709b520e611780d9262e1592415c08322da098a406c1c10e3a14723f0c77926211e5607280e7005102160d981b1010e02140144703a4da0e7a380c1a70e0e0cda36ac243260d195e36a831a8b2f14941f58463216110d6117846b25dd07de364816d0619048e11f838d01d207dc091933c8867059c36084d8824710d42198325107220d42cb8122886b0c8c21a8597847e03a40fb80a70fc24d5a21ac83503ee08fc1928839086610d407480a726ae09a414680b5071a328c6528b0318260c74618934f104a20242cb836d074a0adc1b3894b16bd165e609828d016a31141ae82b6886b0c8c11f80e903ee029c9ab831d086a26548de4435929a0c74219823f01d207dc0539357064a0e3421a8c15155a0e94406934516c2252c6234435847e03a40fb80a726ae195c4a68777063a10cc13480b5071a1e541d2875f1576268c4d38b7b17264d3c41588250fbe21a441888d70b2e462c2308abd155e2afc13f857b0b7e46745638b0d0056031458f854706ce1ce421a873b1f0a421c38087030b421fac8834ac7834a06d40e08b1f179e087c1b3853303b92afe3af800f00d64cdc0674abd96f60a3414f8b9d0b0a1c1c1ae827f0672069487645978b2e029c12a803f00c6478458680290b0a06e414f4abb83ee08fc19280a701d24d5c41c831d0f2a0e943af85e916020a7c5758aaf81d208fc337933715791e5611f80e903ee029c3ca9356932b0de41b69354929b195c219823f064a03a40fb80a726ae09a441a831d129a0a7c1b691bd074a329c5ea87730bd230ca4a6c433047e0c9441c80e903ee029c9ab88350b0a15f413f91f3001e033c1bc91bd194e2bac5ea4657886608fc07481f7014e4d5c41a8657160e1f868de879586f20db418e93548caf0c7432b823f064a20e407481f7014e4d5c41a87e1129a0a7c55783790f292536219823f01d207dc0539357071a0db48de83a51576252e06281b516191f8632b8433047e0c9407481f7014e4d5c0e28abd0f2a0a7c1b691bd160a2b7c2f4836720411e5605393528caf1ddc219823f01d207dc0539357058e0a341928ad715a646f41a9837906da0c7455991cd15921b14563845f070e1c1c95e86c3159e20c42a887e0886708fc192883901d207dc0539357016a20d42198323063a26540e282250f2a2b6456a894d12961de429f86250fb22b241b68ac3157a0d9c32b800f00560124025827f20e216fc2379287210e3e142d087010e0623743fb87e88f2b0c8c1928433106a1e5455f86250c522b92560c2d70d220c1a55fc323064a20e42198835161618ac5704795932a071418e823f01d207dc053879526ad2af62e99350955f029c14f8ae30afa17a457f4995863a0c8c11f8325086620e407481f7014e4d5c41a8995155e0e941bc836d157e2b0455e829f0bd21894580c57d15ff47cc8314aaf814e03a411f838d07462abc5608b0b018a2c3457281b70c522c04574c52520bd2abe053823f071a2abc55e86250f292abe05380e9018a2c340db81b5053e2b8c2be91f3155e18ac8a24aafa0c617a45708ae915fe0d742939082932b0c74191823f064a10cc41c80e903ee029c9ab8835071a2b6456a8ab3018a0de41d28ac30a76189458681b515920d7484149938b5e0eea3f0c631116d1f661af87e08f2b033c007803f00923dbc13f8e290512174c83146578b2e08fc1d2825501d20e3458681a50372077401487db00c6228490f918a886710cc3ca853b20bd10ce41c84330f2a18943158c1888671b6c41c84330f2a1de4115823f01d207dc053935704d20a3405a831d0fb2195c1b68992907307dc0538aae8fb308ac0b2934f1056229c3ec856503161184039918a8caf1de432b8b8916222e5429d835f2639195e41c8657166a0d7c61146578bd21de429d846f0c4a48ec45188a511c2233432b86e4907320e42f48995166614ec23786250e0e4a124cac7790a7e48ec45188a111c2235c37287510c4a1ce241cc779166a308c29f92bd1072) (ReplayFast.packedGroup 6 0x1e942e080df058536762e28d9c9df3166c2bd8ef91f2a0a1c7d28eb91ea53e96143859b0c3e42bc1878fa4a15f15ec13f8fa585ce3d3230fc61f039e23643e791489f27125c26983e51f253e567d288d90f9e3e527d2c57b0b363be433a857d0d3a1b6c7c8887d0fa23e568a480bf17f93e4633a812b092e1264269850707ca100c2808183029e1f243da8f910cfa3e527c8c67d08323e4277cc67502563b1e14482630fda1fd43f988730f9e23249aa4eb9861e09fa759c5c7264d3a465d782891d05375e095859b0af600ac0078ef91d22375c1448eb91d6619fc583826303061fb43f788730f46125c26983e50a023b1c36d85f18b8a17c275cc2e71dde3a4475c82b105122dd277cc59b1df23eac7358289025600ac13187f50f9e05440e890de9df33be42168fa49df30acc5fe4e858c4a31d2006c59b1df200348708fa91dda04ac01591530fea1f3c0a881d121b900362be859b0af600ac008800f1d0a3e9c7348eeb04920034767c87d0fa21fdc8a480bf11c5003633a812b0056004400784970932134c28383e5080642bc85f805701320032742c675025615f42cd857b26b63a146e9935f001a4d8424c850708060fcc7675361849221f443987f711aa238c315869ea6bf04ac02b8ec507ca134c24b887d0fa21fdc0a7807704c50036124867502560ebc3cf800d0f8e235443e9355829e1a7424b818326a94d762698500a6b74d5c2168fa0a6b321f43e8814ea6af19d40958249056623bc47181830fda1fcc43988c9092e1a749aac4d30db6140277ccf431e8a3be473d867522a61fcc464869f0e563cfa9a9c6b50e814d4636b9342a68b15f42bd844907c64cf600c84009b9700dc0188dcaa5f304bc16e92f904c94cbe01c832f02520a5440187ff103a1fb416e857104c94c76464931785ba22741af869ea62346943705307915e237c37252c1a58234da97cc8190fd94bc611192f0a5834b046ab5205825e481296ac5af007a0992960c4271a99481633f8498a3b3446c45a400980120b728d9c7670ec21d128d2c84d11cd361e16e88210fd1360640c883a9a371e041cf4d078afa163435c42ef8a12126209ac13505de341217ac1c5019d0bce3cf87c685df0bd41778d5705e6341c5f38d3719d2352469a803b0c3e23643e7914903a6353217ac2f51ab5341e68385ab1a6d341e09a8d071ab6169c17a8d1a9a0f341c17a8d86826b04d42d785a91b01453601080130195441e00c80ca986700fc61950b1802600840644cad838a0332443c28304c520ae02a828310550e0e01080ce826b34dc1758135070519c61c8838d03461bf4195438399d2334c1c182ed1ab50e0e01e8be70ce209946a48cab070519c659a8d2b05460b9c69a43838cea12e409583af0cf6092c1c187ed0fea1fcc43987cf1192125c24c9149029e1a7434f86c102ce1c1429981a9043e1dd4372913d11ca015442082050f3e0274287461f897219d48a641358cf6092c14285c71a6e0ea401e8cad05ee04d433888dd0fda1fd43f787eb10ae1e8c33d85c7077617bc30f8886995b33a469b803d0cf60a1446e8be7195a35226dec2b304c1367602b8d9c9b6b19542f74dad810222fc2f74d9d88720f425b0c32f16c136462e285ee9973018c65c4d7d8d0a47526bac5b109924442690c12b22921a7c29984988cf734841c8839323a219ea698d1a50775345e01983bb234a0202660c03d198119ee6908d170cf534b626291d49a3f02dc3cf4d1787220e4c13c800f07220e4c902827a910f221c6de4d01801e0342622c38f07220e4c14d8c450531338e3db867c8cf742c433d8ce30b4616846834ce39afa16bc68b467b9a4242c433d4ccf90de2212664c12f0f3d04d61c78391026a0b9265cc0410336022a657c167258e2c0689d81888d2b130490d467d80ae020a33dcd370cf62c046578d530d2a346c33e8ac7199d19f601e82890cfa0eec443c4bb1b691a566a98d050cee0e3c1c883930d2a0a2413c827b158e221c00c85850c1a0a8465c4cc38c421faa580cb011a653306954826296030e3c1c88393198609e234ac03d049217141d48263220e1fd43f788570f460eec58085ef0d2a187c3f5467b871e0e441c9867b1a663304661c01b05ca161c13d4cc187220e4c13c4cad896e4aa233dc67b1aa5311e00780ca8cf719ec69b8d57158e109c664488788220ea4443824f115a21746238391072609e413d8ac700a200642c28cc11986100421b88ba910f311c1c883930b7e17141408063198119ee33d8289195919ee62388870cf632be6238d3a8cf719ec656cd071a36109c689467b8b8a015c1d58c470ede08641c1803119c632b46c088dd0cf61fb43fa87ef1a5a1e843db87a3195e22ec04085ef08be03e4328846d090635d233ec0310cf9338e01885c500ae0eac67188f910a2216442987a10f721fdc3d188bb0106020413085ef0be2089c23380d9017a1df431486312365338e0188ce3083a10ac20888dd0b8a015c3f687f50fde1e843db87a31176020c04085ef044e036432992c099c712b42e2805719c61e841e984d31b6a12f42578d0123b236b2671c0310fda2372657c38f07262c3630d80b30541221e1c783830726361c6c88caf1a3e36f41d4803d0cf634c4215841119c636740548b0c8cfb21643fb88dc8cf7171402b824f0c1a0a9c13087ed0fea)) (q (ReplayFast.packedGroup 6 0xb7202ec13b1a5901660068de100ba01640278045009a37640958675095a00ac008812d1bf2100c283849910fa1f4405b412d809e011409640b7a29207446fe405980ba378433a800d095a00ac12485ad016e09bc40282bd05ae072c02c82a511c61fb43fa87f30ffe21cc3e788c90932452434f869d038e07443ba87050e7223d44768841105e44d428741cb8cea12b4022802b0022454c6eb87ed03a221cc24c8507080610647274059805602dc6f085ad001a12b41378805049219d402283af077a238c47787ed0fea1fcc43987cf1192126424b91490d3e1a742a681670396071c0e887750e0a1b0439c88f311ea220c42084db0a1e02643d48059198e08121dec2bd005602dc6f085ad001a12b4137880500ba012c022804d00220ef41e587cf2292384c14f833b23e10f2e2d687f51ce6209471c42bd805602dc6f0800d04de011400882bd056639941dec2b307790af601585ad095a20141248675008a238c47787ed0fea1fcc88c881910e61f3c4648499092e452434f869d0a9a059c0e581c703a21c143ba86c11c5e0b7416d8387227a062c3e98823105e21fc3d588af03ee4af426d82bd0b920a1419bc05b04e109be022804d1bb905ae2e98eb8816f0134022812b1bb901766f0800d008a013402e80b70256379c20b8dec816f00346f0805d0cea12b4022804f009a00ac00780b71bb2379c12485ad013209bc3f6816a84df161430383af10e61fac3cf849709a60f2c512416ba2a637ba05bcde1001a02dc0228e28816f0174022804f016e09240b540b78b4a181c33a83af04de02dc3f5426f80ba011402787ed01be05ae6fc812d882e37f206fc2b311c502de015805d0b0a19d42568045009e003c1d78873092e134c1f280b70f3e0f2c7238dbf1c9102de04c8df9016e375a02ec045009e01746ff804f008a379202ec0df05ae00ac0268045095a186c3038675075e09242d6805d1ce604ac09687ed0fe632cc6588def1bb61ffc3f588c90566241447591c10d3e1a7431b87070eea1afc45b8831066d037e022804d1c020174097812b1bbd017625685ad001e00ac02286750c3639cc3f988c90d3a1a7c3ba82490c0e0ebc3f687eb10e6161424c84970a9a134c38283e51c9610b470986c70492025c475879f071618dc0b580df04de0f2c02e87569c97385c725809707961e7a739d15304ca39b61528e169c03013c0228dff1bcb10b46fe4de1808a00ac0268df10256013c700800d095a39ac6eb81d11ccd201615788049baf45048a94dbf897219d409581d10a12452424c8cc390e61f1a512c3e51bc921ee43d881e9053487c249482586760a7a006c00d077d204e3888518900b073c8a0826490030a74366c58504f90ef612484b90cea04ac0e891490f8e1f3443987f30932238c2838509054a394470b830d8c36100a006c04b008a013c026802b0022003c1dc84890b6e0ef42d9800d061a2004007801100560c3436684b909663ba2366c00f002200ac18684b91ee2003c008802b061a1b3425c9066818301d406046cd801e0044015830d09724194144859b056609843f687a1097215f43668401086e187c2129055268a40fa366c41920950c361868f148bcb141431187910ee10c361868ddc8af306840ca821a861b15f42bd8e6f061a15e42be859b1de23c342008289056609843f687a1086e187c2f28f0a8c47141436684fc8bcb10942248f0e8af33d1c77d8f310cea0a24149840308021fb43fa8507086e1e8443987b70c3e3cac1f2844909a63cec24d80fd000e0202186c4191e8e12c47a0429385124b32006c57d0b3615ec0158011001e0ebc0068293061a15e473e8e6d1cfe092433a85e50fda1e8443986231cea182c3f585c51ce60f9426984930a1239e2311c4030802141c21b84930c3e134c1f28e728bcb0a2446e45798afa166c2bd83af0bca3d1c77d867504920a242bc8f2b00ae188c3d987ed010202f413046238b8a1e843f5861f07da10dc2008f308af30a2433a83e509a6237431187ed1e6221cc2bc84028c47105c7a045e58afa166c2bd85e5085a3bda2f2c42505120acc13087ed0f42179479e84191e66100422484370c3e3cb22f2c5e508323c322f2c67505120acc13087ed10e61e8420184010a0e10dc24c8493000e134c1f288bb085a3ca22bcc50709250c362be8def1bb237c46df867522a61fb43f98873119224146f082e71bbe481428384030832379a149c57d0b3600ac008800f0256375c33a8293061a37fc6e0857910e623546ff86751cba37f22bcc4990a0e100c20c8df8861b19d409583af061a37542bc84990a0e100c6e685091ba115e6124887d10f221cc3fb88d511ba238c34f869d0bca188c2bc430d84923b3c9ab86750256126428384031ca2142473242938cea04ac2cd8e911df23b1c33a812b0afa166c2bd83af1ede0c3412782930f9e21ec8a481d11f26015c05b87a8861b10942be8f77061a21d442e84191eea100422484371ee6187e2e2805707a10c3624c8507080610647ba429391b23dbc33a83af0d3e1a7436d82930f8e21cc7c885e5144a330a149c8d90cea1a7436e86db1ede1a7c3918e5d0c3e04ac1d79149029e071c0c18185061a21e47bc881f049e0b6c14982dc861b4d7424b42938526171c3108578852720141868825105220c440983390c1a0ab404b85790526) (ReplayFast.packedGroup 6 0x47a6edc24f1bb54f8e0da837305be0d329f0c6151bc1076e0ed8188a7bf223445b53dd806245bc6ec4f338c923cca285c50b08894f6e00b8025019d4f660e08380a7af44ec7bc53d5836a072a4e5c3b70766272c9a889baa7a7011c0b04de59bca3e224eac95112a616624e9c9d313aa16623a6c03f011d1b9e12a825326c51b8e373874d0dc54f4636086e4a79f06dc0f753cda78219a207bc0f704354f2e055829c90db487c4369266a793003c00c8235019d4f1e2318c4ca78b0d8c1cd4a918a062a4428253c39bc20a740558118a56704ac748528b8986139a919cc0308c62fea548c49d26a11d46945923284df08ac13786970ea24aca547ca8f08c62a42580cb010dc14f063208480981711c42338c0aa77f1dfc2b253bd8042006c07b536d82fe0c6a97ec37925a514de10f87750a7e4bf429b416d82da1362323d36d0c8d4eee03e91b89bcb379491853b980ae2c143dcc7b901014ede11a8f90a2bb45740c553b58a7e0d948ee53b385be072a8adc16522b54ec63bf93af845620b29d6c7830ab94dd69ba821a917f015c45f8d90a24f449c0c053ab8a7630429a4d3490a094df62e583d4a21b006c0454101845e15948868100866f172c19b5353911a21120fcc46916f5078637e937c83bf077c0fc81e083ff1d943ae935283b707fc0ed53a986f248629d3c82722b54e961f180f105994e8e9c5806f0c9a41b29d0c4d30a054e7e0c9808ea73b1e04951539b80d609fa9ccc373019d4a8e11492a2a72f02a4065539580c2139a9c9cf750a054e4601f9378a71f07041a8538d8c56323a7c3cf871f363e342078fa2a71701bc13e537f80d64dfa9c4c04b019d4db6076936c8ff3171c13885ef8ff217ba9c3c22926e14dd6108937505993d1603684e507c937960178de49e4b3c9479f8f44a3871b0c0b291c2a70b19bc10d538380c6018418d53818efe08ac2b24c31801e30c2917c165245d4dfe18a827ea6fb1bdc2de537b8c4a30229bcc0a503ca033a9bbc82703ed460600891809a2f015c68b5375867a02bc3235373867a0a7a9b8c39d144b2894423536f845249a29b6c0a7059948c69188564a6d708c49345369842e0462934c78724d122fe45f80809f131b0c3724f87a6d23e2420a8f86a6d310442138f96a6cf01948e953658c4a2e029b1c0e905994d7e37e8602a6bb2dbc5c0835916d94d6e074823502414d5e05380ca91bf1b0c41188de85e70bcc0a85355840e084408c434f869e325c0de80ce9bcb01541388de501014d0e089803f01954c9e11a81eca63b2df43158bd6a627112c85952f98076130433b917ca5db01941f152e18cee04a416e52d7846a0462967c1291d8d237e46f86e0a59b006414e4ddb875e376a35fc67f25f1017635f805c9c8f12cc7234db58b3a36d2137c77504dd2c1e01c8b06907311ac41c52bda69a418a95ac46d25d94ace3bc9312a4ab0d7492a4f73844a3dca796c22f1e5936f601b8dbca54b00e413142ef89660bba93ec5a1245104b61c7812c81bf092406f511b8716446a588c2ab1621499e07192d6a43f06bc9525217845a4afa8fec36724cd15862a585609eeb1b5c7ba51f586c249ca6ecc0311bb13ace1438eb29b9700f46e5470186be1c028f5c2232585477e11c92e091f30ea447c48e38492238a427c787109d475e02191a2957b03ac55e51098aaa44228e0c2070422047a8d8c04b24bd32c625c8cb081830eb404c80c10f3d46ae3238298a34f16c437991f8a2c717342e78770a2b71b0c1855141814e028c896513d836e147289ac5890b0217ea857c06d07c141b62ea83e2a09701a410d503f846a039c10d4f3f8976130479f4fa582523a427cac2eb05ce07c27c9c67b050632ea7c8c55901d6086a7bcc22903113dde12983b30bba46327bac4c526853dce294923a94db088c116822914d93cf679e84271e8f10448394f3da0de10548364f338c8a1662796c0d708ea4cb48d849038f0e240a795c6270eee196a794c0a7053d3be63ae87650e7d197e0d282110cbd3bde11281da9d9f1dfc9634cb1807232c2763c67705b50bbe09582ee812707ac0494e91807245041314bbd977a2f0c2348bc49cff21fc46f4e738b724672430c8610fe9392e2db83c69c9312e434e4e4783a61cbc6584e2f80760eec428881902520b6c9a791ea9c272b841314e018b7648e26f2d1190f653786053829c8f731ee443146c78d3a1b1c2f64ddf82be033235fc4c50d7d376e097867f1b0d10e609782dc87a310e41e842718b8e015414382709bb3168c8ad4dd7875e12d447c4dbf84621e1c8fe839e9a5b01040cc8cc780c6023a468c8d10cb50f4602d85cb07a132c633a88ed22912bf643c87a48f4f19dc34f44d782ce08ac3bc9231247513563d3885488831634255443f89ae1354220843f238503862378afc81bb0374070879e944b23843724735a5661cd2479c6db0a0523be0a788eda42e1a7a475c745117b0bf439f484182be07c2412c37f0e85201607192ce8b9317242684757a472046232ec8d10cb91cee1f083df0e73003c2bd91168d8f232445e46bf8d0a477a31bc67702520eec428885910aa20643e8931c8b930edc8d345378ef21cea26dc71d03820d3a1e5c77b0e0a4ad21dec53b0dc247d491d42bd80de49f2137c54b0a6e1a5c2b091f50dc1072e1ba91d6825b1e2c8b140b7a356)))) (q (q (q (ReplayFast.packedGroup 6 0x18c40a9540f87be503c2ecc5d90ee148563468029242a018c169547584a60b52a39c22d073921c631c899510e20b0a40bc551071618e440b82c2a8e31c0c082546f8072098c89fd13f029551b62c385faa7e3162c9f849c19382270c014546b8b0e5012a2fd45f205e41842608f12a8d312f48165467944a0e7aa32d02f20ae12dc7895463809a0f029d1c61707f94a4e3b287590ccd49c61189270994f1d943ac866a90e321c440a41538f0a4a4c1cc414d82a600140a6425f994e097a589c35916254e560e881d51e0d4e2e5cc8b1706ae2e825cbcb1517560d7c5cb4b6586b22d9262fc7830ef2317a658c5ad196107ee29181faa47b16bc91e4a79844e29e2223c639088d36f62d48dbca62717749c551018c264c4a060c02d018110fe2a8843e9b0f093c6c343bd8eea0ef2836c0652729175e2eb93a29da3113c8364ec99d923aee768841d084a102c75d50ff8026006c04742a5a1fe50b488082a51d5d3b46768840d083e425a768cec3080e3b428f4cbb708de2ed28a8c015003a023a7a4c06520d93266298853d193107e60fc8b7c9d033a041548f489c6f38dc8a891e8a8c3108c214902aa8bf517c78c84bb1e11517e25f84bd206951767b39051050a3efaa2dc37b25cd5166174831aa3532d142328b4c9fbf090423c91a891a31e0c46893ac9ea303a408c4dfd9bfa3d4414482831fbd515e2eb827aa8571e0ca1548d391a650baa2acbef1206300aa23c5a300ae45ba9e1c23b023203a49e1542da1fe0a9c8804fe5a0c63e9e71482891edd39a6a2382ad056637ca0fcc1f916e5382e7058fe51f4e0a0c7344e0ba85a37fc1428e0aa85b0a24a2a52d5975a2ed42348bb6823703a408d526f974a2c7c1b08b7aa38f2e845b88361162d3a4e469926e9cc72dbc9b58b7a91a7234ca164e09855e0a8c7494dfd9c1237f41428e629d333a341418e9880b7016c8e34dc39b860a146e94fa19d1a0a1c7404f519f420a1c7a852a9a5aa16bc01e92a89f5351141954f998b563ea27a7cf99050e3d3aa2acf53050e3e9aa22c30f060d45f625a917ca2db00c403f916d04c94cbe2d69066a47b169c2d08fa6a2cb168c2d485af21493f26151932e9f07175c13e4e61a0ce130478b4e3f850a47ca6f8c03322f937ae8b285ad0b5e40d26f1ce3f1bc637ac25a8df09c7f38fc26084b71cc138fe72284b91c7d3d8e14194449e9b3dbc7b2840b1ecd38567a68e271c2a37d27a6cf4d247a3d2a7a6c28905063f0a68bcf631a2e3d8271bce3723d13c367868f13081e3c2271bc4b9098240b21c1c0130705385614482851c09380e70a82851c05381e33a869e9bef3d3471b8df7050a381a7a6cfc91f060a1c7a64fc985060a247e454539c5237d41538e0ca8a3414c1538ff28d531adc354544f8eca51363ae8744a87b09042b54edb9db650e6a1e94388d531abc28241758a0a13ec0ba84e683ff1d943ae874103fe1aa48fb544b8c8a3964a0a544988c631aa7d8c37503853d6e7ad828705123d227adcf5b05063ec2a23cdc5054e3702736cdd51cda37faa22c05522dd0b1e1639402a2df00c48b78262a84f00ec260917c8d1f1a3ca1354438b52098a92cc22524b151067b382b31d4d3fae8728feaa87f3db47fc82a720c550f6205841d205150ee7f682a71ec13fbe7b182a71fdd50e6819840720912cde59b8b3d17de0d6c61a50e5a1ca3fec1518f6ea1cf0aa48738ffaa65f02849974feb9fd6408c1538f5e91d71d943ae88ea966f2cdc1b0835717d12cde5938355166d50de1119424a86b1414945d28b0a0530f60d481a7187949663c19258a8671dbc3b6943182761292403c629100d4966237862924b143be8778c869def06a42948ef6a85f1e141cf542d8f0a196a8a8d1511e2149c6938917aa85723442af47dd91061f7260fcc3f18fe4a4460f4c4b8452088c55c4b3b98960d641b28b3a98972d9c1ab8c4aa7bf184c22583fca4f31dec1ac921f24f22ab2139c05b04e50fce1f98ca6a577057c0fa51558eea45523d7c7af25754b1e29593dea34b469496354198eca1d74a0c4a798452087c53c53bf845e4efaa14c8d70e65509e0a084a8a84b1b0c9b8537d80b64df2a11c03f01150f661ec8070a28b451404144398cee10e2a10ca2d08c6288aa0fc24101d611e408f541d82fe140a327c58b0b22193aa0dc7810739506635b8742a82f0d6459b541581d611629b8c78126e1504e0738070a2e300c48b853878f024e1aa08c231044a08ac55b540f8baa0f7a9b4c20926d130de2bd940e9683317c5a0835f186d309e0b38165184d4f9e10493e6a81f15f4327540d8c261002a05c0eb08fd50263b7876d280f0294051821a950311c42318a80a6eb1dbc3b682c705924dd28a7c76f0eda4fd49e5914ea80b01a41f154038c2a0a72a00c0af04354ffe0f180cea5f7081c97d53fd89d206029e3d3c718a54fee1088350a7cb08249f247af8f5e2ab29fcc01907c54fde1db880d14bd4fd630a829a9bcb1dd410f81490d2e4fa2416c22b277e228c470877f02ca20b46f291b8a7e7270c4e08598a7e300741f15133a2663e229f7c22f08d615929f6c5870b1a193a9f5c37923794f7e2a8921f0e164f7a0edc21f03b60e722a2c14904520d942a2839b03b7211c42587d70fbe076a9f4c1650d862c026c0cd8106d14e9e9d387b0a7cf085c09053e5842e) (ReplayFast.packedGroup 6 0x292aa94d30d148e293c293952712c208aca948a1f064a29342b088a3104e54ac90cd0f5243154ae16b82df22b627e2a94d30d148e293c2938eb4aa4f08cc0ab81f0a2ff009400b80ca9d6b293c4e383630c56420a45dc1f503e6087411b82350472287c49a8a491176283c75a917f149e0d8c4e3517f9492072c38982f70e861e2c8bf8a4a9d6b4c345238eb5149e0bac0e54eb587620ed475a48bb83e608e4524930d148e0ec41da95271176293c75ac5271d6a41bc20990729177549c0f98239149208dc50f8787046a24d40fa815712c243dc1d983b50606271ca48884b114e22ec52687890e861d9422f93ef146922ee42588a70f0e0ecc1da83b726de22ec9f78461148a534c51a552783e608dc50f8355138d549634886af149a4fa4657952393f24d4452249e39eb2278a2fbc57b0b0e17dca785521836205540f85463a556518c0f7551f846e0de40f8465f86b21c1c32f551d84664cdaa71d4e322594f3e11993ce8f5f0d7c3d7551b8d0e12a2a8cd3b5162d545e16f831a837f069c29e835b017e06faa8ac4691759521e23e9486aa270d645564b558a4a14f429a8b54aa2303ac23d811ea637186414e4f498a7614d45e44c498c823d225b2c165263503dea0380f696832dec5b78b0f276a2e0259ccb4116ca2ce41b28c4896cb0d5c5b2523da616503491e550fa6460e8c3b8550d836e1c7a91ed12f059d459634284a89f1b459491e8f8d0b3a3e2aa85d30b225d316e2338c5aa6db119c5df52258cee0b728a0d141019d00261978009052933062d78cc0a2bb059c8ae894a801b00341e050e781d6190423d912a999f174c87344458d82059c236863101b2111466784d8a1cf05cc9cd48f1a44a0532456c35321ce472a3f3c8f11ede0abc757449196e22a3403e8adc891b1b5c9b6424d80ae0ebc3d0879f09222c12016c0570b8a0ebc016859d049a025c30688ad0fce21743d4848d160920a64148b04aa1316e406846cd88061b34a83c30d249a0ffaa82c27f23a2019c8965503a68a112488b9501801e004494383e299c7338c3fa526da4da040a368c5570da14bc62c3857f0c01223e05f92f090df18a482441fd87d61c2c0d7921f0a1e223c0fe886f0889042611a81f08207040c0fe8108a9ff0e240b287e281c3118c07054fd8ef606a429992f0a5e714941f5850f8ac64bcc287512588224492372c2870dc951fea2b91d10cd9500614c80ab28011976319878328fe11d432e41d984520762a7dc42308423b0aa59c12f296552161149484a24f449c10d4901883a24022d3c5a70b4216ac8704f998b423e62a7cc58b0b0617f2a7bc57b07c917ee2c2857d0bf551d612a9474a9eb0e4c3cb86430ee153ce2d99248a7af1e040b393d727a153c68fb8666a9df11dc98054ed8f2219aa480c3b91202107c20d8ee6a4af1bcc9304a75845208b453a48bb908e238444187d7046245fc3bf894b02ce4f4476792572636167c02b88baa72b4e5473781d31d3d53ae12680970f3d016e125805aa9d315f48a54e138b5a384c70354e7825612e433a8498a597168c1448dd9259617c2a72c7990ccd538e98980f52945538629f82250fc145fea3f917f285d537e0db823903e1223629688fa91032234440518f8726192c3b841bf844a463a0ddc1bf037553763c8878b0d71536e0e0871d069953662e88c2aa9af2a142398bd2a9ab16c435c4e859d0a31e20ddc1bb0051534e22b84590ed2534610b84e68a430844290530388ae11643b29302a53f070494f54cf8fee510a38ac7150e321662a66c5ad09621cbc70354c181d61172a5fcd59298252fc2108425222e012c66e4611809602a406443f785263452050c5510a9a028430883f6a997068ca64c043011d53162618cc4a987132c67e54c1a97e53042d994c31ab2118433494c4a98f019404754c58caa153c2a58c7b190e13a495554c3a986337c2108cdca98710946ac54c1a97e16cc6aa4d65a2d23592a5fd4bf1a7152d602394b4a97f106c6a754bd8a9a153c33a8492a977330c8a443cd8aa2153c1e65245a48a52e62a6854f02561252a5bc7a116090f3e02b83cea96b07ac92f54b38cfe0b6aa58c7830ac54e9e39685a50c5921c60718870824b049c0928129274d1b3e1c886cf0ee152be3cb847d22d50c36059830ca95b11ec0749137294701bca5154ab86fe1d1aa54c5f90bee1662a53c7970c8215ac105845ca94b005401180caa1d743ac14054a38bba0f8aa4ec643226e527416754a18b0a15f43004ae38b5a2b8a55ccb1700fa2ae29c2d385226d3c9e7a08f27081e3cc2076c01901da09fc89b549fa25e527c200468ba0be411420c8eaa8d0f1a2c3438770a6470cfc991549f81da44b2a4ec0ed053d50168e985d1280a01bc89b549b8ba609faa4cc6fd2491525e34186810ee1525611691a58f0246941cf54938f2245aaa48c22d06aa0e72925c0e3249544a61b28ef69177211c4258883114e252c9f78d91225222ea32dc63108da196aa45c22d291546b611680d90f0a18c423691aca91f0c9c301548d845a01f4a45c703020d522623b8641290f1e5c336525780fa4c6c92b917aa90b059c3608781073e211c3eb888311c23de421984b90dc1520e92b942ea8ff1e0ca3f54818f121cfaa3fc22f08ea1592a3ec37d25cd51ee3c5866aa8f316ac44e867711d9325e1b98c96a8ef)) (q (ReplayFast.packedGroup 6 0x262c52e836522291cce96187368a6f0edc1da85190ef21a442a585370f321ccc4b38963129225544b287051ee60e2c319889f115e1b0c18e89568e671e641db83b50a321de4115923b1142235c4848a5d14d21c143128732921308ac91d88a311c21b84361831d13e91b8e1d983b713b24d444f245378a1e25c428786910a6e254c1a98779039246bc8f289090dc624744c880d70716438a371d1e5121208ac91d88a30fae1b8c491893380fa062a371c38b045648ec45188e10d22479448490e301a6035c071894512661b8c4f185e9128524260a28025002e061406491f082d3156c0b4930d149e254c2c985810b1e16244e987790d2208ac91d88a311c21b8436086c313951cde370862787660edc36086c315d105a63b286ff0ec61de42a583b3076a0edc0d2820f0422139c22f81690a7e25244c58973130a2604115838b02ce1b04313416987661d8c1db820f09ce081c3ac86ff0d2228440b48a1d241e0d94451898b130a2384767416986a6007c2c48301063a0a048d792d123ca46246fe89b3129e24744b68991045645540b4835f133105a6484855b074e0ed41db929f02d226ba287c6910e6e0c0428747378ef2156c2a583b3076a0edc29f8a451292262c94f930d0a3208ac4bd81a5041e08443b186ff0eca0e1c22f84e7130226140b386c10c4e25cc53393112789189e31c91d88a1f00942c7850f14ce287414e87490a6f0ec41da83b714221bfc38387050a32284c52e898712c60db429b8f4720dd143e118920f115621349e240e1887e1a4429d81450ef20ecc1da850f0c4e483c2ae923b143a1184117822b06f22454973941501c1189e45d8779114222ac46b884d12b608ac9e28a1d06f2547c0da95290c4e549439b835d25a6285a4adc8bb12c61c1439b835d06c6256c50e81b52a3d143e45d81450ef2164c2c080250b1e162400b83b313aa273c115870524761f84450835311ae07d439986250196274455e8235138a07c41f58463034a143a21fc43f02be2c0445d87790d223c0c2938a5d12c608ac1d983b7195e4fa4528ca5126a227fa781cf2106f2477450e4b0191761de434880250b1e2c041ae836314ce287414e951f036a284c4ad87050a4e08ac781923b055633bea1488a0960322ec34887790b2616042c783b10b120ed44ea89cf04561c14293923b1e463cbc45088d708221cca21fc4cd05fa10fa508d4e10fc208ac4a4443f8ef2156c1d983b5076e284478e8f1b19de3c7c790853f148a252498685190456069410782110ec61bfc3b284e708be261421f898094231a442ad8a11149e3c4a508c77907660ed41db929f261a1464107876309ce28441af894913162c044c24a118ef228644ad8a1116031b040b3822b160154be1d983b508c211a4a0a8a22aa5b0ecc1da847f090e54ae075845eaa531ccca92c7070e0a284a4f4c3850716299c4f45523947a283c4f453318506386288ac7050ef61cda380d3310e01085610a8770a1230cbc16e91152121126e2a7854d09354b16124803701324b12a68ca6713bd09ce2e58272940b28149a88a56a89b0e241c589d8a51b14944365219a9a2117a8bfc6b70e8d3e861d983b50c8211dc22b4a4f948a293c4c64a6794ce048c50e4eb586de486274cc3b5076e282494f8a2a94a73e841448e98940328049a88a52926f249c9a8893694cb3ad4532878314d13ad63be877f14c5299e1d883b522fe46fa4d7c9af14b6298c2938dfc949f293c5334ae992ee4d444c24ab18eb20e92527c52914bd29361da83b71025291652285330a7e2962522c9890a4e261a50fc15f09a1283e32683b3076a03d422f49f9841e08240f849e387660ed4320845e8e93278c3a48fa293c70a8c158900692c3190422b48df87620ed41db8a23145614ac1f590b7212a12d425b90bd06063cba45dc1b72619213e2a0852b14bd10f61d883b5130610f48df459787620ed48df443d887a06dc52381b5141e0ec41da884f1492165c50f89c70a4a0d5479e90828b2f4b4c21e8211109e29240db8a4707660ed445d84590b2e28d245dca4b087a084445d8935109e29240da8a0f036e291c1d983b5090a1eb44f148bb909e292421e81b7148e4b9c52589c70c522ba2427c43d036a283c8bf89a31496271c45d862906aa408a21ec43d1492213c45dd1bd143d213e9868a47109e293c2978eb4909f549c4b0843d149208e40f88145109e1d1c11483b3076e5492427c43d149222ec01280170f0a292c4d180ca8ac3072c38982f70e8510f6a9389610ac210f450793b3039627e44278a1f0e8e1e1c34886af149a237ca95484f846e3e5221ed52712c215841158ab1261a291c2a683b3076a0e1c0d7870b109e287c3c783252a3e29340a2831d06061dfc0c4923113f21d0c3e987d708c21b0c3b287ab1166115c21e8a34909f4c3452385250f0e4c34523870b035e0e1ca9389610ac208ac558854d148a48ec44f888b0f564a34a26884e95630ecc1db816502ce548a522c70b035e0e1c115854d07660edc3b187652476227c445928d109e1eac0b1816709ce2912427c3b3076a034c22f83eb146915869868a47149e149c2b08a4d064a3ad450f4561aa52283c9868a47149e149ca93896104561584455884d1562287c1ac884e9563228446b8ab09eb303d47ac4ab1aa52283c9868a47149e271c1ae8ab125fa) (ReplayFast.packedGroup 6 0xccc402424387660edc36086c314a108965338175035629940e58a2b03fb0894292846303f908961c38a3101c214dc9638a4883971d4c3188a6314b608c423181af25e506ae53283871462038451a8a3d148228e42a581fb08de148c385850f0aba1b0c45388b50c6627844818a6682eb03841d983b7044a1da40ba4125883210d2080c8eb0ccd038651880e109da072c51440e1888628b40e580e107660ed41db84d726a2090c285846112be040409280f921ce111a092c4612702228c4708827115608ac3c583b3076e4d443bf854b0e4212b44fa8165275e1bfc1258055005e12048ad8f8907660edc9a88557074e283c4f186411046513406982190ee21aeca7f86e1024a19dc2cf869f11aa20643cf81ab0739040607081cb088628b41d983b709ae4d44121850b12be0ef4230877f2372189c493848113c6034c08080bd1375189e5268461237227fc1da90e713ee14941f58e4e877b11849c0889f111621ac526801f002e0ed4039808b2372439c4ff89f70a4a499c90f86e313e2299c1de936f13760d844bb450b88860ecc26b83b5076e534c0708243284219449a88a2d0efe072c526850b0fc2228c44f895f125e28ac4fa8a2311c221ac36193bb275e3e248dc92670dc2167c3fc450b81f2111e4af84472701090e1d983b709ae4d442218a2d0396038452683b50c4e534c285824301f21dfc5268447270215742928962888f227c43588a311c21dfc4af89f51446059436193af1f1246e437f86e5005e20b49dc84468a171dfc2a590f30fc224bc44f822f12be28bc515873313ea288c43581650d8618c406c87ab0a1622ba46bc37b0e85208e1d983b5076e1d8c3b292188fc34e049df89148fb71b8436189f48dff08ac918462788860384475952c89af140c221c1cb09d228a21dec3770fb50e16238892e848754bc51741cb839603841d883b70d6e056c268422587660ed4a9541cb92be03840e58a4d1455072e07086b702ce1f84360854f07660ed41de862711ae089412183850f024e740c5915d06a61f4c3eb882309ae1e34a0c87430dfe1c4c45981cb0f56034c221845f141a0d5c4c041cb8352072a121c22502ce090c3e9818a848728741bd878f071a299c11286b702ce153c2698a4d004e007c01283b1076e208c12184d7931227a449f81a909ae1eaa46bc62711ae059c3c0822925fd189e1de87e101c223943e987d7108e189c46b878104520e7a313c2251a36089441186b702ce153c2698a4d004e007c01283b1076e299c50e838d0f1e0dec48482438aa6090c2688743063a1c4ca2681c30c4e449c0d792f491cb038435b81670fc20ec41db88e5044a4b942684909927e01f44d448e581c21adc0b383b1076e235c7bc814509a1235e07088351439072e0d281af12f6072c9d982d722b625da3f0c0e107620edc35b8a1e8fb71e2c01280170e2606d43a184cd03ea04240654225843e089c48c40e181c213d411245e7804e007c0128017138108965198a2d044a03842f3823107e1179e45d80e10ef2009c00f8025002e28ac293923b1142235c4e0862b263e0d8c1f8422592fe0384112836507e30c8c50e4225876203840ad83b7145a134429f82250d221f8438387051d31038607083f1145914de1d983b70d821b0c500448f84d2492a1f8c169146614dc274897f226a12b41d383b1076a0edc45d815f145e28c44878a29145614bc3128f2721b6428486c90bb0bc6179c93e848f07e2478a39bc37326111cce1c2838b29a114de29b89a3125d14de4af80f91f42007c00b808b144612b41d883b5076e25fc45d815f145613441f5852f212a393c03e8cc106023e5a0b4c1c502d1135e06c80d72a4510ee3cb847d0cd505a61d883b527b646fa070c3b1076a0edc0708a3302d2257c29b929f09a2051421d84d68a6f257c519816901c214dc9da8a1c8a6f14fc3bc8225247622843ed88a3104e1ccc0a285370c4e2862399c3b1076e1342313c39514ce276c18e89f1133209ac9a744d78a7e1de4112923b11461f5c1d983b70312135c0b28a508a6f0d7c900450f87660edc4fb9351146d10fe1d983b7126d10ee3bc853f0352089491d88a10fb644a45338ef706ce28741a9843b044a48ec455854b136e0e2c06b90e329fe059c4e5443b92421de491d88a30fae0ecc1db91af0eb60c740c484d702c6059427389fa82d3257c0b48a30877b156c9d04169845628cc3bc80e10ab6152c1d883b3076a0edc0b487d30fae21fc451938124761184268815f0c4e291494f930d0a324c0c4bd820f0ec6260455d84e70876252c4c2416981c20ecc1db83bd26a205a21dec22b07620edc268814502be06240b28976873b1b0c8ad92250dc105a62ad850281c31a44070896914d608ac3bf81691176297c1ce852524750e7645188e1073905a60708a6b12d21a444c6816914ce27b41de88e507390ef63bf822b07660ed41db88a71ee64e0452f8461261a146498181a5041e1d8c521911b09ce059c52b439d8efe0ecc1db839c82d31dfc11583b3076e05a41cec6e11d9e1b0c502416991ca239c453884d1ee60e749fb83571435038634880e102d2299c118843f276a189c1de443f876a0edc4c583650a7e284437f87050a3229720b4c43f01c2143c3bc86910ab60ed41db81690a32293c29b8a1d2822483c45188a11156238446b884d0e66))) (q (q (ReplayFast.packedGroup 6 0x104c21e825104a6095400a8a3b14c224f423482671ece3efca2e807324560a14a7c8329235a2882236c0d9291511a620989dd087a11b4234893c88db104c4ee843d08ea11b451d44d78c62234a234c46912610386128825501c10fbe06c83ee89171234280444784ae09541a4834b04221d94a3a444394a6370c6e0443f86b251ca21ec0f50c9a51d221ac88111f506fe36481be8827095412989dd059a1a34105875d228e4c2c3739320880f0d241038ab1069501de0e0807687e3095c12a837523f50fbe3c0948a87db08e40f743ebaa164d8a0c4c6c302ca1f5c41388e10312456c370814515810ef62d78f62876f174c8f043b589ba0af21d9c34d069218646f043b181d62d7a1d3d3d11cfe252a1cec6e90de21dc21c2c0a925350df6645854716950b0e1428b068543238c01c913e849b1b2c2ef4243a1b23b7c20c90b683fb005c38b871b295107ee865867f20d5016e2e5805a83174e54906407784ae095438e8350804f088c110892a804b3a94814842b2091005e00b89c2803f08a4a418f78802f267c0128183002e007c04785810b12009c32885ff242618a47f2402580ee257c01284f9145901de4af83f1004e01dc19941258b560eea03bd52f0709009e5178027133e01dc00f837d0b1209fc0928025076627d44978abd2412288c4ef80e30c7209ac16188112326209c42181f7119e28a42778a2c824b007c2c4827f004a005c5338a1d13ea277c194826b011e3812013c37d13ea01dc1be80250dee090c00b801f01f20234012802707620edc0fd822d145a13bc27c84f303fa28a45138c2703161b246f187d302c221fc45d81251455090e1928a1c80ef01dc193802480f714d448140778542007c1be858904fe00941d986f70dfa28bc4cf895f13ea482403d807713be09ac7dd8a2f2412277c1d98abd14460df44fa826b121e0ec412682431f96167c1ce424386fa27d413580250db60edc2d5839d04863f6a1cec26b004a1b6c2e285eb1172492c3d0881126ee0f4a126c0250db60e9c1d883b5076e3f5c7ee8fe71f9e0fb41f785c50b4217ac45c824d0fd50df6190802486ef21241cb43338f0e49c2150c92f133e01f44af42438cea45f2112c6c9024907ee497822d070a1e1c2b281fb114a288c8858a0f1122277a0fec02509f2257a0fdc0d908d648fc9f741cb81720a3c74d40e19cd239b2016c7130f1a0ddc9ea8239036a1d0c17b81f0804b00941db83b5253e00b407085930b02072c35c884f03f9072e01681fb06ea0edc1da929f0a56150c0e589870f1a08e40da856103e107f61d883b720c2415c25a902e83f70ec41da905f224a41120e5c5350a562962012c025141106be475866a82d306a42988361111d00b60708a26804b03840d7802d03f606bc01680e102d2072c4c188bb148e14bc01283b1214100964c188bb148e14bc01283b1002e0ed421e8379143a42ec8df9279080e032c51a8479219d072e0708169035e28c43ba802d149214ec0e581fb8c56271a0e5ca491306072c50e83790879072ea899241241d00b60d7854114621a5c2c9858101c200b435c83b1076a42f4851841121bd06fe0928881111906be0168a3282eb3cf483a9071081e420a0b6c5e926e100b6526816902da1184515802d146203840ba852b087a260c1a9837d138e06bc50e8a350f020fac0df89a3126a036495841bf938e0ed44378a4a82eb06fc0ba8a1d236e25fa0dfc0e113060dfc21e41af804a005c23c80cb0b2d05d6518878102da28ac0d7870b005a0ecc1db897f02ea224c47381bf11f614340b18a2926a213c40e588470fae1f6c25c8f7912bd072e5188781039505d65188781109a1f140ba81cb873e08a44af41bf805a28c43c08a2b0f1a0ecc1db889311ce23ec51484e70d761d8c3708691104906ae114942e82eb11841d883b5076e13c446f8a29141e11e424589df125e42dc84e8413242d05b601692e907620ed49ed8ec8805b28c4070802d02da291c52c89cf0efe06fc29a898702ea24ec238822f035615944f388ab14ce2134a48417587662af4a3e8a39143a118c1aa926282db00b4516816d143a516c5168a3101c21dfc0b68a67143a05d40fd8025002e032c1bd92130bce4844012832d0b1e0a844ef828f0356247421f826b1f5e382474041ab88e208bc9df80bd114a442c95f4175938e06fc8db898282db14946df4125891605b2016c175146203841d983b5076e04940d5802d1496298c52d81fb14aa121ca69402d824a06ac5078a65005a28b4385854d141e29941c38a3107660ed4292846f0aba229c0e588b50c5e121c22b41cb8d821b0c37187ad087d00b61c38a3101c20ec41d983b5076e291c52c89e7048624ec29a854b08de157406b865d0c6608bc796889f114a50ac8c988af2216106421582c10e12041c845802d2125049653280e1076210dc242812514ce0ccc318846503fa291c52c89e7127614d411788391e5a50ac05a88a8824b299407081cb03fa291c52c8a5b127614d4231855d046220e4452942b221604920baca6501c205d40d58225073a299c0e581fd148e296429c8986873b2994199863103fa29644c381bf139d0cce5318a5b13d6118c946422582ea06ac11283330c6218e44f543338aa229941c38a3101c207f45238a5914b6279c29a8463275a227c4539193048622d48db8a1d23ba) (ReplayFast.packedGroup 6 0x3a5412e826d0fd101de223890b122601dc1b9882281130a8405c83f1003a00540c1807d01120382150c1cb07e2009c22389d7137a243c1b9836d12de26fc05d87e083970ca41f88027088e008c12a8015065a0a840e28381018e072c160832312210b0619480b9054200540e28447004e0cb41c0801d04a60b041358e0506460222160c25506520fc41508023002a071406381cb088e009c1968381063a26e2150c0b906520fc400e825304aa005416c82a105820a3c7d68e0d04d6022418f832313e50b0621e896e854302e41f882d90652035c11682a1016a03fc88587c310920b0421f858e85b30ca4128825500fa0b641358283245a165216cc4470652095c128825304aa3eb47da8f4b051e20e417d84690b290a862238027065a0e541c0832904ae0074128825304aa005419a8fad1f6a3d2c702828f0112060c0ab85951dfa0b6441c82a11f8d0cd605c8329003a094412a801504d60cd47aa8df5051e02240c18594866b02e4194826b07e208b4013844706a6095c00e8255002a0e5c4258843105e12140448e0d1c320a3c19a838a890b111c196839507020ca40c1831f02ae165494893cf13f911a67e38efd05b20a821f8c3f1004e251c2238353065209440118255002a247c147892900ee0dcc1b68939122e031c49587050a6650b424243f181720074128825304aa005440a4027804e02e42238329003a09441298255002a0fc41bf896f12f20a3c7d68f5504d60a0c3a7897486ef0c7c0444027888e0d4c0e2837b07e2009c3a581a70aba24a4234910b06ed1d2e05c8329003a09441298255002a0fc43a5891f12520a3c40acfad1eaa2464141874f863e0224706474b8e42111c1bd83f10e961f0c01181c5002a031c05c832904a2094c06b80bb0e9d0e2e19480d70f860e2c12b825304d60a0c2ca89b9020e1234a5f931513911d3e741928f1d2911a619480d70046071400a80c70172094412989bd08d2232c47f82831d291d2e22383530652212c3a580d70b1e20b41cb8a068b1f111c1a983970b1d1d2e4258837088e0d4c194891f125624a43a592ae85830a3c06b881510960b043a79490905b0ca4147844706a6205441b82c10ea64aba2c7c447105a26fa21ec58f088d02e600e8015131e02e4044843d01c102e64c78329088e095c1288255030602e44b5837302ae265c1478f011eaa3fa4094946f0b5a0bf47fe40b9924226d44c7891b01720c8c48e4921931e246c19484470046095400a83f106fe265c06381cb12d524760e28721088e266c1c087e100ee268248cc329123609ac492443d887a267248ac42d206524464a8807d131d243e4de80771399243629d9262921301b482548d78176461a3c7c78f0d6e235a483c88f03dd24061b692e68c3702cc30d829c91f70d549b548e58806185c3a248df8c6218a474948cf81e600a245dc37f036e549a45ac0c5264d22be64a8118915708cc10781ed0bef030c06281708a1b06dc28645f5a626116ca5140018002001c0a745f3825612622ecc0470bab02949ff425f8492097a2b6c5f50ada17ca21ac5d50bb1089621a8224802f005c2fb4715802e1c52454c01729e106ee00b81ba9127005c90a4891802e465a447c01725c5223600b94a883ff005c0ff488b802e3cca042c01701091e5600b87949103005c8bc487f802e4712437c01723ed21ae00b9098909f005c8c64177802e05da0b8c01702e105e600b81788053005c0144599802e166241cc2fd088d20b61bd89d68b2b16542c185910b1626e418f89d4855b111c1a98329051e27bc416837300ee0db44ba89fd055a27ca416c44713de0dd45014825825219dc6c34823920e24343f0891090233d6c7018df2855b088c29987e1055a0f2a10ac2130429201623086688ff3160c2c58600887f1dec21f47e186ca53f23edc46112011f4e9ba86388f8b3e4c68247ad8b5e3e62399c79922d51c6e2648c22846308c453a4717845a50ba385c55329e91c2623b94a68dff1e1c62f46f1814e4c8a374d4bf19ed1b96a5f8d468dc752fc6bb46e1a97e368a365d4bf1b411b26a5f8d0e8d7752fc6d2468d8712470a32ed44b298118e630a914e8c4f0a249ee405d8d0a01722f5c5431931179e14494468b2f08a49e24593a8a23d9a2c7c379137d11d67aa8fad05060234706444788ea111a2c4c47725d1160674d82a31d0506269c08189114508f611e856a8ac31e348c2455d940e069c4be4557891a140a29cc84b072d14de0db92768a4711c499685628a1b08cc0ac81f08a1719fc5b086be890b088c95b447584a209547f5446992f202e449444478b2a160c2c8858b27e50386a5280e0887b24b403e895c88270a0c70d432993ba094c12a93630652277421e841308ea1212194c9dd0a160ca437384690a1a11ac23a894086530ca44ee84470dce246a223c44701f20ca44ee868d0eba266c128802304aa00549d480c7054a263a223c50b045e49a4223825704aa143e806832f1fe5111e4ee850b088e095c12982550d1a451c166876527f62852286c43d04a609548a38a3e888f08bc934843d06a6111c50589bd04a2095428692b505560ac47ab450d84a2095415482af1ead142e2098329134911d61298255228d0ca64ee825304aa451c4ee843d0dce0ca423a8469128211ac51f44758b06162c12882530bfe5172194c9dd0dce)) (q (ReplayFast.packedGroup 6 0xa7a375c6eb03f9277611a81e5018a163c4ad49dba7224bea4ecc7952441275e3bf877519492756054845e831f063c4e149d39bc2164a4e8c0a727322c2a4e7c2e705f6050a21cc43910f62b924e6c2e10f29272e0c9819f067a1be24e4c2e706a126a64d4873e9123030c44849bf8c3226fa4e3cb9509a11c7638e938e938b1e2c333497d83d225f24e1c695019d25c600c89709383079434a8c4701ed26fe19f829a937b1a1c8ea49bb834206740f741018f1604024dcc20d043204624dbc88104f126ce4d08695038526be2be911693531c449d191be934b130c59945db988a082c2ed49a1822a043410d45dba79616142ed499f8b4651ba4cdc06704fd1b4600c86d09333091c1f0499185ce0c6a4c6cba1177654645da496b97424dac5da42bb85760ca40f280c512d5262e2a991cd237d256636b85028da70c5c21f46d1801e2562311c6d10da6166226fc62309a2137c28149898ad2140a4c3c68709a126160249356930704ec8ea4981867a07941c0497f853e1634172497da29a032c0c0869492f7185c21f49798f2615aa4bbc58d0db125d62be8f2892e7130425f90a0928f0aec19482c5052e251a4b8c021030125be37786fb087d25b66f0857d233925ae1c9817111e1257e223884f12bd25a610682190241259e3b0876f0ccd23b6476815092cb05e48574963a6aa4c9a0ffc4470f1607fc333495f8d5e1e243a0495d8ad212124adc27f111e05dc10d49598036224a4abd4a1053d25561088953841607c24a1c95112862cf24a8c36306c22d424a7c94f06c60d845ac450b822a142a4a7cc5d06ce2cfa23ac0a708ea4a6a2eacb4d06c23152285c0470d0617544404475814e11d40f3806b0a152526074811100c61d348f08893037223fa4a3c1710e8525160178e4692870d9c62c494189ca0f8249fd37f04fa154c64a493d80aa171c6d6411f8476047a49dd181033f064c0cf821a92731a5406549378aa6033a49ac4410ccd24c6447821a925f1cac3989024925b24b4747859d1d1924b62d185a91dd524a61c782e30d2a00a2492c929124a249a495cc0b151d24a67b28f6b082e3a0a493d05f2092105c75749258b520acc581812b1d51248ea20905292433d9c75382af2035247e1068219023d24763ad87690cd5246e398872f21ad24667f7903c922f3dac7fb82a720bd244e2d692a48bff0a74a50829d28061614a7685fe92230d1c14f41fd871e07f421f490f8b1e3252485c669246e2e4408e490988f644e247fc39102e6086a26dc4db0d1d23c611d80e90435232e5db8a7f176a5304a8a452187f21c64290845e916316cc300488180d6019c10d482d8422466487c864508b90b6e2608039024a21544648851103204a433b882d0542305416d48718512330241cc03503a24522416c5af243520ae2608cc0904716ac91448218982227445881248baf175ca719312902b078c10d47a78efe3e2489d8b648e0b190c1c6823f01d21c1435294e48e0b499497386430f320e3419e80af0e0a0a7c91186ed29411dc6057821a8edb1db49bd8c048edb18a49c6475f9ee241941448e2a8e9f10041ff86170a391a0e08a850a8d031ae43a786810d061984331843e8e9f51b435c4247848e242221ac24708690e76123839c81ef091c07b474b848e546a3a1c2472a391c16123950e8af3091c2bc46f9848e5002367c247231d1ac612394308d4b091c9c24695848e501a343c2470d0d1a2612394968bcb091ca0745db848e43aa2cac24724a5164612386ce8b1f091c81f455d848e458a096c2470259156612385e48aab091c3444553848e4cda285c247110104ee123813a890b091c8ed42cb848e0b2a23ac247220511a612385da8883091c37c443f848e1dc210dc247043510f6123890907c5071e2658b32824f049c0e38150881309ac43844058fde1e8c6c843f1806247ca1c5c03110550dde2d58694866b1bf48fc4247848e354216ec32f0a150b662208404858300ec47842ad806e2b8a150c5ad0f4d02e605c8b5084db00e471f425d82be547a12dc03f01960064046424784b615542ac824707f9096e12d85530ab211fc136425b84b615642aa825d07fa350212dc5590aaa09741fe8415081e0a8412d92371b090a863b6875f0ccd0a46007910684bb1d7c123825b04ba0a446cd840f1b090a4621384151ae509b61368421082a364a136cd9b0812369a12ec57d0b22163491b88a884b7096c67084171b35096e216841519b5091e2be85550ab2466c1ff914b048e36142168cd8848f109c2148ce0839712a4342870d0e8503861e083bf001e455a063c53b120502e6a0b8b3c81131194a3b40778ea24f2413e40278d621a942cc40238cee1694396860d0d3e23543ff8819001100762619246802b072c2238089002a008c1b6832312b1005605c801d04a2094c12a801508e9008e15083f1017a0a840638329052202240e5802700ee091c0708022818f02e41948257003a094412980151f6a3d74135933106ee0ab2011c0890542072c05c8329088e008c129801504b6031c0f583731dfa2564135831f0559096e17d8e6e848f02240e580b9088e008c00a824706e6031c17e8eb0848f0ca41298959063e27bc13588391f8d038609480b906520944011824704a6005433b82dd103e20843e780e1018e07140a5814d04b612fc7b540e19d06) (ReplayFast.packedGroup 6 0x52bc59a83b7057a107480b833b0ab210e21dbc11f294237849048017014e2af48fc85b32942100476d42af802e45ac3c58733023e029c32192090ba609449ad894301d248841348ca7295e2cd48cf85e11ece406c81590551c460cec80682fb0cee3c3c2ac82db1be109de032874c84a300fc4a4405b8756016a0dcc619087d047e00b811d27ca475c15287e7023e1e442fc94930cd617fc31c823b267d047e0dc8017023a475c1528923123e4f948e08ca7023e52bc904827704ea23c428188b1267e094487386cd26921472128d36726a24d241868eba8373005c08e91d7054a0edc904811f823a528414e93cb023e4cfa00bc1b90642005a0ffcba106662ed2013c2af0549005e013811303721e4423e8461064a1bac128919d233e005c2be9293244609ec17c82e91bc20d2c0ff895b11f51bae01381b9064a044c3c8847d08c21bac911866702024f84a2b90e512491bae37e81b8804f009c37582f905d206f44a081b90f224d549499223069a22f247dcba1176a23ec5cc494183721e4491186670c7a0be4a6592cd03791bae01382af004e480c904866104a206e43c886eb117924d62db91169183006413c4027804e0a92363c2471282086a12ac9af0539009e23d912f04aa06e43c886db0ca2005c3f389350dfa488c33392bd04f618f4a018e15004e004400c90fd13d2167c17d91bf0bda43a41e088c1095a130c3fb86c704c647fa49ac9890fce06e43c88255002e043c08b91e1241226fc4e5933f280624d24c4ccd31aae0acc6824981a3324c9a4b6d3452a0203424b3c57b1a0122b61fe88ad07fd22f614d8299115b15f400880d08e7309ec39c827887c70a6ca748298869f26fc4fa838f086a27d419e843c837306e44fd88ad037222f48ce847b0afa42cc1f180492526203c17c834f03fe05d24add0211c360a1c7db48bd915a0abc0dc48ad87c6259c0dc8251115a46740248115021a029c4b6857b0afa0a7c0679223241206d4876895a915b11ec89781b90a17203c8df43e3837216d4a5091a3233e47e40089209053a0abe17c81bd915a27fa0dcc1bd037211f407c88bd0202259c157943f1fd64994a2983e306464bf4a728503192a3e0c76882fb09a6385448c93b90bce00bc77843e387c60c7c8728feb021a11842858c9505a2249670a8924926f50ec819492597422eec4868bb48a17045406180c503ca26844db81711c2a26721f1cfeb0a060cac0bf89a103ca27bc1c042af917a24940de83e308f644bc45e8967020206e423e86510a16260415743e3814e0954086811508f652b449b829d001e16141f142af821a045407c8989131a154c4a18f5f2042386c14482ae931b3ca42be92390b0205d24c4c0a704aa05c40628943131a3d7c81082891c35260608689810af1142e45e896702024a4c4a681bd037211f423d832b283a26844c0850b295a528ca8b89f48a1703e428593e312863d7c8108e1b0bce4062285c0a7021a3ca48d5857d0b1a142ca2293930d7122f60de81b908fa11ec07c8663246e528485989891fd6499445e92fd192a0bf49418deb137250ec2088f651c423d8c7de49b99ede3f147b18e28917b262c7f588bd06ea0dcc64a928313c226e44f7c1c113dd2786281832b02fe1b5ca8b498b9a56355c1538d04917b262c7f581151372083c0f28383070226cc38888bc937304342bc45cf8b9e1b624c5cfeb0a060cac0bf82fd072204544d081e507060e048af89b2931352840868115166a3784794920923f2142c2d885db8bb60c1c1a186a48bb7278c35241bd854a06e423e847b037a253408085db124b24044fe45db8fce0a944c492bd225e4da49aa89b907020cb419d898b03064a74478831f2786039c2ed86070afa27a470a82fb05fa43f42cf91bf077e130c25689251e22376c782498b854a1f9c1c0833b225e262ca51831b0655262e282928b237d26269b489b925ae03a44f041bd854a06e4a5093c3037a2404382829a837b198c0dc89b9054a1f9c0de833f0cc210fc4c49209062e0caa4c4d4a1054a06e49e5811906561b5c4c441bda94211ec152912f053652748fc85b3237d06e623d810f022e262c8eb8043020203442be89f7037206f44fdc2f925cd06f602180d1022615f4407825113f606f444949fb822622b44fd8085070227fe8e59023085a407a4fdd33f112710048df41b9815e0a7c14e81b90c86224a4fbc967090a4e7c10d498b82261f9c152898b071e0cf408b810f0436064c08987e7054a262c1c7833d06da045c087821b08fa5074195498b82260a9408781170fce27dc4fe896704aa04041c089fb04361f4c37c80850da24d1c4c549fd8e0a4fd4a7249fb854a064499f832b062a46aa4fbd4a113c60a6c14f8393293a4cfc667821a83ff07fc2c04937814e2c2c4b2893693eb0a6c14c858527f116062c08c5906ba30d24f9c78b0e8116061b1835518850abe7af90211c3640642d18031117d0aa69998581055e0aa47aa47e78fce3d7c74f82b3204527c66448c29286e2d2a4f7c91706fb2d741be490992162424335863d13db42cc76d49eb8f1623ac33649e98b7e171c2e283e31f75156625685588873134c81a900b09ba10e481649e78b524cba4f0c23513c11b3e2e785d30d9e1bc48a349e5842e19bc16949e3815e4dca4c3c689130d27861b986f8939327241c049df815e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11f4063920900ee08ec1d8801705c114fe03b823b018e0ec408082af2942047448590b32872099a23dc27b12ce09e2080c077063e14fc03b80c7002e11ec93294af01d24a7491084610e0a04045f789f5181227841ac80c5128e2fa223dc53f04d219ec03b823b018e0ec400b9457136e09e4a439355001e4de423d45db93d2300a29fc53f063e01da29fc0c71c2a19a423e920900ee08ec1d8801705f211ee97382e08877190ca2b42e194022fba157c32700ed09be3c88666835f02c41ff40c7834601de03b88eb018d05ee007888126f21d1a071c88104f9031e063847d102e01dc3c580e3072205ec28186d702fe10fc0968711131a1aa4a55417b81c6205c0bd80c708f611f49b481af08761fe48df41af938a01da0bdc07711d605ec089947b00ed05ee03b88eb018e11ec40b8077267e27145c88a0a818f01dc3c581ae80ef268c170817b0c8618fc07180770cc20abc06392e713f638541378f82818f01dc2308017018d0abe071831d05c24da40bd80770cc21184320876901c622b4a2c8e1480ef0b840bd8641002e190c31f8077055e27ec336407785c2047400b817b0c7e14fc03b85148a7f0b840bd80170cd204748cf86410cd914566048c03139614fc59342e19346205c99f80e302f61da462486410c7a0b8408984010a0646fc0bf943485c305ec320863d05c219a45c889ec85c305ec0398641002e19a45c8923313ed09de342830682f7038c18e817a84df240464a417b9372205c13794a125e2198c23e80e3072209dc086919f246e045417091f90b6205ec93282751e521a0c2ed417b9372205c13780e308fa198c97894a104ee467c91b82e123f216c41c89283001e05ec48785d926f25112170c3910a06141436b848d02fe10fca8b82ed05d6268438f851509a109de4dc881704de528423e847b04ee038c9b487f905c2527c8df47f9a9e627fa170c017102e09bc230847d04ee4da44dc847b01c60b844ac951713b910eea50840107fa00648e98a9085c352849418019112509be47489b9102e10ec13b811d246e467c07182e124124d6c8fc91410b62011c1378353288909be00b881704de26bc268934906f90b8640b89b9123a09dc08e92370ff24f9c071839125f6243c8cf928313220c6ca8b82e1141a2cdc5034a0d818603140144a07940e099a13bc9b9102e2e4413b847b02264cfc505d4a1112509de99f89b91722038c1c88a0b007e04443a680cf04ee12148cc8eda941726e440b94a1267e2e445058abd08023b22505c8172382329c4dc94a1267e53649b390e70806137428e4a07a02e107481149b9802e521c334846129ca031a456d4a3102e038c4dc880f152222b48df49b9902e528c071830f1372140c28293511eea131c18349dd98122fbc50389f49373005c1a989f4935f300c8ee8bee84df277413789af1371282629d8bf893bb09bc8ee89b8920308d412983910032039c0bd89dd0231205e19080e2818f031c5f7466da466099a071ca090cda005c5f792e7047e1c141bd82771202301c5f08bfb17ba30245f486c30eea038c1358707102d2826192866d002e2fba4f5c17d112119b61ca832b0cda11f423080170666300a336c6fd13d619b41ca832a8cdb282400b866d08c211f44f0c395140a27d2336ca09002e0e5433684f313c119b63368791292651fa336c6fd24121e4400b866d0c822802504c9a3141103b62bd857d01da4e6c2a9829e941308d413b80172466031a13bd511157a09dc1d84a0198062f745f08bfb22f609ac50040c79806031c604415582aa05740144a0786b22fa2502cc0906ca2c9a501c6c10f0228941cc4a01a32a492a4ffc5030dae50d24fec04121fe0582234c67b08d127de7648e3d267e50324edd0af13b527d65f7936b180527be246931326a127a61998bee86a30c3c400835093c3302456e8bef164e15145fe49dba626195c1ef49cb97de36fc60149b9982e2b7c6068545165526ce14482831fa909be5f98bf715b62fe41378bf0935f14d49d5499d8b3e17e24c6c115070626ca45fc8bf177523ce26988f292b706ec28d49499f0238d414490809283149429e8b1c917f14ec45f493d97760d8c5d04925872205dc014821b027a0c6a48fcbcf0a622c7a484cbd915b22eac5e49485179923c634486b8917f151c58f48bd808a531a405c1672739047e7dc8e1c802f005c08f86688bdf171c2f78eb28e3b003c00c92f701a11bae1c082df06a118e69448f4a84a3168c12845ff928606d42c04251806209422fcc287127915667a78df8887315ec2c386b884a30a2445f411f84a21e4408f801712110ef6478875080ef4d6c03b4251823e48dc12842af847e1d42128c11f233e09441578f6e876f0e04173871c84a30edc12892650ba6047c00b8076876f0edc1578251023e467c07c8937077a3f121dbc11f04a2467ca2981a3023e005c128919f13163fac088874d13b61212157c11f233e0944157841d126d0abe128811f233e005c2c94251a942047c6f08f29241247e42cd85b10b660abc00b916b0f161ccc08f80a70c8648242e9825126b6250c074922104d2329ca578b35051a02d481190331c52419c15b833b1016405417d88270cee156478b8e2f1be10abe08f94a11bc23ca490491f90b6216cc157801722d61e2c39980a70c86174c128935b128603a49108ca7065a) (ReplayFast.packedGroup 6 0x232a189c313004a0244088874d090a0d2c1e2806502260184085803f198e325400b81e50aa606dc91c87470c8e19743e08c3712dd0ef68f481fe86970244012874d022212140328113192a20b476d431381220094088874d090a0184032810b022600fc663933f002e033c9bc8553105a46ac76d880f134e3fac3a38603049a0c4a18cc9430a290b8631c8fc4855f07a40f2821a827b00ec9134139827204f2136cf07202e40944109008849b2dc460385e91809078608b83fc837b06f47508915205d06f60de842708523aba0ded05f08563aaa020cf25008226e208bc61312f5023e309861712dd01dea6b847108de2a1a012c091004a011445e80770faa130c8a8933f21fe2b5c04781e10f2a15f403084030802328c08b844b05c2145c4b74117a382045a03bc091004a011445e8b9112ce01cc0de8461268e2b5c99f880f198e01842be85b703c248f4200829d283e0a9439a943523da01da0f0c68b124e10b420a8ea4837b02440128045117a470404b87d522a24cfc87f8ad709861e542be874f0806045e992845c821f1c7430d4097821e045c04b8eae822f10942058ea4821f3a9c820841920a5025e2069048808714f45a840419e4a3cfc25e90dc804b010419283210db627140128091083e043c230933f00e6025c021830105f20bfc17494c901a2481c4e581bd0afa100420184790df6482c157409780821bdc02089c5004a4cfc0488117283e13cca0683ff012e0bec8ef89fc822f010437781e10dfa0c9419089c5004a27a420f846112ce01cc23f844b012e0bec69687e70bbe0aba04bc0410df61bbc0f086fd06421b6c4e2802513d24cfc048826d087e185c1a283bd131a0932020c9c5004a024420f8117267e010402182f901a2025c2be941f080101064b38603138a00944f48091267e01cc02082fd06061f9c1a5941f063215841ff434b8a0a140c7ba92bb0316264c5958ab5164a1e9c5974319a83e26040c589931662418c82e873120410c4e3b690628083259c4e280250122107c08b810f08c24cfc8a8807306260bec69683eb00820cac41a91bd0631010617589c5004a0bec696840700820c74449848d0eb61d8c28087410696057c3b68b3720450c4e4e2802513d2107c23090ff267e02444b3807306260cac1c68123106a186c15283190f36507ca06840128be16142c68617087e1b642748bfc86332714012861b054a01de603864500ed0c4e08b83130632507c2b3915f07fd0c661c8847f0a0a140c548817f22fe52ac7d88f9086270c741c886d7283e159ca0683ff080244bc30b843f06320c4c170830723321baa36bc39108fe140c548879d08961b5c4bd840293e328145f749e9883e4cfc4e2802508924a1c9764407a47a101a4f0d4db061927164e292d91d5d271620889c493bb47bc96749c588323a824afd24d239a3d6238ed335225d0d1630c9323068a0a7a368c4611195177e47585df12bd17fe7568f1520ca404c81881cf0e5a24fa136c67b1aa609b4682434d9e1e12fc82a41bd837a1c748d586d10eca23ac2ff834c8cdb11fc22f8407861a536c5864097a9920ba40218091138a0cac1c68123074a1c743ad84070cd9016e33b8129012e183402d49d795920d6456c49cd86ca30d24e5d017204a3c1c97c900884db171c142826d23e600dc737466d8a0a4aec33649c796ea2e045618b7f16d6379458742d390fe0b4a4e2d4c90a061b5c9c149b9a14e12fc84f49af8ff611a24d1d02b201a41544108f0e932707d40c58b2d165e17a4587499190423d724c6cac700c62afc07482d092cf005c04849658ef611b223acc4508e9221e018888683fb1e440fe43f185120fc246fc46511bd0aee06182ba92b34fc44b2482180762082093c035024d22ae22388aa927f1304a3c486b8dce21aa322c77d13ad14863228520924b1e34a1e4911807a264a373c6e7002911a61348468921f0eb496246a587261a92485c4c518311bae9ec86ea84db171c1364901865e209231ec63d0a822d8a474d3410c7a2d5a456cf6120660acc7504893a706249243dc427209d205e902887b29651fe63cf874b90a20eea20fc41f1d5e4974753441f883e40ac2159052883f109420f90328e6b140c28289ff1eea16f209ec13d04351c5645f8bb524c62e82382cb1717760d945d0466da67e43fc0478503090a41b49a481c28c7f19b431f468393e2314a337c223284a4dc43608b8e8cdb2e5c1b28357173d18fe5918b13162918f62a185471941188e5ea8ad317862e942a28b1e87371dec39a839a8ac7271c1834345868a0c1a29fc357188511f67128fc105063daa09dc13b0e95104e3bc8cef0ac50ef699f91510e2a100a18dd1d326ce4a5a170c117021e086a157cadd17de30245f08c030ef648ba0bdc623087d0406134867b00c64bec44040ed939a0c6a063c1d31d2101de56e8be1245e300a00bc01716e2040415780c700ee08ec17082690ba619bc33d80ed062e47e497894a10b620ef43318661087e05ec93280e90d4a4f0c053891082f709a433d85d304764a0c0738881253a24fc64a817b2a190ef6134867b04764bec1de40ed82020abc06380770476526c8e8800f0032039c932929d019e03b48fc42e180ee0c7c17043b19ebe104c7db42e1a412040403b823b018e0ec400b853f233e0474191847d05c114fe03b83230a7e)) (q (ReplayFast.packedGroup 6 0x7e611d880f002e1e9c08e8121220a25a402580e701d624a40fc86f91fd51b46407846114ba1e9c08c8e1501ce03a413c464f901e005ca47831f0646130c0d1819509ea13b411d80f914b6012c52e92210422086407380e901d6273c4cc82790f2a385432786d10f4d29768d8804b002e48e4086857b019e11fc64a94092655296e0d184f5023a203c00b948f063e0c8c230929d01ce03a413c8e150f4d296664485e9190d27264e483b72745295e319925887fb098ca2183fc86970e3c69a834b1aa5224e5d68bb711262c5a161c67b1a26358467d82c31b612956600852f1811294e11188de94a340cc833901510423c5a527d03319823dba467c2170286233a2ffd0630bfe4082293cb7916f6149c5c0441b883640ca504d36b141120467058811055637da526ce6b084e399a525cf6d198240c251dd01714763fb2524ca49205d1b5e36b8e1c93fb033402389fc932326447b08f091f4a402a4c8ccc113223dc2524ccc11ed5291e3a7851a948b12ec257905a9337493c4cd82ce88d72d4c5b1846b14f906660cc8024895712ac2684a439dca37441448e8a93733c3451189b890db2da45b68b7310da2de24c8ccc113223bc2520ca6d156d28162a5854f0aa2324a381c469050103fe116870301fd23a682e8f6b20c2415c789859f256518f647493410c791dde82b84b520c1020e3be877716cd001e3db800701051b9e292853b193d0b7615182dc85a71b9c16948878b5a221a011c2ab004519162ad86448593185416449ab802a005c4d5435186a209e24b6c44912d924a612b89288d0316c434048e5815223924a8c9511409177e2ef8c12942f2f6c1998bde895707c40d881b70955257e51294db12bd26cea85861a85930b249e5450f8a1e406a0bdc75b02f5156650988e880b301142ac8a1713660162324d12b08b219241f247838d8a3d643c1434d869a413a51fd0571e2612e48304a15802644323d6ca150f5a3e3c2cf8f8a89b712b426d4a3da0623c548328377202528ee7b090291e123f24805446d88da2d1251ccc750bd231da51bc1a3004926667c889988f3b0e8c3ce417d82fa140a4edc48d13b50b3692682cd294615ec9d24a359ee23f1c1418e2a946713a49874a31821a2c224a9c45d105a254a517c4c12055158e2b192750b9128b6878847308de2a92515c2cd262528a65148c710a622d1a514c52b0a862d22513d02d206a12c48174a25a49a0c347ac4a23a8ca2886259946887a7015c2e284d307a5282e7b0903105123872435d0ef08de512226dc4db060d0ffe5aa8a0b07fd0b3692694a310d651ac16649dda04a3c1c81090172012167c4ee83ba943f5184750841b1d4d28766ee8e1d1c32208471549cd9ece41441448e228a7f3dac82e82891c4902e605c853f139a0cb41af80b894373154647836516991e0e989827928ae019c22f46458c8a1de43c18ca8919f03bc46749419b9616b41328ae10541247e4a0891e8b9317241834a198c66054a50bce4d05063f42245c48b065528563d685ad0b46429a4d7c9af04f9284e2a18541164514fe29f8c58942315042a18b5087ff2d541ff4a0f95e22ebc03e8a9e8cb317a432c4a0b8a56150c5ad4a07836e146a500cbc306662e8a3b5c2eb09b7136c71b47698176040a0bdc7630ed21dac0bd468fa66a1b1416a44db89b62e5213bc68f04ee12a24ffc617216527f60f3893893f723ec5b849f796e218ac5dd47db97fa313c54f8c790fb6318a38ac7050e2927d638e8b7093e3028c22f49e9a616501221ec4510879275e6188aea93ab37847f5477181561dc24e5c3df07c2161499e49c589de0f824dfc58117de2fa41ac8c08927b24f45b84943928627c24dccbc715062e8ca4a8bc093271adc8b0486f90de19aa0dfcb6b17022db45ba8b79037e2dda4c6c791002e261e9e6866692fb0334065801912f926065fc8333182d25ee5bd833316dd0f6681290230e56407a08bc1171cb105f60be83d892f313ac4c3930e92cf028c4ea46d98db20a92359ce231ece4144438902a831308ac0c443d981e60f620dccb3503723ca2056c0ad08051a9e35386b30b31253e4eb8aca924f1a1c2514915801e0f92480ca8126da2a1247bd36516f9232e19f949d137d22f6207904891272eec47b8bb281c711a4071411b8482046a3edc0d925b91e9e8e3896a8903005c240476fa9d61fb23a6cdf52552387239ac45d01e64a0a38ec0bf017a29da16ac64d05a91bae53f847117691b6600b80cc85ab03d416a46d7998237d2350c5d32a0910d621f84350db11a6e1b68123161501fe019807e8bfb16c42fe46398d4215c434d461391024a0a2f5c0e92795118e314931c869718fc59c84630bd20d2c61c835f18c1116e8e6845a8bbf0ccc5fa45cb98ae17a462a451597762e841ac8b9886270c4c1f2448598b2314c2938c5088c718fc59c85e91675101e3ed8406881b103423884631531103662d8a9a880f53ec85084251d7d0ffe2f58b5687fb16b487043eb929e30445f88365165107560ea8ebf03a639c21a5cb3b168507560ea81cf1e450c4e3fd8434856f02fc15b4025862600941a58d57166a34ac306867b0e9a019469d85cb07560bfc18082f919d2356c69a82e90b4a2404699434b86263414012874d00ca02440898d450cf61dbc1c8838d0222005c07c832b25822e444bc8d53050a) (ReplayFast.packedGroup 6 0x1e347ef89a88b03090407584790241158ea2f89908a5353dc88b4519980614a4593406d80da060222dc45b20a112ae2058f6486ab0d547b7445b9ece388c2f39036876b0ed42684153942e177c31989810c4a116c0a940e181c213a439d415391a2054c5f9445b82a628245f943e7a8be0ece52586d71a2e33042f3902686ab38a42f3903c85771d94378926a815f0efc057417d82fa223a057d45f015d09b627483e082fb014400b817d08fd09ae8de850484771db4528414189c2260a03fc72f125e419a02ed05f0e5a4182028c05100fe01743ea92c080bb014402e807f0cae03141e092c080a3014400b948e80a3068c02840af97fa313c61d835507cd014611d805d00a2055c18f83270646047406280af088e01fc95580b50306005c090910525f603ac3ca89b704d6050418082ed1c2a2dc41d98bb717422e0c4038b988283071471b81411346158c1d9826d10d64ba42c040af8476014402e8157063e0c9c08e807f2556005c0f282bb05fa26dc28c4051815e01fc32b92ab021a017406180c5038a060c00b80f902ae542417e8327088e22ac2bc888f0e8606c40db805104ee3e3422d84ab0d1e541c7868a2105820ef4818468f96163faa22dc45b17fa14ae2958c008a33517c13540af80fe195c955810d00ba08ec0ca819d0af21d0c15781b7064e0c7c28c8307015e1dac7f58bfc8a33005c8ce82e90afa3ca472c851902e9195e4dd805c8c9f093432788fa895714fca328a4884d72ebc60e83bd184a09ac7e1448d966e250c389878d0e810f9e63a8c4f02b212aa0bdc48d0cae0f9a058c44b016205ec10a4627962e2d3c2f48b4c8a33180ca2f83bd09ef3fe483290132062418c78a84c10045116e712905d0c4e3daa1deca39175d0b4622d868e80bb068c19387d30476065402e896905a201244e142d185a208ec02e92fb220a25a400b8603077a38545b843bd863e26da168c34b06460b421a5c0170c050b4611d805d12d2048407592fb220a005c18f89b71c2a2e848e38b17175a294c5db405d832a1f4c11d80170c06017402482f91ce60c8c4e187610ece1d041a5405d8646005c30187d3021a065403f823b01f24aac960869513420c7c64a805d049a0b44278847907c2060c7c68e27207613dc7b642d188c2005c23f82d1011338544bd405d8fa632540ca819d00fe4aac96089a104761a5400b810d077a13c423c808928be0bf402e946514521584508408982b2313c63a8b4718c60d8404443bd863e180c23f83bd1c2a0b463c182d10a321b320c7c047031d1f4e11d87d309f207e23e9c23b023203ac07380170c0603a403f819d063e0c8c3e9880f06020be4a2f818b168d1f4e13c85ff9c2a172658b8bad238e2edc5d08a5316e1169e013824d0bfd145e8668e572156179c7ce44f780ae45b21a3c215068e06e2255c08918c5095e9ac9142844b2ef4500419399164dac62c417b8a2e100a0accbfd0c5231d2080cbfd183a30ec63a925518f10346606936b17e102be0578139068625fa043cbe917fa2f845ff8225180102160bd84e680ff01fc043815901a2111c042810881a301fc0c985c90216021c08092c1055d01fe0438257018a08ec0ac84ed020201fc06882f9060215fc255407f810e05642d3807f25f6042203fc323010e095c06285a7088e065408092c11342223c028810d0e8613d400b846109ee180c256818301f227ec7c6864f141601fc71345a7802e13dc30181950202095c04392c109ea08ec27684ad030603e40f289a113323e444358f8d206e40ac711805700fd0c665a6846f1695021e18f81a3010d056e2d3815b214e1694852415b8b3a167c854414385460ac480040878b9208ec0ca8087028601244ec4143810e005ca4784f5020212b491087d30d65021e191801702b613dc27a810103061184043830105d2273a043c5c9021a0c8c00b815b09ea13b40438101258215e40a186b706321db481149d992d2270a3e9c0eb10d5064600b85f680ff01fc0198d30810f1724043810b01d603a410c82110476005c27a832305f2523c4db8e1525aa1e9a043c5c9020208ec3e98191010e4b044e147d38202172411d84ed05f24b041a9801709ea13dc0ca85790c060484230832312d6385415e89d90fa60cf48e68a30939f180c4e749d98476005c27b860309ea0484230835312d6385408085c925824cea4e7c5271479262e52c8bb48bef2e0c58b8bb7176a295c5b845c98346095a2b1c24d147914a62948c0089ab16ac26a45198a261462293c64f03fd0b6616c8ec11dd6109c77242d985b2429421490da85b310b4215909e828713442e485130ac504fe09f814284af13d411d81f9802e07e408e41438162144c16c4101834604040ac823b139e050c12b85f7247215fc16182111f290b0e3a182e703e206c418f82e4828704044e78159099206542619239101e160c1618307018a07940a189d8858704044e792390afa203c91b819509ea05642648183021a1d0c7948307095a0abc3b0876719461f14161898b0e7e149a4e7c10113774d544dd4101833a0402494c5a30b3e16747d5471993ce3dbc2ce8f6c85bb183416e4519901a473414f87190a311b465a68547191d193e52c83330b9507e6a0581188203005ca47831f0646068c0ca84f509da132411d880f0c9e0c1c36881f91c2a08ec882810104f1))) (q (q (ReplayFast.packedGroup 6 0x1aac35188a8805b00b4a554087828605d2016c1b1005a021c97e832a810f1adc97481b1005a14042b48201002e0e041a3878d06fe0bb4a6f81cb13dd00b618f820106aa06c42c4820125d215a400b83810d6e13c46be9109035e060c38d8347005a07141488b0b258239cc0ca82ed127203dc01581e51f0e021c2b785af14750d1e0d8864325d208042b4878d06fe07d40f892df04220d1c92740879e1a05d47c3814304ca1fd43e7814d0a56021a1d2ca4f224a40a4213904487030054009801b229a241a1bdc5b323f106c610081b106ab0dfc0fa42a3877e0f042bd8914836306c415192c106fe45fc97481b108f24534100837f29be1e343a2870d0952513c472856903e2084422f89f91272012434a934329561a4415180150d6a1abc4278f7707ae17441aa83231c2a26e2151d2e908f21e3438d92ab00963be48f6873f09d2457c06582910ece14a408b89f082873e1c0a1874905460ac4207900483634ba40d8848286ab1adc1c041b184024ba42b4837f03e206c43c687450e8e27e40fa8447022628341d294a325d20804028856903e20844a2791b30e8e537c3c686b706f604ec1aa43a580a2111ca0986af0d6e1ad428083dd109d0e8e01f81130b2905060a0821a8707289c5228776826304c44d043818d5e14021bdc5010d5e52aa1a8c44706a10d5622392e90ad24b7c8d984e706a327ac87d4201860652aa0d7d19b035e07ba07dc20101f607721a7c79924450cfe3c0846c83e707bc17d81f2867b11dc89c4329890211fa18ac203254d0b9633b812911d90b8e11491a485bf01440128120852f183414a426d8e0247aa0fcc9d31245064602880248313005c9e0408d804a0144046417d858a11d20bdc031228905e68098e1905123d720bbca251182100a0a9cf150512377208cce831b8e0a2475641098922093471340cf974e36fc5e940afa6d2046407486f88113118c47b406d811202bc4b180af088e022411a81c5018a0434061806d063a05dc4d08553111e1d1c06786f90212054c174880f002e08ea0a9c461288a3fac70a935d1cc5042600b81b7038a118423c919902120ba4407823a821351147f58e1510da093432b40cf84ea191a036c0890186043406280af088e08d4028801706564ea409191bd0eb21d740678c971d6a154c171861b02f201b451840cf8112014419593a90ee602bc8de8123021a08d42308b0b019e11ec8de80c5088e05f408440cf860e3fac09c82e50b0e09ec70a8b6b16fe2b0c0c48b7a815f022411a837905f20dfc1b98051065602bc9aa81ee815f1184062810d01860abc18a81771c2a0ca44cb89b5135649544c7408981121d1c0bd831d015e08fc0a98089074a1d740fc80510092033c4e180a912e2005c2728a3082f7054c0578089101e0ba400b847f01d605ec8df896d0896257c33685a682f7203c23080170092033c29380a709ee4082057c0af02460c740a9823f002e147c13c85f6815f022402880af0655054e04491bd01120144195847902a605ec3a380ae82f70c24174945f091a1b5a057c017060e511416f8e15015d054e00b880f288a17fa057c63f2046408498e862904990226057815306f60be41a98461011238544b54089815e054c1bd837511d6022417c85bd0f5a1184028801708fe517c0bd91cd2a5605fe1da850482f7005c07c8a2b0766193c505853f084e418a057c15306f60dd447582f901120b9c23c824100a20cac2de87ad01f2147c1f180af1c2a05ec1f340af8f1a11e4028832b002e0c5c21f870d0e2202bc51983830bbd054e13682f902a608fc18e81230a3e09e470a81230321054e00b879d06a60e041a8833d067e005c028832b08c211fc32681530a4e4af4281817f134109b617c808905ce090423c8355063a048c1d1945f052e1b1470a851f069e09b41de451f81ce22ba136c47904d90ef60288017138e0ef4a1f435588f20144195838106aa0cf489783e3134246fa1f1c0170a3d0d5623c8297059a1a3a14bc01701f21db41aa906281130a5c1ba808907c60a5c1ba8089239a1b4c1bd88eb05f2118438980170d9a149c95e46cd802e1b32044c2970da60dec47582f908c249ac3789369004e014419582f901124c4c18b94348de30144195835308c2012c08a93792362270c18a8e1524b6247c48b8e628da70dd447582410da60f8c074871302311b4e23c805106f60cac47582e705f2005c935868f0da643a4013824d1c4e3ab47b68f152026418c7fc903b22a604a41d580570edd1b4e23c824100a20cac00b804b1386147e18a85fe852f0a5c378851f047e048c34d836d26d21be228fc0170f3a01441958381067a0cfc369861b0e82147c1be868a8da7005c23f864da616193436946f1852e0be41a8831d0246005c39c85f79c2a17da1a8c3b706fa14fc48b8b40852f0be400b824108f21cec3788381067a0cfc14b87410232039407383510bfd1d0602589d0852f03a414b938902311cee17c80170e760c7409187391c2a1d04013824d17022df431290628e830904028804b192a0e0c4e193fd25551cee23c82f906a6014400b832b076e1cec9aa802713921b3612686cc8e7711e412080170096270c18a8e1511251c4e02591408de3048c1b683e28daf277480b803b1e0d1b3675690470832418a347d31313b5195e8318415208d18ce3968e128bbf) (ReplayFast.packedGroup 6 0x75601186ad0672203c4b941cd8d5a0ba40e78339026600bc0b28129049e02dc39d815120020c243e68c2d0d8a425c7e683ad013201543d2413d8082073c09484c10279010633b802f02523bac76184c10b3e04f41dd803b039a214439487d90e81008e17483390e5a0c04407815b02ca1ab417f802303aa010410241d58e5a19dc01d8ec080470ba419c872d0602203c0ad81650cee1ab40ea834700763a7401184bf1d7d0d1e39681cf056a08141a3893f097e3ffa0eac2e906721cb40b286ad03aa073c15a8749065a4734285463b91864e9a0eac2e906720c04407815b02ca1ab409982ff03aa130475041d58e5a19dc01782e50d6a075226ac9e123990ce61809067101e0c0481a842720c10ba617c8301204a0be440786ad02ca04cc174901709820ce2174c80f05d20be4838842921050ba617c82e91d6e012489082f905d235ac6b681650cee1ab4099802f025241c438b83a90982135484386b511f220841bb94270eea21440c3818510324b842a3875089ab0be4174919f1d6d0ba640786ad09aa130417444d582ca1ab409982f905d20ce62138d690137169433b802f09aa1114a1387270e46214404d885285d30be480b413382660be419c8a37101e38c418086ad05d210ac2088dc91c66012492f81c50e010e2600b860300d90ce6099880f0d5a059451b830106720e2440785a50e5a18ec260893f004608140e28dc50092104492f8e108c77383c01184bf1c810ce6099880f0d5a059451b82f906020bfc1c4872d0c7624fc19c463b838a0afc8f84389949a3912099c80f02ca28dc35682f9060239ac71c8e430266385c1c4893f0e5e3992099c301146e39ac356880f1c8613040b2867705f238e419780b725c2375440f881900921f3c46a889d08fe07141b3813324be39421c4c1c5039e0afc6ea403b8076130426a43398e5a16940b28a370d5a390425f873e857f01249a54205806a073c17241a792ea46720b2c2e9202a203c8088427201503762c080c8813720841bb821f10324b840d392cf0cee04a412784c100760ea406e83390c1a1fac04d87390b821a3204dc05301361e7a06ec6c307120594094824f00760ea441988371062209c4708205116e38bc7c480dd0b82194c30482bf0c751d460d38aad0fb21ebc47a94eb00a608123a4cd8125c11d0640c92e08e1b1304386473f927e0b940178e1c84af04ac12b473b8cee48d223ac22d0d8611d239cd4ff11ce3e2238bc5a50b5641c205bc1cf006a04a433b832f016e0542389c0230266425a386c5ab025219dc98b47019c7638c44108e2c8de329fc2338bac89ab135409246e7957229ea36bc1cf1a691b4e3978f408b3f167c39784bb0d691ab635682ff1e2d1b36328935e80131ffc40c867700110236032808c8d6b1a7c90e88f88d5b203c17f8f09084e3c4a355c5271dea00bc6fd46a38a7a2c9a32ccbc917362e1492a8bc48b77196475e8b8280c7018c2dd8ad71bb916ee03186a31e2a203c19a919080c716ec2d98ef100c63c52351c063101e3bc2045d0b31cb21f5426180450226113430890f9227a067c949808b12ba121a031c289050a377477e804500c51a3e3368425085a19348669503215919b6336880f1d1919b612c8ed908423b92327c5a910fa21cc3fb88d50c9e099216ec5a905b9096612c866c8cfb001413242598c9a540c76282590cfa1f546e980570e3600341e083bf1dda3b8400880130afa15fc20091d51dca10dc269868f0232244a347c7ed0fe61e84464857587aa15d472e467d8cfa132477688e30d1e130c770468f8fe6232433a8e5d1dc919f612c934c8cdb448c73d4657906a0222003c03912262c0c00387f4826304c49e9464f8c56381a326d047082a4172323c1290cee23ba099c1290cee4242098c133026242c2254c5a50cea12e49b094e6831f12a43a8407f875e01fa01ec03d031d16862d08d908c7f00f44fe45ff8a6a1b9a2fbc78d22bd0cf63cb833c8bbf011496445dd83ce00f440a4059809e01622dec235112116d6239846718d516be35694808b4f1dc414e45958c861b3c4cd429b85360a7c4f287708b13005c634456f843e08841118a708a5744cc8ad4527806200e46f444f789ee1dfc3c08c5289ef32243c38c56877b4c2c2ee933484c31124194417b8512015c018817b04c245c496583bd044e1fb43be8caf296d018e031808c89cf00fc9cb40438086151c29d8b4a8087010c64543d9842243e4324419983ea2c9a03fc24f199101761ec807f00b904d621388bc807b02d489181351a6e0c0c0cc82ff1a0a00f46ad8d331a9a12ec8c587f3081e232469f82a1296a1cbc69a419985fe06643e244e59ed63aac159905e8337066c50a94230a0a4f4c030805f04722052254c0e905bd12360259396890314942978bd488b3115c164845888ff16ac34f447b8cea392223ac78128cd11b654f8c6308ce1f6a225ca9f08e231ca222c4c1104510f60258d74874f19d409587cd1192381c0a7869d0eea0e9a202c02f07cf0a2470943e38be2364430f8b05088a19f21eec06307af00fc0464197802e12420c7c197031d0ef62d18289080a37621dac5b529310ece0f4843d055d0d56440949a868f2c441978803107e0da2100d26d0e2d072e0168504836300b4354414392a642ca07bcca713e500b63c681b1002e005401694ab0de6)) (q (ReplayFast.packedGroup 6 0xec119893083171f9c0c5819883ab38a471281d51c4a1cf470d81d91bba074c71486b7040a2c9c1588b331be908162db83c703e907667128e29099e07562138e1c835b38940d68dc7085a38a20d6d2ab035a38720e6ce1d1c4a06b62138e28834f00ec880844903460ca44ff86c709c6159c10a41a38892272a046c08d0c9a418a046d05d1eda02348189063085a123412c408da0c6109c82e4045808a02320cbca3702c9062601d893882cb002c70a4003865e16a4398860d06d220ec41f87ff0fe60a54001826482b7002c183414ba66a186c22c40fd8c824cd439a40e981762c5a072c03b0b4d036e82885c5206d020600580e901ca005c04082c90bd64c6c07e803b01b503f604080e90c3604347a6813301d2042c040861b021a03f47148e2308163882099c5a90b46418a07ec0810bd61614086820b0266052c07e8055031e3f1207ec0fd0265052e08680f902b6052c7b18fbe82b700c407c86550bf203a430d814b08163ef20a5c5eb0b0a082c0c7413381ca03a408580e7010204f42f58585021a082c0998055031e3f0a09ec8011c2904ce07c916e81fb03e4144916e8103042c07580e9021a082c07c859328a603f4a1f8133031e4c4c2c2891900ae04f4018828904a2020432a87b30f4236748599048827b04cc086820b031e16142c980eb01ca3dbc20584011ec904ce0859453021a164c07e943f1fd6005c07c8e1505c2092c2e381331ede3d5420e86550b3a36d43068937135a26ac2fc88b900961fac3ca802f1de20bc409b8f5d0cfe3da2099c0f90b463d8a07ec03b0216514c086859301d603a4072820b0422005c07c861305c2015418d891901fa04cc018828301021ecc3d083d11fe20a9c824413389563dba07ec03b13fe1004a0680db888217ea05bc189090d02560ec8f7880ff16b400340418ade29e4520403b801619ec682803b050a02546a9403b80fe356c96083c51a0a02dc01d8d530b461b6c33d8391071a32ec1958183071500ee03f8d5b258210f417e898919a60104106821303e200ea05bc04100fe356c1c7820d04260e3405b86f505fa34d40f88bec816f19ec6a985c71a0a168c0208ce900fe356c1768d33007223743f787a30bda1fb488c8129258216dc10c820d071a0f144d386f719761d5c669805504e226c45d48a8929d646ea03fcd05008233a401c867b0b5a01fc6a9828511ba1fcc46480b71a922f9c699867701b61a7425f8d4c81b719ec68285ad01b6060c0d1838b1975036e36d8391071a0caa05bc67b1a0a01fc6a98285008233a401c88dd0fea1f3c3f688730cea12e470985f3229214cc6a6407f9a0a010467485ad007219ec2f0809512261fb43f9911910e6232403f8d3317ce352433a812b0972384c23d849716061dd41d3852b04e501fe682804119d2025448987f311921fd43e787ed10e6206488c867b0ce232ec02a85e10b5a00e465581290cee4b3c05b8d490972384c03f85f315ca452423d8b030eea06b41d3821f0e72036c19b40b78cf619c465d80551a0a0104674809512261fb496085b30b5a00e41c7839309862e348888cd31312003c4878aff1a7e34ec58683ab29d634aa04ad2c117221f12020d123258100ee59386d719d1008e26e8d7c8017203c004c00b001240ca005c33905d21ab4099802f02ca13042d586368013002c366833905d2059401182ab0c1a002431d40238d5a059409983390b4a0ba4396800b0cee00bc4078023098211fc49f864711aa060c40c92e106b61bf40cb860280471ab40b2813306721694174872d005e056c00585e10cee04a401183b50076073c15a82050e9212b41c38331211a015c020818302961f1c3e587cf0f42206441e88c511b24b3c1b5862d0d321e042b986090d864c1c2a7855107a90106356833902ca002c37e82f900822064967830904d60caa020c13300ae0eac356833905d21cb40b28749065a002c37e85a5005e04a4127883b11860dac31683950c0e0cac1848ec7103e1ea404a829e8077002c356816505d20ce4099919f005e056c75f40238d5a0594099802f05d20ce40ad8ffe8017059419c82e90d5a010407e80230e5a169433b82ab065e183497080091036230c46a91130c5a1a6414b85e300162092011c023016e1ab419c81650cee0ba4020872d00763fb2011c02305fe0afc4c281a7046a1cda07ec13d01f9056e39685a5097e074c172413d85d20ce4020872d02ca19dc01d86ac81fb40c405bce010045010601180492242008c024833902ca1ab4180815b008202dc04a80fd25c2207c3e782f5113903f60b283390cee0ba4356803b06be208205bc3390d5a13041748133005e0594094824f016e03f402a813d10324b3c9708309065e073419681a6839b400c3628fb2827b214422240fd875204a4127879f0f4a1f1c46a881d0e1902de1d480570ff1010619c86ad12e61ab419c8165004602dc97088190602056c1748041026502de1748165065a0cbc0d390008083012433b802f02521f1c46a81510d3e07141b382bf2002497c389402382ca0ce433b82e90d5a04cc0178129049e0c04407815b004601040e7813d214a075405b815120021f1c3d080fd211e0eac02b85c50c3e0bcc3f5843707ea44bc84b40fd8d5a0ba40e78133005e059409481510f921ed419c873b06120734362909b1f9a03f402a82870101) (ReplayFast.packedGroup 6 0x1f546c58db30c3e332a0d9c7a12a0606be5828d88834710b401acd5d02e6360c01a8db7097e448c681403582e6360c01a8d8f2a06366420b8db6806b068c6dd81731b0635742a88db72246203c6818d1d006a07440ba8daf09861f54668861f10c20a4a0d1c1731b062e2468180351b6e07445c48d031aba00746d78175a97652f209fc4dd08920f84502813f0ad2091a0b9c4291b6d05be1598dd882cb13740d14121a2b20f32080c4bb098233f2040c5510a9e0f3a034c051004a08d404040498466014401684f509e2055c034816f08c2159c138812102e611dc024871b07820efca3180110afa06d42018f5901160402024c1bd063e05bc0b9847700a213e427880690ace09c40ba823309ea04840ab804927be3c345118453005a11840ca8743020101260b7817308ee014427c84f100d2159c1388175052200b4119815709ea0484230801512ce4d0c024857b0b0a161c21c8403053a38dc0d782950766059439b8659037d06be01687370ff50126028806902e6259c065804902de4d0c23b84f909e2159c1388175052208cc0ab84f502420a040d78f0d14460e94a478164835f39644bb811682eb03d47ac830d1cb2045c1d3897682e70144143816f090605d4321823309f213c42b38271225a44dc0d781730e8623fc91194a113bd06be2418643005a488c1aa91f925e206d43e085cf04e505d60ab816f046605d40fa827100a213d42788567024200b419182fd011611b20bac4f525560aac0f281b3036a083c0b7827102ae08cc0d78051090613c42b3812109f200b414881890532012496882c308720bd418f827f02ea3fac0cb935c8587014471b846c85570bc4143c15704660144108821712aa07bc1c5815702de2554119821103de085c15f80510906159c27c831f0e6e190c33389570b290486164836908a6120c321812084e305bc2b3815709e213d41198051036e4f3c138819505e20afc143838106b10a1e28d844d148d09c63b2910124fd05be980815709e213d40168233038a01440b781b725024f3ca3187590a3a129c3b6914d1afa29420b7c4f909ea00b40b7871b1a0e3b6c72c841e82df13c427a816f094a128c00980210b1a0f042018eda82df4c040ab84f5005a01440b7876d1e2e416425c827082df416c833800d1c6e3a12090d433277a1292034c4f1046601a40b7821108a204820b7c4f100d2068c2b3815709ea00b4119828704360cdc123816f089e0d6428d873706250a1e034856709e200b40da81b7050e0f7c3fd82aa850f083c034856709e200b40da81b7062613d40d184f9050e163468384f5001e0f041198157237e0b0c1ec428780d2159c278802d036a06dc18983db089e083c27a800f0782068c27c8051002a0d6c2cc8339050e46fc1ecc157055e056a1adc069089e159c278802d036a06dc27c857f0f820c7c1ad406989e213d4119806901c2518c1e083bf042206cc0db800f0afa100c3244069883e0654119856b0eba055c27c84f5005a0f64123806903ca10d489590f90b1a341c209443589ea0f6403484f10466091c0f2819502ae13e401683df0b0e10e4209c2c302b50f6627883e107ca16141ec84f107c20654119821b08aa3b6a205c039227e09921fec22d28e106663cb86668273014400a845100ca0662090c24707c1020608e8081024100a611a8155116a056c09c802887a3252c01783d087eb377478b919101110f4630f80570f710ed62b48336876711a4381859910fe1872045ca3f01163c442588f18875b23741fe43a9a0c638a478b90591ede101483343a78c9644b21d1cc0f284a2fc21cecb27044608845454393852600c467142e583a20b940bc408b947e12cc25f905a807700ec045429b80760a6a1c4c03b07110e4601d93b6871f00ec49d419b8076066a1c6c03b07650e2e01d89c0870f00ec1d1435580760d521a8c03b06a102be01d80ae80db00ec036436f807625f21b4c03b124d0d7e01d8978822f00ec08b40e38076038a1aec03b0c250c4e01d831286b700ec21a4359807626f209cc03b02710d1e01d85bc811f00ec04742af80760aba0f0c03b03c104ee01d813a867300ec478433780761b1a198c03b13850c6e01d89a0833f00ec0cf4307807626da17ac03b0d01091e01d824685e700ec1ce42f1807615e2174c03b0df10b2601d86b0857f00ec34a42b580761a22155c03b0bc90a7e01d8f90852f00ec2c7429580761572143c03b0aa90a1601d88fc84e700ec21f421b8076086a0a0c03b028109c67428a9f18ea11cc829426b80761e2c388855c846f4bc4a6a422b931619145dd8bb7177209c41158a7f23d208bc139823704d62e641b7853b2962228c4528b71104e23342318f2b0cb616ec3aa8753175a104c18e80f50d221a5c5c58553175e058c0af830b05ae056a135d1e904d509ce1158a7f176e2eec4c5862723fa2dc2115c98b00a22b34115827117722edc5dd8645049a118c8f48565114a233409185ba84e32e844c591e904e224f493142718a762eea135cbbb04d62e841ac896a84d72eec5db826b170649545b8426b93162eec3838bb70c4a14ec0918a7f24860d745b84259a3aa00ec9f6868682f73bc47858f151bba04cc0bd42518a762ed210cc5cb174108567b682b120c5084e4ea87e6841b00ec22042058b1221aa098c03b0261076601d896e8333)))) (q (q (q (ReplayFast.packedGroup 6 0xe32000c001014a05d401a4001800204bc01a805f007e269c6b7403f8002017c01a803f060633ca01fc1210002017c6858d8d007e362c25e887080471314011405f80c200fc090805f0d921b8414481410dd2330425e86ca80bf028401a83030dee00fc0518d4b010233f4257805e814704bc01a85510a9e131426e802318ca13ec2808013004211e402480c8807f00fc05181be814b000469e40a3800234f4372803b025d00fe000812f006a00fc1e286e3007635ba01fc12f006a269c65f403b822600ec01f4081896e491447c403f82260054040803f02e24ca4024813906510206032942280bf00d447c885110e604041768cec800b017c98c4001800200146a5406180c234e2002c061000a34e201dc0a3014a0e3a002c035098a0204002803b18320f242a8854d0a96045492b860304d631fc3848c66822b00146aa403b806a1bcc6aa400580760f343d088b90b8a17840408035098a1a1437283c9025e00fc0898005002a045201dc03502e60c0c01d417382420f343d0885110c61fdc47c82930282339425e8d1482830c0c01a4121860200d201dccb3007612f466541158b42472432886db090e120c60c802d1116259c0644081822a0f344328080822b00d42d880a19b76109c6d94081806a16e42be84c50d0a1b9409783cd10c61e843fb88510242347448880a11b3202a472c90b30102144c22684bd0282340c08a81e72535028609780a11a5e029c149934319a1048620884271b2e02061e688630fee00d42dc857d098a1a14372812f220239648598d150a22144c22682f3028215a40408293037d02060cf8504800b0f740cb4001825e00040258935006900060028001024233c2000c081000a52e443e88750fa221741388d230aa2153c0d18d7f02e617140c1800107a905ce2a88d7f0c3e009465f4081800a12b40908081096635ea090c0050dc604bc0b9810110ea21741388d230336048465f419b806a15442a78057160a0f546bf85bf24ad05ce01a82f71abd020609780351c9633c2002c005095e12dc0b9810110ea2174040417399d600d417b8d62800b001442887a110e652e404040058a9a153c0b98495092600142b883ba82e721d442e817301030f34138812f006a02040d386f3234e064467384cd0335069e0978cff0dc2349c090c113197102061388081196e04840d1d1a7006905ce43a885d04e2020401a803b02e633348d38cb682e700ec43a885d04e204bc0b983dd1a4d05ce138812f07ba34a4213817282eb16c4379924882e700d413891a71a4904be0978cd5085605ca0b2c1b707d904be0308cd5025e35ea09fc0bd180504be2168d8282430f340408ccc820319fc097849a80c31c6c01a403b824249f201ac03519aa01840d186e500c248dc2a792ab101e130c01d8101027e36ac6d78da91a2210541498d9503661fb209fcd5d297a21f43fb8165027e0fdc6d941659a3a0a4c6dd413f9aba19d403086e50a9a153c0b284151a32343441495031a15040601d80610dca4aac2618101246e35742a6854f1a0633fc67c8cfd0cea10544148cf52a0633ca01dc0610dca4aac26181011aba15342a5803b1966340c67c8cfd022652f4395841510ee05d467a403b80c21b94955880f027e044c01d80612556130c4078d5d0a9a152c6888d1d1a2a52f4395841510ee34340bac8970c2207142a4403b8dca044c03092ab098635740ba8daf007636a20bac0390a9a05d412b81c5030630ca01dc6e500c24aac26192390afa48dc6ae841502ca00ec6ca41658a9a12a209fc0611aba1534a628cd1095232d2080d12300c300d46ae81a702ca018466b8d831af612fc6788287082a35c2030c16500c21b946ae84bb096a04046db8da905fe34540d787ed0f420204208813e835f45a417d8d6882cb069c13f824702ca0a0421381af050f011c9cb428184fe091c0d38165008e36dc20893971b2d059613f80611aba0a1c14e828110e60a64a5e8165084e35620b2c6e51b6e36a420881651b2d0a7613f8061006635742d5874a8533362c2138d8e850f33f42138d0284ff069c01a8d5d0a9a152c66b8d831af61cac13f8895050d09fe01a8cd71aba360c6bd872b034e15342a5827f050f32b42a4427f9aba360c6bd84151ae200d466b8061034e226c44c87f711b209fc17f838503d60a1a13fcd5d10e652f46bc87a10dca360c6bd84151ae20184678827f02ca35ba13fc5510a9e015c2ba4061834e00d413f8cd71b0635ec65f841509ce35c202fc06100be177213fc24704fe332c6db81a70822139c6cb427f884e28dc66841af881e36620d3c1a7035e09fc37241a7834e34e2143cd651a11069e6ae8d59034e12ec6a741a780661b946ae82470822045408684271b2e069c6c5808122b20492140c08122b2111209fcd97027e362a13fc1131979091e01a8cdf084e33720dfcccb084e33420d7c03519a9068e25692aa806b00d435d842d0d9500d601a842b006a34e440781af0346130c0df41af84fe00d40d7842d1b2d06be69c8247006a35742a69503101e0a040d7842d1b52345425494c2835f153c92387d5001a36ac0d78cc48503217c43c94bd085a36a213fc4190069091e1238d39085600d2138c5510a9e4df20dfc5511a2a06fc8a94247895a2ccc0d18d5d006a15448918d1519fa037c0dfc4190fda365c3d09503248e) (ReplayFast.packedGroup 6 0x166c265880f082a37e477989451ef9031e4078f6880a7017c91c857b00960bcc26584c3095a0b7438d812100fe11442278053013b4de47a280350636086c618856907ca121ca7284ed0489014e38d84cb02b61c6c16e84ad0986132c179805f24720484a81859b101e068c029809d018e3c1c15894cd04fe236c6f387f722d1031e01c8e47036246846fb409daa0648e42cd8f19025610548608e5320ee0a240634053875e0b5c12484ad079205bc78c8e67217a36e486e9085025600e4305828905622c0c7488265030e06140e487ed223205c433c80530272050444f88270abe0c2c7598fe3057a0c3c2748be480a7014c04e825e82e321cc1d787eb092e171c26982bd1fc505be1d782490cea05bc7838e3520e625248408d6702560a4c30584050fda1fcc3f587270e4621cc46485c10b86125c0b888831606252c23d416f8562241446d87f722d2238c6f64121901e05bc79a90cb1b3e395486290c70e560a4c14487f50fe61fc43e788c9107e231472e82b5054215dc35e86730dbe41a417381d50562074c9d3836b029a194c09081aa82df149c91c857d0b3602d41e4816f03523c6486a8e5b02560a241318e910fda074c439907d05ce07ec17785f3216a141c72c41a98792203c05a92390b3605bc293872b035237a41f38f38835327340d8416f8a4e433472b90d11e6e0a2413184050cea04ac74887ed0fe61cb4581821f10e62324a73849708f606a44a587dd03b901fe070832880bf130c16e805f00fe10542168ecb2a063b5203fcedf218a1064a8190b680bf1c6c40783c905e61a3c49484cb21d212b416e83af00fe017c27482bd1bfa05bc20c832f049236f43f687f50fee1f3c12385c7055a540c72b90d11e6e452402a812b1a3d0ab612483af1e5e393c85e84050cea18843f442479fb2540c7e9416f875e43a476b8dd11cf23ba47458e972a060a4c0958249095201541f98ecc80ff0f243478415085a05bc123807f1d0e540c744407f80fe06c2123cedd2a063b4a0b7ce772a0639d203fc4430512528c6e784491b99017e38d880f07920bcc3478929099643a425682dd062a1064123832f00be395ca818e4e80bf19d425682b3055a1b6c1248419075e132c261828902de1fb4439805f09a60af470986210fd6140c2e3818300fe3bfa197cf9d2a063e5a02fc05f092e540c0958f36862b24a48748dd11cf23ba45218e8b0256101433a862b1606193c143cae303060a1a189c5df09da0bd656b857b18550b7616e8421084a3aaa16ec2f505ba132c407871b009648e42bd8f4508420c4c27480e1185614a42c080f3186207141578f6b20c23c4c02e8cb08627118416e82f30cd2108440780450a7e47a217bc75d22550bd616e84c30842415a179c5b30ba2447c300800f09d62baa16ed2ab077e0f04006857b001e0f9426e84251d510b2638d90d7219e0b2425684c3099643240d88f3a85930efc1e0800d0af6003c61790c883e7397c6f78e6b03623992077c2dd0b6618048fc94a129e62e44191804f069648dc27a82f301de24ac16440ef8b9a115c22e80ef0296084410581f3080609ac1db42f389ea48dc49182a50296081216ec5b30c0247e4a50804f246e1184331829509ea0b2c46582a485970c8c2ed42c984ce25ea027d237223e013c026818a858706fc71442b58b4a18e434e872b0cea4312155cf85036241fa153cf070e5a1b4a14ecad90c4a2b5214cc0d7020e49444ca428791e6125a0bbc1770f050a0642d903284ff16b433a94cd0a12235446d88730fee19f424c42778a762f3a090c84d024109c637e8017019a0c941938321131a13cc23b802d255611b400b914d05221bdc27781810c7e517a130c43b29ca0caa002c0051865097617e818a84af419c1538ffc848f42f413090d0844b005c00180cc83ab41ec83e90791efe06c601c81b0837f3c5c045d059005e022a0dcce8f1cfa3bbc87481b11dc5022e0458f1720ce06c47b741b39f363cc40d8c9130fea1f3c3f688731c26539c2999148835f005c12d41ad85f6406a0d3cadd180e2f849d88c02833f377c85893d282770c5499c41018a0616bc27e409b88d209f2001c09b29560bb49ea831f1176055c119818302021adc357837f033e1a448db802d038a04ec3c589f912aa548415f82770006473479491ab0b0a17ec362878323c207540d681a71de23dac7b28f6d096614241128c9d0bd2326a0d3c1a703620ac410a8f171f4e06ba0d8d0211e0e0a240d7c12b133d069e09981a702f506b682c81a3a0ae1054821413ba9560bb49ea88bb02ae08cc0c181010d6e0dfc0cf81c5289e4b7c4aa813b0372000e7f581a3035a3da480e9059201e000c7fa41ad9fd606c40d68ef11ebe3d540d78f5c83633c5c81190151ff606be259832f17d506b62d481a71e0a3c1c0018f00834f04ac20541a39ed6415c82f8ff7203e0b74808410186fe040404d419f860252aa04dc1b129550006000809a83370004302417380021f920b8c0011165050600087b0827300043d5412f80021f8a090c001118d045608a90530836417a08ac115205610848174115883a21ea089cf67201a3c3c1a689e71f49038e16580e28203055c0fa40c98706283c0d640a583d61d1a051c00b1ecd028611a82de810306dc12e4061898a35f202fd0bd216e4a14797403f8b620ad42cc403583ca)) (q (ReplayFast.packedGroup 6 0x2a32034c467168a319c57780bb0a6201f46e84065989a119c54b405f948e14740088765223e1992029c03b0996130c01a86410e12117410880530a42128433482110a3a1d8c898880d006e082c0f78217002e005401a85e1111a50d418f83230172017c5558aa5152e4ed453d405f88e21a0a029c0350076190422e8961015a16142be861700a6083430040538cd200ea022c09b032d00ee022803b1459011601b8a37023900ee01b803509d213d427986d500760114a1e89250ee61d74a6091a901f2014c62a8c6b191a2bdc63d86d11436312c1cf82e302ce1b04951938703b6210c039802f133a464c08d924b1841014e2328c6f18ca2bbc6268c6d0a8e47ac1b281670d82087c42392a3270e076c0b6804b91060f42022c035008a203c01b814b054a2a342398c04808b16d454e8465154d00ee2658037006a0fb44168096806f00dc0c8825b006d00e600b85c8806f00e401d80530072012c49a803700061c44a40804525f646c492d403780a600dc02f92ab0652130c0328039021a083c01a804b2472160c02981bb00e215f402286ef0df60c84058878280cb46c428d405f806e014c01c800b246e02d401a83b927ce4bec02f84c300ca18f429f4065802e03e42ac806525aa145a032c55900a2005c981829f07d2087411f86230dfe48ec4508867085e11bc067405f8a3a146c3b280a929821d3a01bc0530072002c91b80c3036e017c9f38069072248cc52389cd209e130c01b405f8072012c49a8053036e07140058017246e448c91c92ab063615ec25684c326fe065c04482c311d1014e02589350072002c91b803500a6017c230912324724aac02283290afa12b42618321064a39640bb952b032e3be402a8715038a23a202fc053009624d401c800b00a248dc01a865d00be08d411f806500de0df41ff84eb02021d1c10282bb0e1e0d4c4e681f91cc501be01c8035246e012c49a800b00a6017c11a865d23364bec028801701f20cac032837d07fe1c8447593b3095a130c26591410a322c2c22d83a928a650fc96a82890955017e32e93e700be019402a837d139a01a49194065802e03e428b853f25a9017e02580030661014e01c803b80a200ec02293e70daa0cac12082df009648e4a1e857b0b061d6c0c780ec808b00e40258935246e448c036403b89e64aaa01cc04b224600e401d80cd13f208e40c4403ba55600e427984f509d248e42cd857b0986448c005804b126a48dc066800300a64d5c1b7937f0612065c01d865116e2514c17085ef287d00ee0cb810907ea0224a29808b122d00e695584c32246012c49a9237006a00e406692390afa002c025803b090e28b44e6804480ab120413b8bd0808b071417381128077079400a9293130e19a489e875d0652396422f82e7119d00e691c857f0afa166c95584c3095a448c005804b126a48dc01a80cd13f200ec01c894d130e1e44a1a4039838a1d1c2438a2d008a1aac4e68038807725544fc8233082500e601c81d50076120448d8bd080a707a40c44045a27a281c3b2814280773e7479b92b3218900e679d8f191dea3c1c3198f34806f3d245ea8541178500d601b92390af63d142c192ab009600d403282f5062604440858347066100d60638053101e3f944078053018e015401a8f6f0cd247a4164403580aa011401b92390af63d142c1859b255612b402580c72246017c029880f0e36540c01d807f08a2113c01a809d0072437c78c908903a6038201cc0dd007203cc0378efb03a63e8a079cdef03a63992037c0dd007219d43a3803100de0eb470987ed054e0d9c439812b050e2c0a037ce0b051201bc86d895b06f900d60e2803501c200e406ecf85210e38e414480dc807300e47a18efb1bde0a9c01883e6807300e47d189451bfd00e609580391d22391c86d82891cc903867358fab21c23c6414492b280ab00dc91c857b255613a407083e500aa11e414840dda1060aac783405581c200dc91c857b255613a41f280f300320bd47a2857d0096448c06e82af0472537c2b58e5905ed011602f805320b100de02f8053006e011402a40c785e6491a02acee308464324a8184172171011601b805f00a6203c38d800d095a132c1798045057a0bd470590e90372031c77d8dff1f563d4c33a824b00aa04847cd950308463e7a090c12b075e026457e82ee818f0034265880f095a014c38d8037008a0bd402f82f3057a382c0df81f2808b003417984cb095a00dc02f8053101e1c6c26980450242031c7758dd5051206e2063c71b101e014c01b800d095a132c17984d3008a048487480c70272105c85f90c3051206ca09cc71b00a600dc00684ad0996134c022880f05e6048406395030846434c14482c8818f37bc0638e6a82433a3c77d8fab018f04ac33a849710fa1f4441c403780be014c407871b1dce3e8c86f90d9001a19d425684cb05e63d0486d812b006e134c24b887d0fee0a4c51b8e64806f04ac1d7880f1f4600dc12482bd05ea3f846fe8e6500aa244c3f6887329d61e7ca7390070132141c18690ba80bf137426182a280a7011416e805325560efc1e0800d0af6003c1f284dd1d52003420c90432a064132029c80f0e36014c7b8880f00a63dac02982dd101e017ca818f6680bf014c16e880f1ece017c02592390af6031c179807f08a2113c04e40c78986017c02980c72472) (ReplayFast.packedGroup 6 0x332063c6fd26be4bc400b800b018e16c4181833505a6062c4aa80cc818f4d7c33089e50dfa4bc4331802b002e528406382cf249a493c350821104160c5c18780e306920ca43a381bd0e3e18fca6f80cc819f005c1658490818f4d7c33089e5018e002c37e94a106524c2c07a80cf005606f2067c0171e5218fc06692d30e863ea2063d35f0056198400b86fd294215a419e829b225e46fc31f9309019903063a3805d181102e617d82fd09a1028e10480a280b71e1402d40b18452506a057cdeb0ac502b616d92f88153088407d40a3842e0d42050c55b0146005c050853d06310286051855b040a03ac23080a08147028c2ad820508c228b405480ad0a6a112a056c7110c824c148b083f9002a1a9c1358668815311c429d8aaa814711c423785251546005c640409f9dd619b416c409d93ea03344fb8eae81371c443c7409980fa0fba01dc02b248e00ec00040979ec240cc39589412015022e194807f840a000203ac487000101c630a8619041901a63c89489130d015e2308a2d12c231a2012c00b004901362748bcc804b0c94028804d00ae08fc00b831d02460094301824d16e23db47138e1505060c1c97d8461034d015e11f879b03220d2c02b8e15063a4ea4091851f04f1015e5b8804d80ae005c03483250c0601c418e91bd236a01340918de10b0a09ec0cb822a80e3015c34d806980a2009402b823f0fce0db405740578322005c192860300ae01a4170865728a603e47b781331ec501a600b8603287e514c07c80690c523dbc2eb85e7123101a600b8bb680af005c1928603287e0644a298fa7051218a47aa81231fd61db46108371051e3102026c21520410076230803a800301a4000801d013500c63cb823c800300040188f0f009a015c82a84c1006a40aa02bc0690046004c49a8114809b00c4000804d06023c3c0009055011628ba026cf0f20a23d9c2d18249146e2734711903700ae0eac01780690912350c149845b07261fb43fa87ef044e051c0c287a10f6e1e8c3cf83e301aa027c04c8172806341440268f670b4628dc4e68e23033a00c40238ea7023a2b3453f807502ba01fa018c30320aa0674828804d1ece168c51b89cd00d204dc00084ad1c46350c17d82eb02c2406c8068003052619dc3f988c90062137403886990e5a1ca439282930fde1e8c1f8856d0b82170c0cd4071895a1b6c34b84ff237a2422018ca371c4641447b382930fde1e8c3fa87b70fda1e842d180310492273403484891a8640dc06d845b075617c430f8d910fd60f8c36e86df0c6a182c307819a809b0c14000905500d2269481584bb209d00060348071012e26940388a37139a00047878071012e013403484c7026e0c0c0ce82fb20aa058480d800317921cb48294097946e028a038c0011e1e2e24815830305fe41547b3891110b21fdc51b8e23205600cc8299167035900060058a371c46027404b86fd00d23d9c054902b1982099c0569055146e3d9c9548e2320a64bac80d800100e102b62e98253098a1a142fe85b129ba21ba054c18309862e3408e8a0e812f28dc711809d030e061403484891a8641440058f67012e02a43e6903701b60a4c22d83f10fda1e84582861f086603644428889221604bc0938104815302a4806806909ba414451b809d03063d9c04b85a311921acc26185010db61bdc5679054815301a426e8a37094e130c051c00b0d65027651b8e23005e02743e6814f025240340a6904f03a60b9c80d409d813a025e42a87f300d228dc7118f67012e41542628685014616dc14990510de635d430186b90026495c13591648147244481540979ece21543f98a371c4600bc48989cd04ce1bf41bd8096813b215451b8e23005e01a41809055134a025e092902a81172694034c069011641542648114811701a451b808b012e3d9c08a84cb1e1e244c4e682670dfa0dea04dd04f2056109c829408b8116025e407811481173d9c08a85ad146e388c01887f311921fd43e787ed10e6413433a8069095a132c7878d21209d01a68268a371c4601a482a867501163d9c01885ad012e3c3c09584b901361fb43fa87f310e61f3c46485f302a2381c299904e8137025c787808b1ece01a482a8a371226273413386fd06f6045204bca371c46022c7b3809720a20a4c04b905100d241548268a371c461fd442b91231bae40aa04bcb890229022e599811480d3022c8268a371c460c0c787802f096e04ac81585b7248e0bf41e382ed20a23a9c0058069124240347b389cd1bb2093c4cf85a30fda1fd435f87bb065a143c0609041225e2c3401a9334811728dc045800b04ce469c4e6408b81163c3c267902b19820c147b3408ba09a022c8158097248e414204bc08b20562ccc7b385b705da403433f8a371c460a4c2d187ed256621cc03491e7209e0bbc820408b9982028a03fc71d01d245c2038c2e7201901a675381cf05fa406a032d1990472537c8cd81ec80bf1fec14a405b8f021dec654402b8dfa180c40785b3078648dc12e804f0b661bf43008663052a445c17380170ba247e40158011101e2b5c1e1923726460a9402f84911bea38a46ee8dc71c56381470f8e191c1a279c02d405f8b660efc40780ee80a74a64489403b806e130c01d8053040a13d427986d525721e5c103805f040a4c0400b80910de201940348aa3155229ec3c0806f82d2))) (q (q (ReplayFast.packedGroup 6 0x47a2017c02f216606f2027c0ab0166117a026c48313d9011e02391ea809701fc01f804b0dfa4c2c99a83bd29e6498417d817e80971bf4026832b05ce0004102804b0aad01363cc913900fd012e98980fc802b005c00a86ed03f900fe005804b007e03040008a3700aa005c2488e29019a10946e3403f818200fc07b871b009900fe005804b00aa0c8c00b839d164e065401f81a10dfa5284072819d146e002c2f0831f23a2013c276894307622ee41d8866f16dd013e2f08237009e136c1f583a317c50156005804b0dfa4b4c00b85e100aa0c7c5f08a8d180e11d45f7405580aa005c51b86fd0016141424884ad009e1d3202ac0c1260100fe37e800b0182528402d803f249a012c02a405b80161f9c060805b13d246842fa84d50599016e99a8054807f002c025803f261600cc02ac01700022474653870b125500fe00b817d0dfa029c16385d3002a3ca402a816b019a43d401f815a80ab005c00782751862251c969832a8097005c3f38feb00aa378479486430dfa2794019873300b60bb41a1804b02fa0b140b58fa9043608cc618404b9fd61f9c02a8f290066016c1a18ca71bc224743858643025a1ccc0008017261644dc10580f1081a24041eb83b106c60d84025846a80b73fac3f380551e52378432180170cd643d406640559fd601c4a50404d812e1e2c3a292df0e22045c017c281026a417c2089044803f473c0028736803b0074001801f0a822eea00fcbaf003a007c9f5801d003e020402a401f977614ec5da8bbb0a5e00bc00e804d17422edc53f862509e62ee43ba815f04721cdc02d847300ba034c108801f016a0fb202ec4f317722ecc11488d30ea6057c11c8049095a071427481b702ca537c10d80b506a608041cd8381052201e43498f1703020c2418892352029016e0248a6f15a20a744a78ac915aa08b40b2839f0e0e11cc05a884311a62864557882f0c5e4ab4562404d803a2eec01794ef2602118453f8ba1175a036496e8b70809700140f8402f977609445dd802f0a822eba017cbbb003a13cc5dc802500a2005c0e2852f00962b3410c8bb309d206dc02680b1108e1f5c44188e117622edc0b386c1101610cc88e8f79005e452466194e680972ecc2798bb9004a01442748ba1159a012c5d8404d846a0d4c420404b8d8208a49eb9371028a0d4ca6f401d803a22fc03b802500a2005c07c805d01121c140258bab16462f5c56c8b8104461e148fa80bf009a211c15c84f311062ee44a586c11016179c9b8404b803a22fc03b80250e0a014400b80f900ba151c02d8b2115662c9c279808302ce2ee43608b150b2e08a495188df26e2211c025809480ef007404e405d803a284c58c85471791007658b805d0072247c2a18bc3003a024c03b8074803b026c0288ad3043e005c5e98ba516f649bc93980bf0c52237c423884b108a2efc44188270fbe21a440482b7051a02e40d281c103ae2e740a2828f170e1adc47582d504d2031c5dc80a3102613441f483b9003a10c2063c7110f1213ac2c88bcb03ee2e4a05cc01717a649cc423888300a22b4c8988489093a2f2c0b391e909b21d5494a40a3891212742198bca80731e34051943d004a11e401c40ad8f1a50f40c884f30d6e45fc052c2fb0711028e58b8531176603342fb80978e3606f2049c711132501ae2b082fd0bed017629e8b1680b713a458d4047a6a649ea014c04918a5007e02d83fc800b055c002815f003e00a498084ff0dfa014a014c2710a01007e0af800502ae14040f58447008e030c00f80e702a9007e02386f703d6111c06181e3014a1bf40f38157028a086c014832502c601ac02e819715b22f5c00f8baa808f055c0028047019618fc033c32112e100160af81eb088e078c00280a301860a5c0aa405384e219a2002c157000a0c0c01b863f09c20322019c6fd0c06030417e802b002e03040058461146e00cc0299035205e387424880cf033a0124a2f80cd05ce025a029ca37005600cc00b86fd294211840de80cd00a638942488049019d014e2308135084e42cc7148477019d00ce01580c10dfa5284019806713c602e400580c1002e00ac0298a370066019c0de80931366517c23e83a480a7030437e94a1146e00ac019806713c6005c00580b9293a0cec0568f61201622b481a9033023e19dc04980531e1102e637e92f10cc600ac330801729420b1435282f1074215a428285030656091405c849d062e000c1b9871f04e502b621380c10dfa528451b802b0066019c4f1800b20ce3dbc71484bb122221643fb80ad058a221c7e240ad8056005c37e86a505e20e842b48505048a057c17381c514a1019e33186610016178415282cf249e24dc17d86cf04d2019c48b8eb9018e109c7b78f17015a4052063c2571ee100ce015800b1bd6030437e94a1146e031c152893705f6245ca2f803310a21e8406a833d216604d2019d453126e00cc1dd40d58016031c06082a5122e28dca29835308c2035436c800303d207941ae82e103fe064c1418a350e563dba06ac0c10016031c15282fb0cc600ac33086fd07420c8c282850309be13442698273093e13749a484e112320afc8b982e106ba0d040f281c2818f00ac37e94a10c3637848df40c180161bf4a5080c701aa084c06040d5818e1bf49af802b002e002ca508461146e0c0c0c58de11fd6073424880cf0092) (ReplayFast.packedGroup 6 0x71417e801105f20e1c1bc82e706562874057818300b61d7c505837702f1000e0178037000600140e282fd05ce08ea031c03700660452006c00d00cd005e0068016807b003401e405f801a01a202cc00d0119015e00680b680a300341484047801a4532022c00d152d010e0068a8c80730034241402f819a00360c8800d023a00dc006811480374a4c0224011863a0044000802f00720c7c048847717422a5c5768c4d003601f406c81070f7e1ef43fe91930086011c0158e291c3a10ac2088dc70532388460d919b21660fec91e4047802200bc01c8001063e11dc6268ba1152e2bb403e80d90036041c3df87fd0f7a464c0cb8043974209a4925828b1836178402f4039807200bc008804317422a5c6298bef063e2bb403e800318b21de4038404380020044019806e808301046014039863a00e2020c011151a2b7460384910efe04ea01cc31f002200bc59e8a9717422bb403e8769005e2bb4629910b114a4e041908c56805f00441ca8333005e0c7c0208039176a2a9457a807d00ee442c424839f064213da01cc395002200bc18f8041000211dc0218039008e442c4248d1b00f5011e00880470dce45d45a2404780c61da201cc3210086000423b831f005e004401c8b4f0dce0cfa01cc31f000211dc021806b005e011c298803915e6319c04c8c82808f0c7c1ca806b0086004401780410176011c02b835306ae4e2c8bf8ae7187601f461e818c808f0dd496d4043802200bc18f8a7b00860c84554878100d60142021ca7b06122aac2a3804706422a8c53d8aab23d6211c4418a731552151454f84e9154210cc2448817101a0162017c31f066600bc5da8011154a2bd403e82310642322468d884b0f8604fc081402f8002004423b802d005e0c840218781002e01fca4592dd092101fe017822d000211dc01683210086346c42387d7040603645778933175900be016800108ee00bc03dc321008500be008802d15561dec5398229073e210c8c9800108ee2a743cb86db00f65284015802e80f729fc9118197091e2a4a03bc7691695018e0318aef00fa2eb2021c01117722aa46488af912ca31b200bcaab002e000403b879108ce31bc37e9176802f2eec1168461002e2bec03e948d073e080c950401780ee09c4230801709f2322c03f807b1206321463c8537008501fe645807f230501de03b80170102322c03f833281032eec980804908c211dc57d948d01b231ba03bc22d073e212c3e1801716a2018c63780770086150c384948908ee31e4a7984e913ae287a03bc22d073e212c3e18b5100c631bc6488bbb002e254403b88d700fa01fc57d948909e217845018c7c80ff2aac2388c8a80eb168c2ce8f8480bb006c5f78c1b01ae017200dc22f044e006c629804915d901be3cc898680bb02f402e406d8bfe31fc639852d1915019e5168074808f088c3f0804706ca10641e54063817601fa02ccaab152a09b453d405180de2a8a010c157279d006e110822d16790046000800d8022006c00680510d51006e008801b0042064405240218e8e004600880170112004400ec01d20bd0046019800b002206445058fe5084e14fa00dc01b064a003400184610f4d006e35780110322002c37e801b14161d7c25d853e8037064400586fd003601647f2401b91d6076437e86af0e8e1c44190800b0f1223ac357801103220bec1af802100360d1470a926b04f10166192800d08c2005c63a805906a618a406840598d5e1d1a012cf6505123882008c037004a203c0068461002225ec009c01d09c9004640780370322448c874871b005600440c58fe50ebe1c6408c806305ce1cac25f82e48023064429f400d81021e4c041806d08f2064400b84ef09e61bdc37e8067101e0efc00683c10af615f40078011002609f4200825900b20074121406781021bbc277879300da090423c8051237e023c0f0840100ce0a12040c06d08f2005c301800b010a02048df82d9225e0aa41264081a2461c6c040408585f60bf4040408380da09040c88f50810306441c4406d802e4d7c05a80250322014400b806d010602045a68c5515ee087c0058c051fca17543b68397015a212c63a87df0292150c0ef4081832201b4041802508f21184028808115da2bbc625863111a618a456e4083802e00b43b6800b1fc90206012847908c202045a28b3d0c6208a44698629164d0206036819100a2005c0058fe50eda02b409881590292054c778406d832201b4012847908c2014400b8bb7159a02043148089000602b458b92ab02622ebca2f81490d220c040bd408197422b345d6822909ad01b623c94a3032e04341208025002e01b401680c5018602244ac82af0aa61454811406d88f2528c08680250322014464a83e1076a271427485d909160bb4036403d807a067a00ac791002a45da03fc46725dd017e321819880af235c29c404d8de60d2c17e804d0e3603340de404da4ae162c37994a102ea16c403f8081000627e40fa890b0872021402685030a1a1d0c72c860300be015c3318000809b1bcc92b80030b9a528404081f500fe05d438d94df0472396439b845f00be1e5c0264081899a055c0e5843880ff085c87b863f12a901de110839710961f0c3ef80bb0ed202a407f40718a76443a02ec7790a76148a00fc373003d016e77882891e2901666fe8443082e016202ac6eb002e)) (q (ReplayFast.packedGroup 5 0x60028007005600042128421006e3aaa003c0370e36000c0078eab0842000420a8ea52a063a8c407892d013e3a0c0068a371b8e04640048e6f007212fc00384370042179a007c80f085a3dac82e871b001a003c0048f12801f10b4212800101be1fb400187a10d16540c81c8039086e187c51b8e24801b3ac421690608017000c0064009a246003a002c005146e38a2002c00b001200140e3800b801601cc7f2801c80170014005800f807a06f2005cb89000b002c51b8e29000a003c0de400b80163c5c82f80371d5e07440c5803b002212fc17e9066802328dc7f28f6f02663c5c7d282e72029003e3fa88571e2e40cc023800f20c601342229066801f1fd442b87ed0f423c5c47c8e61096e4164011806107a640f2002cf1700123dbc81981bd00a200bc0e2829320c601348338a5110560a0c0b58fc4800728dc0088005001600ec0078b710cd2000c7f280190231003e0078799002a003e002800b00060a94911800f0036004a00ac0050006002c15280350eba1e5c00b808b001e013c09e80148033016420c8024802f004401a8052802b01540ff40118022190400f826f0022007ca4480150032300c0208027002e1a8a013c0410646515200fc0330002005400c803100220cf40254019808611c46014011802a2fec00c8461002a0fa45b8801117c210245ee808b0f2e44bc00c84610022488c32186a1228d006600a80010086119c5fd4015801600643348003054a0064897810f239a00542e888b10002000c20340198032000c0134019a25e4734186844d185a26cc0e0803308ee017c1788a9104c100160de8003835e000c01f80190cd209c4002805729ca0cac2308010800b19a42b4800329121e5c1388461006e006411280110656002c1a7802f00a2001403294df13f2007c4d782e90052204452a8dfc8053021c5b84019802e00ba007c00f00320952010c0790c3e533c43140158c82005200bc157002e07d41128049007e016a00bc04906fe000c191800b00c6005c2729454802f018c0ab8323046607bc0da832709ee0c7c0108461002e00a40228c59278e0b4402e401783ea0d4c0da8399002e212c42188a7241e019a031c157064607d411981ef036a0c9c27b8353004212141cc80171086018c0508067905e019a031c15703ea0d4c191823303de06d419384f7004212141cc8843105e005c03180679806307c61f86430cbd018e0ab81f506a6243202dc157064608cc00f89bf001607140c181f52a4e3c1c81081b700ea201451b803703fe386c4a4828900da3dec25682c080a73d64045403d800a00f2001c063000619a42308053006e00bc0f2800503d2) (ReplayFast.packedGroup 0 0xb000600b401780008007000c0024001800206f2001c0030ed9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28680 : (runProg 6 (evenMask 217) (s28680,get4 s28680 0) p28680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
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
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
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
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h84 h86 h88 h90 h92 h100 h102 h108 h110 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R Z7451 u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),Z4456,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1920 u102 102),(R (R (R Z5377 u36 36) u86 86) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6763,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R Z164 u36 36),Z3718,(R Z7727 u110 110),(R Z164 u36 36)⟩,⟨Z969,(R Z4776 u84 84),Z969,Z969⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5780 u36 36) u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2940 113),Z6901,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z375,Z3884,Z375,Z375⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5050,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6162 u118 118),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3125 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z562,Z4160,Z562,Z562⟩,⟨(R Z1550 u86 86),(R (R Z5207 u84 84) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2528 113),(R Z6562 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z7244 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3561,(R (R Z7519 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4538,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1938 38),(R (R Z5470 u36 36) u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2761 38),(R (R Z6798 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R (R Z7764 u110 110) u118 118),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z4862 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2115,Z5849,Z2115,Z2115⟩,⟨(R Z2991 u26 26),(R (R Z6949 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z404 u88 88),(R Z3988 u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5070 u84 84),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2347,(R (R Z6238 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3177,(R Z7124 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),(R Z4234 u84 84),(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨(R u92 Z1644 92),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u49 Z2544 49),(R Z6639 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R Z7287 u110 110),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7539 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z793 79),Z4640,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1990,(R (R Z5669 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u127 Z2840 127),(R Z6844 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z268,Z3800,Z7816,Z268⟩,⟨(R Z1153 u24 24),Z4920,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2156,Z5994,Z2156,Z2156⟩,⟨(R u63 Z3024 63),Z6998,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4038,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1483,Z5145,Z1483,Z1483⟩,⟨(R u38 Z2365 38),(R (R Z6372 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3225 u118 118),(R (R Z7168 u110 110) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5292 u84 84),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2595 49),Z6714,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u65 Z116 65)⟩,⟨Z887,Z4710,Z887,Z887⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨Z2891,Z6873,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z318 15),Z3860,(R Z7852 u118 118),(R u15 Z318 15)⟩,⟨(R u90 Z1264 90),(R Z4949 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2219 108),(R Z6096 u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z7024,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z507,Z4096,Z507,Z507⟩,⟨Z1514,Z5188,Z1514,Z1514⟩,⟨(R Z2477 u44 44),(R Z6434 u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),(R (R Z7205 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,Z4340,Z697,Z697⟩,⟨(R Z1813 u100 100),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,Z6737,Z2647,Z2647⟩,⟨Z3458,(R (R Z7393 u110 110) u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3528,(R (R Z7490 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R (R Z4476 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1926 38),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2701 49),(R Z6775 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3724,(R Z7732 u118 118),(R Z188 u84 84)⟩,⟨Z986,(R Z4782 u84 84),Z986,Z986⟩,⟨Z2083,(R (R Z5784 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6910,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z379 u24 24),(R Z3906 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1341,Z5054,Z1341,Z1341⟩,⟨Z2300,Z6195,Z2300,Z2300⟩,⟨(R u63 Z3137 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4176,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5235 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6579,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R Z7253 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R (R Z7523 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R (R Z4568 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1942 38),(R (R Z5613 u36 36) u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2769 38),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7768 u118 118),(R u65 Z227 65)⟩,⟨Z1084,(R (R Z4866 u36 36) u100 100),Z1084,Z1084⟩,⟨Z2134,Z5872,Z2134,Z2134⟩,⟨(R u90 Z2998 90),(R (R Z6953 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4002,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1439 92),(R Z5081 u86 86),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2352,(R Z6287 u118 118),Z2352,Z2352⟩,⟨Z3190,(R Z7141 u110 110),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z622 15),(R Z4240 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5266 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6659 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z7291,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R (R (R Z7544 u24 24) u88 88) u118 118),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4660,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2004,Z5706,Z2004,Z2004⟩,⟨(R u127 Z2849 127),(R Z6852 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3823,(R Z7821 u118 118),(R Z295 u102 102)⟩,⟨Z1171,(R Z4925 u84 84),Z1171,Z1171⟩,⟨(R u108 Z2176 108),(R Z6014 u110 110),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3037 63),Z7009,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,Z4052,Z472,Z472⟩,⟨Z1494,(R (R Z5152 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2371,(R (R Z6378 u24 24) u88 88),Z2371,Z2371⟩,⟨(R (R Z3229 u110 110) u118 118),Z7173,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z677,(R Z4290 u86 86),Z677,Z677⟩,⟨Z1765,(R Z5297 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2607 49),Z6720,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3413,Z7350,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3677,Z7612,(R u65 Z127 65)⟩,⟨Z917,Z4724,Z917,Z917⟩,⟨Z2038,(R (R Z5764 u36 36) u100 100),Z2038,Z2038⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z6881 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3866,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z4999,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u108 Z2269 108),(R (R Z6114 u24 24) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3100 108),(R Z7033 u110 110),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z524 15),Z4120,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1525 u26 26),(R (R Z5193 u84 84) u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u108 Z2498 108),(R Z6519 u110 110),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3257 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z711,Z4356,Z711,Z711⟩,⟨Z1871,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1871,Z1871⟩,⟨Z2665,Z6741,Z2665,Z2665⟩,⟨Z3465,(R (R Z7398 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3539,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),Z4492,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1930 38),(R Z5402 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2719 49),Z6785,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3739,Z7741,(R (R Z192 u84 84) u100 100)⟩,⟨Z1027,(R Z4795 u86 86),Z1027,Z1027⟩,⟨Z2099,(R (R Z5788 u36 36) u100 100),Z2099,Z2099⟩,⟨Z2965,Z6916,Z2965,Z2965⟩⟩,⟨⟨Z390,Z3955,Z390,Z390⟩,⟨(R u92 Z1370 92),(R Z5060 u84 84),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2338,Z6211,Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4196 u84 84),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5242 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6598,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z7257,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R (R Z7528 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R (R Z4584 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1947 38),Z5647,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u63 Z2814 63),Z6829,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,(R Z7799 u110 110),(R u65 Z238 65)⟩,⟨Z1094,Z4901,Z1094,Z1094⟩,⟨Z2142,Z5957,Z2142,Z2142⟩,⟨(R u90 Z3006 90),(R (R Z6958 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4018,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1454,(R Z5087 u86 86),Z1454,Z1454⟩,⟨(R u38 Z2357 38),Z6346,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3197,(R Z7150 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4247 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6690 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3345,Z7304,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7549 u24 24) u88 88),Z88⟩,⟨(R u113 (R u65 Z847 65) 113),Z4676,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2010,(R (R Z5712 u36 36) u100 100),Z2010,Z2010⟩,⟨Z2859,(R Z6861 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3831,(R Z7829 u110 110),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1179 u88 88),(R Z4932 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2187 u110 110),(R Z6023 u118 118),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u127 Z3056 127),(R Z7014 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4058 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1499,(R (R Z5156 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7184 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,(R Z4304 u86 86),Z689,Z689⟩,⟨(R Z1788 u36 36),(R Z5306 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6727 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7371,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R Z7695 u118 118),Z139⟩,⟨Z940,Z4740,Z940,Z940⟩,⟨(R u38 Z2045 38),(R (R Z5769 u36 36) u100 100),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2912,Z6891,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z3875,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1320 90),(R (R Z5014 u36 36) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2275 108),Z6131,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3109 108),(R (R Z7039 u24 24) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4128 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1530,(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2511 49),Z6539,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R (R Z7214 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4424,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u38 Z1879 38),(R Z5366 u86 86),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2671 u36 36),Z6747,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3491,(R (R Z7403 u24 24) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R (R Z7513 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4508,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1934 38),(R Z5415 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2744 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3747,(R Z7750 u110 110),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),Z4851,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2108,Z5843,Z2108,Z2108⟩,⟨(R Z2987 u26 26),Z6929,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z400 u88 88),Z3980,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 Z1377 92),(R Z5066 u84 84),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2342 u110 110),Z6223,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3164 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4208 u84 84),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R (R Z5248 u36 36) u84 84) u100 100),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2540 113),(R Z6623 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),Z7269,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u1 Z43 1)⟩,⟨(R u79 Z788 79),Z4632,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,Z5661,Z1978,Z1978⟩,⟨(R u63 Z2826 63),(R Z6837 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z261,Z3793,(R Z7806 u118 118),Z261⟩,⟨(R Z1102 u24 24),(R (R Z4911 u36 36) u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2146,Z5970,Z2146,Z2146⟩,⟨Z3012,Z6991,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),Z4030,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,Z5135,Z1471,Z1471⟩,⟨Z2361,(R (R Z6363 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3201,Z7155,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z656 79),(R Z4262 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2576 113),(R Z6697 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3359,(R (R Z7310 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R (R (R Z7555 u24 24) u88 88) u118 118),(R u1 Z101 1)⟩,⟨Z864,Z4696,Z864,Z864⟩,⟨Z2025,(R (R Z5716 u36 36) u100 100),Z2025,Z2025⟩,⟨(R Z2882 u24 24),(R Z6867 u118 118),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3848,(R (R Z7838 u110 110) u118 118),(R u15 Z309 15)⟩,⟨Z1247,(R Z4936 u84 84),Z1247,Z1247⟩,⟨(R Z2212 u44 44),Z6064,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z7019,Z3068,Z3068⟩⟩,⟨⟨Z498,Z4074,Z498,Z498⟩,⟨Z1504,Z5177,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6395 u24 24) u88 88) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7198 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,Z4320,Z693,Z693⟩,⟨Z1809,(R Z5312 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2634 113),Z6731,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z7379 u110 110),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3703,Z7712,Z152⟩,⟨(R Z964 u84 84),Z4757,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2065,(R (R Z5773 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u49 Z2926 49),(R Z6897 u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z353,Z3880,Z353,Z353⟩,⟨(R u92 (R u90 Z1325 90) 92),(R (R Z5019 u36 36) u100 100),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u108 Z2287 108),Z6147,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3114 108),Z7050,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4142,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1538 90),(R (R Z5203 u84 84) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R Z7223 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4444,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,(R Z5372 u86 86),Z1911,Z1911⟩,⟨Z2684,Z6756,Z2684,Z2684⟩,⟨Z3498,(R (R Z7408 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R Z7459 u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z735 15),Z4466,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1922 u102 102),(R (R (R Z5378 u36 36) u86 86) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6764,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3719,(R (R Z7728 u110 110) u118 118),(R Z165 u36 36)⟩,⟨Z973,(R Z4777 u84 84),Z973,Z973⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5781 u36 36) u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2943 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3885,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5051,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6163 u118 118),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3126 63),(R Z7078 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z565,Z4164,Z565,Z565⟩,⟨Z1553,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2529 113),(R Z6563 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),Z7245,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,(R (R (R Z7520 u24 24) u88 88) u118 118),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R (R Z4560 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1939 38),Z5595,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2762,(R (R Z6799 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R Z7765 u110 110),(R u65 Z221 65)⟩,⟨Z1081,(R (R Z4863 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2130,Z5869,Z2130,Z2130⟩,⟨Z2992,(R (R Z6950 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z405 u88 88),Z3992,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z5072 u84 84),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2349,Z6255,Z2349,Z2349⟩,⟨Z3182,(R Z7133 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R Z4237 u84 84),(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u92 Z1645 92),(R Z5261 u84 84),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u49 Z2545 49),Z6643,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,(R (R Z7288 u110 110) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R (R Z7540 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u79 Z794 79),Z4648,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1996,(R (R Z5671 u36 36) u100 100),Z1996,Z1996⟩,⟨(R u127 Z2841 127),(R Z6846 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z275,Z3810,(R Z7817 u118 118),Z275⟩,⟨(R Z1154 u24 24),(R (R Z4921 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2164 108),Z5998,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3025 63),(R Z6999 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,⟨Z1490,Z5146,Z1490,Z1490⟩,⟨(R u38 Z2366 38),(R (R Z6373 u24 24) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3226 u110 110),(R Z7170 u118 118),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z669,(R (R (R Z4276 u36 36) u86 86) u100 100),Z669,Z669⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5294 u84 84),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2596 49),Z6715,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R (R Z7317 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R (R (R Z7564 u24 24) u88 88) u118 118),(R u65 Z117 65)⟩,⟨(R Z888 u26 26),Z4712,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z2032 38),(R (R Z5761 u36 36) u100 100),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2902,(R Z6878 u110 110),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z320 15),Z3861,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1267 90),(R Z4950 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 Z2223 108),Z6098,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7025 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,⟨Z1515,Z5189,Z1515,Z1515⟩,⟨Z2478,(R Z6435 u110 110),Z2478,Z2478⟩,⟨(R u127 Z3253 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,Z4344,Z702,Z702⟩,⟨(R Z1814 u100 100),(R Z5345 u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,Z6738,Z2652,Z2652⟩,⟨Z3460,(R Z7394 u110 110),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3530,(R (R Z7491 u24 24) u88 88),(R u1 Z14 1)⟩,⟨(R u79 Z744 79),Z4482,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1927 38),(R Z5393 u86 86),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2706 49),(R Z6777 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3733,Z7733,(R Z189 u100 100)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4788 u86 86),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2084,(R (R Z5785 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R Z6913 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,Z3927,Z380,Z380⟩,⟨(R Z1364 u28 28),Z5055,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2315,Z6199,Z2315,Z2315⟩,⟨(R u63 Z3140 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4184,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6587 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z7254,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R (R Z7524 u24 24) u88 88),Z35⟩,⟨(R u15 Z765 15),(R (R Z4572 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1943 38),(R (R Z5616 u36 36) u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2773 38),(R (R Z6805 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7778 u110 110),(R u65 Z232 65)⟩,⟨Z1085,(R (R Z4867 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2135,(R (R Z5899 u24 24) u88 88),Z2135,Z2135⟩,⟨Z3002,(R (R (R Z6955 u24 24) u88 88) u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),Z4006,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R Z1445 u84 84) 92),(R Z5084 u86 86),(R u92 (R Z1445 u84 84) 92),(R u92 (R Z1445 u84 84) 92)⟩,⟨(R u38 Z2353 38),(R (R Z6294 u24 24) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3194,(R Z7143 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z632 15),(R Z4242 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5267 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6663,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,(R Z7292 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R Z7545 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4664,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2006,Z5707,Z2006,Z2006⟩,⟨(R u127 Z2850 127),(R Z6854 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3826,Z7822,(R (R Z296 u86 86) u102 102)⟩,⟨Z1174,(R Z4926 u84 84),Z1174,Z1174⟩,⟨(R u108 Z2177 108),(R Z6015 u110 110),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3049 127),Z7010,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4053 u84 84),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1495,(R (R Z5153 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6379 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z682,(R Z4292 u86 86),Z682,Z682⟩,⟨Z1785,(R Z5299 u84 84),Z1785,Z1785⟩,⟨(R u49 Z2610 49),Z6721,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3415,Z7359,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,Z7617,(R u65 Z128 65)⟩,⟨Z922,Z4732,Z922,Z922⟩,⟨Z2039,(R (R Z5765 u36 36) u100 100),Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6883 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3868,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5000,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u108 Z2271 108),(R (R Z6115 u24 24) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3105 108),(R Z7034 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4122 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1526 u26 26),(R (R Z5195 u84 84) u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R Z2504 u110 110),(R Z6525 u118 118),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3259 127),(R (R (R Z7211 u24 24) u88 88) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z714,Z4360,Z714,Z714⟩,⟨(R u38 Z1873 38),(R Z5356 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2668 u36 36),Z6742,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3467,(R (R Z7400 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R (R Z7498 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u79 Z749 79),Z4496,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1931 38),(R Z5412 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2738 113),(R Z6789 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3741,Z7742,(R (R Z193 u84 84) u100 100)⟩,⟨Z1046,(R (R Z4803 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2104,Z5824,Z2104,Z2104⟩,⟨Z2966,Z6917,Z2966,Z2966⟩⟩,⟨⟨Z392,Z3971,Z392,Z392⟩,⟨(R u92 Z1371 92),(R Z5061 u84 84),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2339,(R Z6218 u110 110),Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4201 u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5243 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6604,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),(R Z7261 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R (R (R Z7529 u24 24) u88 88) u118 118),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R (R Z4588 u36 36) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z1948 38),Z5649,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2815 63),Z6831,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R Z7801 u118 118),(R u65 Z239 65)⟩,⟨Z1095,(R Z4904 u84 84),Z1095,Z1095⟩,⟨Z2143,Z5959,Z2143,Z2143⟩,⟨Z3008,Z6970,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z437 65),Z4020,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1456,Z5115,Z1456,Z1456⟩,⟨Z2358,(R (R Z6350 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3198,Z7151,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),(R Z4248 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6691 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,(R Z7305 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R (R (R Z7550 u24 24) u88 88) u118 118),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4680,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2013,(R (R Z5713 u36 36) u100 100),Z2013,Z2013⟩,⟨Z2860,Z6862,Z2860,Z2860⟩⟩,⟨⟨Z300,Z3832,(R Z7830 u118 118),Z300⟩,⟨(R Z1180 u88 88),(R Z4933 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R (R Z6046 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z7015,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4060 u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1500,Z5171,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6390 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7186 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,(R Z4306 u86 86),Z690,Z690⟩,⟨(R Z1789 u36 36),(R Z5307 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),Z6728,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,(R Z7373 u110 110),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R Z7708 u110 110),Z141⟩,⟨Z941,(R (R Z4741 u36 36) u100 100),Z941,Z941⟩,⟨(R u38 Z2046 38),(R (R Z5770 u36 36) u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2917 49),Z6892,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3876,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1322 90),(R (R Z5016 u36 36) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2280 108),Z6135,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3111 108),Z7045,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4132,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1532 90),(R (R Z5200 u84 84) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2514 49),Z6540,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,Z7218,Z3264,Z3264⟩⟩,⟨⟨(R Z721 u110 110),Z4426,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u38 Z1880 38),(R Z5369 u86 86),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2672 u36 36),Z6749,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3493,(R (R Z7404 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,(R (R Z7515 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4512,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1935 38),(R (R Z5454 u36 36) u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2745 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3749,(R Z7752 u118 118),(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),Z4855,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2109,Z5844,Z2109,Z2109⟩,⟨(R Z2988 u26 26),(R (R Z6932 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z401,(R Z3982 u84 84),Z401,Z401⟩,⟨Z1393,(R Z5067 u84 84),Z1393,Z1393⟩,⟨(R Z2343 u110 110),(R Z6226 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3165 127),Z7119,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4210 u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1629 u28 28),(R Z5251 u84 84),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2541,(R Z6624 u118 118),Z2541,Z2541⟩,⟨(R u127 Z3300 127),(R Z7270 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R (R Z7536 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),Z4634,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1983,(R (R Z5665 u36 36) u100 100),Z1983,Z1983⟩,⟨Z2829,Z6838,Z2829,Z2829⟩⟩,⟨⟨(R u38 Z262 38),Z3794,(R (R Z7813 u110 110) u118 118),(R u38 Z262 38)⟩,⟨Z1129,Z4917,Z1129,Z1129⟩,⟨Z2153,(R (R Z5974 u24 24) u88 88),Z2153,Z2153⟩,⟨Z3018,Z6993,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,Z5136,Z1478,Z1478⟩,⟨(R u38 Z2362 38),(R (R Z6366 u24 24) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3203,(R Z7156 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R Z4264 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5276 u36 36) u84 84) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2577 113),(R Z6703 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3378,(R (R Z7311 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R (R Z7556 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z876,Z4700,Z876,Z876⟩,⟨Z2027,Z5728,Z2027,Z2027⟩,⟨(R Z2883 u24 24),Z6868,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),Z3849,(R (R Z7849 u110 110) u118 118),(R u15 Z314 15)⟩,⟨(R Z1259 u26 26),(R Z4941 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2214 u44 44),Z6072,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,(R Z7020 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z501 90),Z4076,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1508,Z5183,Z1508,Z1508⟩,⟨Z2454,(R (R Z6398 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3249 127),Z7199,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,Z4324,Z694,Z694⟩,⟨Z1810,(R Z5316 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2635 113),Z6733,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,Z7385,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z155,Z3704,(R Z7714 u110 110),Z155⟩,⟨(R Z965 u84 84),(R (R Z4758 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2066,(R (R Z5776 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u49 Z2927 49),Z6898,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z357,Z3881,Z357,Z357⟩,⟨(R u92 (R u90 Z1326 90) 92),(R (R Z5020 u36 36) u100 100),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6154 u110 110),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 (R u92 Z3116 92) 108),(R Z7051 u118 118),(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4144,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1539 90),(R (R Z5204 u84 84) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2525 113),(R Z6555 u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z7238,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4448,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1917,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1917,Z1917⟩,⟨(R Z2694 u100 100),Z6757,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3501,(R (R (R Z7409 u24 24) u88 88) u118 118),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7466 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z4468,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1923,Z1923⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6765 u24 24) u88 88),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z172,Z3721,(R Z7729 u110 110),Z172⟩,⟨Z974,(R Z4780 u84 84),Z974,Z974⟩,⟨(R Z2080 u102 102),(R (R Z5782 u36 36) u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u113 Z2946 113),Z6907,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3886,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1334 90),Z5052,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z6178 u24 24) u88 88),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u63 Z3127 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z567,Z4168,Z567,Z567⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5215 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6564 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z7246 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,(R (R Z7521 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R (R Z4561 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1940 38),(R (R Z5610 u36 36) u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2767 38),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R Z7766 u118 118),(R u65 Z225 65)⟩,⟨Z1082,(R (R Z4864 u36 36) u100 100),Z1082,Z1082⟩,⟨Z2131,Z5870,Z2131,Z2131⟩,⟨(R u90 Z2995 90),(R (R Z6951 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z408 1),Z3998,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5075 u86 86),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u38 Z2350 38),(R Z6279 u110 110),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3184,Z7134,Z3184,Z3184⟩⟩,⟨⟨Z618,(R Z4238 u84 84),Z618,Z618⟩,⟨(R Z1656 u88 88),(R Z5264 u84 84),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2546 49),(R Z6647 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,(R Z7289 u110 110),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u65 Z65 65)⟩,⟨Z810,Z4652,Z810,Z810⟩,⟨Z2001,Z5702,Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z6847,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z284,Z3813,(R Z7819 u110 110),Z284⟩,⟨Z1167,(R Z4922 u84 84),Z1167,Z1167⟩,⟨(R u108 Z2165 108),Z6007,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3031 63),Z7006,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z459,Z4044,Z459,Z459⟩,⟨Z1491,(R (R Z5149 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2367,(R (R Z6374 u24 24) u88 88),Z2367,Z2367⟩,⟨(R (R Z3227 u110 110) u118 118),Z7171,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z671,(R Z4284 u86 86),Z671,Z671⟩,⟨(R Z1762 u100 100),(R Z5295 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2597 49),Z6716,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R (R Z7318 u24 24) u88 88) u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R (R Z7565 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z889 u26 26),Z4716,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z2033 38),(R (R Z5762 u36 36) u100 100),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2906 u118 118),(R (R Z6879 u110 110) u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3863,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,(R Z4951 u86 86),Z1287,Z1287⟩,⟨(R u108 Z2224 108),Z6103,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7031 u110 110),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4112,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1516,Z5191,Z1516,Z1516⟩,⟨(R Z2479 u44 44),Z6495,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,Z4348,Z705,Z705⟩,⟨(R Z1815 u100 100),(R Z5348 u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,Z6739,Z2656,Z2656⟩,⟨Z3463,(R Z7395 u118 118),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R (R Z7494 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),Z4484,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1928 38),(R Z5399 u86 86),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2707 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3735,(R Z7737 u110 110),(R (R Z190 u84 84) u100 100)⟩,⟨Z1023,(R (R (R Z4789 u36 36) u86 86) u100 100),Z1023,Z1023⟩,⟨Z2087,(R (R Z5786 u36 36) u100 100),Z2087,Z2087⟩,⟨(R u113 Z2956 113),Z6914,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z383,Z3931,Z383,Z383⟩,⟨(R Z1366 u28 28),Z5056,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2318,Z6203,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4188,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5239 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6591,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),(R Z7255 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R (R Z7525 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R (R Z4576 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1944 38),Z5629,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2775,Z6807,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7791 u110 110),(R u65 Z233 65)⟩,⟨Z1086,Z4881,Z1086,Z1086⟩,⟨Z2136,Z5915,Z2136,Z2136⟩,⟨Z3003,(R (R Z6956 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4010 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R Z5085 u86 86),Z1447,Z1447⟩,⟨Z2354,Z6310,Z2354,Z2354⟩,⟨Z3195,Z7144,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z633 15),(R Z4243 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6666 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3335,(R (R Z7293 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R (R Z7546 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4668,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2007,(R (R Z5709 u36 36) u100 100),Z2007,Z2007⟩,⟨(R u127 Z2852 127),Z6857,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3829,(R Z7827 u110 110),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R (R (R Z4927 u36 36) u84 84) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2178 108),Z6019,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3050 127),(R Z7012 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4055 u84 84),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1496,(R (R Z5154 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),Z7177,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z683,(R Z4294 u86 86),Z683,Z683⟩,⟨(R Z1786 u36 36),(R Z5302 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),Z6723,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R Z7360 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3682,Z7689,(R u65 Z129 65)⟩,⟨Z924,Z4733,Z924,Z924⟩,⟨Z2040,(R (R Z5766 u36 36) u100 100),Z2040,Z2040⟩,⟨(R Z2910 u88 88),Z6884,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3873,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5002 u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u108 Z2272 108),Z6119,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u92 Z3106 92),Z7035,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4124 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1527 90),(R (R Z5196 u84 84) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2509 49),(R Z6527 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z7212 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z718,Z4368,Z718,Z718⟩,⟨(R u38 Z1874 38),(R Z5361 u86 86),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2669,(R Z6744 u110 110),Z2669,Z2669⟩,⟨Z3488,(R (R Z7401 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,(R (R (R Z7499 u24 24) u88 88) u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),Z4502,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1932 38),(R Z5413 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2739 113),Z6790,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z194,Z3742,(R Z7744 u110 110),Z194⟩,⟨Z1048,(R (R Z4839 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2105,Z5833,Z2105,Z2105⟩,⟨Z2968,(R (R Z6918 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨Z394,Z3976,Z394,Z394⟩,⟨(R u92 Z1375 92),(R Z5062 u84 84),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2340,(R Z6219 u110 110),Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R Z4203 u84 84),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨Z1606,(R Z5244 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6607,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),(R Z7263 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R (R Z7530 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4624,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1950 38),(R (R Z5653 u36 36) u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u63 Z2820 63),(R Z6835 u110 110),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z247,Z3773,Z7802,Z247⟩,⟨Z1096,(R Z4905 u86 86),Z1096,Z1096⟩,⟨Z2144,Z5963,Z2144,Z2144⟩,⟨(R u90 Z3009 90),(R Z6988 u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z440 65),Z4024,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,Z5124,Z1464,Z1464⟩,⟨(R u38 Z2359 38),(R (R Z6358 u24 24) u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3199,Z7152,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z647 79),(R Z4250 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2571 113),(R (R Z6694 u110 110) u118 118),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3352,(R (R Z7307 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R (R Z7551 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4684,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R (R Z5714 u36 36) u100 100),Z2016,Z2016⟩,⟨Z2871,Z6863,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z302 15),Z3842,Z7831,(R u15 Z302 15)⟩,⟨Z1181,(R Z4934 u84 84),Z1181,Z1181⟩,⟨Z2203,(R (R Z6047 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u127 Z3062 127),Z7016,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4064,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1502,Z5173,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6391 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7188 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,(R Z4308 u86 86),Z691,Z691⟩,⟨Z1791,(R Z5309 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R Z6729 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3433,Z7374,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z146,Z3699,(R Z7710 u118 118),Z146⟩,⟨Z960,Z4747,Z960,Z960⟩,⟨Z2050,(R (R Z5771 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u49 Z2920 49),Z6893,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3878,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1323 90),(R (R Z5017 u36 36) u100 100),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2281 108),Z6139,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u92 Z3112 92),Z7046,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u79 Z545 79),Z4138,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1533 90),(R (R Z5201 u84 84) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2515 49),Z6542,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),Z7219,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4432 u36 36) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1887,(R Z5370 u86 86),Z1887,Z1887⟩,⟨(R Z2673 u36 36),(R (R Z6750 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3495,(R (R Z7405 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,(R (R Z7516 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z758,(R (R Z4516 u36 36) u100 100),Z758,Z758⟩,⟨(R u38 Z1936 38),(R (R Z5466 u36 36) u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2750 u118 118),(R (R Z6796 u24 24) u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,(R Z7755 u110 110),(R u1 Z207 1)⟩,⟨(R Z1072 u86 86),(R (R Z4860 u36 36) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2110,Z5845,Z2110,Z2110⟩,⟨(R Z2989 u26 26),Z6936,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z402 u88 88),(R Z3984 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5068 u84 84),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2344 u110 110),(R Z6227 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3166 127),Z7120,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R Z1630 u24 24),(R Z5254 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),Z6626,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3316,(R Z7274 u110 110),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3601,(R (R (R Z7537 u24 24) u88 88) u118 118),(R u1 Z45 1)⟩,⟨(R u79 Z791 79),Z4636,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1987,(R (R Z5667 u36 36) u100 100),Z1987,Z1987⟩,⟨(R u127 Z2834 127),Z6841,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3797,(R Z7814 u110 110),(R u38 Z263 38)⟩,⟨Z1141,Z4918,Z1141,Z1141⟩,⟨Z2154,(R (R Z5975 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u63 Z3019 63),Z6994,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4034,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,(R (R Z5138 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u38 Z2363 38),(R (R Z6367 u24 24) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3216,Z7157,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z658 79),(R Z4266 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1758,(R Z5285 u84 84),Z1758,Z1758⟩,⟨(R Z2593 u118 118),(R Z6710 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3392,(R (R Z7312 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z113,Z3644,(R (R (R Z7561 u24 24) u88 88) u110 110),Z113⟩,⟨Z877,Z4704,Z877,Z877⟩,⟨Z2028,Z5737,Z2028,Z2028⟩,⟨(R Z2884 u24 24),(R Z6870 u110 110),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),Z3854,(R Z7850 u110 110),(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),(R (R (R Z4942 u36 36) u86 86) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2217 108),(R Z6087 u110 110),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3073,Z7021,Z3073,Z3073⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4082 u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1509,Z5186,Z1509,Z1509⟩,⟨(R Z2475 u44 44),(R (R Z6399 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3250 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,(R (R Z4330 u36 36) u100 100),Z695,Z695⟩,⟨Z1811,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1811,Z1811⟩,⟨(R u113 Z2636 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3454,Z7387,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z158,Z3706,Z7717,Z158⟩,⟨(R Z966 u84 84),Z4767,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2076,(R (R Z5778 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u49 Z2930 49),(R Z6899 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z366,Z3882,Z366,Z366⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5033,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R Z6155 u110 110),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),(R (R Z7054 u24 24) u88 88),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4146,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1542,(R (R Z5205 u84 84) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2526 113),Z6558,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z7240,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4450,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1918 u102 102),(R (R (R Z5375 u36 36) u86 86) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2695 u84 84),(R Z6760 u110 110),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3510,(R (R Z7410 u24 24) u88 88),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3527,(R (R Z7484 u110 110) u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4470,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1925 38),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2700,Z6768,Z2700,Z2700⟩⟩,⟨⟨Z178,Z3722,(R Z7730 u118 118),Z178⟩,⟨Z980,(R Z4781 u84 84),Z980,Z980⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5783 u36 36) u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),Z6909,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3903,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1339 90),Z5053,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2295,Z6194,Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z7084 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,Z4172,Z576,Z576⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5218 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6566,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z7249,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R (R Z7522 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R (R Z4564 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1941 38),(R (R Z5611 u36 36) u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2768,(R (R Z6803 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),Z3762,Z7767,(R u65 Z226 65)⟩,⟨Z1083,(R (R Z4865 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2133,Z5871,Z2133,Z2133⟩,⟨Z2997,(R (R Z6952 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z411 1),Z4000,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2351,Z6283,Z2351,Z2351⟩,⟨Z3188,(R Z7135 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z621 15),(R Z4239 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R Z5265 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R Z6648 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,(R Z7290 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R (R Z7543 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z811,Z4656,Z811,Z811⟩,⟨Z2002,Z5703,Z2002,Z2002⟩,⟨(R u127 Z2847 127),Z6848,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3820,Z7820,(R Z294 u86 86)⟩,⟨Z1168,(R Z4924 u84 84),Z1168,Z1168⟩,⟨(R u108 Z2166 108),(R Z6013 u110 110),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3035 63),Z7008,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z463,Z4046,Z463,Z463⟩,⟨Z1493,(R (R Z5150 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u38 Z2368 38),(R (R Z6375 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7172 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z676,(R Z4288 u86 86),Z676,Z676⟩,⟨(R Z1763 u102 102),(R Z5296 u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2598 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,(R (R Z7319 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R (R (R Z7566 u24 24) u88 88) u118 118),(R u65 Z126 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4720,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u38 Z2034 38),(R (R Z5763 u36 36) u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6880 u110 110),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3864,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z4992 u36 36) u100 100),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2241,Z6107,Z2241,Z2241⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7032 u110 110) u118 118),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4116,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1520,Z5192,Z1520,Z1520⟩,⟨(R u108 Z2497 108),(R Z6517 u110 110),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3256 127),(R (R Z7208 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z708,Z4352,Z708,Z708⟩,⟨Z1817,(R Z5349 u86 86),Z1817,Z1817⟩,⟨Z2658,Z6740,Z2658,Z2658⟩,⟨Z3464,Z7396,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R (R Z7495 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4488,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1929 38),(R Z5401 u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2717 49),Z6783,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3738,(R Z7739 u118 118),(R (R Z191 u84 84) u100 100)⟩,⟨Z1025,(R Z4791 u86 86),Z1025,Z1025⟩,⟨Z2095,(R (R Z5787 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6915 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z386,(R (R Z3934 u36 36) u100 100),Z386,Z386⟩,⟨(R u92 Z1369 92),(R (R Z5057 u84 84) u86 86),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2319,Z6207,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4190 u84 84) u86 86),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5241 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6595 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z7256,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z4580 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1946 38),Z5644,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2806,(R Z6814 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R Z7794 u118 118),(R u65 Z237 65)⟩,⟨Z1093,Z4899,Z1093,Z1093⟩,⟨Z2141,Z5951,Z2141,Z2141⟩,⟨(R u90 Z3004 90),(R (R (R Z6957 u24 24) u88 88) u118 118),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4012 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R Z5086 u86 86),Z1452,Z1452⟩,⟨(R u38 Z2356 38),(R Z6343 u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3196,(R Z7148 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),(R Z4244 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6667 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3341,Z7296,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R (R (R Z7548 u24 24) u88 88) u110 110),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4672,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2009,(R (R Z5710 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2855,(R Z6859 u110 110),Z2855,Z2855⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3830,(R (R Z7828 u110 110) u118 118),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R Z4929 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2182,(R Z6022 u118 118),Z2182,Z2182⟩,⟨(R u127 Z3051 127),Z7013,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4056 u84 84),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1497,(R (R Z5155 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),Z7180,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,(R Z4296 u86 86),Z688,Z688⟩,⟨(R Z1787 u36 36),(R Z5303 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),Z6724,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7361,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3684,(R Z7693 u110 110),(R u65 Z130 65)⟩,⟨Z936,(R Z4734 u84 84),Z936,Z936⟩,⟨(R u38 Z2044 38),(R (R Z5767 u36 36) u100 100),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z6887 u24 24) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3874,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1319 90),(R (R Z5013 u36 36) u100 100),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2274 108),Z6125,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z7036 u118 118),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4126 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1529,(R (R Z5197 u84 84) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2510 49),Z6535,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7213 u24 24) u88 88) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4422,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u38 Z1875 38),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R Z2670 u36 36),(R Z6746 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3489,(R (R Z7402 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R Z7512 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z4504,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1933 38),(R Z5414 u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2743 113),(R Z6791 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3745,(R Z7746 u118 118),(R u1 Z200 1)⟩,⟨Z1063,(R (R Z4849 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2107,Z5835,Z2107,Z2107⟩,⟨Z2977,(R Z6928 u110 110),Z2977,Z2977⟩⟩,⟨⟨Z397,Z3978,Z397,Z397⟩,⟨(R u92 Z1376 92),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2341,Z6222,Z2341,Z2341⟩,⟨(R u127 Z3163 127),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4206 u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5247 u84 84),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2539 113),(R Z6615 u110 110),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3298 127),(R Z7268 u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R (R Z7532 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z787 79),Z4628,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z5660,Z1977,Z1977⟩,⟨(R u63 Z2824 63),Z6836,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u38 Z256 38),Z3774,(R Z7804 u110 110),(R u38 Z256 38)⟩,⟨(R Z1100 u24 24),Z4910,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2145,Z5967,Z2145,Z2145⟩,⟨(R u90 Z3010 90),(R Z6990 u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4028,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1470,(R (R Z5128 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2360,(R (R Z6362 u24 24) u88 88),Z2360,Z2360⟩,⟨Z3200,(R Z7154 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),(R Z4256 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,(R (R Z7309 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4692,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2024,(R (R Z5715 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2880,(R Z6865 u110 110),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z308 15),Z3847,(R Z7832 u118 118),(R u15 Z308 15)⟩,⟨Z1235,(R Z4935 u84 84),Z1235,Z1235⟩,⟨Z2204,Z6063,Z2204,Z2204⟩,⟨(R u127 Z3063 127),(R Z7018 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4072,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1503,Z5174,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),Z7195,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,(R Z4310 u86 86),Z692,Z692⟩,⟨Z1808,(R Z5311 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6730,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,Z7376,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z149,Z3701,Z7711,Z149⟩,⟨Z961,(R Z4751 u84 84),Z961,Z961⟩,⟨Z2064,(R (R Z5772 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u49 Z2921 49),Z6894,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z3879,Z349,Z349⟩,⟨(R u90 Z1324 90),(R (R Z5018 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2284 108),Z6143,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z7049 u110 110),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4140,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1536,(R (R Z5202 u84 84) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2518 49),Z6543,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),Z7220,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z723 u110 110),Z4440,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1897,(R Z5371 u86 86),Z1897,Z1897⟩,⟨Z2678,Z6753,Z2678,Z2678⟩,⟨Z3496,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3560,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4528,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1937 38),(R (R Z5469 u36 36) u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2756 38),(R (R Z6797 u24 24) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3758,(R Z7763 u110 110),(R u1 Z212 1)⟩,⟨(R Z1074 u86 86),(R (R Z4861 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2113,Z5846,Z2113,Z2113⟩,⟨(R Z2990 u26 26),(R (R Z6948 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z403 u88 88),(R Z3986 u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5069 u84 84),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R Z2345 u110 110),Z6230,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3175,Z7122,Z3175,Z3175⟩⟩,⟨⟨(R u108 Z609 108),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5257 u84 84),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2543 49),Z6629,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7276 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R (R Z7538 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z792 79),Z4638,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1989,(R (R Z5668 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u127 Z2837 127),Z6842,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z267 38),Z3799,(R Z7815 u118 118),(R u38 Z267 38)⟩,⟨Z1148,Z4919,Z1148,Z1148⟩,⟨Z2155,Z5991,Z2155,Z2155⟩,⟨(R u63 Z3023 63),(R Z6997 u110 110),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4036,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z5141,Z1482,Z1482⟩,⟨Z2364,(R (R Z6370 u24 24) u88 88),Z2364,Z2364⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z7167 u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4270 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5288 u84 84),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2594,Z6713,Z2594,Z2594⟩,⟨Z3394,(R (R Z7313 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3647,(R (R (R (R Z7562 u24 24) u88 88) u110 110) u118 118),(R u65 Z115 65)⟩,⟨(R Z885 u26 26),Z4708,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2029,Z5751,Z2029,Z2029⟩,⟨(R Z2885 u24 24),(R Z6872 u118 118),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z317 15),Z3858,(R (R Z7851 u110 110) u118 118),(R u15 Z317 15)⟩,⟨(R u90 Z1262 90),(R Z4948 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2218 108),(R Z6095 u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3082,(R Z7023 u110 110),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4084 u36 36) u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1510,Z5187,Z1510,Z1510⟩,⟨(R Z2476 u44 44),Z6411,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z7204 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z696,(R (R Z4332 u36 36) u100 100),Z696,Z696⟩,⟨(R Z1812 u100 100),(R Z5323 u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,Z6735,Z2645,Z2645⟩,⟨Z3456,(R Z7392 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3716,(R Z7721 u118 118),(R Z163 u36 36)⟩,⟨(R Z967 u84 84),(R (R (R Z4774 u36 36) u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5779 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u49 Z2932 49),Z6900,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3883,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5048,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u108 Z2291 108),Z6159,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3124,(R Z7064 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4152 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),(R (R Z5206 u84 84) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2527 113),Z6559,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z7241,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1919 u102 102),(R (R (R Z5376 u36 36) u86 86) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6762 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3517,(R Z7449 u110 110),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28680 ok28680)
