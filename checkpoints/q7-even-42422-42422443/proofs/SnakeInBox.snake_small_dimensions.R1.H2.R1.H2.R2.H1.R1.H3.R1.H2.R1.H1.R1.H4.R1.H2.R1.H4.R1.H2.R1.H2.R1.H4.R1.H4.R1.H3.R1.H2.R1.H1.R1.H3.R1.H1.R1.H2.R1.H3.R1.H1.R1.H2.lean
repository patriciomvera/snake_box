import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s17017 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 891787497707962376) (lf 155655) (lf 155655)) (node (lf 32438747488267) (lf 7785283652) (lf 32438747488267) (lf 32438747488267)) (lf 139103322218715) (lf 94569274638376)) (node (node (lf 95117487743115) (lf 846753703544717324) (lf 95117487743115) (lf 95117487743115)) (lf 135802102669491) (lf 7986913395) (lf 113262180548666)) (node (node (lf 14429642899) (lf 103358119936036) (lf 14429642899) (lf 14429642899)) (lf 5436399685) (lf 17249050865) (lf 81370236354580)) (node (node (lf 1237135) (lf 990893079265738800) (lf 1237135) (lf 1237135)) (lf 12470512453668972421138) (lf 3440993) (lf 105015306780722))) (node (node (node (lf 4630814725) (lf 74773770403848) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 115456506216528) (lf 33538124898341) (lf 33538124898341)) (lf 778331) (lf 116559775957036)) (node (node (lf 13892722831) (lf 945832894541742092) (lf 13892722831) (lf 13892722831)) (lf 16644513974) (lf 2039929) (lf 138554572243056)) (node (node (lf 14698127515) (lf 120952453627940) (lf 14698127515) (lf 14698127515)) (lf 58829979607051) (lf 3375385) (lf 105015708942372)) (node (node (lf 160531650773029) (lf 108858631045168) (lf 160531650773029) (lf 160531650773029)) (lf 64327672045589) (lf 3252619) (lf 111057050353732))) (node (node (node (lf 13356032135) (lf 76969035464716) (lf 13356032135) (lf 13356032135)) (lf 131403384971407) (lf 876647) (lf 102266258800686)) (node (node (lf 87970662154376) (lf 7748461254658811691028) (lf 87970662154376) (lf 87970662154376)) (lf 9224227823600260169882) (lf 70926889558077) (lf 74773166587912)) (node (node (lf 121506572230805) (lf 91264834371622) (lf 121506572230805) (lf 121506572230805)) (lf 6241689613) (lf 3211569) (lf 945860936248999974)) (node (node (lf 819750800968704134) (lf 8117414170323392626744) (lf 819750800968704134) (lf 819750800968704134)) (lf 15101255893) (lf 8855193839290336739344) (lf 108858027147334))) (node (node (node (lf 10403029131) (lf 846753699786522636) (lf 10403029131) (lf 10403029131)) (lf 91882494582086001678942224) (lf 2072749) (lf 1753174)) (node (node (lf 1946329107) (lf 945837293393559572) (lf 1946329107) (lf 1946329107)) (lf 1564859) (lf 2105535) (lf 860290892316508172)) (node (node (lf 8117414157133615939724) (lf 846770193803214890) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 7583965263) (lf 3359055) (lf 6375899184)) (node (node (lf 26940786647049) (lf 103359462277180) (lf 26940786647049) (lf 26940786647049)) (lf 9224371956933029675162) (lf 138548129792016) (lf 6980100176)))) (node (node (node (node (lf 1204357) (lf 6789149491433807593480) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 120954064437316) (lf 96218878664843) (lf 96218878664843)) (lf 139103053766813) (lf 100066832859176)) (node (node (lf 95118293082253) (lf 990868890010025996) (lf 95118293082253) (lf 95118293082253)) (lf 9076653869361651925158) (lf 7718199347) (lf 131955220676686)) (node (node (lf 963870385950048390) (lf 101159633616932) (lf 963870385950048390) (lf 963870385950048390)) (lf 5436399625) (lf 17248952545) (lf 1004413777510744084)) (node (node (lf 8191210140627507527822) (lf 103359462211632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 981902380739747986) (lf 3162467) (lf 945860937456959544))) (node (node (node (lf 2617319431) (lf 846751501300236296) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 990907374527807570) (lf 26941055082509) (lf 26941055082509)) (lf 1827035) (lf 138550008840236)) (node (node (lf 13892968591) (lf 990873288056274964) (lf 13892968591) (lf 13892968591)) (lf 33539064487979) (lf 16712130745) (lf 8855446081551400173658)) (node (node (lf 14698111115) (lf 108858631045156) (lf 14698111115) (lf 14698111115)) (lf 13826089098) (lf 3391773) (lf 14965833764)) (node (node (lf 1368103) (lf 120952453726256) (lf 1368103) (lf 1368103)) (lf 121510330785941) (lf 3187075) (lf 14965932100))) (node (node (node (lf 92918464454791) (lf 909804095509135372) (lf 92918464454791) (lf 92918464454791)) (lf 1071961176664227982) (lf 6912794663) (lf 116559910174766)) (node (node (lf 5570453523) (lf 846758099175309332) (lf 5570453523) (lf 5570453523)) (lf 68723570860061) (lf 16980599005) (lf 1004413776705437704)) (node (node (lf 103914654638229) (lf 891803992664358950) (lf 103914654638229) (lf 103914654638229)) (lf 100949364644900102929432590) (lf 3359031) (lf 122606687518758)) (node (node (lf 1384489) (lf 945857082321043512) (lf 1384489) (lf 1384489)) (lf 136354475983060) (lf 95667175669776) (lf 108858631249990))) (node (node (node (lf 13624270987) (lf 990868890009862156) (lf 13624270987) (lf 13624270987)) (lf 63225878470707) (lf 7584210991) (lf 2031736)) (node (node (lf 117108525670533) (lf 91262686642212) (lf 117108525670533) (lf 117108525670533)) (lf 565253) (lf 2023663) (lf 76972189941772)) (node (node (lf 270351) (lf 93463857627178) (lf 270351) (lf 270351)) (lf 925777) (lf 3162451) (lf 12818448432)) (node (node (lf 57727112224777) (lf 103361072988220) (lf 57727112224777) (lf 57727112224777)) (lf 53332555817045) (lf 94568469331996) (lf 120953259155548)))) (node (node (node (node (lf 80273610948740) (lf 7305676339897124077576) (lf 80273610948740) (lf 80273610948740)) (node (lf 102266259734699) (lf 108858631127110) (lf 102266259734699) (lf 102266259734699)) (lf 139103053717661) (lf 131952670539816)) (node (node (lf 774704907278172292) (lf 891789699013197836) (lf 774704907278172292) (lf 774704907278172292)) (lf 1515577) (lf 1675407238955417684) (lf 131955623329876)) (node (node (lf 1261038684136980488) (lf 909830483788398628) (lf 1261038684136980488) (lf 1261038684136980488)) (lf 7046995977) (lf 3285391) (lf 990896931314827284)) (node (node (lf 270353) (lf 108856349327408) (lf 270353) (lf 270353)) (lf 51132995625029) (lf 3441009) (lf 105015977476156))) (node (node (node (lf 9597689991) (lf 74772159954952) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 12987084341976450695248) (lf 117659287601196)) (node (node (lf 82209907429036952849072140) (lf 846758097833033748) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 138001394393259) (lf 8389615707) (lf 1004384089891045384)) (node (node (lf 33537051025429) (lf 7785283620) (lf 33537051025429) (lf 33537051025429)) (lf 6241787979) (lf 3195173) (lf 115461539381284)) (node (node (lf 10846928735012546469894) (lf 120954064437296) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 12618104422856248573974) (lf 3506557) (lf 120952655151172))) (node (node (node (lf 92368171745412) (lf 747674509326467084) (lf 92368171745412) (lf 92368171745412)) (lf 26941189333009) (lf 66528037642281) (lf 138550143057966)) (node (node (lf 14161191059) (lf 990873288056537108) (lf 14161191059) (lf 14161191059)) (lf 139100905906333) (lf 16980353213) (lf 74773770788872)) (node (node (lf 121508719763613) (lf 945847188998209574) (lf 121508719763613) (lf 121508719763613)) (lf 1071978770998051014) (lf 3547567) (lf 105014769516586)) (node (node (lf 57727112241189) (lf 891813888269008952) (lf 57727112241189) (lf 57727112241189)) (lf 16644833492) (lf 116557896908816) (lf 122609103142986))) (node (node (node (lf 7453250302387237781643) (lf 6936804511016068513804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102266796662930) (lf 16040714415) (lf 131955220676686)) (node (node (lf 116558232961156) (lf 91266444738596) (lf 116558232961156) (lf 116558232961156)) (lf 5302181895) (lf 9445859000902036996286) (lf 105012756643852)) (node (node (lf 1319063) (lf 990885382684540970) (lf 1319063) (lf 1319063)) (lf 7584096337) (lf 3424599) (lf 12818743344)) (node (node (lf 57728185999369) (lf 108858631045188) (lf 57728185999369) (lf 57728185999369)) (lf 53332555767837) (lf 123155772080156) (lf 630578719186059272)))) (node (node (node (node (lf 2483134469) (lf 846751500763267080) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 111057654382666) (lf 1417261) (lf 1417261)) (lf 1135030266232520860) (lf 95669054717996)) (node (node (lf 5301985295) (lf 945832893065330700) (lf 5301985295) (lf 5301985295)) (lf 1405189058262908968) (lf 7986667575) (lf 138553095848026)) (node (node (lf 6107389979) (lf 108856349327396) (lf 6107389979) (lf 6107389979)) (lf 1477237857751433224) (lf 3457297) (lf 122606686879780)) (node (node (lf 15100813469) (lf 120952453627952) (lf 15100813469) (lf 15100813469)) (lf 46734814781461) (lf 3178869) (lf 108864469516356))) (node (node (node (lf 11208351879) (lf 74773770665992) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 12987084341976450596896) (lf 136350985551916)) (node (node (lf 720655664502898824) (lf 990873288056373268) (lf 720655664502898824) (lf 720655664502898824)) (lf 7010609527555859234970) (lf 16980598971) (lf 1004393985495842824)) (node (node (lf 51131384569877) (lf 91264834207782) (lf 51131384569877) (lf 51131384569877)) (lf 6241738765) (lf 3326245) (lf 860285396503117862)) (node (node (lf 100617059377319) (lf 891810588123512882) (lf 100617059377319) (lf 100617059377319)) (lf 14430036119) (lf 85771570872336) (lf 14966128708))) (node (node (node (lf 2885787659) (lf 765688907030675468) (lf 2885787659) (lf 2885787659)) (lf 62125695672361) (lf 7181262891) (lf 1523770)) (node (node (lf 14161240211) (lf 81370840432660) (lf 14161240211) (lf 14161240211)) (lf 1135011022429847708) (lf 2105595) (lf 860280996711710732)) (node (node (lf 121508719730829) (lf 93463857463338) (lf 121508719730829) (lf 121508719730829)) (lf 663631) (lf 3260747) (lf 105015306240048)) (node (node (lf 31338833174537) (lf 101162049732664) (lf 31338833174537) (lf 31338833174537)) (lf 138003542139091) (lf 117657408552976) (lf 122609103339594))) (node (node (node (lf 3020038157) (lf 828739304229896204) (lf 3020038157) (lf 3020038157)) (lf 1499191) (lf 62129454063665) (lf 113261912113206)) (node (node (lf 450583) (lf 93463052107812) (lf 450583) (lf 450583)) (lf 117661570228358) (lf 8658034801) (lf 105013292957716)) (node (node (lf 1269911) (lf 846777889042399280) (lf 1269911) (lf 1269911)) (lf 50033618231379) (lf 3391835) (lf 1004411580500721714)) (node (node (lf 11342758024) (lf 111057654333508) (lf 11342758024) (lf 11342758024)) (lf 8389369941) (lf 131951865233436) (lf 747672307484622856))))) (node (node (node (node (node (lf 1161938600137375748) (lf 74772159692808) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 58827831894059) (lf 990907372917112900) (lf 58827831894059) (lf 58827831894059)) (lf 123709890977949) (lf 95668786282536)) (node (node (lf 95118293049483) (lf 891789696731480076) (lf 95118293049483) (lf 95118293049483)) (lf 101717107859607) (lf 8255348851) (lf 123157785346106)) (node (node (lf 12282159239) (lf 4563796004) (lf 12282159239) (lf 12282159239)) (lf 7047012421) (lf 17249050849) (lf 122605479165972)) (node (node (lf 1564823) (lf 101162049536048) (lf 1564823) (lf 1564823)) (lf 120410953392339) (lf 3473761) (lf 860290895269298232))) (node (node (node (lf 9463472261) (lf 828737102790721544) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 120953259130960) (lf 24741897609229) (lf 24741897609229)) (lf 778327) (lf 117659287601196)) (node (node (lf 11745222795) (lf 990868890815528972) (lf 11745222795) (lf 11745222795)) (lf 136351858475176) (lf 66528306077753) (lf 138555109113976)) (node (node (lf 12550627475) (lf 6979878948) (lf 12550627475) (lf 12550627475)) (lf 12175328519692063694858) (lf 3424537) (lf 105015977410596)) (node (node (lf 1315075283132653572) (lf 111056043720752) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 64327135043605) (lf 3375481) (lf 122609103093828))) (node (node (node (lf 1122313) (lf 828739301008506892) (lf 1122313) (lf 1122313)) (lf 855780147877691534) (lf 942183) (lf 1425454)) (node (node (lf 1204243) (lf 828743702276407316) (lf 1204243) (lf 1204243)) (lf 1548349) (lf 68727329235005) (lf 122604673859592)) (node (node (lf 103914386186381) (lf 945847186716393510) (lf 103914386186381) (lf 103914386186381)) (lf 1495245659191148556) (lf 3244337) (lf 1004418176765280294)) (node (node (lf 95668787273862) (lf 891813885987291192) (lf 95668787273862) (lf 95668787273862)) (lf 16711868629) (lf 94567664025616) (lf 122608834707526))) (node (node (node (lf 11476770955) (lf 76970377740300) (lf 11476770955) (lf 11476770955)) (lf 11216124826914795094032) (lf 16913399980) (lf 1785946)) (node (node (lf 5704491029) (lf 990873288862040084) (lf 5704491029) (lf 5704491029)) (lf 1564855) (lf 2056439) (lf 105012756250636)) (node (node (lf 8117414155484147122316) (lf 846770195413827626) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 5436465169) (lf 3440975) (lf 122608834625584)) (node (node (lf 57727649128485) (lf 103361072889916) (lf 57727649128485) (lf 57727649128485)) (lf 9224371956933029609626) (lf 8265069165716397735952) (lf 14966128720)))) (node (node (node (node (lf 1138823) (lf 747672310303211528) (lf 1138823) (lf 1138823)) (node (lf 102815948431499) (lf 7785480260) (lf 102815948431499) (lf 102815948431499)) (lf 139103322218709) (lf 113260972589096)) (node (node (lf 702640716170477700) (lf 76972793823244) (lf 702640716170477700) (lf 702640716170477700)) (lf 9076653869361651925142) (lf 68727597867123) (lf 136353267253326)) (node (node (lf 1261025489326342152) (lf 101160438923300) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 7047012361) (lf 1157563659344281824) (lf 105013293219860)) (node (node (lf 1318945) (lf 990895278289027120) (lf 1318945) (lf 1318945)) (lf 119860996235410) (lf 3211625) (lf 990896933730746424))) (node (node (node (lf 4764803079) (lf 846751502105542664) (lf 4764803079) (lf 4764803079)) (node (lf 33538393350157) (lf 115456506396754) (lf 33538393350157) (lf 33538393350157)) (lf 1827031) (lf 100067101294636)) (node (node (lf 1187857) (lf 747678906567671828) (lf 1187857) (lf 1187857)) (lf 103916399648939) (lf 17249018041) (lf 12818571332)) (node (node (lf 14698373275) (lf 111056043720740) (lf 14698373275) (lf 14698373275)) (lf 14631395466) (lf 3522845) (lf 122608834625572)) (node (node (lf 30239724216359) (lf 6979977264) (lf 30239724216359) (lf 30239724216359)) (lf 14832803989) (lf 3219847) (lf 115455096930372))) (node (node (node (lf 92918464454789) (lf 76971182948364) (lf 92918464454789) (lf 92918464454789)) (lf 26941189365801) (lf 8121032807) (lf 123156980039726)) (node (node (lf 10134659219) (lf 846758100785922068) (lf 10134659219) (lf 10134659219)) (lf 68723570745373) (lf 16980598973) (lf 122604673957896)) (node (node (lf 121506840682645) (lf 909818389563260966) (lf 121506840682645) (lf 121506840682645)) (lf 131405532717255) (lf 3506487) (lf 105014769352746)) (node (node (lf 26940786663461) (lf 101162049634360) (lf 26940786663461) (lf 26940786663461)) (lf 15034138836) (lf 100065222246416) (lf 108864469893190))) (node (node (node (lf 11476885643) (lf 76972793659404) (lf 11476885643) (lf 11476885643)) (lf 1378164161762451474) (lf 7449731119) (lf 2064508)) (node (node (lf 85771907383428) (lf 828753594659684388) (lf 85771907383428) (lf 85771907383428)) (lf 1630279) (lf 2023615) (lf 1004423672578670604)) (node (node (lf 188431) (lf 93465468239914) (lf 188431) (lf 188431)) (lf 663569) (lf 3277139) (lf 6375997488)) (node (node (lf 31339370061833) (lf 103361878294588) (lf 31339370061833) (lf 31339370061833)) (lf 68725718605853) (lf 94568469331996) (lf 120959097798748)))) (node (node (node (node (lf 1089541) (lf 765686708812726280) (lf 1089541) (lf 1089541)) (node (lf 95669055742090) (lf 108859436433478) (lf 95669055742090) (lf 95669055742090)) (lf 1135030266232520916) (lf 136350717116456)) (node (node (lf 774704907479523460) (lf 909804095912099852) (lf 774704907479523460) (lf 774704907479523460)) (lf 3825655849) (lf 1675407239156768852) (lf 138552693194836)) (node (node (lf 1261038684136964104) (lf 103359462211620) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 7047094281) (lf 3293443) (lf 105013293416468)) (node (node (lf 794657) (lf 111055641018416) (lf 794657) (lf 794657)) (lf 64327672045651) (lf 3457393) (lf 103360469008444))) (node (node (node (lf 10134560903) (lf 74773770567688) (lf 10134560903) (lf 10134560903)) (lf 11611234445) (lf 12986944728738600452128) (lf 119858310889516)) (node (node (lf 79724190736521) (lf 81368424251412) (lf 79724190736521) (lf 79724190736521)) (lf 102816351084699) (lf 8389615675) (lf 105012487553032)) (node (node (lf 51129237069845) (lf 990907372917112868) (lf 51129237069845) (lf 51129237069845)) (lf 5436432397) (lf 3227941) (lf 120959097602084)) (node (node (lf 10847144912193109426215) (lf 828760193340211250) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 14430134471) (lf 3539325) (lf 122610311200836))) (node (node (node (lf 92368641532038) (lf 765688905688498188) (lf 92368641532038) (lf 92368641532038)) (lf 62125695688745) (lf 7584161833) (lf 1490998)) (node (node (lf 12013723795) (lf 81370840334356) (lf 12013723795) (lf 12013723795)) (lf 103916332482716) (lf 1153060609606779068) (lf 122604674252808)) (node (node (lf 103914386137229) (lf 828755793683021866) (lf 103914386137229) (lf 103914386137229)) (lf 999912930287337614) (lf 3424585) (lf 93464864358442)) (node (node (lf 31339370061863) (lf 909828285167910968) (lf 31339370061863) (lf 31339370061863)) (lf 1794139) (lf 131951059927056) (lf 1004423676739420234))) (node (node (node (lf 1155085) (lf 828739301813977100) (lf 1155085) (lf 1155085)) (lf 12483739827) (lf 131957436039342) (lf 123159530176596)) (node (node (lf 954848892909928580) (lf 93461709930532) (lf 954848892909928580) (lf 954848892909928580)) (lf 6912925767) (lf 2105473) (lf 105013292859412)) (node (node (lf 1319055) (lf 93465468338218) (lf 1319055) (lf 1319055)) (lf 6510223377) (lf 3473751) (lf 860290894866645042)) (node (node (lf 101716168335497) (lf 108859436351556) (lf 101716168335497) (lf 101716168335497)) (lf 8389402717) (lf 100066027552796) (lf 7305541231908302716936)))) (node (node (node (node (lf 4630618117) (lf 74771354484744) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 945866979402203210) (lf 26941055131685) (lf 26941055131685)) (lf 1135030266232471708) (lf 95669054717996)) (node (node (lf 9731956875) (lf 990868890010124300) (lf 9731956875) (lf 9731956875)) (lf 136901614297257) (lf 16712130775) (lf 131956428636256)) (node (node (lf 10537361555) (lf 111055641018404) (lf 10537361555) (lf 10537361555)) (lf 1663051) (lf 3178773) (lf 105014769303588)) (node (node (lf 15100813457) (lf 6979878960) (lf 15100813457) (lf 15100813457)) (lf 64327135158293) (lf 3277173) (lf 108858027065412))) (node (node (node (lf 13355835527) (lf 666609713886167052) (lf 13355835527) (lf 13355835527)) (lf 26941189349415) (lf 17248821469) (lf 138550008840236)) (node (node (lf 79724123619464) (lf 81371645476884) (lf 79724123619464) (lf 79724123619464)) (lf 9224227824150620029098) (lf 16846119099) (lf 105012487651336)) (node (node (lf 85837127663781805736280076) (lf 91266444820518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 6241787973) (lf 3162407) (lf 1004400584578973734)) (node (node (lf 96218610196615) (lf 97863514849330) (lf 96218610196615) (lf 96218610196615)) (lf 16577650839) (lf 85771570872336) (lf 12818743364))) (node (node (node (lf 5033271307) (lf 765688907835981836) (lf 5033271307) (lf 5033271307)) (lf 62125695672337) (lf 2072817) (lf 116560715481146)) (node (node (lf 14161436819) (lf 81371645739028) (lf 14161436819) (lf 14161436819)) (lf 138551150084252) (lf 2105591) (lf 105012756086796)) (node (node (lf 6936696433977169445004) (lf 93465468076074) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6510223439) (lf 3342667) (lf 105015708942384)) (node (node (lf 57728185999399) (lf 101162855039032) (lf 57728185999399) (lf 57728185999399)) (lf 138003542139083) (lf 123154966773776) (lf 115455096930384))) (node (node (node (lf 3020136461) (lf 846753700323491852) (lf 3020136461) (lf 3020136461)) (lf 31339772796967) (lf 13577380161132323209296) (lf 131953610063926)) (node (node (lf 712727) (lf 93463857414180) (lf 712727) (lf 712727)) (lf 13826056326) (lf 8658034785) (lf 860285395295158292)) (node (node (lf 1269903) (lf 101159633616944) (lf 1269903) (lf 1269903)) (lf 12470512453668972429395) (lf 3318163) (lf 105015306485810)) (node (node (lf 101166412513416) (lf 115454224498756) (lf 101166412513416) (lf 101166412513416)) (lf 6241820701) (lf 138548935098396) (lf 74770012209160))))) (node (node (node (node (node (lf 1106053) (lf 74773770305544) (lf 1106053) (lf 1106053)) (node (lf 10994736874783114616842) (lf 115455700910148) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 139103053766869) (lf 100066832859176)) (node (node (lf 86321394720901) (lf 909804095509397516) (lf 86321394720901) (lf 86321394720901)) (lf 135802102669479) (lf 7852679251) (lf 131953878499386)) (node (node (lf 14429642887) (lf 5369102372) (lf 14429642887) (lf 14429642887)) (lf 4765294601) (lf 17249018097) (lf 891817739512496148)) (node (node (lf 1564815) (lf 103358656905264) (lf 1564815) (lf 1564815)) (lf 118211795902611) (lf 3490145) (lf 105015709040696))) (node (node (node (lf 10000343173) (lf 828737103596027912) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898317) (lf 120954064437328) (lf 33538124898317) (lf 33538124898317)) (lf 778319) (lf 119858310889516)) (node (node (lf 13892706443) (lf 81368424153108) (lf 13892706443) (lf 13892706443)) (lf 16644513960) (lf 13872528070710259417144) (lf 8855419056655101018196)) (node (node (lf 14698111123) (lf 7785185316) (lf 14698111123) (lf 14698111123)) (lf 14631420107) (lf 3490073) (lf 12818350116)) (node (node (lf 160531382312964) (lf 990902974870536240) (lf 160531382312964) (lf 160531382312964)) (lf 14832804051) (lf 3424633) (lf 12818448452))) (node (node (node (lf 139273) (lf 846753699786424332) (lf 139273) (lf 139273)) (lf 1071961176664260774) (lf 194621209395302) (lf 116559910174766)) (node (node (lf 3422724115) (lf 828743703081713684) (lf 3422724115) (lf 3422724115)) (lf 33539064438813) (lf 14020102025499227422780) (lf 891817738707189768)) (node (node (lf 121506572230797) (lf 91266444984358) (lf 121506572230797) (lf 121506572230797)) (lf 1695823) (lf 3162419) (lf 105014501376038)) (node (node (lf 100066833784966) (lf 909828284765208632) (lf 100066833784966) (lf 100066833784966)) (lf 16711950551) (lf 94567664025616) (lf 1004418178912763974))) (node (node (node (lf 13624254603) (lf 909804095509233676) (lf 13624254603) (lf 13624254603)) (lf 11216124826914660876304) (lf 1957999) (lf 1835104)) (node (node (lf 10182981046450943836164) (lf 990873289667346452) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1564847) (lf 2056431) (lf 76972189843468)) (node (node (lf 8117414157133615890572) (lf 846770196219133994) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 62128917192783) (lf 3457359) (lf 111063492804656)) (node (node (lf 31338833158153) (lf 891816085681651772) (lf 31338833158153) (lf 31338833158153)) (lf 9224371956382669815962) (lf 8855446040869469945872) (lf 7785406544)))) (node (node (node (node (lf 1204359) (lf 747672311913824264) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 909835981749305414) (lf 102816082649227) (lf 102816082649227)) (lf 123709890928797) (lf 116559507521576)) (node (node (lf 774698310208405636) (lf 891789697402585100) (lf 774698310208405636) (lf 774698310208405636)) (lf 9076653869361651826838) (lf 68727597867093) (lf 138552290541646)) (node (node (lf 1261038684136980500) (lf 101162049536036) (lf 1261038684136980500) (lf 1261038684136980500)) (lf 7047094341) (lf 3162371) (lf 81370236452884)) (node (node (lf 270365) (lf 103361072824368) (lf 270365) (lf 270365)) (lf 119861130453138) (lf 3285391) (lf 105015709335608))) (node (node (node (lf 2617434119) (lf 846751503716155400) (lf 2617434119) (lf 2617434119)) (lf 33538124849165) (lf 1827023) (lf 113261241024556)) (node (node (lf 26939175837705) (lf 7748380189865518874644) (lf 26939175837705) (lf 26939175837705)) (lf 138001394393267) (lf 140754200477880) (lf 12818645087)) (node (node (lf 1286173) (lf 120952453726244) (lf 1286173) (lf 1286173)) (lf 119860593516682) (lf 3359007) (lf 12818448420)) (node (node (lf 30239724199943) (lf 7785283632) (lf 30239724199943) (lf 30239724199943)) (lf 120960574963860) (lf 3391869) (lf 122609640030276))) (node (node (node (lf 79174032212100) (lf 76972793561100) (lf 79174032212100) (lf 79174032212100)) (lf 26941189365777) (lf 7047274537) (lf 131953073193006)) (node (node (lf 10403094675) (lf 81369229721620) (lf 10403094675) (lf 10403094675)) (lf 103916399599773) (lf 17249050845) (lf 1004418174752014344)) (node (node (lf 103914654638221) (lf 990883183661285414) (lf 103914654638221) (lf 103914654638221)) (lf 113813078204559) (lf 3277113) (lf 860288695306485802)) (node (node (lf 31338833174565) (lf 101162854940728) (lf 31338833174565) (lf 31338833174565)) (lf 16644751572) (lf 1179664) (lf 122608835002438))) (node (node (node (lf 13624369291) (lf 76973598965772) (lf 13624369291) (lf 13624369291)) (lf 1378164162030886930) (lf 16175194319) (lf 116562057658446)) (node (node (lf 954848892909928580) (lf 91264028819492) (lf 954848892909928580) (lf 954848892909928580)) (lf 5839118407) (lf 1958111) (lf 105012756545548)) (node (node (lf 86441664369572614215221262) (lf 891806190077001770) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7584096337) (lf 3293523) (lf 120959097602096)) (node (node (lf 57728186064937) (lf 909835981346619460) (lf 57728186064937) (lf 57728186064937)) (lf 6510321749) (lf 1277980) (lf 12818743400)))) (node (node (node (node (lf 1409359877) (lf 765686710423339016) (lf 1409359877) (lf 1409359877)) (node (lf 102266125508746) (lf 108859436630086) (lf 102266125508746) (lf 102266125508746)) (lf 1008927827197329564) (lf 138549740404776)) (node (node (lf 3154255887) (lf 8117477196528920117260) (lf 3154255887) (lf 3154255887)) (lf 8120639543) (lf 8121147479) (lf 136353804124246)) (node (node (lf 1946378251) (lf 103361072824356) (lf 1946378251) (lf 1946378251)) (lf 1477224662940811272) (lf 3482023) (lf 105013293514772)) (node (node (lf 6509830161) (lf 5369266224) (lf 6509830161) (lf 6509830161)) (lf 51132995624981) (lf 3482023) (lf 990896933999181884))) (node (node (node (lf 11208302727) (lf 891787498379329544) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 12987084341976450695200) (lf 123156845821996)) (node (node (lf 88520417976457) (lf 81369229557780) (lf 88520417976457) (lf 88520417976457)) (lf 138001260109995) (lf 8255135803) (lf 122604673597448)) (node (node (lf 33537050976269) (lf 7785480228) (lf 33537050976269) (lf 33537050976269)) (lf 6241738821) (lf 3260709) (lf 12818645028)) (node (node (lf 10847144907794660253702) (lf 909824986230325298) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 16577650899) (lf 3359103) (lf 12818645060))) (node (node (node (lf 92368641532036) (lf 6789167508031340363788) (lf 92368641532036) (lf 92368641532036)) (lf 62125695688721) (lf 8121032745) (lf 116560447045686)) (node (node (lf 14161207443) (lf 81371645640724) (lf 14161207443) (lf 14161207443)) (lf 138551150198956) (lf 974959) (lf 860268902083624972)) (node (node (lf 121506572181645) (lf 846770192460939306) (lf 121506572181645) (lf 121506572181645)) (lf 1071978770998050958) (lf 3457353) (lf 105014769811498)) (node (node (lf 26940786663433) (lf 945857082321141816) (lf 26940786663433) (lf 26940786663433)) (lf 104576584825608357357961242) (lf 100065222246416) (lf 111063493050442))) (node (node (node (lf 1946263563) (lf 7453313345080875483148) (lf 1946263563) (lf 1946263563)) (lf 12215279762) (lf 1974385) (lf 131955623329876)) (node (node (lf 116558702747780) (lf 828755793682972708) (lf 116558702747780) (lf 116558702747780)) (lf 5839052807) (lf 8658067577) (lf 860278798225293332)) (node (node (lf 1564833) (lf 846774590507466800) (lf 1564833) (lf 1564833)) (lf 7583965201) (lf 3490135) (lf 105015306387506)) (node (node (lf 101166412513416) (lf 111056043720772) (lf 101166412513416) (lf 101166412513416)) (lf 6510321693) (lf 113260167282716) (lf 630578719991365640)))) (node (node (node (node (lf 2483200005) (lf 891787497708060680) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350187) (lf 990907372917112912) (lf 33538393350187) (lf 33538393350187)) (lf 1826911) (lf 102266124582956)) (node (node (lf 9731956871) (lf 76972793921548) (lf 9731956871) (lf 9731956871)) (lf 12416630952) (lf 16712130743) (lf 138553498501216)) (node (node (lf 10537361547) (lf 5369266212) (lf 10537361547) (lf 10537361547)) (lf 6107553867) (lf 3277077) (lf 12818186276)) (node (node (lf 123156108116112) (lf 7785185328) (lf 123156108116112) (lf 123156108116112)) (lf 64327672045637) (lf 3309941) (lf 122608834625604))) (node (node (node (lf 11208417415) (lf 666609715228344332) (lf 11208417415) (lf 11208417415)) (lf 96218744414351) (lf 15101304993) (lf 8265123224305089069100)) (node (node (lf 87970662170764) (lf 828743699860488212) (lf 87970662170764) (lf 87970662170764)) (lf 9224227824150620029082) (lf 138555311210682) (lf 122604673695752)) (node (node (lf 86322065875085) (lf 828753597881057318) (lf 86322065875085) (lf 86322065875085)) (lf 5436383245) (lf 3162411) (lf 860288695038050342)) (node (node (lf 100616656707719) (lf 846777889579302968) (lf 100616656707719) (lf 100616656707719)) (lf 135804116164807) (lf 92368640737296) (lf 7785406532))) (node (node (node (lf 5033517067) (lf 765688909446594572) (lf 5033517067) (lf 5033517067)) (lf 62125695639569) (lf 1974445) (lf 1687630)) (node (node (lf 7748434236364146507923) (lf 8117513229723985657876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 516151) (lf 2105583) (lf 860285394758287372)) (node (node (lf 8117288054694580748428) (lf 846770192997908522) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7583965263) (lf 3391821) (lf 105015977410608)) (node (node (lf 57727112241161) (lf 945857084602859576) (lf 57727112241161) (lf 57727112241161)) (lf 121510733373595) (lf 131951059927056) (lf 120952655151184))) (node (node (node (lf 80999653353768227677749252) (lf 846753701128798220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 93696104730989123407757334) (lf 13577380161132323012656) (lf 136351656640566)) (node (node (lf 5838921751) (lf 93465468026916) (lf 5838921751) (lf 5838921751)) (lf 14362927238) (lf 8657969249) (lf 860290892853379092)) (node (node (lf 1564827) (lf 909828284765110320) (lf 1564827) (lf 1564827)) (lf 12470512451469814947858) (lf 3375457) (lf 945860937054306354)) (node (node (lf 12349415560) (lf 120952453726276) (lf 12349415560) (lf 12349415560)) (lf 8389369885) (lf 8265096193911231774748) (lf 828737101985251336))))) (node (node (node (node (node (lf 1138821) (lf 747672308155727880) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 115456506216516) (lf 102816082665643) (lf 102816082665643)) (lf 121510733455517) (lf 1376296)) (node (node (lf 95117487743109) (lf 76971183210508) (lf 95117487743109) (lf 95117487743109)) (lf 100617327796375) (lf 7852679219) (lf 123159127523406)) (node (node (lf 14429905047) (lf 6979715108) (lf 14429905047) (lf 14429905047)) (lf 7047094343) (lf 17249018081) (lf 909832138022010900)) (node (node (lf 1826959) (lf 909830483788398640) (lf 1826959) (lf 1826959)) (lf 119861130461395) (lf 3514795) (lf 891817741928415288))) (node (node (node (lf 10000375941) (lf 828737105206640648) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350181) (lf 7785480272) (lf 33538393350181) (lf 33538393350181)) (lf 1843423) (lf 123156845821996)) (node (node (lf 11745222791) (lf 945837291111481364) (lf 11745222791) (lf 11745222791)) (lf 1531963) (lf 13872528070710125199416) (lf 9298167936022699835476)) (node (node (lf 12550627467) (lf 108857020432420) (lf 12550627467) (lf 12550627467)) (lf 119860593516682) (lf 3522841) (lf 6375899172)) (node (node (lf 160531650748420) (lf 115454224498736) (lf 160531650748420) (lf 160531650748420)) (lf 14295916693) (lf 3449251) (lf 6375997508))) (node (node (node (lf 335881) (lf 76970377641996) (lf 335881) (lf 335881)) (lf 1071961176664260750) (lf 7047274535) (lf 113261375242286)) (node (node (lf 5570207763) (lf 846758098370002964) (lf 5570207763) (lf 5570207763)) (lf 68723570860077) (lf 14020102025498824769596) (lf 1004411577682149384)) (node (node (lf 88521223348365) (lf 91267250290726) (lf 88521223348365) (lf 88521223348365)) (lf 100949364644900102929465358) (lf 3326259) (lf 105014501474342)) (node (node (lf 100067236438150) (lf 101160439021624) (lf 100067236438150) (lf 100067236438150)) (lf 16711950549) (lf 7600833256674315042832) (lf 108864469794886))) (node (node (node (lf 11476787339) (lf 76971183046668) (lf 11476787339) (lf 11476787339)) (lf 32439284424723) (lf 7584211023) (lf 1966192)) (node (node (lf 117108525670547) (lf 81371645935636) (lf 117108525670547) (lf 117108525670547)) (lf 696389) (lf 2056383) (lf 122604942295052)) (node (node (lf 270359) (lf 891806189405896746) (lf 270359) (lf 270359)) (lf 794705) (lf 3490127) (lf 5369225264)) (node (node (lf 57728185999397) (lf 891816087292264508) (lf 57728185999397) (lf 57728185999397)) (lf 1810525) (lf 92369446043676) (lf 120959097700444)))) (node (node (node (node (lf 1204363) (lf 765686708007419912) (lf 1204363) (lf 1204363)) (node (lf 837765199746654346) (lf 945864778902536262) (lf 837765199746654346) (lf 837765199746654346)) (lf 139103322218653) (lf 123156577386536)) (node (node (lf 774704907479523466) (lf 8117459182130410602508) (lf 774704907479523466) (lf 774704907479523466)) (lf 9076653868811560468630) (lf 1675405039932162132) (lf 123159530176596)) (node (node (lf 1261038683465875464) (lf 103358656905252) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 5436383241) (lf 3219847) (lf 945860935041040404)) (node (node (lf 6509830173) (lf 103361878130736) (lf 6509830173) (lf 6509830173)) (lf 1744981) (lf 3408241) (lf 105015709433912))) (node (node (node (lf 4765048839) (lf 891787497708224520) (lf 4765048839) (lf 4765048839)) (lf 103915460059277) (lf 1843297) (lf 116559775957036)) (node (node (lf 44533509398541) (lf 747678909788897300) (lf 44533509398541) (lf 44533509398541)) (lf 103916399583387) (lf 8389615731) (lf 1004379691844468744)) (node (node (lf 15944730714125) (lf 6979977252) (lf 15944730714125) (lf 15944730714125)) (lf 5436432453) (lf 3178789) (lf 6375997476)) (node (node (lf 56628540203047) (lf 115456506216496) (lf 56628540203047) (lf 56628540203047)) (lf 1761367) (lf 3416479) (lf 120959097602116))) (node (node (node (lf 756683911430455428) (lf 747674508521160716) (lf 756683911430455428) (lf 756683911430455428)) (lf 62125695688749) (lf 8121098345) (lf 136351119769646)) (node (node (lf 12013707411) (lf 945837291111743508) (lf 12013707411) (lf 12013707411)) (lf 139100906021021) (lf 17249050813) (lf 105012488110088)) (node (node (lf 121506840682637) (lf 91266445082662) (lf 121506840682637) (lf 121506840682637)) (lf 131405532684431) (lf 3350935) (lf 860290894329774122)) (node (node (lf 22542605918217) (lf 891813886658396216) (lf 22542605918217) (lf 22542605918217)) (lf 16644833494) (lf 113259361976336) (lf 111057050402890))) (node (node (node (lf 13624500363) (lf 801717704049704972) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 16175194287) (lf 119860592590926)) (node (node (lf 116558702747794) (lf 91264834125860) (lf 116558702747794) (lf 116558702747794)) (lf 6912860231) (lf 1958079) (lf 76972794044428)) (node (node (lf 1319067) (lf 891806191687614506) (lf 1319067) (lf 1319067)) (lf 6510223377) (lf 3342675) (lf 12818645040)) (node (node (lf 57727649128457) (lf 108857020432452) (lf 57727649128457) (lf 57727649128457)) (lf 68725987057749) (lf 116558702215196) (lf 7785480287)))) (node (node (node (node (lf 2483101701) (lf 828737101985349640) (lf 2483101701) (lf 2483101701)) (node (lf 102266259726474) (lf 990902974870585418) (lf 102266259726474) (lf 102266259726474)) (lf 9298167940976811344028) (lf 8855364989270316662824)) (node (node (lf 3154239495) (lf 909804097522712588) (lf 3154239495) (lf 3154239495)) (lf 8120639529) (lf 8121147447) (lf 138552827412566)) (node (node (lf 3959660571) (lf 103361878130724) (lf 3959660571) (lf 3959660571)) (lf 1477237857751449608) (lf 3293453) (lf 105014500835364)) (node (node (lf 10805813393) (lf 115454224400432) (lf 10805813393) (lf 10805813393)) (lf 64327135158341) (lf 3506545) (lf 105015977869372))) (node (node (node (lf 13355786375) (lf 891787499989942280) (lf 13355786375) (lf 13355786375)) (lf 103365704237196) (lf 106390194929471084095471648) (lf 131952938975276)) (node (node (lf 720655664502898824) (lf 945837291111579668) (lf 720655664502898824) (lf 720655664502898824)) (lf 138001260044443) (lf 16980599003) (lf 860278797419986952)) (node (node (lf 51129237020685) (lf 765703200681836582) (lf 51129237020685) (lf 51129237020685)) (lf 5033730061) (lf 3309861) (lf 12818743332)) (node (node (lf 10847144912192706764806) (lf 97861904138290) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 16577650887) (lf 3383707) (lf 6980100164))) (node (node (node (lf 1138699) (lf 6936741460621285212172) (lf 1138699) (lf 1138699)) (lf 26941055115281) (lf 13282196226605860044840) (lf 131953610063926)) (node (node (lf 12013756563) (lf 891794095449096212) (lf 12013756563) (lf 12013756563)) (lf 138551150198940) (lf 115457138689183988937637950) (lf 105012755988492)) (node (node (lf 121508719730837) (lf 93463052156970) (lf 121508719730837) (lf 121508719730837)) (lf 1071978770998018190) (lf 3162443) (lf 105014769909802)) (node (node (lf 57727649128487) (lf 990893079265935416) (lf 57727649128487) (lf 57727649128487)) (lf 121510733439179) (lf 113259361976336) (lf 111057654505546))) (node (node (node (lf 1946296333) (lf 828739302619283468) (lf 1946296333) (lf 1946296333)) (lf 12483715218) (lf 70926084153393) (lf 131956428636256)) (node (node (lf 188423) (lf 846770192460890148) (lf 188423) (lf 188423)) (lf 14362984647) (lf 8658067553) (lf 860280997248581652)) (node (node (lf 1826977) (lf 97861903990832) (lf 1826977) (lf 1826977)) (lf 62128917192721) (lf 3539287) (lf 122607492431922)) (node (node (lf 12349415590) (lf 990902974870536260) (lf 12349415590) (lf 12349415590)) (lf 68725987057693) (lf 123155772080156) (lf 630578721601978376)))) (node (node (node (node (lf 4630683653) (lf 74772159791112) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 115455700910160) (lf 26941055131661) (lf 26941055131661)) (lf 794719) (lf 1409068)) (node (node (lf 11745239183) (lf 76973599227916) (lf 11745239183) (lf 11745239183)) (lf 136351858475176) (lf 16577650871) (lf 136355548954736)) (node (node (lf 12550643867) (lf 115454224400420) (lf 12550643867) (lf 12550643867)) (lf 7181295691) (lf 3293461) (lf 105015306240036)) (node (node (lf 1315075283132653572) (lf 108857020432432) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 51132995510293) (lf 3342709) (lf 111063492804676))) (node (node (node (lf 13355901063) (lf 765688905285795852) (lf 13355901063) (lf 13355901063)) (lf 131403384971431) (lf 1153045214564941984) (lf 100067235512366)) (node (node (lf 87970662170760) (lf 828743700665794580) (lf 87970662170760) (lf 87970662170760)) (lf 9224227824150619963546) (lf 2072701) (lf 105012487815176)) (node (node (lf 103914386186389) (lf 909818389160558630) (lf 103914386186389) (lf 103914386186389)) (lf 6241787917) (lf 3178801) (lf 105014501081126)) (node (node (lf 100617059360903) (lf 846777890384609336) (lf 100617059360903) (lf 100617059360903)) (lf 9076798001593970114710) (lf 92368640737296) (lf 14966227012))) (node (node (node (lf 9597722763) (lf 828739301008605196) (lf 9597722763) (lf 9597722763)) (lf 11215841098488869093392) (lf 16980517037) (lf 1736788)) (node (node (lf 1220629) (lf 945837292588253204) (lf 1220629) (lf 1220629)) (lf 516143) (lf 2105567) (lf 860288693293219852)) (node (node (lf 8117414157133615939732) (lf 7453331375972059414570) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6510223439) (lf 3490125) (lf 12818350128)) (node (node (lf 31339370061861) (lf 891816085010546748) (lf 31339370061861) (lf 31339370061861)) (lf 138003407855819) (lf 136349106503696) (lf 122610311200848))) (node (node (node (lf 86321394720907) (lf 846753702739410956) (lf 86321394720907) (lf 86321394720907)) (lf 101717107957927) (lf 17181843694) (lf 138550679928886)) (node (node (lf 12282159251) (lf 101158828245028) (lf 12282159251) (lf 12282159251)) (lf 117661570228358) (lf 17249050873) (lf 105013293121556)) (node (node (lf 1826971) (lf 101160438923312) (lf 1826971) (lf 1826971)) (lf 12470512453668838203410) (lf 3408225) (lf 990896933328093234)) (node (node (lf 32438747504683) (lf 6979977284) (lf 32438747504683) (lf 32438747504683)) (lf 123709890978005) (lf 9298113862040845713436) (lf 74771354386440))))))
set_option maxRecDepth 524288 in
private def p17017 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ff2252c5810b0616942c484a509aa11ea579c29515e5125e14a80f9092e09f257ec45501e92bee08383be95e703e457940d98236056a06ac0d901aa062257cc453062d2bde0b08a7b023a0852076c02501d917fe1f983f507da17fa57ac00700160142579c4fb1557064c5554af1800a002c0484aef85c2047c0c44aed89b211fa575c47101520d5a574c2230e392b9e480886104462552572c1490b152b8e031821295c3084c033806301792ae61678ab88a33047c49940b18a3202c256fc23108c52ab62388aac95bb01140884adb804a013256cc5650b052b5e08d80e702b92b565028248955b02a4124456386aa29e42d744b3801a03aa1bccaad0ac5045e08b84b306f204ea569c209048d2b3e0dc8245048613a45674ad183720924567c181051916be05485ae959b162c0784acb82f602fa55ac18f01c62ad45044ac9819e03c2562c20b158915a62b4857e881f140c2074ac7837e2b1613780109587046c08e8a3a958301fc55fc08514c52af608d811d00212aee09181889573047c53e4ab788722ad65478112874f03441d380f095670c741a3c46b068d29c627e8a7108712ac6286852f034d0fde1fb84f7086d216e114885a8aab15542c14aaf83720a340c08548955b15c41d84aab88722a3c0884aa9842a090a043c04b010e02ea553c09906912a9625d83e4954708d405d4aa1810e02040084a9f893203f41d84a9d9096216c10d88668b67027c103824686f313141bc85b2953712cc2624a99813e29da54bc03503852a5607d8110881f0664207843e87c704841f14a89873627ea05cc17b017116de2db847c94ff027c1234a6b813e16d2434c999067a21a252bc0650121254623382ed069116de21c85850b2d16d623782468b5f11c412345ad866e24722d5c435098a15e42bf45a983ba241a258c4b10989169e01880330311168e23683568b430e5c459459b88de09122cac0db04ed164e002800d01e516361718a7e81eb0a5407a4119884204622c3c951151115ee12e8a6a8a8b11642a2456782ea168a2a8c01f14ad10de20f843684fb0b7413e4347884a0d1a293c5510a4d157e2c3855e8a9f161c2b345258b0e149229cc54f0a71151e2a78546800715ec00145178af6145a2b6c57b0ad916262ca85928acb16542b245558b2a15522b8c5a70ae1154e2d385528af316bc2d645698b5e15e22aec5af0ab9135e2db84d682db16dc0b645618b6e15822a6c58d0b35150e2c6854c8a8316842a1452d8b561502222c5a9088914362d4850c8a2716a42b444d78b6a135a222c589088905b6296816c8007144c001450d8a1a000a1d8c42307610d262128348886b107c21a4431883e10c2219c41f08650aee17082ba81df10a4077493385c224ca536c19514d91526172854894831024520424585ca09121a9c42d06a50d46216835086af10b41ab428985c60a22146c2e305190a3e171828e85830b8416042b985c20ae21dfc42b077d0a2e171828a87cb10a41f243e188520f821f1c42907c510fe213843e949f0b8c5274a9388de11fa548c0bf0072070a547c5810a47169c2914a8d81a203ca2bac5870ae92a2e01c8188915f047c0ad48ad915a22ba519c3ab00a928a628f859c85ff010417f4a05814e028c0084a03824e28ca4a1c25704b21772490c4b70812134a456c921115a0e8c4a1492187360e5c455452b85ca027c2a444b58736280a1eac3a3073628121bcc5510a55046608c84b506f20f5215dc4b9057522a6454891f114a0e544904439883e10e22d2c5a70b49282620f818f07e210d24a8c297052a18224a3c8e514120e645144083823a020c0ad48af915e25441cc8946935f267445d8399135d0af617082bc9513184c149867c950f03441c54a85806a0712541c42908560e1a499c4b9057922a649988a7072222a2499c39f073224ca540c02500a129fe146810300a10afe17082be94fb0b8425c82be94f7047c0b04a7980de085253bc197011202f2124c2e5049127de19f833d066627da53ac653052a19a228fc57b0a3d29ce14b848e94e311a428a4a6f813e02f2536c41f09fa0ddc21b40938336024a2a2c05d040903062d48544817703040b980ba94d7094c2e44a6981b60e32533c27f147d2996032832694c710ac080801102360622530c175030a02e2294c5af0a51024e04f80be811f023c003809294bf01941944355885a02a41aa4a5d80ca0caa52dc09f017516162c3858494b310a417084bb09e1059606d827482c7058c0b7816494af0e8c06280e494ab05640484a538442069a528c2af0311293e24f81070515293625d827694970e6c06380e48a3b039429a858d0a39168e0b98171049213a4146454988de092207ac2dd01f2125c13e84a50a9216dc2d140ef896e0f8202ac0f5001203ba029c055000a014a524c03d0389291e075858b819a032c0c4435588e20d52123c2e5048d15ae21683548aaf16a42ab453d8b5214f2288c5110ad5143e287858a84870b94121453b8b5214ea522c0d1074e03ca28cc5830b2a1462080c101020a0042521c10301fe0042520c4b702420f8251fc041038914562c185150b2611f251ec0cf04e928ee024804b002128e60b8817902c128de0b9817b02c128d613f82a09467138426c820b057d28c627084d9023e0af2517c0cf0021178e1b3836b06b2178a516c02701e5) (q (ReplayFast.packedGroup 6 0x12ec09582be8dc3010417e40b982de02e20dac02f0369069e11681a68a37144c28d41a7826a14740d346dd895613c236cc3d10d9e141427846d58826048420d46cf87a2126c1e546c5859e09da1e9c27f04e90d1624f8afa84f700840d342698416049c15c4203804e03cc100c00f012106be0e581a282730f5c543411785b22c440d78201022e00841c783d304f61dcc3c0871b0a6e14d428f854d0ee61bec1c7820302721df4525848504d104e63b986fb027205d40be85ed074a057a101c2e10cb104e609c820284f700841c782e104f61c543cb80c50e3614bc32c8b3b05521cdc3ab427b83820b84172827b0dfa1e6437b82a90de6190213dc4870042070417180c5068a1c7c297853501821534135848f04f612841508782868b03142438021068a1c6a1e9c0210dba1b5437087230de203140d38487068b14bc29b85350182147c2a6826d0aa209a61648490845f00843ad81c0822f0b6410081af071e2c4411786dd0daa1bc424380c5004209a410c81a70a5e14dc29a80c10a3e153413685510922123c0c6811684d307045998268845f0b6410081af071e2c441a283d3045e1dfc19d877a845f08d411781c105ca1b143ab877104362c7a362c0c5046a07042438269039607443b743458e161c4a101c3a50efd08060d7838f05b22c443ba86e30dfe080406281c1046a1eec243820304d108063ba81c10dfe080413d8785003a1e4438d8775071e0b8c29a854d0f760a8424386c48403070410180c5003a19143dd41af835e08041a286fe8cab003c0464645890e069413580c10a5d1676590853b01822ce21a2c3450dc61eec1d087af07a705642ce43458dc60d141728644868b08bc3a887c7038109a600e8269034908060d782d916220d1436a83d316221b7410086d9018a00840e082e305ca195432281ab034a1ccc2974201818a0f4c0e082e105c60b9432a865b040219121e9c3a30de10d1632f83450df60e8c3c043458cbe1b3c3a08345073e1c4a1a2c65f0d9e1d041a283a30fd90d160e087110e2a0d140e586f8868b0e5c3878021038206943a7852f088211242ab870507660bdc17e8345001a0e241e983d70e0e017419147418382074422387410e8a1c4438a874f8042121c1cb81a50e1e14bc2228459160a1c1a3a2c39d0e291d061cf83a30b3a05643f5459d85c21672367c22f0dee0e8c3ab426985c214dc29a851f0a9a03943a28490845f08bc3a0411787fa13d408b4201840200840d581ad164506be16c8b110d9e1e4437080210ee61bf438f852f0f321d3c0d783a30f2d06be0e082e105c60b9432a865b0c8a09a40d7471f838206940e5875c8d9f0b64588871f0dc61b7436a80210e46069c367852e8e67070417082e50e651b3e0628b3b0c3e1b3c15487370db11b3e0e082e105ca19040d6850d00ae1b3a39bc1c105c20b943218733835a143402b82168e470864110873f0db11c7e36b8b110eea070417082e50f321d4415487c70c811c6e0e081a5034e072c10c82210e821d2a379c23b0df11b5e173865e85b30b8416c872316221c7c36b87990e360aa40e082e5166e190216ccb110e3e1c9436b82e105b21bcc398c1530b3b08d416942d98dae1cc4399859d0e6e121c51682d88e67147c39b82e10aa228b409682d285b30b8424884bf05b20564399833b0e5928b611a86d68e632cf4398838f148a1ccc0ac873707461bcc0688a2c967b0e5c39b4a45873e1bcc0138a4496770b8c3294a4582a6291259cc1b3088609aa594c1d316512cde11d871c966b14ec0da4b3383961b6a598c00b01192c6e0118b1a965f0024007808a965b06140ba80bc8407072c3af41af835e080c2224b298476097a58fc23b0c351d6e0d281cb039a1d6a583c3970f111f2e1cb848e8e170c3438547c784761d7a3ccc2e105ca2ca23c6c24d0c991b3e17082e50d6d1b16250848e8d6f085c11b4605852a18aa0e0c1c10d6d13ae583860483832c7c27084eb0d9e1f1c3cc87cb0f1a12b40e083110d891e3658f82e30cd2128c15087868d9f2cb418186cf05c629d4150878c8d9f0c0c27084eb095a070418286ce965b138427587b50f760c2c35f81c10f0a12b4595c4a30cd107060f981c0853f0b8c14f4b2980c6085a593c06f042d2c9600b81a496471434590c52f034915b62b685368007000c29b4b1f85c60b9458ec041038d2c6e0268b0d8016022a582c3d714b929ce1d98747806e0bf23a2c12d097e0b623a0c2e105ca2c6a39fc2e105ca084239ec487018a0a4c13580c10b3229ca38bc15305a51ade35b87168e73003c07846f5961a069235bc73d16221ce458281c905c61d1439f8021034a14d42a683110d6e0a842508747090e123c1d1838f072e1bd43a0802516292c6e031820e963312841504b17891203241be4b1581a203c239ec2e30e7a2c4e53a84e109d612b2588c2e105c609ca587c1a7161b123c584c54d0a692c161718b090ca50a7e582829e9617121c2474b0985c60a7439e8b078526181a582c4e105c613ac14e84ac83830b8c172803503812b4e0088a0515a52c0e2848373833610fa1a3c099068d04ee09584bb07c1045604d809d002101d603a8115027509f60ca8373087103f624c80fd04f92c064d0830513352bfe0f28906822f0b2408b44d589aa2bfc48681e113052bfe0f781e911fd135640b882703c6) (ReplayFast.packedGroup 6 0x2e65ab863909f218042288a4908e218b42e084650c6a0d9423d85970b0a118c238862d06ca139426e84650b0610c40c5818f07ce02e42f5811309a5059e49781e11071011e23286010c72114c27c847b0b22154c3008453008e059a591cb570b8229242388465106a2d8412c8b23164a183c2f3844f16bd2d86300862d0c6a17ac229836116bf063c2c1449585da12541d84b5d89fa10e2218c4fd08612d6e32f844f05ce25ac10d892296b307e40dc82a103f92d5e52481f9037611c45aac2fb061103d622780f4949328b45248b538f1a284c31b4a2d92a228b431b491986220c2c48c4a4983fa07e45248a15061201040e3829b168a199a5a8c803123a0c444974b45849e2d145a3864a949307e40fe8473142a18dc050846514920c2405f80410316071c14d86390c6a2d3e2278582948b29140c44b4d942a0d843434b4b856606225a4caab01f2194a33ec44f0cf91a562278694968f064c23283710b052d16127844f0c9d160e27e85830871131e1fc84c6968702cc025804909de13b42748473038e2aa451d8a430516035c0c44aa981422aa259ac1f3068a041c14780db0b2a083451d4aa980c2019438c8afb06a50d761ae81f894930dc431a4927820e0a323abc3ab0ead03d627c80f48ba700840d245c7966a14ba224c00d00990d8e1b185d2836b11240da435d83720a820dfc37506c2171a0b3c62d06ba0c5c18c8a6905ce0f043174113813e13bc276819700fe02140a182cf0312044c5248aa8823700740d1411389de13b45218aef03122aa408d81bf0021043e0898167021d17062e089270c6d2d0617d80a704852cfe57f804108e20bea59ec3d1079e0e941df45cb8cae096c2e58b3b84b6177a59cc12314752cde0ac82da9613008c58480231066090a0e9c1d311e1172e14a85ca8caf19a414a86568f1b1e3412d824f0b912cce333824f0c852c9630583650c1d2c8e30982590d3d250e032808c8b8317044a1825b0b7d2c860118a6c9613028c046495192a2093c12c8602960b04ac160495192a2184257fc041038529063fc81d710091a260518a4086c70d8c3444a4582f629141214afb807e0ee417e478d8f1a17724a8c24b0c9917064a889430b811c6e469871b11cd2ade27d819308712ace16082d2950f03e45554a8380820bea536c06102860242417c007105d29a631682ed0c6115562aa8438942b066c0498a14948b0abc0358aa8808f011c3004a4180c6090a516c60104a6186a05cc0b91453060405b4a15817e02842394a138c3609542e240b989de02e405b8719013e11ca508c12b07c9254612b8610924f171412e86008b13027c12145838b06162423d48e3889e19a241bc23f08e520d604f8197017d20ce031808c84070554101482f801601323f5c0d304e91f8e011808c8fb3065c0ad47cd806e0bea3e3c6150596179a3e2c09f032e02da28ec0c50a391f0e0c98ab687d31394576411987d20462221c0210885069e00c81a6812b065404a47bb803a06923dcc099156506f61b089508207040c0de43f7831e0fda3d7c23315c5168e05085a28f3310a4520479782de05ec05e4785844e086c4b04781860e0c3448c477f85aa0b6c08f82c08deb0e6c37a477d89aa077c0f688048ef70f5c19540f38b1603ca078c02501e10f8620383e08ef3018c02f8246886f10dc56c834887c30e0c09083e08ee700ec0c445e586ce0dac1b485e4837b06f4146476383d607c457f4733832e02740c4471b873a0e8c47143098ec61c6c399830b06111c6e3b1871b10620c1c41947638ee61ccc3b183088ee71c6c41747638e660c4c4f74309861227fa399c30f0e651d6e181830d124d1d0e3a183030602289a3a1ca15061a284a399c311060a2842184c313061227c238dc71b10720c0c41a471b861a0c0441b46bb8382073c0e586ba8e3310b4050818886ef01bc204832a8163071c0fc409584aa02541bb80b114d91bee03182148ad3066c05e4119823215a421946f5803a1c6a28ec48704d5137e00e851d03490bfe17f84de8d73134416d44df885610b438c42ff8e220bfc3a18733090a137c35c801703d2109c215838f034a14d42a686fa85ff1ccc215842914d20bfc37a838f15051bd626f86b903d22c9429a854d090e109c21586fa8cef0b3c26944df8dee1f0c37b84df09da11fc3b18479084e10b41afc67106be19da226c39b091d0bfe215842d05fd112e0f481a48887110c225844d0de91cee58481a485ff1de417f873a8e8710ac216874305fe1f12363c1e703491ae6215842d0d8e0bfc35c46bd83e62a1220ac1e303d21af20c3c155084e10a41d5841482ef061c0bb80be8eaf055c02a474f84ea0b023a4c00f01e51d16242848e8e131be43844741819e03aa395c0190452078c0d147098e821c241d587108d970c44181830d0f861bdc36547198e320bfc39547098e120cdc38147418e460d043a045218a4204423a0c3390f451cde01a80508e6710ac216874905fe1f32391c7d3066e1eca38fc0cf04ed1c6e24286fd14951c563dc86f90fb20cbc3f14711884e10ac1e5470b825a1c2a37dc6fb091d1bde215842d0de505fe213817702fe10a420a86f702b51c3e037832c8e1712fc20c4707885610a45344705851e0a8237eca2909211bee25083ce8df310a421683248def109c21484d108251bce01b82f88de3))) (q (q (ReplayFast.packedGroup 6 0x19a22afc0a106a5153e27d869a8a5b00f40e34527832e022405b44f582e228a2263c6a10bf20b24342435b82e20d6a262c18d0bed0d7e1b4835e89630f9420c83ac80bf018402f8188893313bc276823f04822912246c4ef09da08440588a50807700ec17d448b88aa1842125c0610495120e035818888a704f4048445182de2b2a21bc36706b21a1a219c7851226087447d42cb859619aa1a1c17106850fe6114887087e315dc228431d8c5a0c743194379824e084a1adc181017d0d0e0c080bc8217009c07540e387e2038c2198a8f021503ce27784ed01e50c7e3028638849b06e42b3424b828a0242088c02300a104364948305124502663be81eb09a9011e023845b013102c603382128133011c23780b104960934236831f0132066c570868d0a4e0d643e680fb8b0a043c10d89728133011c237824b08da137423284e90ca21a3434e809906b2149c07d80430f9a0b9c349810d0d4612b414d83c30cfe044434b410d83260d642298af30b0215f433f85710ac204343dc86970b061a6218fc0b10c75092e31d86510496185207dc91d043608a44b48ae3110d02c602380b10c3e11b426e846509d20d6c18f84ad078a0d0c14d865d0cc203ec329431f8c3e0d6c023824d01622c0c25f846d08de0d0c18f83f906f2089c49a8931061a24921fcc19b07f10de648b837904362b8c4b2431f8496011c1f3846d0cd21974293835909ea12343e6810f0cbe0c7c11383ff0b6212c433143f985b60fe420683cc87f3139427482d505b6047c0ac80bb017a012c3e68181013604541df821301b60b021adc04708de190a088c0f9022103ee07d809906b20442131c3590cd902c630f824d008e11bc26e84e904c612b4148835b053602c4021866509ee0d9c5a440b1817602c424c80050016065c048435b88de0bbc2d283438496181a131c2630cc90c7e1ac84650a9e157c2458aa685df192c125860e84c7187c126804708da119427b81930b76072413183f3086a15f42bf85610aba15e41b383430d16026421b834705d60bbc18f810f08a2131c113848309890d0e023846d0c3e064c12685bb04c613dc1f984350afa15842bf85790aba16042b884e507f1098e055846d08de0fcc0e4819309ee11d421a857f0aba191c131835b0a5a149c29887cd021e08a40d28021068516ee0c984f7008e11b423784650b761694125860b01320fcc1ad8435086e15f42bf82eb0ac21574245c347063e0bbc08784510916131a2d2c46d08de180c323835b0b49131e1148445068614bc2e94499817e027405843f98cba04341a387b90cc20c6c331849904560b2c1fc85ed07c2197a24cc4c71536197c32c8383142104461768499022116ee309824b0c9d16962378565152e02e22cbc1e3039620322c8c9d9139e0c0c4e345778e86282c18389f28acb15942bb458387060d122bbc92f0396253a2b9ca97152115960f181d711dd07be0f781d503c223c2293c309150607e2263c4f5091a131a1fcc3f90a470b9c1a144a7806a0132126c5cd008e11bc30f824d0c850f8e20483e288f70aac108445389f610e21f7c3ef08a6171412585c888a716fc1f7c3ef04ae094430d43ef8c02093430143b1820e0a3a1bcc8810452245a1a4c5e901c6188218cc1b903ed093e44e84a3113d06fe0df8843043621520dfc229043e23d20dec21f108d05ae3fa889d0622221a0b4c3011245059e1b88166822713dc1f7843482230de41a4410f831e24ba023c667022228b42388047021e0964303410f8c5a180423287cd08a60d8408781670c6a0f1c1e2862f14d2044a087c62d0c02010c232863908a60d8427c847b0b2216942b885530a460a5c08684a7021e0c6431883a30c5e0f0431a81678326160a088c16902d611c40b380470086137427481bd095a0a6c1e28291037e096c2eb85d5022217620dfc62d0c56044431841bd82d205ac238816708c6103c04781bd04b62cec2eb85bb089e0d8403d889c837b023c0df85c50c7217ac2278077113905ae3c68a1282d3059c023804b02d611cc23184dd0336012c0b4843f049e102c11f861f16b619a20b4c04b09ba13a425681f3049d044607c82ed09320ec42b985770aca149c0de81690221093e0cd8a6f081e1a24048416b833613bc05080bd15520244207846282cf011c02184dd09d2059c12d816b0f1a176c23884fd0bae0d941278b3b095a0a6c1488a870ba9093e12d85db0f1a11c42eb846506ca064c5a7416b82ce093c0b583710c960d84238868682d71994023816702d613a426e84ad0536010c14884fd169105ae5a284710f9a165c23887cd09fa010c2748b47155603e407d86950cfa06e40b581f68b2f2d1414881f7047e2d1c2c2c18f043612564b6830312d1059e023804302cd11463a18a00831f1d6c48e416b966a16220b3c4dd08ca13a431a84fd06e2064c2c1844f0c7212b414d8291150e18aa086c0fb0929011e5ab85c1142a011c5ab8611149211c41af80b982ce07bc0f18802808f2d5c2e08a15008e09645ab860f149211c4592860b0b82137423284e9164620d425685e70522063c1848b5d05d60bdc2c0857d0786148c2b0860d0692038c0b5810c808f2d5c52484710c02011c05c83c7078a18bc17b8a6908a6044e17389f081732d5c2e08a4908e2119441a8b60808f29245ab85c108e202e42178b4d008d) (ReplayFast.packedGroup 6 0x1c5c08b456f84621cfa28dc1c104761d42220c58b01e10e6e3d9842d073610a42208a650fa5110619787de87371bac37c872286ff1cec34b4205818e0e6c242837e80b301640d1851b0a5e110429e82048a37171c0d1448995fe02a4541412182420664201815e88f3008c416445986a20d342b5412b8256109625d82bc869b05ec1a683e4884704ac552441d88da15aa1bdc23506f50ea61c984c30d2d0e06050835680db01b41954323800e1d2202ec4250842017422c832286f7009c24440ed81da1ef209cc3a9027104962108423090a0dea076c0ed061e0c3418086d10f921f3457d8037024a1ab419e833b065e1bbc3f487d710d60f7452e41258b8a0cf437740ed8842108c3db830706261e6c36080370e8e0ecc3d5848501da014c02681c900260094380872707360dec2b681a481db1edc183879b06261b0409286e50e8e0ecc3d584850f9a00dc57d80a1083a1d84076856f0a721cac39340ed8842108c1c0837b0186031c1c780ed0e01107624286ab08421074211812d032e062455e8013004a1c041cd837b0a36292a092c7470f9a00dc35581250b8a028403f8197157d049601187cd006e2bec355841d08f21ec458d80b510d6017c0088125066229743d0447980461d1c1d987ab0f9a00dc57d86ab0842107420f88551636028405a886b0ad61d8402f846d08f2004406681250e021aa41cd83c10d4921ae05a871890ab008c52e834d00ca0f740c480b5011521260aa8a32905b0194008482980be02d42e247ef80c600423dec7bd061a1fba244c15314ad09ae244826a90430b8c24e84f0903b11bc3fd480f80de0caa400c49b09591956023847e8bd3002432a45b992ce25ac185880e80ef01dc2e1807b0b7101de03b80790bd116f6451888f06062222086c80112320432022c0450b79200640287ff0606200240dc1f300a5205e25c82c0901b11b43ecc50908fd06460c88adc8e37065c3ec84d102b915462a884870df9095612a86108b7716ec2e642558c0609542df46a38dc2092423882f68b9f0044502803504910f5635183d50e350dd60e581df12790d8e1b1837506c2173a3fbc7f711b11a8e3518a0a901318e459d869e900f199c12d85cc8b2f165c4cc89b1074622e23fec2a505151fee282847e839f073c0148003033d1fe636a87d908351fde466830311ad1a8627e84f70d41192e325860e8c8b21ac111895a8b23164432289cb0602274234cc1550d3119b6281866c8a9f13e42a7446b88d62a9a225c01708950f8e25b83e28feb127c4934519859e14623f9c58d0b0d0bbe01182ee8b1b1634146802306850bbe207809081f70bbc07d469586760cc44c945158aca14520e8c8ad0d2a0c340e886a281e7009407947b986020c344f3478d86961f323c2c335112510c61b684308efb212c19788488d4728ac1cc88e683a30e5c1d1877d03a2237a34ac8ad0d2a1a8c0e883d514151df61cb83a3114d1a8e45288ab03a2234a2d0c6a30b4226ba3adcab50c1916a619f83411329165e2cb88bb073a22ca2cbc3a1073e267228ac9051356074449c443189fa145421841f1813e02da0edc1db0b5107be4c1897b0622205a0f4c7f306061fda0eec90f066e24420edc1ef0b2e29020ecc8bd118a0e5c46041cd83b2073440287f903b61ff20e6c1dd03ce073440641dd8eb6209a0ecc1dd03e207640f288f083bb07a447581dd121907a60f481cf12791d6e0e888088e871d0c1d1839913b91d0e4e6839b1391124624384908d33009c1d48a8c8b5316a441086990ff516a63a185a911d11d0e0f481cf12751c1641081e70ff51a8e4d7839b0746265a100c00904011a660f481d1100d1a5e24284908d2b247c452839b12490bbe1b382ee8c971a6c129864a8d27256c4c68221120d1a0e341868d903e26ac343c31113291a0e341830d0626206a341c821061e266a33fc3bf079500ee1ad8451017e1c6401d467d8cfa208440e8303103519f6580830b0622264233cc9c7104a0c444ec466d881610fa331c663105a20a4186882a8cc7198c189831113c1198e4f1830f13d1194611f82128c8f191c2fb458f8c9e163c4cd83011341193e4ca899f060626aa2f5c3690bd50d1e56c83468c8f1a0c1628634852b0a5433c46458b220c3418389c2898b064c262463b91ba0e5c4684633877e0f3a318c0c50c8916862d088b68b1f0c1c18689908abb15742c74605860a22422dbc4fd0b6d17ae1b3869a86f30aec1bc8932870b0f441c283ce8bb70cdc4e945d98816134a141c1fd050607e20b3c16708ba011a0b3c5bb02ce1732296c52d1516071a253c1fd03ee008c25345d780760efa2e4c6a104aa19422e2c023009916ee33382550c8515862ed869b04aa192a276c005161911ce0b083ab02b5059e023845d02cd0ffe2c2847282cf15840b385bb008e13b40f983ff08e513b6239819b0b0a2d0c1ffc19b009613740508585087e02041ff84ec8b77158402482a1038e07da276c4ef09da13a414785770311059e0b386668b63028453b416788ca238c0b386648b4b049c59c45858336160e05080bc8aab0a2c0f9828e862f155418b457983e61c122bbc0d7147515c61e7810705410ffe0808afb079a0d4c1ff8a5c8acf17dc34182c90d391586023845d08a20d6c27784730e32066c332845109de0d6c2398719031611943338371169e)) (q (ReplayFast.packedGroup 6 0xfe20d5c07500a21c5c17286f70356094c132c50507d213c20e9c59b0912091a0d5c1a700ea064c3e68aad0b5e28fc24d810715ea0854132807500a21f3415b81a70b5e2bd410a81ab03c607b418b81d310850c5e0d581ed03c6014403a87cd034e16bc57a82150f9a0adc5568a3f00a61e5c1f482bd04fe242c19e890883570c5c0d5892f067a248a18bc2b70356213215bc037022106ae03a87cd155a28fc24d81a70b5e064c57a8215020e06ac132c2ab0ff906ae0ef81e3034e01d43e685af155a28fc0c9805115ea08540e98215149e09bc36881aa83a71f345568a67006e206c088879707d20af20d3c45d00a1064e3708aad0de501460288606831713340e9411384620b6a028c18b1506014c01b81110b0a069c08983d10dc20ecc028802515ea28fc24d8b3f091201d417286f7075a15ac19585ad080a142c27841138dc22a0c029803702221614028802500860bac1e1819304ca065c08942658dc20ecc5418585147e041c24d8075167e122417286f7031209941e186d509fe074e26484f083271a3c0c984fc834f1bdc03a818b09122a0c59f8a3f09361b840838053006e044402880250766069c1e181d30b0a2bd42d782e5056e062410a84610daa0c5a15bc07503162a0c59f848900a61bdc51f849b0dc2041c01b811100a200941d981a70786074c2b181970b0a118416b87f9062d074e2d782e50b66074c0c486ef056e1b7409a41d38b0a065c0e98135095613c452c84b9082e0c5e34882659152078c1ea41d3856a13c427f8462834f062c3708a3f00ea145c34f818b147e09fc5418053006e04442c2869b034e0a5c0e981e30d6624220e9c879067a272a0d5c6bf1395069e5418053006e04442c2854f00860bac0c983de831701d401b80f7955a0bea03ac07500a5038e16688ae81c3056c08f86b680eb00dc57a811101c62bfc03a86f3054a1fd42c38329033d01d6235836715fe038c18b871708fe136c27d84f3035600dc0888583031616c423a846b085e074c10c8051002602ac02184390afe14a40d382650bce2aac3e1853f07ea038403a80f6834f2bfc27d8037022201440128375054622fc4858877138e0f3c1d981a713a913ee14887f2862f11ac07181d30c26010c175836709f6064c245831683572bd41098aff01c61704023803702220d0c23f84f309b609ac2c382a3037e06aa24dc49f0e8d11ae01b811103a60bec2c2860e83a7038c57f82a503a50f7e22a831686eb0a942c641ab8c0218e430d81ab0c550dc657a832884a7126c3a340e381c6141438b847e81c700dc07183c305f907461ef83ac81c7038c2358037022216145408aff07960ecc0e8846b006e04442c28291145a16c4325804304a6185427b86e484a7118451640e38e8e0f0c57f803703a611ac0888a2d0b621614262864b07961fd407141d38aca15ec1ba86ad061a074a0e8c56503a2094a071c0430c12179c30880f906e2038c306446b95fe0bac37983c50c960d7c28a81930c22180c3058b5d15b211aa38bc46d0f99170651685c10e03011c2ed46ff88de1aaa12ec6670b9a097430346fb847a2aec10a41a78732069a377c28716951bae55e8197031202f403f8a428dcb1d6c2f346e3955a0ca22efc6130d3e09742ef46d1806e008c3f742538c92094c348464d8462084a2bdc57b11da075c491457b83c6072c4a242518af6193412885dc8d83028404d832884db121c13646bf93b20cf443c46b390860cf448546ad86ea23ac0eb890c8d57140423f437583c60dd2354c46f02cd03de07b850c8d4b136c320c4e908fd186610a821100ce09222f9c16512ed176e04f8248883b028420e45c784661bea27ec37109fa2d72089c65f0e8e17b417580430c0e0f14332811309e61414504866709fb16042a985c682271d1c1e286650bda197c24d82eb0086044c33584ad05222ad427e845b0ccd044e303818d008613dc0898ab50b020a4414985530ca6171c3fa866715262a5a2e3c37115f1122e227848a8763127c1d845ad87b60caa2cec485161d146e17087308a2f041c24f8a4f051e06e41524483832e057a0d3c0c7034d07560e086b303aa1c721ecc20f00ce120a146c3d9070d07663a181d8835706ac57e426b854a0a32064c0c904d50c1e18385ad12550c1e199833d12350aa64f189e1060e277a133c4e3057906c64c28861067a26220cfc19f10e621dc1978874833f067c4e383331389067e19e85da826b127414540af957a056a03ec75f05ca02bc03e873f0ea2146c10e861a80fb02bc3af82e105ca06c428d8233042e1b8c3928019001e07040e58219033e14bc29b851704ce1dd409a807d025a06b6007800701d501f6392801905ca0b8428d8b270f3e016c03e80ab015a20bc35f413585ca0b8428d8b270f3e016c16181c102ea0b8c37f8083026a031428681ad0be5073e09a85ec83631c9410c80af05c20b941548751164e08cc3cf82170dc6016c3718019001e1d7c0e081cb04ce1dd40e7819f0b3a14bc000853b0361099e17082e304e1073e371875f05c20b9432081c1039600640cf8267039e1afc2e380ab105d171e299854104bd0aa617082e516221dd41548640815f1d7c3c8856f0a3607043da81d70b8e086411a86e30e4a1cac299854104be02bc3d245c78f22171c3af87910ade146c1728751043e18622e3c2e10dc6) (ReplayFast.packedGroup 6 0x1bf407243df892a25ca182c5b9060a0f7c408430586060c1440a4385870a18ca127c24f10ed10562b58a830611083e031846b041d08ae24e84ac801b00342e7421d87861b820eec22b03ba086420a8701161208720afc17b02e6057a20ac22b03ba086410e841508de1de43f18a6b016a10ca20ac21d0456077410c80470ef210543f1450d89c6136425644158ef2008c2e782e5043202d453f85c7082a048c069893308c5087610e814f96a2053c3ff83131245053e186830f100905160a7814500ad13ee00080e489e7027c1728085023e14640bb8ac7007a0404286443388de1de401185cf05ca171c20a812301a62bb415e40f7806e2a0c07b422b843a10cc11584fb109910ce10e86391229089e0848056843b087431585c703ba10cc237821908fe136c26c8505044e14ac2a4817b03020af4419802303f217a41358274844f10cc0ee846f08fe087431585c7044e0b9410c823d0cc6018c01180351066024405a8abf07b228c428681768867077410c8433013e13cc315821d0b8e0774219809f044e08642d3858b0c1a114405f81fd1266065c1e9c20107a5183603185c705ca02d42d28a3b082a034c49945a78cc600d408844f3808e0922219c21d044e086431586150cc5087610d822703ba16bc279895d14be257c197896083bb07743d784330b4e192c306821d061a23f2306c1dd0f5e10cc2d3860d0c9507762d3863b03ba169c11584fb90960c3442341dd8432169c0ee84fa8cc30ee417c44fb89f60874115883e8c97243c10e88f88c772454115884c8c73244c186890e8b4f18ac10d82270f5e169a315c227045221fc113822910fa0c3443d461b84fe2c720eec84500de077230ac0231065183e41782128c1b0c3448a45a792c625741868432857f0fa415f459980be02322c5c21908c514b64828867045a2622286c0d3021113c654e80730c1a24141118958888b02f43cb80dd022911060938123002106260c48af0885b218c4ca833313250fde2c787cd0d050d1e1a383f687cb03fc06e4129801e04a452683e4807b00f401c805686fb12141be442b8566015a1c8c42b072223841ce88ce87230e441c988d4885718ec472442980d6015a213cb0b0e7a167c29c87ba807f13a429f82fa8007000c01f441580061bea0c5c00303150f6600186ea8737000c566432180060f6217fc00310510bd6001844080bf000c02f42f3800614b2176c003104106260018732830f000c36c417f80062b920bbc00315dd035600180d4827b000c2d340df8006162a02dc00309e1015e001818880570a443b180990e0900a6001813d148d005e001803f05f5000e00186cb0e29000e015839b084e10ac1e583ab0e060e943d680c7071e0f3c25080030dee1e743df860f085210b400b872905e60bb417a801d0cde123c2cc84450a1a015c19082fe802f10ac330400380061ca400180170d69000e0c38003002f0c4438a400382ee000c38486e68007061c00b817700560e6c214842d064a1b9c3d1805b01be0e943d680c70e2a00a400140df82ee037c0bf41878d8605dc35783370df21b220bbc02b0736109c21481770d6a1b0c01081870d62186c38883a50da61b3406384150a6e14d428f854d0c2a039220ac1770d861ad42e984150e29186e1d186d282ef05dc38a83110f51061e0158187073505de213842d02ee178a30ac70b0d2d05fe015817f073512ce00284b28c27009407542ff865a1e8a015c6f90c261852014c02900560bfa30ac7a306761f42309c33506621ea2308c0051661183e24284870f5a1c1c3bb41d187b607422aec40106e5114e0fb805286fb031c1cc837c807f00fc3b9406f80de084a030c06108a5148e27484dd095911f6291855d08f91836306821b10b5183647d821f1095182e3cb80708933121c58742a38546161c0df41af804206ba246c4990919126e091849a8c1300840d141d58d760752076c0ed0e19180e076876a8c0303b43d345e781da1f822e0c0ed0fb916ce07687528b3b03b4397458d81da1ba22bfc0ed0f9d15de07687da8acb03b43f2454f81da1f020c7c781031d151e10e8b288a7f02842b5444b90a6088442040038006112a294c0ed0f25145e40b82d289fb0ec41e644fb908a087c47b44f3843608a442b44b7896e134a266c0a105c6041c24f85550e3215dc03080bc83330664206815c893709bc160448987661b82235cae30571119e05080be887310e434a89a5065e266221cc9a313520cd44ca42c988da1fea12ac2c90cd509461288254885f041c24f8b3c8847065c23944058a0a12b21fcc4e509a50f7e188896e87ab138c2694375910e22641cb889e862f10441d641bf837e0c5a14bc2970cd10c5e4a988ff0446217a15bc4230831099600c859c83a7121c06485470b3e1f2a0d5c01900b62ac202cc01900b1069e23787d88233119c2db4075832a0462028c6f700ea0b94028871706ea09940d581a70c0201d4028871700a6064c0e9852b147e2a0c15b8583032e06ac23f8501034e158c18b82a5149e0aac3e3884512260cf4487437589361f3451f8aac862f01d401b80f7062e069c0d5860100ea064c51f80510e2e069c0e98af5056e089c11482150522293c1558881165621fa18bc075147e064c18b8a670a2d0c5e028871700ea28fc0d38a83056e06ac0e98193149e158c1558601044e)))) (q (q (q (ReplayFast.packedGroup 6 0x44c10c81e9038607cc295806f083a08b600687cd0b1d070e0898225043207a40e181f7037201bc058841d0ad210da112c00d0a59070e15081c283d300340f48257045a08944794257801a112a0e1c113038507a60068ae6838729d40c9c00d12f2217c11688fe8227064c08982c914be0962089c11303260b24278800d0432070c16d819703d202f20e1c4d1160610da089c1930a0a003410c834315261fec246806f032e044c26884388327095c0e1819314d608640fe81f908a20d6c1f4845b035207040c481c704fe1dfa12cc00d0432087c21c4257809608640e18a6d0326096405980b50092087c581825b08fe138412b425b8432087c58180b3016a13bc2b8805684b302cc05a804b009207dc0d481c114da015c0d481c107d229ac0e383d9050e2aca10fc1590d71070e05d8193001a13c40e1856903d31b040de41c38432070c236858308fe065c12c41c38386064c150834303d2012c0248219079e127c22d82db043e0f620e1c3e90f2e064c0f4804b14d608640fb81c30ad22c0c0cd82f3022a134415841c383ee08640c98a6b03d2070c02580490b46028458e845b07b20b6a0f4c00d0e962ba436d41bd885a0cf41978864832706f43d781a703260776006868283271ebc04f80630432012c05a8192837b02ec10c81bd03e614ac23d834305420ef4320828e837b02ec0de809f0dfe02f40cb8112837b01240fb821908f60d0c0e386a50515063e14182a080c302d403040fb94022a2446640f596421142030c0b301be28ea023c02700c100f61e787f514e9003610c800d008e0fbc023800d12a208640ee80f5007a008c0238af514aa2c0c023803d01ea00343d7805101f503e62e7832081eb011c006803d00a2077457a864d01e9011e10c8047007a03e4086c023105e023207cc047007a003410c860f09e203e4186810c808f08640de8047007a01240f481dd031e02d4059847f09c2142412bc501079e2b0416d418f8432011c0f486ab031d08a61fe85f6831f08640ee82db037a00f402581e9031e065c2c184db0a120d0c05e821f87a2065c08a87cd167a2b5a0c7c18f03d1086e1978894838710dc27841bd83d214140c7c2190ca905a6256849d038d043e25d8b0480bf063c0878169125100fe02f8090807b00f40068219007e0fba0a6c00b04b504360de821b0452216201fc1e908b6077410c82db05aa047c00681f903fa00fc0f4810d04fe011c1f482c100de02c420a40f9843e086c114885c807f00340ee81f903fa06a40e080f9007e095c0a6814305e503e60fc81fd001a1ebc0f481dd04320b6c16a814301f2186c1f482c0807b02ec14281dd0432050c0c2835b031200f400681c305db076c303403d83ba0a140a18085001a1ebc03f819703d207e40fe81a9038200f400881a9038200340ee821907d20bcc01f82b189360b52142c1dd03d2086422d82da84b3140416d425784322bc400681dd03f207f416d803f038d07a60068b32837f065c0ae410d801a07e458e810d045206fa01fc1dd043200fa07cc00d021a086c3d78304807f132c267803e809f138c156828e807f06a40e08285008e016a006c03f01f2096412b8a6b08de0034027802300a203d207cc25904ae03e42cd400d801600320dfc1bf03d20c4430242af89fe0bb212bc2570dfe096601f82588557080408542598c0e09643334257843207742fc803f05aa0b6c1068463044e0aac12b85cc855700fc303422785ca027c0cb852b00ae00f40e28a43010a0d0a0dfc88311160c2c3f841bd837a23e20a8c39f072104061c883a3128d00fe01f81010b3606e40a886bd0b6a00e453585c5037e207453a4151807e04042cd81b903fa042640e82a0820300fc37f8100801b0014006410183ba086416a82ab044e00fc23781010a9207dc0c083bd08fd04060ee821905aa0ac415782db0202089c01f82e5037206ec35e823d0b8a013400480250af206641f083c3080a094c084805702a2173403c86650cd60fcc2de43e1844e06ec2e2804d004a06641e783e1101e00fc23783551506125a2bcc46f0fb211bc1728186892f11fc28485e3092d040604f803f03ba086416d8227032e012c16a820d0202069c40e83ce877b136c2828578876b1b3c1d683b5079d089e10c81dd03f207f40dc803f054211bc172845b05aa0ac42d3419382020f3a0c8c04b012100fe01f880681eb13c407a821b04522174186885881eb063c10f403f83220864113804703ba162c0fb804b007e133c40086e101ea199c1b4849681eb29fc05a87790b8e13cc048403f844e07dc0dc81a9007e086440485cb01e900fe10c81dd044e011c53f85f903ee06440dd81b90b16132c26784d114ea0b9402d8a7f0b22064c01f83bd01de203a24bc10f0452223444383031139089e0c885d5100d06460fc81bb03fa2d6417281dd0322089a07cc5af150603e2113c21908c6132c2d34191847e11c417d80f9821a086c18240f5844e03d424b80f90bba152c29281908c1b186412245d5843207cc380425b801e042210fc8fd043e2132113c5d504b619ea080c2e5042a04042e7417f82fe052409f82268bf30abc03582148b9f0abc02b45b98996133c02d45a7895212ac02d456b95ea084a0c2c175030a02fa01dc0bf030a00ea038ca3b022a01c224ac5f9058a1a12154c2a90f7227a418189e488d7) (ReplayFast.packedGroup 6 0xbec5568a73009a00941d7821906ba0f042dd85a10cbd0d760e485bb0bca26b445a8995120a269c1be860885db0a843a0855484ff2cbc23c410b899a0a8205cc50306e500ee05c80bb04660c2411e803b09d62bfc176403b817202ec1198309046a198c044829108c200ec0cd83d1079e0ecc13f83ad0216095213fc4190de20db413f42f9847a2c7213fc669098e159c227827e81731a0c05c85ba847b16bc27f40b981720c2411e80a7078a0d7211ec4a5014f1a8c05380a905f102e634185bb0d06097428a820901720b9418481f9047a08fc37084890cca10542d383c30bca16b432f83ed07ed02e628b851504661a0c2f280b902d60d742ef85bf015a122c41c45178b761a0a28ac5af061213fe5418b4088530bcc0fc43fb87f610a20bbca05048505860bb821680d7058453d806a89ef29c433344eb83f20a6c58e41418282164a085c02702161d0406682b8851f040432f426984d20a3a26ac5c90bc10cee19d886913510cee2d488630676219a0adc17b02e6056a25ec1f905360bca25dc32b037901a60348328896b0b8412a44ad82ca28f41d6436d86da131a01cc03906ad02961ab80a506550fe626e83f887ab136c1ea446988d216da252c3c5054905060a5814100ad125e0038738892b27e4199888a851f290c147446988d2190a214c67307ea17ba1fdc3ed07f617c21fbca1d144a0e5c4fe43e18036212a1b5c1470b310d964e3839713a90d1e332866b0bda19741a3864280cf019c21440f9816203e201ec03d03f60ac4284847f08da0c2417b8301078a161a0f7c36b10cd00f622e83c9007a141411581fb052607ba01ec03d05610ce6034805683d70eac20d41df83be07ac4014293852613aa180ca8306010796482881f03ca25fa180c7f505ed0a4e14986528437034c13b41d3937226dc18189ba82f30eac1b941138226086c0bc833882330d9408c4189867a06220bcc3410f0905c60bc81708223074c088803707c2008c39b83010c0d0f860e98111006e163a1ebc3690ccd0e861a283cc86db0db42b3439181ea1c0451643318a4629fa069c0d30661054624a8636820304041c883a102a10dc6245866884ff0f8455b422789fe12b20e9c1d3044e0dc41eb860683a70fdc48281d31356079c30341d380a6089c36080bd032e0fdc43385a9135225fc14e8279054a12844ca8a33135a22d41d1865f074a269c30381d30a2a09fc4bb43f780a6089c1fb86c10ad217aa1ebc05115d62a5c180438987ae0e2219cc887067227d2246c1ed03be24ba113c2270c0d038e0cb80e2844f0fdc0de805100a6123411381e3086512362af835986d20d64338447b911a0cdc506443393fe10cc50c433f867e242a237c86713460ce44d4442d804210b2225c36906b2185a1bec56d06f910ce19b889c885f0ef44288337129510b600c801d107910ae08f806a883b22d41d089ac825704ac59343fd931e22c41d18984825704ac38743f781ea014a0b8c17102b5088e04d860a80b3088c02c43ef8746154212fc00d04bd0986006826087c7140c2ae41af801a06ba1f0c4f909490bfe00582fe8793003430f43bd928224fc199884e85b717fc16d85fc837b06f421689a3066e219a188c9eb13c20e8c464428b94860a2a089c311022505461ca8151140d0e7e41281e112150cfe0f189d8852f0a5c303433181ae015a10dc1130435049e00781270e9d0cbe4c1830d12f50c0602f851503c6072c2bd830112910b6e1fd83fd0d4d0a8e2d2806a84ab17b412a865881eb117407a421b9136285c19b89fc80d701ac10b4101928e040425a83908227044c4fb821a850f11b41fb428387c618f212cc2ad04e503d607a861e845b145c16d4193893e0f22089c9fd13ee222207ac1dd032603d412c81130046003410c822d0b1e00dc14340f5832603d4006869313120c344c24193822602d407a82190f5e0a0c29541138176116c07a8225065e1e5c0f483310a1214141f48113043210dc2c1841d032e15ac57a8a790f8e14ac15182bd04fe0a5c0c9433182260864549856a865f03d40068985044a003419e886086270b142f6430f85c6290c008805701ae0a3a183c3db0979089e183830f108d06261978896830b13dc2d540f58312089c282818501ea06260c480ba86230cfc198833b110906261138505043211fc23681131526003457a8213065206f4278418584320614228835b08fe06242368b54805700ac26a4227844e0772187c3070ef90c164bd897d066a2602113c0f5044e0d0c2378113152e13a410c8af504260c12135c867132a0d044d44227843211fc28083430f2e1a940898af5054609ac54b822705b50a8e089821905462a14295821281eb02d4089821901ea008c0398af50222024409e8153022d0c1613582a28593003443189030446255a158c67905620c4c18789ca8563208c1868826850b10bc1e740038006198402b425b85c6041c2158a4e82270774006811305920fda0e1c5230ff5044e02580490226003410c81c301660a140f9852b0f5e1a4c15082e307b2295c12d8257061a255c1108902850f02cc05a85a3083a1d1c5608a56850b070c05980b500960124089800d043207dc0d481c105060a141ec8a57083a2a0c2c7428594d6071a141c43315c5096e4c48985065e261a12cc00d0e96088438e4257801a241411089588387)) (q (ReplayFast.packedGroup 6 0x1c6408a80c304ce12f407a845103f20a8451a835f002a083c12b861e84cf103c096815907920d7c02788b509be2412100c0f501260224231409384de0a0414d827f04ee2bc4100809303f2099c58e830884cf114413a89330256158c133428184fe09dc13781f908a228d415089330256005213fc27f04ee0f4c0fc427f84fe09bc13b82d30972114440b806303f219442d3427f84ee09bc22881f905a60a8451a881703721eba137c0f504ee118a00ac27903920f244ba88191162263c00a890084cf03d417d835f04cd024e0cd809304dd09de07a8012843712241d641518762041c10d80568233054413b81190c8d09de31685f5058a1a02138c0f506bd09be228842884db22fc4e3839913a909a612182bb0255099e4f4882b06162792132c22d0571098e583878e84370acc10d42438486187a12cc645120d05de0bb81e8848b06e45564243859617b2120c00d0c5d079e047802706d506260c4843283cb07940efc1df073d06d60da848d067d06d64d5890503ce25fa085c10b0cc906664de834110e106260c48494818f031c1ca84de807709bc01d417d852a1a2a014c17d00510656276827e830b140c2ec40e38112038a0bdc36908f905be03f84f280e3012c038411d85c60f62014c16f005103a624b811d08e5039e07480e7002105de1bc821082b7095c4c440d784ea09cc06b8a7c82571964189861e8243140c20084b681630904058406d80da0ce419540e186ca276a041c08301c1043e32184f70cc9042e0ca85cc81f724b4512889b04ca2872078c18b01dd03ae17e8352819b1bd44d340cb856e0b5a027c41d135100ee5018010802b005431840138076044401d80f1009607cc0e4810b08c2010c10c8291019608d43cb80eb00260b342d881bf00be10b40d1852f0182013c14d827307e21e5c0df81970686033420183c5088a0f1c1c340cd86be0ef2027c2a1050a0ebc0cc817701b60e82009c0eb01e2032c11a8343165a08c4161803b0096004c0f981c90216118410c82d70b1e017c1f8842d034614d42a6804f09420a6c25480cd02ca09641df85a702560e3c1e383ad098a0f9c2478493095e061433240cd8942086402f842d034614bc29d83f10f2e043c16084e5070203ec1c783c70932033207dc4e50702163c1a180fb03360f141c3844481f70fec1af841712e2253432f823b0241013e1a18797165a0a840b3804f09360b04140811500b615a428540eb81e2032c11a83430076012402581f3021603ac53b8157013628bc0ad8177095612a41b980fa82ef13f4150415b81ce28ea07dcb150cfd03ae07880cb046a1e5c118803b0096042c23082d701d61d04160800f021e13941c083270eae044a065c0f1019603ec044815b14ed03ee065810b055200ec078804908c209542d280fb04660bb415c40fb81e200ec230810b055209542d280cb0092012c00981f30392086411b820b147603ec56282bd09c609a207dc05f05520fc40d0852f0182095415380c304da10b41a184b50a6a153415084a1095612a407d8165056a0efc02d846502560e3c1d683c7161e124c1f384c50cca12bc24084c1083e10d42be84d705ba0b7c31f412b87fe0f2a07dc2a904aa037415e81d30bd60dcc1e383c50519032e085803b00be08640e483f1034214bc06080f10096004c23080cb011229dc56185b1046e108c04d811515922c5435b80c302560a9c13681d306660db413140cb8552012c12a80eb00aa1d0406582a70b4a0af406182a109ca09b41e38381019b0d7c0e940cb85360b8c02580eb00aa1d041be800f019a032c13386b681e3004c08585bb0b1d028e0a4813f0279004e01d81f301e208c42c4824300622b6c0b9817b046a2ab411c81c90216086405182cd02ba03ec14d8009009a09c4009805f07e2068c29785350a7615341dc865f06c604863fb83a313de06d44a040fb83e600241d782a0814700ec0f980f104621624121817b048a139423082d70582028c14d800904e9028e078803b03e608c42c4824300622b6c0518235155a08e40e4810b0432017c1f8842d03460a8429782790dc614ec1b1828f085e10cc1738443036503c601d81f301e2008c11981770b120022078c03b03e62ab40858461043208dc103835d153209dc14d800904e20724021829100be0fc40d0852f0a6a03042a683b901e2197c1f68121078a0e341b182e701f50fb62f183bd8cca1fdc0e986a1150e14721dcc4a1071e0f1c58585e303a509de0f9800905420ebc51c8a37049213a413b8554875f0a1420683cd04ee0ec21aec255055100260048448851f14ec1de828f036a27b2176c073016a02cc550811701a5032e06580e705d90a3e29e853b0a8a259c0da893683a30a04156805a821707441ae846100761f342d88a730e8e042c1e283c3051d042e3e685b102222bec53987470f1a139427483af077202d408543b98b0a1e5c25883d0875f16c4088804b05d90df6040806083a300ec0e8837d078a1d1a18ac55306290df601d81d106ba00dc2308a7305f60bf41e185b1051f015420d828e83a300ec1ae874703a21f340cd810b0221074601d846106ba1d1c1dc83b3076e0f4401d8111009600dc17d85b10a7e0a8428582ed05c6016c1d681d108310cce0d0852f018209b4437833313690db61cb830d11420ccc50d435d807600dc17e811103e6) (ReplayFast.packedGroup 6 0xcdc3ea8b27046d038e07186da81bf0b8427781c103521864172876f0eaa003458f407380e6037a071c33d0ed1006e03e801b01c60d043ab87e68037038c03e82e100360d043f384d105a9006e3f681c100fa1dbc39a81af0a6e147c0e5871301c6006c0d4818305c205d417283a30c0e07dc07c821b0eaa0b5c11d812d09f60162071c6ed01bf075408b40dd8cc60f0c3a382a881b30ecc1d28389001e1dea002c00515b501860ea806081a30b742b9400583aa0012067c1d503cd02de0ea82fe815f0a6c0884093846a087a043c45d0025001e07a800680cf00340bd406381ea001c11b403b906e07ea003c03b000e066c0338463000e066c01d82dd0076001c043809f05ca0b2c2b4806305dd021e003819b0076019e1198a6e800f024c003803b08c608cc52d4007810e00ec003823f068a0f22003c03b0222012c0248093013e092401481b9015e08c4569820704660d0c3cb800700ce03dc1ae40678076001c57582b914e609cc06e81eb00aa0f0c12a8a7500cd02be2318093810e11841e44087800e021c230809300c6064434140938076021c2308007098a024c106856304e204641698988812702ec01d827f0f2e021c04f82e5012611c45758245155a0ae41428a73076e03c2049c3290379021e01d800708c608c41198207010d020e041898a810f09540d8408390c20d044c2403b8106118c00387af010600ec009827f03fa07dc0258049010e0d0c0498271015e122458e86e1149e2b14593821702521062057c38109d2148c59e40938b0a0d62043c03b002608c400387af04fe07f4519804903ee024c21d858502d2021c54186690fee073c1274093810600ec003841b000e1ebc04182310076004c13f81fd03ee28cc0438255041628ec1a1804900960a8c1d280dd158a071a043c2c5062219a432f83c30dc20aa2033c199138100ee01d87af04fd00ee3d780bb00260a9c04383430f2e08c4003803b0c2606b43a08217057a138c26c850d05160dcc057403b810e1ebc05d8049016e004c1538343165a08c40e3809303360dcc03384db042e00ec1454093876a0f442aa8ac5012502de00982310f5e02ec153834302d2071c09a803b164e044a057cb1d0709020e230806f0f5e01ae1e481bc800f065c003846100d61ebc215821304221c6c1678a7b0756125a035c00708c21cfc207806b0106132420880af03160abc0c940af813e103c0cb823f02a20f2a041c06b013e001c230873f081e065c05784cb0bf20b3c02b85c7020e0f3c15780b702220a6c291406b800e11840358083015e0b3c14e829314f2085400581c507220c12057c09f000e11840cb8af707f2171c0b782488107020c0cb85c702de0b3c1fc85da8107027c230873f032e07c457b828f0096012402b81bf02fe0e6c1dd83c30b720a8411f82a680d7027c00384610e7e103c0cb84d1082201ac165804b00922b0c1e580571582298c074817080d7001c23084d1013e1cfc03585c7010a051412587eb126501ae08887c4800f2b7c0038463013e0b940cb82330a4e08240888a3b01be0362003c7af00d6001c05d406b88561ebc56f8422800f1ebc0cb800715be01ac21d846300260d1408880830b0a1e5c596803505e604540688169052a0f32003c7af032e0f2c0828353000e026c05e4007800e2af408887af032e193451d8217015e033c2124007800e009410980e3042d04160cb800b013a04140b040f9846215bc07c435395be1ebc0cb841300d50d1600982a6867f06b45174339918e0c3446543338a06062c21f432388a607ea18fc4630bd21b14047431391aa236c18688e685fb0724088418788da061a0f4c1e90c3d0a1e22e83c884c711741e48682845f0a1c23f408d83aa079c013808d15f620bc184422987560c8a0eac07305b208a417182a103aa13840ba83c700aa055421f42298a3601f41718027045e14d42a683a716261e3c13187830f12197c1d483ab0f1507564248073162201f40ea82d9004208a43b887590eda0e740d28535066a15343b2849106f6130c3ae42298a3608a417e84e109ce134c17284630b7602243ca84e109ce134c25a422989c2139c26982fd05ca0c4c18f820f0d3a0224114431f85ca0bf427084e709a60c4c00683f307ea17ec0448628862715841f984d483ab072408881d485fb03d40e081a905fa07e456d845d0c210bf60e081a9053e0a9c01e422184420c7a141c40f05050bb62e282df806a0a9a16ec09f04dd0b1e335861f058e1962166c0a715d50b2e00a81fc858b26fc4f484a313d507660ec865e8587110453e42c1890a113215cc6e115d600e2052c0a506490ade119823c856b078430341f3893a089a0a3c6e1149e0be2014c1f3022100162598031000a00a40a3813c85670a4c158415d8b8e17e40ae42a783ee044214ac301068900ae0e4811100550a3e5618110851b059409d8272850b11c41aa880f048d0a0624380c508d509fe08880ba84df044405f42678026118a05cc4d1017106460c88110822b012c08a8a3b00c615a212bc35106ae06040364039963a00e40e3421b88be004a05bc4f5016e027c190404784360f4200ac0150175005e0cd866c802b005413b82ab008e065c1ad8719002e0c22107c00d0c6908060cd8466812716541d640158176024c100840f010a02240cb81c901ea11441ad8835017e))) (q (q (ReplayFast.packedGroup 6 0x3414881fd00ea03d42e6847903dd01d60de8b37087101be3d7806f037901ae53a80698522070a02ec291052e0a4c24e8404806700c40198118807711c411e87cd0075015e2038459069a06741ee8056809f00743dd85370a3e14bc289837f040a0fac525402783ee07f401a81c6801f01740b6400388c2009c208865f004e003c0aa81570812013c001806908221c7c55c8497042501a603f840f0a3205dc31386250b861874311836f00e9000e013800f029605540ab8411009e000c05d80690a3207f407e8181020a07a2034c40f0e3e28f425c8ab904b602c40a0400f804e104420483e7009e01fc207845b16a601a42d0838b001e17a425d40698cea192431085d10ce601e404a402788b6009c03f804f16a601a42cb806b0b2a0c5c32f406b804e01fc0278b53081e12fc09680a880d32ae416787af02c50106517828a804f009c0a9808c804f0fe40348003017601fc020835706a228dc0138942808307dc0fe804115b501a603f804f08b62d4c207806b15721ebc037806880d7013c108807f08b62d4c05d81c9081e12fc2f189ad00d60e3c38f890512ee12442cf85390342056c0a984f080d7103c22d807f009e2d4c2f189a9135a26541ce865e809f01ac00180bb08c2013c27484dd07f202f40428acf049a06e40ae871f05110216027800308c20f24238807f081e148c53a85e312fd013e230808508b6013a05ec4b90ced0216035800301762b440dc83d5059e1832027c085059e000c230806b017601fc20784bf025a18340dd85e503fa2b6c1e4804e810b01ac1ea800308c201fc207822714ea0f242f2897e80d701ac1aa846109a21044204807f081e12fc09685e30792268c18e8225040617a41c5808480d710241bb85af0649000e22d806b05a2000c03f840f079213442f2826a811b0b44036c3c909a20cea035c00300fe103c22d801300d5000e046806d000601fc2078013017e02f426e84cf02be0f2406682470216179408740cd8f5e171c1248a350a3102fe03f808d0026000c20784bf025a102420885e9071617941e48084817b023400980bd124229741e48438817b01fc04680130792000c20784bf025a0c7c054c5e512ee26b445a83ef1329023622f850101b101b623083c900d9013e0278085135a241445a8165003a0a044bb406d81760a6c001807f081e12fc09680ed0bca265404289ad116a0fbc2f940698bc611ba001c0bb00fe01a403682cf029204fc02b808d031e015c046821b053607e408a83c90ac6000c33e408d80662b6a036c07f0436103c046845b00d71794112861e80d301fc10d8181019e01a4280847f079211b405e40698302086c03f80cf02e601ac034806d015210245a9833a80d701fc0c0821b019e01aa05ec069037902ee05d811103b902ee230861e813b0a5c0f98292810b241445a80cd135901fe03f87970e36065c03f80bd013602840428409064e11840354085832e01fc05e809b04fe02ec025879701ee0d0c0738b150f32054203fc07f013a03ac17d807f01660c2203fc19704de02fc024807f010a03c45618061081e03bc2418411079503be0cb826f017e01fc51d80d500c2056408083ad0cbd03ae0cb80a104de02fc092814302b20124050807f010a065c51d80f101aa03ac0778a5c824b0124050807f010a065c0308ac301e2120c075840914b903b6282845d01b30f24117405d81b201742c6857f066e180206cc05d0aca163430085e7068217042ce80ed0606153c30180d90a6a1caa076c3a3072e03b409c857681b3144409280d90aed0176301816f043205a40b081710b661674300827b0a5e155c02e857f14be16bc00984a704a105c62f3816f0b3a08d429481610b66022410c841f03c60684297855700ba15fc52e86f10cca0f8c12a416f82d2107c0b7846302e2297430183e3041d05c62bf86010aca05c41ce8397074617042bb869901d905c60b085b300ba1564288855b0a7215940928577066a170404986990a5203b400f8a530b3905be0b481610c06118c0b78a5f0b5e2d4a0b7c00d011e108420f828282d3180c1e481690c0205842d982350b3a14a40108a530a5e155c02e857f101a297a0b4c41f0cc90586301823307910546036811282830abc1e8409f813e06e42ed868909d205020a2c00714fd0506024804b061d006e00d8186827b006c19940a38036028a00ac01b002904d600d82568253006c0e8406d803601b208cc01b0281034e00d80d2822f006c2dc40038036000a01fc01b007d045600d82f2820f006c0c5410580360c8207ec01b05e903e600d871881ab006c06a40f7803604f2078c01b14c5016e00d805a80af006c02b40e98302175a06bc0d70575038e07e854b0aea149454f830b1529037e0e4811103b501f619c88c880a7014c3414073935625fc59589ac80b3128c189402f8a6a1534160401b803601f403980e2803701cc074801b000e00bc00d81c10352060c17084ef02ea0b9407c8619105e1ada017c1c1035207e414f401b80fa006c16c833d0e59006e01782e30542070400d844700fa06bc298850f005e075c250845708ea014600983c8805f016400d81c103ae06a40fb80df0e9a1b7c3908051047600ba02cc29101d100be02c802f0f0d03a60e081a9054e037e0e081a905ca07ec01e8a6104a1006e03e82e105ca006c06f80730dda) (ReplayFast.packedGroup 6 0x1dc030865e8083021c133840f006a023c0364035810e007c00b80148053061425c840b07f2004c207801f011e00d4150802903721832014cb530105007e00f8013079200a4029401f803e117428480d8803f010400f80510001010600f845d005d007e21b80290bca11b400f402984ee00a201ac12b0972090a014c3c902221a0a011caff0005007e3fd82a4803b142403e40098bca013a001c58f079211740088309105e000c0088309000a017c0438591043204441f88009003a2bac18c832906c606243fb84a304ea074c21380c505ce27bc4fa888703560bc432e401d802216ea001c0110612008c417808b0006007c00e802901da099a00fc0110b8a0c2200ec2df0611003e05980b515420354007401186120444024858f002e00440148035016602d40448aa101aa007402f40118612005c07a80110702004c29140118612005c13b8011013629dc0408569000e01941118461063603d41ac8346802303d41848111002e09dc1ac84a10092012c0e4801100ca0ca403380ff093a1554020805f01b600943fb83f1003e06244fd8303141d019e184801704ee044402481c7054d01962918144806b00d42c885690b0a026c194818916560fc201ac5910612163c00383cf07a20d0c3cb8111004e0e141df8071070629d418c81670149009e274849f028a009a014c05100ca2bac1848111005203d435486a5034e1524004882f006a0f441e7818101d2008c59e8383065a044a032c28700ca004c5a940658026005c184405787a2122402b83ac80c320ec43683a310c5013e2dd8000807317940004035802206ec56a4031894624c2016c393009d009601c81108017003412c40058222001456d803503ed00160148adb001600c40168005004a0e9c25980a300c2000c133854900cd018600982370a92085c09d832b02250136259804d067d007658d800f82220074054800e803b02d402480b301a62a8400b400f801e020400b400f804602441198111001e0a440118049002202440fb8147003a0f9411a846100f20aa200ec111001e0a440fb801d0092071a00ec111001e0a440118091016a02cc04f8233048e148c53a400f8222008c0078065032a024410c8277003900e605a807e803b02d402480b3015601940e4802303ee004403f80610352030c06a808d0072276413689d5136601a408d852f0a262c5c29b851f0182007407280c9031a038a01cc069023614cc2a0859106d21b84541834b04c2293c11c8038811b0cbc000400f9636044405a800f009216440fb874715060d5426681c6810b004c00b407d886e0002026c025009a1a0a03dc507045501360268075810e0f22026c025009a0264303404d804a07f2019c2db01f5006601980210032221a019c3e1123900be1e48000803f00bc3dd400193560004343881e8003010c019801f135622d400089ac806700cc007801e80670094026802d000a0cea016c3ab0065007e341802d054e007c2c7402d836a01d445a401f8dc20edc57d8a83006e009456d80a1000e0be4020811d045202dc19d400f84ee005a000c81f005226541d1801f01be00040168905034a14d42a68b0b0582003a016c0011631003e2f989a6800324e422380df132a0e8c00f876704f224140d280750a5e14dc148853b0a3e06dc0d98001005a025c072818d001e04bc098813310ce262404989a880eb24144ca85d30a6a15344d689ab12fe128c160864f134e29cc3464067842607a201fc03f013a11841e4846100ce051407a800300ea131433285eb08d2199a03ac19b09a20484205846100ce041c00380f5007e01f41e6807b076e127c09a80750cad01f62308067028a07cc013407b879a0edc24f82a907be088402f406781ea000c1f384650a460f2430f86690cce17b427c843100f6019c332840b0cbd00fe01f840b081e16441588a730e8e1f3421e83b7027a0d3c07981d880e716443e682b0807f116c01f84bf0b220ac453983d1071e17ac33489db13b2271c4ea890b08aa0ba41bf403f844e164412982b0802f0444024804b01ea001c2318003007e140c03980b90586005c095865f00fa0ff4006834880e705e402a403f800e00fc0f4808500e6044401f82a10f2e001c014858901ea118c00182d309a2133c116812902ce0cea042c03f0f2e01cc04280f508c6000c00381110092012c057808d09a212b4116408d80060b0c09580dc807f01cc04280f508c6000c088804b012202d401f808d015e0f0c0a6408d81ea118c0018111009602d401f857100e701cc08881f7011a03d423180070cca187c1b3800d000613c40ad82ab01260ed408b4073822207dc003808d012a059c332836700e502a60d68060812b044407a81b914fe00ec53a8590811b03d4003811100920232042c0f5000e0444024808503ee0f44046c08d0662071a046c1f308c502161e8800701ea118c00180af010a09cc16980290b12015413483c90c3e25541fe864903fe196a042c0f508c6000c02a80070222012402580d70972049c2688091088228ec13280db051a04041958241037901fe51d80b301a501e6091825480eb0d840be406b855a0c1a034c8bf117a0c34461400f801e148202ec45d000601a402e861f05aa0b1c006898f1656263202ec11f00d6017414880030d4a0fa40818aaf0c3e003403782bf093603d42e6861f00f2)) (q (ReplayFast.packedGroup 5 0x141e28028800b005400480150bd60034003800b03ee000c5418489007608f41aa8afb03fa203c002801307b6006a006c007002a002c08880190bd6077c00b4007802a001c00581f7002a17ac001800d043a1b5a003c011000d006600a8006802300540084017852e0a940888371003a209a009c669002e004c01088d8802f007c49740138cd20bf400980170946275401689d6802f288451280c7026e006400b402180b201a200fc0311215001e0038038803b001c0224009800e002200dc00700ad001600380048023001c12e400f8b76001e005800f0022001a007c01b001e07f200dc01b0336034200dc01b003a003c10080f50896001a00ec00f03e9006e00781cc8033003c176401186d20d9c0084017802e002c1274017801622740b588771096221c01086c7060614d4446854d14e6227c44c83750e89001e0038000802b000c07a800b002a2a0c229803c802b117413180f5021a002c22d826301ea00dc56d801509122bec406846d07d21fec00d882f00ae0eb4195841900ba067a00ac263022203d40058322800f001c1e4400f802e001e003836901ea199a003c00f000e010c0a7400f800e003c0038043003a181a003c00d002a006404080250016001c1538147000500660058003054e2a0c2d88585022200643c686e100c603d40038027022e008c0a384a1009a007c0234023950616c42c286e100c603d410c8007004e045c0a3804d05ce007c24483ad0065007e20d806b0786010200cc0630226062401f830308f62a0c24485850b62032a00ac803015608640058007154620940f28813105600040d085330a82151c12f880b047207f4011401181ea1a6a007c1e100010036017845d13fe000c1758001001a003c11c8011110e199c00589c7014e07b448e81a10a66150412f80ad047207b400681a10a66150412f8477089e19a41e2866504fa0c542c04011805e003c15b8002801f013c008800f0016007c07a803b0289003e00a801f001607dc4e3800f016a0064000800d123a07244ff81a30a6a150c07a8b1d04f200d2020c50b00b500d6333844f0531005600581fd003d003e00f800f03fa003c00a801e801f007c48e802f001e1e5c1a180f90f9a000a007c0890092003a00fc001123a044415a8830803b002c0fe401391b224bc5138a1f005a288a005c01d010e002c03a806e8017002c043861e8017021c03a8013003e0b24005830d0001007e07a810d0d05007600f8013010e2a4c1e4801c803f007c1228109002500a617b8002802700a401a8013079200e201ac01f010a0052014c267006a010402583c70051012e1338087006a103c04780550792) (ReplayFast.packedGroup 2 0x2800d0012001c001801500160004007824514e9002e00380150016003c000400b800e000c0058aad15d60b3424483c101c2197a006c607001600aa004c0050012002c03d82a703f20aca004c3c50006002c291807b0571001e00a83d68007001c0058073001629d41808002800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17017 : (runProg 6 (evenMask 217) (s17017,get4 s17017 0) p17017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h88 h90 h96 h100 h102 h104 h108 h114 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u118 (R u114 (R u113 Z2568 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2572 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2573 113) 114) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4377 u26 26) u32 32) u90 90) u96 96)
  have u33 := (R (R (R (R Z4379 u26 26) u32 32) u90 90) u96 96)
  have u12 := (R (R (R (R (R Z4968 u26 26) u32 32) u76 76) u90 90) u96 96)
  have u36 := (R (R (R (R (R Z5532 u26 26) u32 32) u90 90) u96 96) u100 100)
  have good : Claims4 f s17017 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6755 u82 82),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1037,(R (R (R Z7753 u98 98) u104 104) u122 122),Z1037,Z1037⟩,Z2377,(R (R Z5197 u32 32) u96 96)⟩,⟨⟨Z276,(R Z6991 u122 122),Z276,Z276⟩,Z1371,(R u49 Z2914 49),(R (R Z5655 u32 32) u96 96)⟩,⟨⟨(R u79 Z551 79),(R (R Z7204 u82 82) u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u36 Z1819 36),(R u127 Z3292 127),(R Z6131 u98 98)⟩,⟨⟨(R u79 Z751 79),(R Z7508 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2109 u33 33),Z3760,(R Z6446 u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6803 u88 88) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1081,(R (R Z7822 u104 104) u122 122),Z1081,Z1081⟩,(R u63 (R u15 Z2417 15) 63),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R u79 Z335 79),(R Z7024 u116 116),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R (R Z1443 u76 76) u90 90) u96 96),Z3071,(R (R Z5751 u32 32) u96 96)⟩,⟨⟨(R u79 Z648 79),(R (R Z7253 u82 82) u98 98),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1891,Z3432,(R Z6186 u82 82)⟩,⟨⟨(R (R (R Z886 u17 17) u26 26) u50 50),(R (R Z7536 u88 88) u116 116),(R (R (R Z886 u17 17) u26 26) u50 50),(R (R (R Z886 u17 17) u26 26) u50 50)⟩,Z2155,Z3854,(R Z6539 u98 98)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6903 u82 82) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1171,(R u49 Z2514 49),(R (R Z5419 u26 26) u90 90)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z7112,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,Z1499,Z3190,(R Z5991 u98 98)⟩,⟨⟨Z704,(R (R Z7355 u98 98) u104 104),Z704,Z704⟩,(R u38 Z1942 38),Z3546,Z6270⟩,⟨⟨(R Z964 u81 81),Z7639,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u108 Z2269 108),Z4781,(R Z6575 u104 104)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6948 u88 88),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1205,(R u118 (R u114 Z2797 114) 118),(R (R (R (R Z5536 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u12 Z460 12),(R Z7162 u122 122),(R u12 Z460 12),(R u12 Z460 12)⟩,(R u127 (R u79 Z1595 79) 127),(R u127 Z3252 127),Z6058⟩,⟨⟨Z721,(R Z7437 u104 104),Z721,Z721⟩,(R u36 Z2036 36),Z3680,(R (R Z6363 u88 88) u98 98)⟩,⟨⟨Z982,(R (R Z7690 u98 98) u104 104),Z982,Z982⟩,Z2344,(R (R Z4858 u32 32) u96 96),(R (R Z6643 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1052,(R (R Z7765 u98 98) u122 122),Z1052,Z1052⟩,Z2384,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z287,(R Z6997 u98 98),Z287,Z287⟩,Z1389,(R u49 Z2932 49),(R (R Z5729 u32 32) u96 96)⟩,⟨⟨(R Z562 u76 76),(R (R Z7228 u82 82) u98 98),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u36 Z1825 36),(R u127 Z3298 127),Z6140⟩,⟨⟨(R u79 Z757 79),(R (R Z7515 u88 88) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2131 u97 97),Z3765,Z6470⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6829 u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1088,(R Z7839 u122 122),Z1088,Z1088⟩,(R u127 (R u79 Z2443 79) 127),(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R u79 Z346 79),(R Z7049 u82 82),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1452,(R u108 Z3107 108),Z5863⟩,⟨⟨(R u79 Z659 79),(R (R Z7262 u82 82) u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R (R Z1920 u97 97) u102 102) u117 117),Z3452,(R (R Z6196 u82 82) u98 98)⟩,⟨⟨Z917,(R (R Z7548 u88 88) u104 104),Z917,Z917⟩,Z2169,Z3866,(R (R Z6544 u98 98) u104 104)⟩⟩,⟨⟨⟨Z173,(R Z6909 u82 82),Z173,Z173⟩,(R Z1180 u88 88),(R u49 Z2610 49),(R (R Z5457 u32 32) u96 96)⟩,⟨⟨(R u1 Z426 1),(R Z7121 u104 104),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1510,(R u118 Z3211 118),Z6000⟩,⟨⟨Z709,(R Z7367 u116 116),Z709,Z709⟩,Z2002,Z3572,(R Z6292 u122 122)⟩,⟨⟨Z970,(R Z7646 u98 98),Z970,Z970⟩,(R u108 (R Z2289 u100 100) 108),(R (R Z4802 u32 32) u96 96),(R Z6591 u116 116)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6955 u88 88),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1248,(R u63 Z2815 63),(R (R (R (R Z5540 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨Z503,(R (R Z7174 u82 82) u88 88),Z503,Z503⟩,(R u38 (R u36 Z1725 36) 38),(R u127 Z3257 127),(R Z6075 u104 104)⟩,⟨⟨(R u15 Z728 15),(R (R Z7446 u98 98) u104 104),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u38 (R u36 Z2042 36) 38),Z3697,(R (R Z6374 u88 88) u104 104)⟩,⟨⟨Z986,(R (R Z7715 u104 104) u116 116),Z986,Z986⟩,Z2349,(R (R Z5074 u26 26) u90 90),(R Z6691 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6784,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1071 u81 81) u117 117),(R (R Z7779 u104 104) u116 116),(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,Z2393,(R (R Z5265 u32 32) u96 96)⟩,⟨⟨(R Z298 u102 102),(R Z7006 u116 116),(R Z298 u102 102),(R Z298 u102 102)⟩,Z1394,(R (R Z2990 u26 26) u50 50),(R (R Z5735 u32 32) u96 96)⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R Z7240 u82 82),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,(R u36 Z1834 36),Z3324,Z6154⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z7522 u88 88) u98 98),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,Z2141,Z3828,(R Z6494 u98 98)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z6841 u98 98) u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u118 Z1111 118),(R Z2475 u44 44),(R (R Z5367 u32 32) u96 96)⟩,⟨⟨Z377,(R Z7084 u88 88),Z377,Z377⟩,Z1482,(R u63 Z3127 63),Z5960⟩,⟨⟨Z677,(R (R (R Z7277 u82 82) u104 104) u122 122),Z677,Z677⟩,(R u38 Z1926 38),Z3489,(R Z6210 u82 82)⟩,⟨⟨(R Z938 u17 17),(R (R Z7563 u88 88) u122 122),(R Z938 u17 17),(R Z938 u17 17)⟩,(R Z2214 u44 44),Z3878,(R Z6555 u98 98)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z6925 u104 104),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1188,Z2665,(R (R Z5463 u32 32) u96 96)⟩,⟨⟨(R u65 Z441 65),(R Z7133 u98 98),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1546,(R u118 Z3223 118),(R Z6019 u116 116)⟩,⟨⟨Z713,(R Z7387 u122 122),Z713,Z713⟩,(R Z2024 u104 104),Z3620,(R Z6310 u98 98)⟩,⟨⟨Z974,(R Z7657 u116 116),Z974,Z974⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z4819 u26 26) u90 90),(R Z6604 u104 104)⟩⟩,⟨⟨⟨Z244,Z6971,Z244,Z244⟩,(R (R Z1282 u81 81) u90 90),(R u127 Z2852 127),(R (R Z5563 u26 26) u90 90)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z7185 u82 82) u116 116),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,(R u36 Z1772 36),(R u127 Z3263 127),(R Z6098 u122 122)⟩,⟨⟨(R u79 Z743 79),(R Z7470 u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u36 Z2047 36),Z3719,(R (R Z6398 u88 88) u122 122)⟩,⟨⟨Z990,(R (R Z7738 u98 98) u116 116),Z990,Z990⟩,Z2361,(R (R Z5111 u26 26) u90 90),(R Z6721 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6795 u88 88),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z7800 u104 104) u116 116),Z1076,Z1076⟩,(R Z2398 u102 102),(R (R Z5313 u26 26) u90 90)⟩,⟨⟨(R u15 Z320 15),(R Z7016 u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1416 u26 26) u32 32),(R u63 Z3037 63),(R (R Z5746 u32 32) u96 96)⟩,⟨⟨(R u15 Z634 15),(R (R Z7248 u82 82) u98 98),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R u36 Z1844 36) u44 44),Z3395,(R Z6172 u82 82)⟩,⟨⟨(R u79 Z788 79),(R (R Z7527 u88 88) u98 98),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2145,Z3842,(R Z6534 u98 98)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6866 u104 104) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R Z2479 u44 44),(R (R Z5371 u32 32) u96 96)⟩,⟨⟨(R Z401 u104 104),(R Z7091 u88 88),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1494,(R u127 Z3154 127),Z5968⟩,⟨⟨Z690,(R (R Z7313 u88 88) u104 104),Z690,Z690⟩,(R u38 Z1933 38),Z3496,Z6242⟩,⟨⟨Z948,(R Z7598 u104 104),Z948,Z948⟩,(R u108 Z2224 108),(R (R Z4754 u26 26) u90 90),(R (R Z6560 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6936 u98 98),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1195,(R u49 Z2719 49),(R (R (R (R Z5521 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u65 Z450 65),(R (R Z7155 u104 104) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1550 u96 96),(R u127 Z3248 127),Z6042⟩,⟨⟨Z717,(R (R Z7404 u88 88) u104 104),Z717,Z717⟩,(R u38 (R u36 Z2031 36) 38),Z3666,(R Z6350 u88 88)⟩,⟨⟨Z978,(R (R Z7670 u104 104) u116 116),Z978,Z978⟩,Z2327,(R (R Z4853 u32 32) u96 96),(R Z6620 u116 116)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z6979 u116 116),(R u38 Z263 38),(R u38 Z263 38)⟩,Z1341,Z2878,(R (R Z5600 u32 32) u96 96)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z7192 u82 82) u98 98),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R (R Z1813 u97 97) u100 100),(R u63 Z3269 63),(R Z6114 u88 88)⟩,⟨⟨(R u79 Z747 79),(R Z7501 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2084,Z3735,Z6416⟩,⟨⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z7745 u98 98) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,(R u38 Z2365 38),(R (R Z5145 u32 32) u96 96),(R Z6748 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z6757 u82 82) u104 104),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1038,(R Z7755 u98 98),Z1038,Z1038⟩,Z2378,(R (R Z5211 u32 32) u96 96)⟩,⟨⟨Z281,(R Z6992 u98 98),Z281,Z281⟩,Z1375,(R u49 Z2917 49),(R (R Z5659 u32 32) u96 96)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z7205 u82 82) u88 88) u98 98),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u36 Z1821 36),(R u127 Z3293 127),(R Z6132 u98 98)⟩,⟨⟨(R u79 Z752 79),(R (R Z7509 u88 88) u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,Z2110,Z3761,Z6450⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6819 u98 98),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z7827 u104 104) u116 116),Z1082,Z1082⟩,(R u63 (R u15 Z2420 15) 63),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨(R u79 Z340 79),(R Z7031 u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1445 u76 76) u96 96),Z3086,(R (R Z5752 u32 32) u96 96)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1897 u33 33),Z3434,(R Z6190 u82 82)⟩,⟨⟨(R (R Z887 u17 17) u50 50),(R (R Z7539 u88 88) u104 104),(R (R Z887 u17 17) u50 50),(R (R Z887 u17 17) u50 50)⟩,Z2156,Z3858,(R Z6540 u98 98)⟩⟩,⟨⟨⟨Z141,(R Z6905 u82 82),Z141,Z141⟩,(R Z1176 u88 88),(R u49 Z2515 49),(R (R (R (R Z5420 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨Z406,(R Z7115 u116 116),Z406,Z406⟩,Z1500,Z3196,(R Z5992 u98 98)⟩,⟨⟨Z705,(R Z7356 u98 98),Z705,Z705⟩,(R (R u38 Z1950 38) u54 54),Z3547,Z6272⟩,⟨⟨(R (R Z966 u81 81) u115 115),(R Z7643 u98 98),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,(R u108 Z2271 108),(R (R Z4785 u26 26) u90 90),(R Z6576 u104 104)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6949 u88 88) u98 98),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1207 u32 32),(R u118 (R (R Z2803 u102 102) u117 117) 118),(R (R (R (R Z5537 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u12 Z472 12),(R Z7167 u116 116),(R u12 Z472 12),(R u12 Z472 12)⟩,(R u127 (R u79 Z1598 79) 127),(R u127 Z3253 127),(R Z6062 u98 98)⟩,⟨⟨Z722,(R Z7441 u116 116),Z722,Z722⟩,(R u36 Z2037 36),Z3683,(R Z6368 u88 88)⟩,⟨⟨Z983,(R (R Z7694 u98 98) u116 116),Z983,Z983⟩,Z2345,Z4879,(R (R Z6644 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6772 u104 104),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1057,(R (R (R Z7767 u98 98) u116 116) u122 122),Z1057,Z1057⟩,Z2386,(R (R Z5260 u32 32) u96 96)⟩,⟨⟨(R Z295 u102 102),(R (R Z6998 u98 98) u116 116),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1390,Z2966,(R (R Z5730 u32 32) u96 96)⟩,⟨⟨(R (R u12 Z587 12) u44 44),(R (R Z7231 u82 82) u104 104),(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,(R u36 Z1828 36),(R Z3316 u96 96),(R Z6142 u104 104)⟩,⟨⟨Z758,(R Z7518 u88 88),Z758,Z758⟩,(R (R Z2134 u97 97) u121 121),Z3794,Z6478⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6832 u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1090,(R (R Z7841 u116 116) u122 122),Z1090,Z1090⟩,(R u127 (R u79 Z2446 79) 127),(R (R Z5341 u32 32) u96 96)⟩,⟨⟨Z353,(R Z7058 u98 98),Z353,Z353⟩,Z1478,(R u108 Z3116 108),(R Z5915 u98 98)⟩,⟨⟨(R u79 Z660 79),(R (R Z7265 u82 82) u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R (R Z1922 u97 97) u102 102) u117 117),Z3458,(R Z6200 u82 82)⟩,⟨⟨Z922,(R (R (R Z7549 u88 88) u104 104) u116 116),Z922,Z922⟩,(R u108 Z2175 108),Z3868,(R Z6547 u98 98)⟩⟩,⟨⟨⟨Z179,(R (R Z6910 u82 82) u104 104),Z179,Z179⟩,Z1183,(R u36 Z2655 36),(R (R Z5460 u32 32) u96 96)⟩,⟨⟨(R u65 Z434 65),(R Z7125 u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1520,(R u118 Z3212 118),(R Z6004 u104 104)⟩,⟨⟨Z710,(R Z7370 u104 104),Z710,Z710⟩,Z2015,Z3578,(R Z6294 u88 88)⟩,⟨⟨Z971,(R (R Z7649 u98 98) u116 116),Z971,Z971⟩,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z4813 u26 26) u90 90),(R Z6598 u122 122)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z6956 u88 88) u116 116),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1259 u17 17) u26 26),(R u63 Z2826 63),(R (R (R (R Z5541 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z7176 u82 82),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,Z1765,(R u127 Z3259 127),Z6088⟩,⟨⟨(R u15 Z735 15),(R (R Z7450 u98 98) u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u38 (R u36 Z2043 36) 38),Z3703,(R (R Z6375 u88 88) u104 104)⟩,⟨⟨Z987,(R (R Z7717 u104 104) u122 122),Z987,Z987⟩,Z2358,(R (R Z5077 u32 32) u96 96),(R Z6698 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6786 u104 104),Z35,Z35⟩,⟨(R (R Z1072 u81 81) u117 117),(R (R Z7781 u104 104) u122 122),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,(R Z2395 u102 102),(R (R Z5266 u32 32) u96 96)⟩,⟨⟨(R Z299 u102 102),(R Z7009 u104 104),(R Z299 u102 102),(R Z299 u102 102)⟩,(R u12 Z1402 12),(R (R Z2991 u26 26) u50 50),(R (R Z5737 u32 32) u96 96)⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R Z7241 u82 82) u104 104),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,(R u36 Z1837 36),Z3325,(R Z6158 u116 116)⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z7523 u88 88) u98 98),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,Z2142,Z3829,(R Z6507 u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6845 u98 98) u116 116),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u118 Z1112 118),(R Z2476 u44 44),(R (R Z5368 u32 32) u96 96)⟩,⟨⟨Z380,(R (R Z7085 u88 88) u98 98),Z380,Z380⟩,Z1490,(R u63 Z3128 63),(R Z5962 u82 82)⟩,⟨⟨Z678,(R Z7279 u82 82),Z678,Z678⟩,(R u38 Z1928 38),Z3491,(R Z6218 u82 82)⟩,⟨⟨(R Z939 u17 17),(R Z7571 u104 104),(R Z939 u17 17),(R Z939 u17 17)⟩,(R u108 Z2217 108),Z3879,(R Z6556 u98 98)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z6932 u88 88),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1189,(R u36 Z2666 36),(R (R (R (R Z5510 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u65 Z446 65),(R (R Z7134 u98 98) u116 116),(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1547 u90 90) u96 96),(R Z3226 u122 122),(R Z6028 u122 122)⟩,⟨⟨Z714,(R Z7399 u88 88),Z714,Z714⟩,(R Z2025 u104 104),Z3654,(R Z6323 u104 104)⟩,⟨⟨Z975,(R Z7660 u104 104),Z975,Z975⟩,Z2295,(R (R Z4823 u26 26) u90 90),Z6616⟩⟩,⟨⟨⟨Z247,(R Z6972 u98 98),Z247,Z247⟩,(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z2855 u115 115) u117 117),(R (R Z5568 u26 26) u90 90)⟩,⟨⟨(R Z510 u90 90),(R (R Z7188 u82 82) u88 88),(R Z510 u90 90),(R Z510 u90 90)⟩,(R u36 Z1773 36),Z3264,(R Z6102 u82 82)⟩,⟨⟨(R u79 Z744 79),(R (R Z7471 u104 104) u116 116),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u36 Z2048 36),Z3721,Z6406⟩,⟨⟨Z1004,(R (R Z7740 u98 98) u122 122),Z1004,Z1004⟩,(R u38 Z2362 38),(R (R Z5116 u32 32) u96 96),Z6722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6796 u88 88) u98 98),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R Z7805 u116 116),Z1077,Z1077⟩,(R Z2400 u102 102),(R (R Z5316 u32 32) u96 96)⟩,⟨⟨(R u79 Z328 79),(R Z7018 u104 104),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1429,(R u127 Z3050 127),(R (R Z5747 u32 32) u96 96)⟩,⟨⟨(R u79 Z645 79),(R (R Z7249 u82 82) u98 98),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1871,Z3412,(R Z6174 u82 82)⟩,⟨⟨(R u79 Z793 79),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2146,Z3847,(R Z6535 u98 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6887 u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1130,(R u108 Z2492 108),(R (R Z5372 u32 32) u96 96)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z7094 u88 88) u122 122),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1495,(R u127 Z3166 127),(R Z5974 u88 88)⟩,⟨⟨Z695,(R (R Z7317 u88 88) u116 116),Z695,Z695⟩,(R u38 Z1935 38),Z3498,Z6244⟩,⟨⟨Z949,(R (R Z7615 u104 104) u116 116),Z949,Z949⟩,(R u108 Z2225 108),(R (R Z4757 u32 32) u96 96),(R (R Z6566 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6939 u104 104),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1198,(R u118 (R u114 Z2790 114) 118),(R (R Z5525 u26 26) u90 90)⟩,⟨⟨(R u65 Z452 65),(R (R Z7157 u104 104) u122 122),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1552 u90 90) u96 96),(R u127 Z3249 127),(R Z6046 u88 88)⟩,⟨⟨Z718,(R (R Z7408 u88 88) u116 116),Z718,Z718⟩,(R u38 Z2032 38),Z3670,(R Z6354 u88 88)⟩,⟨⟨Z979,(R (R Z7672 u104 104) u122 122),Z979,Z979⟩,Z2329,(R (R Z4855 u32 32) u96 96),(R Z6631 u104 104)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z6982 u98 98),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1343,(R Z2880 u54 54),(R (R Z5605 u32 32) u96 96)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z7195 u82 82) u104 104),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R (R (R Z1814 u97 97) u100 100) u115 115),(R u63 Z3270 63),Z6118⟩,⟨⟨(R u79 Z748 79),(R (R Z7502 u88 88) u98 98),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2104 u33 33),Z3756,(R Z6422 u104 104)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R (R Z7748 u98 98) u104 104),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,(R u38 Z2366 38),(R (R Z5147 u32 32) u96 96),(R (R Z6750 u82 82) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6761 u82 82) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u17 17),(R (R Z7756 u98 98) u116 116),(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2380,(R (R Z5222 u26 26) u90 90)⟩,⟨⟨Z284,(R Z6993 u98 98),Z284,Z284⟩,Z1376,(R u49 Z2920 49),(R (R Z5660 u32 32) u96 96)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u36 Z1822 36),(R u127 Z3295 127),Z6134⟩,⟨⟨(R u79 Z754 79),(R (R Z7512 u88 88) u98 98),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2113,Z3762,(R Z6454 u98 98)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6822 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1084,(R (R Z7829 u104 104) u122 122),Z1084,Z1084⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R u79 Z341 79),(R (R Z7043 u82 82) u98 98),(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z3096 u44 44),Z5844⟩,⟨⟨(R u79 Z657 79),(R (R (R Z7256 u82 82) u98 98) u122 122),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R (R Z1918 u97 97) u102 102) u117 117),Z3437,(R (R Z6194 u82 82) u98 98)⟩,⟨⟨(R (R (R Z888 u17 17) u26 26) u50 50),(R Z7542 u88 88),(R (R (R Z888 u17 17) u26 26) u50 50),(R (R (R Z888 u17 17) u26 26) u50 50)⟩,(R u108 Z2163 108),Z3860,(R (R Z6542 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z6906 u82 82),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R Z1177 u88 88),(R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50),(R (R Z5424 u26 26) u90 90)⟩,⟨⟨(R u1 Z414 1),(R Z7117 u122 122),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1508,(R Z3201 u54 54),Z5994⟩,⟨⟨Z706,(R (R Z7359 u98 98) u116 116),Z706,Z706⟩,Z1977,Z3553,(R Z6282 u116 116)⟩,⟨⟨(R (R Z967 u81 81) u115 115),(R Z7644 u98 98),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,(R u108 Z2274 108),(R (R Z4788 u32 32) u96 96),Z6580⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6951 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1208 u32 32),Z2806,(R (R (R (R Z5538 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R Z484 u26 26),(R Z7169 u122 122),(R Z484 u26 26),(R Z484 u26 26)⟩,(R u127 (R u79 Z1599 79) 127),(R u127 Z3254 127),(R Z6063 u98 98)⟩,⟨⟨Z723,(R Z7443 u122 122),Z723,Z723⟩,Z2038,Z3684,(R Z6370 u88 88)⟩,⟨⟨Z984,(R Z7698 u104 104),Z984,Z984⟩,Z2347,Z4898,(R (R Z6651 u104 104) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6776 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,(R Z7769 u104 104),Z1063,Z1063⟩,Z2387,(R (R Z5261 u32 32) u96 96)⟩,⟨⟨(R Z296 u102 102),(R Z7002 u104 104),(R Z296 u102 102),(R Z296 u102 102)⟩,Z1392,Z2977,(R (R Z5731 u32 32) u96 96)⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R (R Z7235 u82 82) u116 116),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,(R u36 Z1830 36),Z3317,(R Z6143 u104 104)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z7519 u88 88) u116 116),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,(R (R Z2135 u97 97) u121 121),Z3823,(R Z6482 u116 116)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6836 u116 116),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1093,(R u127 (R u79 Z2447 79) 127),(R (R Z5365 u32 32) u96 96)⟩,⟨⟨Z365,Z7062,Z365,Z365⟩,Z1480,(R (R Z3119 u116 116) u122 122),(R Z5943 u116 116)⟩,⟨⟨Z671,(R (R Z7274 u82 82) u104 104),Z671,Z671⟩,(R (R Z1923 u97 97) u117 117),Z3460,(R (R Z6206 u82 82) u104 104)⟩,⟨⟨Z934,(R (R (R Z7551 u88 88) u104 104) u122 122),Z934,Z934⟩,(R (R Z2187 u98 98) u122 122),Z3874,(R Z6548 u98 98)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z6914 u82 82) u116 116),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1185,(R u36 Z2657 36),(R (R Z5461 u32 32) u96 96)⟩,⟨⟨(R u65 Z437 65),(R (R Z7130 u98 98) u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1534,(R u118 Z3217 118),Z6008⟩,⟨⟨Z711,(R Z7379 u104 104),Z711,Z711⟩,Z2016,Z3585,Z6302⟩,⟨⟨Z972,(R (R Z7651 u98 98) u122 122),Z972,Z972⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R (R (R Z4815 u26 26) u32 32) u90 90) u96 96),(R Z6600 u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z6958 u88 88) u122 122),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1260 u17 17) u26 26),(R u127 Z2840 127),(R (R Z5559 u26 26) u90 90)⟩,⟨⟨(R Z507 u76 76),(R (R Z7178 u82 82) u98 98),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u36 Z1770 36),(R u127 Z3260 127),(R Z6090 u116 116)⟩,⟨⟨(R u15 Z741 15),(R Z7454 u104 104),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u38 Z2044 38),Z3704,(R Z6386 u88 88)⟩,⟨⟨Z988,(R Z7733 u98 98),Z988,Z988⟩,(R u38 Z2359 38),(R (R (R (R Z5104 u26 26) u32 32) u90 90) u96 96),(R (R Z6706 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6790 u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1074 u81 81) u117 117),(R (R Z7795 u116 116) u122 122),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,(R Z2396 u102 102),(R (R Z5267 u32 32) u96 96)⟩,⟨⟨(R u15 Z308 15),Z7012,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u12 Z1404 12),(R u63 Z3024 63),(R (R Z5741 u32 32) u96 96)⟩,⟨⟨(R u15 Z620 15),(R (R Z7245 u82 82) u116 116),(R u15 Z620 15),(R u15 Z620 15)⟩,(R (R u36 Z1840 36) u44 44),Z3335,(R Z6166 u122 122)⟩,⟨⟨(R u15 Z767 15),(R (R (R Z7524 u88 88) u98 98) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2143,Z3830,Z6518⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6849 u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u118 Z1122 118),(R Z2477 u44 44),(R (R Z5369 u32 32) u96 96)⟩,⟨⟨Z390,(R (R Z7088 u88 88) u104 104),Z390,Z390⟩,Z1491,(R u63 Z3140 63),(R Z5964 u82 82)⟩,⟨⟨Z688,(R (R (R Z7291 u82 82) u116 116) u122 122),Z688,Z688⟩,(R u38 Z1929 38),Z3493,(R (R Z6222 u82 82) u116 116)⟩,⟨⟨(R Z940 u17 17),(R Z7589 u98 98),(R Z940 u17 17),(R Z940 u17 17)⟩,(R u108 Z2218 108),Z3880,(R (R Z6558 u98 98) u116 116)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z6934,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1192,(R u36 Z2667 36),(R (R Z5514 u26 26) u90 90)⟩,⟨⟨(R u65 Z447 65),(R (R Z7136 u98 98) u122 122),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1548 u90 90) u96 96),(R u63 Z3241 63),Z6030⟩,⟨⟨Z715,(R Z7400 u88 88),Z715,Z715⟩,(R Z2027 u104 104),Z3656,(R Z6338 u116 116)⟩,⟨⟨Z976,(R Z7667 u104 104),Z976,Z976⟩,Z2318,(R (R Z4827 u32 32) u96 96),(R Z6618 u116 116)⟩⟩,⟨⟨⟨(R u38 Z256 38),Z6974,(R u38 Z256 38),(R u38 Z256 38)⟩,(R (R (R Z1285 u81 81) u90 90) u121 121),Z2859,(R (R Z5569 u26 26) u90 90)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z7190 u82 82),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,(R u36 Z1774 36),(R u63 Z3265 63),Z6106⟩,⟨⟨(R u79 Z745 79),(R Z7490 u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u36 Z2049 36),Z3722,(R Z6410 u98 98)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R (R Z7741 u98 98) u104 104),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R u38 Z2363 38),(R (R Z5140 u32 32) u96 96),(R Z6724 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z6797 u88 88),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1078,(R Z7819 u104 104),Z1078,Z1078⟩,Z2401,(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R u79 Z331 79),(R (R Z7019 u104 104) u116 116),(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R (R Z1441 u76 76) u90 90) u96 96),(R u127 Z3051 127),(R (R Z5749 u32 32) u96 96)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z7250 u82 82) u98 98) u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u38 Z1873 38),Z3417,(R (R Z6178 u82 82) u88 88)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z7530 u88 88) u98 98) u122 122),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2153,Z3848,(R Z6536 u98 98)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6891 u98 98),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1167,(R u108 Z2493 108),Z5408⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z7108 u98 98),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1496,(R (R Z3175 u117 117) u121 121),(R Z5976 u88 88)⟩,⟨⟨Z702,(R Z7340 u116 116),Z702,Z702⟩,(R u38 Z1937 38),Z3517,Z6246⟩,⟨⟨Z951,(R Z7633 u98 98),Z951,Z951⟩,Z2229,(R (R Z4770 u26 26) u90 90),(R (R Z6567 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6943 u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1201,(R u118 (R u114 Z2792 114) 118),(R (R (R (R Z5534 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨Z455,Z7159,Z455,Z455⟩,(R u63 (R u15 Z1572 15) 63),(R u127 Z3250 127),Z6050⟩,⟨⟨Z719,(R Z7434 u98 98),Z719,Z719⟩,(R u38 Z2033 38),Z3672,(R Z6358 u88 88)⟩,⟨⟨Z980,(R Z7677 u122 122),Z980,Z980⟩,Z2330,(R (R Z4856 u32 32) u96 96),(R Z6639 u104 104)⟩⟩,⟨⟨⟨Z268,(R Z6985 u104 104),Z268,Z268⟩,Z1366,(R Z2883 u54 54),(R (R Z5606 u32 32) u96 96)⟩,⟨⟨(R u15 Z531 15),(R (R Z7199 u82 82) u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R (R Z1815 u97 97) u100 100) u115 115),(R u63 Z3272 63),Z6126⟩,⟨⟨(R u79 Z749 79),(R Z7504 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,(R Z2107 u33 33),Z3758,Z6426⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z7750 u98 98) u104 104),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,(R u38 Z2368 38),Z5174,(R Z6752 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6765 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,(R (R Z7758 u98 98) u122 122),Z1051,Z1051⟩,Z2381,(R (R (R (R Z5224 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨Z285,(R (R Z6994 u98 98) u104 104),Z285,Z285⟩,Z1381,(R u49 Z2921 49),(R (R Z5728 u32 32) u96 96)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z7212 u82 82) u88 88) u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u36 Z1824 36),(R u127 Z3296 127),Z6138⟩,⟨⟨(R u79 Z755 79),(R Z7514 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R Z2130 u97 97) u121 121),Z3763,Z6458⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6826 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1087,(R (R (R Z7831 u104 104) u116 116) u122 122),Z1087,Z1087⟩,(R u127 (R u79 Z2437 79) 127),(R (R Z5336 u26 26) u90 90)⟩,⟨⟨(R u79 Z343 79),(R Z7047 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1447,(R Z3097 u44 44),Z5849⟩,⟨⟨(R u79 Z658 79),(R (R Z7258 u82 82) u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z1919 u97 97) u102 102),Z3439,(R (R Z6195 u82 82) u98 98)⟩,⟨⟨(R (R (R Z889 u17 17) u26 26) u50 50),(R (R Z7546 u88 88) u104 104),(R (R (R Z889 u17 17) u26 26) u50 50),(R (R (R Z889 u17 17) u26 26) u50 50)⟩,(R u108 Z2166 108),Z3861,(R (R Z6543 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z6907 u82 82) u98 98),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R Z1179 u88 88),(R u49 Z2598 49),(R (R Z5456 u32 32) u96 96)⟩,⟨⟨(R u1 Z415 1),(R Z7118 u98 98),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1509,(R Z3203 u54 54),Z5996⟩,⟨⟨Z708,(R (R Z7361 u98 98) u122 122),Z708,Z708⟩,Z2001,Z3561,(R Z6290 u122 122)⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R (R Z7645 u98 98) u104 104),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,(R u108 Z2280 108),Z4791,(R Z6590 u116 116)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6952 u88 88) u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1247,(R u63 Z2814 63),(R (R (R (R Z5539 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨Z492,(R (R Z7171 u116 116) u122 122),Z492,Z492⟩,(R u38 (R u36 Z1723 36) 38),(R u127 Z3256 127),(R Z6064 u98 98)⟩,⟨⟨(R u15 Z727 15),(R Z7444 u98 98),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u38 (R u36 Z2041 36) 38),Z3686,(R (R Z6373 u88 88) u104 104)⟩,⟨⟨Z985,(R Z7702 u116 116),Z985,Z985⟩,Z2348,(R (R Z5062 u32 32) u96 96),(R Z6690 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6783 u98 98),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1070 u81 81),(R Z7776 u104 104),(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2390,(R (R Z5264 u32 32) u96 96)⟩,⟨⟨(R Z297 u102 102),Z7005,(R Z297 u102 102),(R Z297 u102 102)⟩,Z1393,(R (R Z2989 u26 26) u50 50),(R (R Z5734 u32 32) u96 96)⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z7238 u82 82) u98 98),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,(R u36 Z1831 36),Z3320,Z6146⟩,⟨⟨(R u15 Z762 15),(R (R Z7521 u88 88) u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2136,Z3827,(R Z6490 u122 122)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6839 u98 98),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1110,Z2454,(R (R Z5366 u32 32) u96 96)⟩,⟨⟨Z369,(R Z7067 u122 122),Z369,Z369⟩,Z1481,(R u63 Z3125 63),Z5956⟩,⟨⟨Z676,(R (R (R Z7275 u82 82) u104 104) u116 116),Z676,Z676⟩,(R u38 Z1925 38),Z3488,(R (R Z6207 u82 82) u104 104)⟩,⟨⟨Z935,(R (R Z7556 u88 88) u122 122),Z935,Z935⟩,Z2189,Z3875,(R Z6554 u98 98)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z6922 u98 98),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1186,(R u36 Z2664 36),(R (R Z5462 u32 32) u96 96)⟩,⟨⟨(R u65 Z440 65),(R Z7131 u98 98),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1536,(R u118 Z3218 118),(R Z6018 u116 116)⟩,⟨⟨Z712,(R (R Z7380 u104 104) u116 116),Z712,Z712⟩,Z2022,Z3613,Z6306⟩,⟨⟨Z973,(R Z7653 u104 104),Z973,Z973⟩,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z4818 u26 26) u90 90),(R Z6603 u104 104)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6961 u98 98),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,(R u127 Z2841 127),(R (R Z5561 u26 26) u90 90)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z7181 u82 82) u104 104),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,(R u36 Z1771 36),(R u127 Z3261 127),(R Z6091 u116 116)⟩,⟨⟨(R u79 Z742 79),(R Z7458 u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u38 Z2045 38),Z3706,(R (R Z6390 u88 88) u116 116)⟩,⟨⟨Z989,(R (R Z7734 u98 98) u104 104),Z989,Z989⟩,Z2360,(R (R Z5108 u26 26) u90 90),(R (R Z6707 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6794 u88 88),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1075 u81 81) u117 117),(R Z7799 u104 104),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,Z2397,Z5289⟩,⟨⟨(R u15 Z317 15),(R Z7013 u116 116),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u12 Z1414 12),(R u63 Z3025 63),(R (R Z5742 u32 32) u96 96)⟩,⟨⟨(R u15 Z621 15),(R (R Z7247 u82 82) u122 122),(R u15 Z621 15),(R u15 Z621 15)⟩,(R (R u36 Z1843 36) u44 44),Z3378,(R Z6170 u82 82)⟩,⟨⟨(R u79 Z786 79),(R (R Z7525 u88 88) u98 98),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2144,Z3831,(R Z6530 u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6853 u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1123 u82 82) u88 88),Z2478,(R (R Z5370 u32 32) u96 96)⟩,⟨⟨(R Z400 u88 88),(R Z7089 u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,Z1493,(R u127 Z3153 127),Z5966⟩,⟨⟨Z689,(R Z7297 u98 98),Z689,Z689⟩,(R u38 Z1931 38),Z3495,(R (R Z6230 u82 82) u122 122)⟩,⟨⟨(R Z941 u17 17),(R (R Z7590 u98 98) u104 104),(R Z941 u17 17),(R Z941 u17 17)⟩,(R u108 Z2223 108),Z3881,(R (R Z6559 u98 98) u116 116)⟩⟩,⟨⟨⟨Z194,Z6935,Z194,Z194⟩,Z1194,(R Z2669 u50 50),(R (R Z5518 u26 26) u90 90)⟩,⟨⟨(R u65 Z449 65),(R Z7138 u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1549 u90 90) u96 96),(R u63 Z3247 63),(R Z6034 u82 82)⟩,⟨⟨Z716,(R (R Z7401 u88 88) u98 98),Z716,Z716⟩,(R Z2028 u104 104),Z3661,(R Z6346 u122 122)⟩,⟨⟨Z977,(R Z7669 u104 104),Z977,Z977⟩,Z2326,(R (R Z4851 u32 32) u96 96),(R Z6619 u116 116)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z6975 u104 104),(R u38 Z262 38),(R u38 Z262 38)⟩,(R (R (R Z1286 u81 81) u90 90) u121 121),Z2877,(R (R Z5581 u26 26) u90 90)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z7191 u82 82),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,(R (R (R Z1812 u97 97) u100 100) u115 115),(R u63 Z3267 63),Z6110⟩,⟨⟨(R u79 Z746 79),(R (R Z7494 u88 88) u104 104),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2050,Z3724,(R Z6412 u98 98)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z7744 u98 98),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,Z2364,(R (R Z5144 u32 32) u96 96),(R Z6728 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z6799 u88 88) u104 104),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R Z7820 u104 104) u116 116),Z1079,Z1079⟩,(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z5329 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z334 79),(R (R Z7021 u104 104) u122 122),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1442 u90 90) u96 96),(R u127 Z3063 127),(R (R Z5750 u32 32) u96 96)⟩,⟨⟨(R u79 Z647 79),(R (R Z7251 u82 82) u98 98),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u38 Z1874 38),Z3418,(R Z6182 u82 82)⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z7532 u88 88) u104 104),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,Z2154,Z3849,(R Z6538 u98 98)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6902 u82 82),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1168,(R Z2504 u104 104),(R (R Z5418 u26 26) u90 90)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z7111 u104 104),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,Z1497,Z3177,(R Z5990 u98 98)⟩,⟨⟨Z703,(R Z7354 u98 98),Z703,Z703⟩,(R u38 Z1939 38),Z3545,(R Z6254 u98 98)⟩,⟨⟨Z960,(R Z7636 u104 104),Z960,Z960⟩,Z2241,(R (R Z4773 u32 32) u96 96),(R (R Z6568 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6947 u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1203 u32 32),(R u118 Z2794 118),(R (R (R (R Z5535 u26 26) u32 32) u90 90) u96 96)⟩,⟨⟨Z459,(R Z7160 u116 116),Z459,Z459⟩,(R u63 (R u15 Z1573 15) 63),(R u127 Z3251 127),Z6054⟩,⟨⟨Z720,Z7436,Z720,Z720⟩,(R u36 Z2035 36),Z3677,(R (R Z6362 u88 88) u98 98)⟩,⟨⟨Z981,(R Z7688 u98 98),Z981,Z981⟩,Z2338,(R (R Z4857 u32 32) u96 96),(R Z6640 u104 104)⟩⟩,⟨⟨⟨Z275,(R Z6989 u116 116),Z275,Z275⟩,Z1369,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z5607 u32 32) u96 96)⟩,⟨⟨(R u79 Z550 79),(R (R Z7203 u82 82) u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1817 u97 97) u115 115),(R u127 Z3291 127),(R Z6130 u98 98)⟩,⟨⟨(R u79 Z750 79),(R (R Z7505 u88 88) u104 104),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2108 u33 33),Z3759,Z6434⟩,⟨⟨Z1025,(R (R (R Z7751 u98 98) u104 104) u116 116),Z1025,Z1025⟩,Z2375,Z5177,(R (R Z6754 u82 82) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17017 ok17017)
