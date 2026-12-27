import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 7453367386077380771848) (lf 57349)) (node (lf 1335331) (lf 1597560) (lf 7969840217733447778360) (lf 1335331)) (node (lf 103916332548252) (lf 1080983764853276712) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990891) (lf 1098983322371915796) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 3424585) (lf 882786896194338836) (lf 79791760605869319544422404)) (node (lf 1053937981793255562) (lf 123154966773776) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535120437257) (lf 131949449314348) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960527) (lf 1004413778987139114) (lf 7449960527) (lf 7449960527))) (node (node (lf 5570453523) (lf 3342709) (lf 7453367401470543560740) (lf 5570453523)) (node (lf 64325255864357) (lf 981897974504865816) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 113257751363648) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880247) (lf 1004413780731969604) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 102265520603176) (lf 1098969576328790054) (lf 14698373275)) (node (lf 35737953542169) (lf 138548935098396) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 105015306608690) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 666607517010395144) (lf 909407) (lf 909407)))) (node (node (node (lf 1204363) (lf 3162411) (lf 8707836055084459556872) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 810727101253746704) (lf 8707836081472738623544) (lf 88255274414891845003001860)) (node (lf 96718788228421268288241696) (lf 900818886352863276) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958119) (lf 1004410480049553444) (lf 1958119) (lf 1958119))) (node (node (lf 1269899) (lf 3195219) (lf 7231871364596804927524) (lf 1269899)) (node (lf 11745452175) (lf 100059182333976) (lf 11745452175) (lf 11745452175)) (node (lf 1663051) (lf 138550143057966) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242064) (lf 1004411580500721714) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 1098968476817162276) (lf 10182836929063844724740)) (node (lf 134702322573461) (lf 927827290380107804) (lf 134702322573461) (lf 134702322573461)) (node (lf 1089988771729391762) (lf 117661166649416) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 1004413780866187334) (lf 16980599027) (lf 16980599027))) (node (node (lf 12684894365) (lf 117658683621420) (lf 8707691958588081111082) (lf 12684894365)) (node (lf 1531963) (lf 95661806960680) (lf 1531963) (lf 1531963)) (node (lf 1567320846287716380) (lf 860285394489851912) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067577) (lf 9002749773083725561864) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1220741) (lf 3359031) (lf 6789149498030877360148) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 837748699420786704) (lf 891820483728162884) (lf 88859811120682653817520134)) (node (lf 11953940559313576148996) (lf 109955995140140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742795) (lf 1099000915631702052) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301985295) (lf 3244381) (lf 8117333094534983532580) (lf 5301985295)) (node (lf 32439284424723) (lf 113254932512792) (lf 32439284424723) (lf 32439284424723)) (node (lf 15906611403) (lf 8265105214304626065460) (lf 15906611403) (lf 15906611403)) (node (lf 7718199347) (lf 882810542673657912) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642899) (lf 963859940119330832) (lf 7969759143044550311974) (lf 14429642899)) (node (lf 31339772796967) (lf 1134992876326191132) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 8043744299713359953998) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 115455096930384) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778263) (lf 927843788759089210) (lf 7969903260431649685546) (lf 778263)) (node (lf 9224227824150620029098) (lf 12214255656) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 972852292678778888) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 7453250292487068925960) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 7453313349478921994260) (lf 11208351879)) (node (lf 32438747504683) (lf 900799095143661584) (lf 1062958370958999622) (lf 32438747504683)) (node (lf 118210990497927) (lf 113257751363628) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 1004418176765280294) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023080250851336) (lf 3178861) (lf 7453313358275015016484) (lf 1225023080250851336)) (node (lf 8929061901273685835922) (lf 100063611633688) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100949364644899552838074382) (lf 1135009369000771642) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936103172250681396) (lf 1004410481660166204) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1269787) (lf 10939727896) (lf 7231970444888118886438) (lf 1269787)) (node (lf 7010591510958326464662) (lf 900805692213428252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 138553095848026) (lf 66526426767385) (lf 66526426767385)) (node (lf 139104664527069) (lf 1099000918718709842) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826959) (lf 138549404860480) (lf 9002857882564526833714) (lf 1826959)) (node (lf 35738221977629) (lf 1135017065582231592) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474209) (lf 1004403881905946644) (lf 141302345474209) (lf 141302345474209)) (node (lf 3490065) (lf 828737103596027912) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 90119) (lf 3195173) (lf 891787498379329544) (lf 90119)) (node (lf 417827) (lf 1008923977362178134) (lf 7969876246530466807864) (lf 417827)) (node (lf 1135011022429913244) (lf 1135030259721961512) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1990819) (lf 765702100834664484) (lf 1990819) (lf 1990819))) (node (node (lf 79174032212100) (lf 3244363) (lf 1062930883168305172) (lf 79174032212100)) (node (lf 59926403964965) (lf 8265123208911926280208) (lf 59926403964965) (lf 59926403964965)) (node (lf 12101460473106039095304) (lf 98967723868206) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175194343) (lf 972882534281707562) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161191059) (lf 3449251) (lf 8117450188125295378468) (lf 14161191059)) (node (lf 64325524299797) (lf 14630469656) (lf 64325524299797) (lf 64325524299797)) (node (lf 12396716473473078722576) (lf 16107044928) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1112522164304265398) (lf 945863686705791044) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 33537319477269) (lf 1597480) (lf 9003074048749571244070) (lf 33537319477269)) (node (lf 66524279119897) (lf 98959536521256) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407790235) (lf 107764958093380) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 6272631650169745866760) (lf 2105583) (lf 2105583)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 6125057704176870785044) (lf 7158066364012550996100)) (node (lf 98967120789636) (lf 1008885487810838544) (lf 882808886426894396) (lf 98967120789636)) (node (lf 565315) (lf 1135006070465789996) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1004413778584485924) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3359063) (lf 7969741127546529169444) (lf 11476885643)) (node (lf 131403384971431) (lf 117653515862040) (lf 131403384971431) (lf 131403384971431)) (node (lf 12175328513094792527882) (lf 9297978767246163886132) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974511) (lf 97862910869554) (lf 1974511) (lf 1974511))) (node (node (lf 99516339626117) (lf 89620667195420) (lf 8117540260117842952228) (lf 99516339626117)) (node (lf 134702591025317) (lf 85769960357916) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 138551887888456) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 1004421477447696454) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832345237) (lf 11678277678) (lf 846770193803214890) (lf 14832345237)) (node (lf 67623924949035) (lf 837768490630152232) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890977949) (lf 1004403881100640264) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 7231871349203642138632) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 9002758786880050085908) (lf 13221666949)) (node (lf 1035927981531652258) (lf 9664036880) (lf 909834882237677636) (lf 1035927981531652258)) (node (lf 1630279) (lf 123151745286188) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 860288695038050342) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892722831) (lf 3375457) (lf 6936777502612443775012) (lf 13892722831)) (node (lf 92487031301390908245950482) (lf 8053424152) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810629) (lf 12214337590) (lf 1810629) (lf 1810629)) (node (lf 16443662515) (lf 1004413779926663224) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945346069) (lf 89620666875928) (lf 6936777503711955402790) (lf 48929945346069)) (node (lf 93696104730989123407855638) (lf 783712101364776988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 8855419053356566134862) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 120952655151184) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319063) (lf 981886984287633466) (lf 1098971775352045610) (lf 1319063)) (node (lf 1548349) (lf 900822184887795752) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1098983321566609416) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 8117333079141820743688) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 8117396136133673811988) (lf 13356032135)) (node (lf 58827831877675) (lf 79172890787856) (lf 8707854103567829532742) (lf 58827831877675)) (node (lf 7896134315035445444742) (lf 15033172012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429734148749317144620) (lf 1004423674323501094) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1187983) (lf 3309933) (lf 8707691955289546227748) (lf 1187983)) (node (lf 31339638579221) (lf 113254932676632) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978770998050958) (lf 12483231802) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 103360469008444) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6107127827) (lf 819744752848519196) (lf 7969840207837843128358) (lf 6107127827)) (node (lf 9076653868811560468630) (lf 85769960554524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15034163414) (lf 16107110512) (lf 15034163414) (lf 15034163414)) (node (lf 9445872513900345131228) (lf 1062972122102333528) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4362346525) (lf 963883580894396494) (lf 9002893911361545863218) (lf 4362346525)) (node (lf 68723839311901) (lf 113257751363624) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 1004411578487455764) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 8707691939896383438856) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 8707773004689676255240) (lf 1106053)) (node (lf 1466531) (lf 1080987068958376032) (lf 909828285167910968) (lf 1466531)) (node (lf 516155) (lf 837765192095219756) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 1004400584444756004) (lf 7315693605) (lf 7315693605))) (node (node (lf 109960827576454) (lf 3359055) (lf 8707836061681529323540) (lf 109960827576454)) (node (lf 1351139265865949226) (lf 837755296490422296) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 14564270279) (lf 8264961095818015064110) (lf 14564270279) (lf 14564270279)) (node (lf 16040943791) (lf 1098983323848310826) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 3219847) (lf 7969885242734605287460) (lf 14161240211)) (node (lf 101716973740197) (lf 16912449560) (lf 101716973740197) (lf 101716973740197)) (node (lf 12470404365078690807826) (lf 1008926169741606976) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872496543863466033208) (lf 1004421477313478724) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478164998020239958042) (lf 138549404860456) (lf 801734197529428010) (lf 10478164998020239958042)) (node (lf 66524279021593) (lf 109955994976296) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029609626) (lf 666607518017028104) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 7231862342004387381256) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 6936714443421567451156) (lf 4630585349)) (node (lf 56628003282983) (lf 7379400270195359711248) (lf 7969903270327254335548) (lf 56628003282983)) (node (lf 1614019) (lf 927841584031383596) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1004418176631062564) (lf 15503777959) (lf 15503777959))) (node (node (lf 1286283) (lf 3211609) (lf 6567806592340562624548) (lf 1286283)) (node (lf 1425552) (lf 8053391384) (lf 1425552) (lf 1425552)) (node (lf 15772278987) (lf 109963242962996) (lf 15772278987) (lf 15772278987)) (node (lf 2105585) (lf 1004421476105519154) (lf 2105585) (lf 2105585))) (node (node (lf 98966046916740) (lf 1597475) (lf 9003074047650059616292) (lf 98966046916740)) (node (lf 134702859460757) (lf 85766202294300) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 8855446071655795523656) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 122609103142986) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 837769597188259894) (lf 7305793452179133595690) (lf 270363)) (node (lf 103916399648923) (lf 12080021544) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 882780300131205128) (lf 16980386013) (lf 16980386013)) (node (lf 8657969217) (lf 7969741112153366380552) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3473723) (lf 9002776801278559600660) (lf 2617319431)) (node (lf 31338833174565) (lf 810727102059282448) (lf 990899676335702084) (lf 31338833174565)) (node (lf 98530627489893313900199942) (lf 927851479636181036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 882810541465698342) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706439) (lf 3490145) (lf 801730898994544676) (lf 13892706439)) (node (lf 100617462112403) (lf 927840484519739416) (lf 100617462112403) (lf 100617462112403)) (node (lf 1695823) (lf 927841586850152502) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 1004418177973239864) (lf 16846315699) (lf 16846315699))) (node (node (lf 48929945329673) (lf 10939269144) (lf 6936804525309719674918) (lf 48929945329673)) (node (lf 135802102669491) (lf 810733699129049116) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769431) (lf 119861129461846) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245757) (lf 129757338239056) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269911) (lf 102265521111098) (lf 6936804531906789441586) (lf 1269911)) (node (lf 68723839311931) (lf 123151745286184) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555735073) (lf 860278798225293332) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178761) (lf 6936777487219280986120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541129293829) (lf 3260741) (lf 7305757411287486660628) (lf 22541129293829)) (node (lf 90068884478223274941366282) (lf 8043681215233716191248) (lf 1062964968028782672) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 1008923970718318636) (lf 1646665) (lf 1646665)) (node (lf 139104396091627) (lf 860285396771553322) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3441009) (lf 7453331372673524531236) (lf 1204243)) (node (lf 64325524299827) (lf 8053587992) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843434569) (lf 9298167921729048674362) (lf 62127843434569) (lf 62127843434569)) (node (lf 138554908754100) (lf 1004421476776607804) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10537361555) (lf 10940022812) (lf 7453367402570055188518) (lf 10537361555)) (node (lf 66524279136309) (lf 8265042150715703230492) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 8855446079352376918102) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 1099000919389798492) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509830169) (lf 14362001475) (lf 1098976173398556722) (lf 6509830169)) (node (lf 68723570745373) (lf 15033172008) (lf 68723570745373) (lf 68723570745373)) (node (lf 942181) (lf 81370236452884) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 7453331357280361742344) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1062924286098538504) (lf 1597573)) (node (lf 55528357437477) (lf 131954482544752) (lf 990893079265935416) (lf 55528357437477)) (node (lf 1564855) (lf 95665565057068) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 860290893927120932) (lf 1892455) (lf 1892455))) (node (node (lf 5033287691) (lf 3244369) (lf 6272640672762163413028) (lf 5033287691)) (node (lf 61026049810471) (lf 1008892084880637976) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502109321) (lf 119858445107246) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 860290894866645042) (lf 1974385) (lf 1974385))) (node (node (lf 29138736029715) (lf 3539325) (lf 945846087204864036) (lf 29138736029715)) (node (lf 103915996995733) (lf 131949449314328) (lf 103915996995733) (lf 103915996995733)) (node (lf 133605361377491) (lf 113263120072776) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615731) (lf 1062972120760156228) (lf 8389615731) (lf 8389615731))) (node (node (lf 12684861595) (lf 10939269164) (lf 7453313361573549899818) (lf 12684861595)) (node (lf 12416630964) (lf 123151745122344) (lf 12416630964) (lf 12416630964)) (node (lf 53332555816989) (lf 1004392885984198664) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 7748371176069194350600) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122437) (lf 3277107) (lf 7969732111551181389844) (lf 1122437)) (node (lf 30239724199943) (lf 810727101253877776) (lf 1098981670956695612) (lf 30239724199943)) (node (lf 1613893) (lf 102258876825644) (lf 1613893) (lf 1613893)) (node (lf 16108011720) (lf 1004423674189283364) (lf 16108011720) (lf 16108011720))) (node (node (lf 1286277) (lf 3440987) (lf 7305676355290286866468) (lf 1286277)) (node (lf 1966224) (lf 100059182366744) (lf 1966224) (lf 1966224)) (node (lf 8634058124478159274122) (lf 119858847760436) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 1098983324385181746) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691192343) (lf 819744752043212816) (lf 7231889380094826070054) (lf 3691192343)) (node (lf 9002839869819446395028) (lf 963856087935975452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 123159127523406) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732019261) (lf 1004423676739420234) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 221207) (lf 981884785264377910) (lf 8707746001783609655338) (lf 221207)) (node (lf 138001394393243) (lf 1135006070465789992) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520860) (lf 74773166686216) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248952545) (lf 6789167505832317108232) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9597689991) (lf 3277117) (lf 9002812830075578630164) (lf 9597689991)) (node (lf 1333096278779019300) (lf 819734305072136208) (lf 8117540277710028996676) (lf 1333096278779019300)) (node (lf 118211393167559) (lf 109959216431148) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 1004413778718703654) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 3195235) (lf 9002812838871671652388) (lf 44531361898505)) (node (lf 6863008549520194945170) (lf 100059853537304) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 61028331806791) (lf 1008906380142968886) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867123) (lf 1062954527768805432) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 84628054252200188107210772) (lf 117658683621400) (lf 7969822193439333613606) (lf 84628054252200188107210772)) (node (lf 100617327796375) (lf 7379535384781250838556) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882073) (lf 138552827412566) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719069) (lf 1004421478253002834) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237135) (lf 1597504) (lf 9002839868166017318962) (lf 1237135)) (node (lf 33539064438813) (lf 927851479636181032) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095537184) (lf 1004396185324437524) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326217) (lf 6936804508817045258248) (lf 3326217) (lf 3326217)))) (node (node (node (lf 40134926082057) (lf 3211591) (lf 7969840197942238478356) (lf 40134926082057)) (node (lf 129205167055019) (lf 8043708236831480463376) (lf 1098999263142838352) (lf 129205167055019)) (node (lf 48933703852103) (lf 1135026961187029036) (lf 48933703852103) (lf 48933703852103)) (node (lf 138554573168874) (lf 882810541734133802) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5570207763) (lf 3539313) (lf 8117414159328276348964) (lf 5570207763)) (node (lf 33538930286629) (lf 1008916274136809496) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434513) (lf 109959216431168) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121147495) (lf 1099000917242314812) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 1008913529384468508) (lf 8707755006783841157158) (lf 12550627475)) (node (lf 31339772715033) (lf 119857237147676) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626072694859) (lf 105012488036360) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 6272559592575707807752) (lf 1007735) (lf 1007735))) (node (node (lf 10805813393) (lf 15033720928) (lf 9003074055346641010738) (lf 10805813393)) (node (lf 103916399665309) (lf 1008923970718318632) (lf 103916399665309) (lf 103916399665309)) (node (lf 106994141370981130044981282) (lf 1004421474092253204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 8117414143935113560072) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 882780299124572168) (lf 90117)) (node (lf 303139) (lf 16912769148) (lf 8707709980683172020280) (lf 303139)) (node (lf 138551150198964) (lf 119854821228584) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925315) (lf 1099000914557960212) (lf 1925315) (lf 1925315))) (node (node (lf 79791760605869320014209030) (lf 3457353) (lf 9002893894868871446548) (lf 79791760605869320014209030)) (node (lf 1053944578863022218) (lf 9664659472) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933166948361) (lf 138546787581996) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927759) (lf 105014769614890) (lf 7449927759) (lf 7449927759))) (node (node (lf 10134659219) (lf 3252619) (lf 882795692287361060) (lf 10134659219)) (node (lf 64325255864341) (lf 1008919572671741976) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078771784) (lf 14362001472) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577781975) (lf 107757508788287) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 10939269160) (lf 8707809049979369701414) (lf 8043618171440365453450)) (node (lf 66524816023605) (lf 1008892086491807772) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139091) (lf 105015709261880) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 8707529810309797806088) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1335435) (lf 3244331) (lf 9002983960264349253640) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 819734300642705424) (lf 9002983986652628320312) (lf 88255274414894044026257412)) (node (lf 11806492703664705601568) (lf 12080021548) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2023655) (lf 891802892548751396) (lf 2023655) (lf 2023655))) (node (node (lf 1400971) (lf 3227987) (lf 7305658340891777351716) (lf 1400971)) (node (lf 16040452267) (lf 4295295000) (lf 16040452267) (lf 16040452267)) (node (lf 58829979639883) (lf 6863008549512073887796) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723024) (lf 909832140035276850) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10182836931262867980292) (lf 3473791) (lf 7969939285930133831716) (lf 10182836931262867980292)) (node (lf 103916265447589) (lf 10469310492) (lf 103916265447589) (lf 103916265447589)) (node (lf 1089990970752647314) (lf 119860189937736) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 108858027147334) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832378013) (lf 119857706909740) (lf 7231970447087142141994) (lf 14832378013)) (node (lf 33539064487979) (lf 900815587817930792) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846489067548) (lf 801715506838388744) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8658067569) (lf 6272640657369000624136) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1351813) (lf 3408183) (lf 6936723450620822208532) (lf 1351813)) (node (lf 88859811120685952352403462) (lf 79169132527632) (lf 7969885260326791331908) (lf 88859811120685952352403462)) (node (lf 1459221259480481796) (lf 113254932676652) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 860280998456541222) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3277149) (lf 8707628904894762926116) (lf 9731956875)) (node (lf 63225878470707) (lf 360472) (lf 63225878470707) (lf 63225878470707)) (node (lf 1810635) (lf 102266795671606) (lf 1810635) (lf 1810635)) (node (lf 16577896691) (lf 1004410481391730744) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 1008895936393117712) (lf 8117333095634495160358) (lf 12282159239)) (node (lf 65424767508531) (lf 6641611578635998052380) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571270) (lf 8265105228598277226574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329366077) (lf 122609640030288) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778255) (lf 12483584058) (lf 8707773023381373927466) (lf 778255)) (node (lf 9224227824150620029082) (lf 1008906378532012072) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 1004421473286946824) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 765686708812726280) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 828743700665794580) (lf 13355835527)) (node (lf 25841543503883) (lf 927820693310537744) (lf 1098987168514834502) (lf 25841543503883)) (node (lf 127008023109831) (lf 1135020364117164076) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792429613) (lf 972882534013272102) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1225023081257508878) (lf 3195245) (lf 828752496758816804) (lf 1225023081257508878)) (node (lf 1482805) (lf 102258876825624) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 9298059835337991585850) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087124272316468) (lf 891816086688284732) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1946378251) (lf 138549404860440) (lf 7305757421183091310630) (lf 1946378251)) (node (lf 9076653869361651925158) (lf 927827290380304412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210438467608) (lf 131956428636256) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139104664527037) (lf 990910678095855704) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8191210140627507527822) (lf 13825761358) (lf 7305793456577180106802) (lf 8191210140627507527822)) (node (lf 68723839311925) (lf 13825065000) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564942040) (lf 860290892853379092) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522833) (lf 7748461248061741924360) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155655) (lf 3227941) (lf 7969885227341442498568) (lf 155655)) (node (lf 1351843) (lf 117658683899990) (lf 8707746009480191049784) (lf 1351843)) (node (lf 138551150149788) (lf 131949449314344) (lf 138551150149788) (lf 138551150149788)) (node (lf 1089999768120737954) (lf 860280998322323492) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 900799099506311300) (lf 3260747) (lf 1098959680724140052) (lf 900799099506311300)) (node (lf 59927477723179) (lf 8855446040869469945872) (lf 59927477723179) (lf 59927477723179)) (node (lf 119310502125765) (lf 9297969756748374245422) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194319) (lf 1004421475568648234) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3506553) (lf 8707745998485074772004) (lf 12013723795)) (node (lf 64324987297813) (lf 15033171992) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 983104) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 1004418178778546244) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51131384569877) (lf 119857706909736) (lf 6789203553321033809962) (lf 51131384569877)) (node (lf 35737953443865) (lf 100059182366760) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675210) (lf 122608834625599) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 6567779555349635563528) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1089541) (lf 3391789) (lf 6272631656766815633428) (lf 1089541)) (node (lf 1368103) (lf 79172890460176) (lf 8707746011679214305340) (lf 1368103)) (node (lf 581699) (lf 837769590141796396) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 105014366961700) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3424599) (lf 8117315080136474017828) (lf 13624500363)) (node (lf 131403384971407) (lf 119852807553048) (lf 131403384971407) (lf 131403384971407)) (node (lf 12175328519691862294538) (lf 102266661453876) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952557) (lf 122607492530226) (lf 17248952557) (lf 17248952557))) (node (node (lf 810733704834072708) (lf 100066497421366) (lf 8707836070477622345764) (lf 810733704834072708)) (node (lf 134702591025301) (lf 1134992876326158364) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 8265105225299742343240) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315707) (lf 1004423676470984774) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730837) (lf 11677491246) (lf 7969840210036866383914) (lf 121508719730837)) (node (lf 94905178124558541550665754) (lf 98960341893160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 846751500964691976) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 7305658325498614562824) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 6789167512429386874900) (lf 13221798021)) (node (lf 1035923583015338118) (lf 981863889644126224) (lf 8707773037675025088580) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 131948912050220) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 1004403883113906214) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222795) (lf 3408225) (lf 7231925407792333471780) (lf 11745222795)) (node (lf 92487031319405306755432466) (lf 138546786959384) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1941701) (lf 1008906378532094006) (lf 1941701) (lf 1941701)) (node (lf 16577880275) (lf 101161445752888) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 10939105304) (lf 801731998506172454) (lf 31337759301641)) (node (lf 93696104730989123407757334) (lf 95667980976156) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 981897976518230094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 122610311200848) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319055) (lf 1008908582051905594) (lf 8117540263416377835562) (lf 1319055)) (node (lf 35738222026805) (lf 109955995140136) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 1099000913752653832) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 8707628889501600137224) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 8707691946493453205524) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 1134986279256588304) (lf 1098989367538090058) (lf 32438747488267)) (node (lf 8486430125394151096454) (lf 16107044908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788193594314407980) (lf 1062954526560845862) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10805715081) (lf 3342701) (lf 9002839860469435924516) (lf 10805715081)) (node (lf 64325255864371) (lf 524312) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071978770998018190) (lf 138550948364346) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16913441010) (lf 122608163618876) (lf 16913441010) (lf 16913441010))) (node (node (lf 3959644171) (lf 837759151358033948) (lf 8117414160427787976742) (lf 3959644171)) (node (lf 1515577) (lf 1134992876326354972) (lf 1515577) (lf 1515577)) (node (lf 14564376776) (lf 138554572243056) (lf 14564376776) (lf 14564376776)) (node (lf 9445872513900345131196) (lf 1098997069152944216) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6509830173) (lf 1008919577168183374) (lf 9002902918560800620594) (lf 6509830173)) (node (lf 33538661785629) (lf 1135020364117164072) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564909216) (lf 909832138022010900) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326229) (lf 9002839845076273135624) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 945830694042075144) (lf 1138821)) (node (lf 1351717) (lf 123156242038880) (lf 7969903268128231079992) (lf 1351717)) (node (lf 516151) (lf 95661806960684) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 860288694903832612) (lf 7852564549) (lf 7852564549))) (node (node (lf 109960827576452) (lf 3490127) (lf 9002983966861419020308) (lf 109960827576452)) (node (lf 1351139265865949220) (lf 85766202163224) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 119310502125705) (lf 102266258800686) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 1099000916034355242) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3375485) (lf 8707755005684329529380) (lf 14161436819)) (node (lf 101716973740181) (lf 1008923970718318616) (lf 101716973740181) (lf 101716973740181)) (node (lf 12470512451469747699730) (lf 1080987063388209216) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259286072) (lf 990899682979577924) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 10478164998020038606868) (lf 100066497314860) (lf 9002812842170206535722) (lf 10478164998020038606868)) (node (lf 94300641405253634983526424) (lf 113254932512808) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 9224371956382669815962) (lf 1004384089891045384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 7305649318299359805448) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2483200005) (lf 3522863) (lf 7231862348601457147924) (lf 2483200005)) (node (lf 30239321546759) (lf 85771570872336) (lf 972880879511273532) (lf 30239321546759)) (node (lf 1630403) (lf 12214255660) (lf 1630403) (lf 1630403)) (node (lf 16175128777) (lf 972882533879054372) (lf 16175128777) (lf 16175128777))) (node (node (lf 10537279621) (lf 3277145) (lf 6789167521225479897124) (lf 10537279621)) (node (lf 1966254) (lf 138546786926616) (lf 1966254) (lf 1966254)) (node (lf 15772377291) (lf 8265042163909842763828) (lf 15772377291) (lf 15772377291)) (node (lf 1990771) (lf 1004423675128807474) (lf 1990771) (lf 1990771))) (node (node (lf 810733704834072708) (lf 119857706909763) (lf 6567806593440074252326) (lf 810733704834072708)) (node (lf 134702322458773) (lf 900805692213264412) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 1008916275747618888) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 1004418179181199434) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 100066497396790) (lf 7453367404769078444074) (lf 270359)) (node (lf 138001394393267) (lf 963869282075574312) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 1004410478170505224) (lf 15101304989) (lf 15101304989)) (node (lf 8657838145) (lf 8707610875103090622472) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 6789203541226405904404) (lf 4764803079)) (node (lf 22542605918217) (lf 98965710602256) (lf 1062957271447371844) (lf 22542605918217)) (node (lf 98531217785703672605851654) (lf 13422362668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 1004410480183771174) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892968591) (lf 3514795) (lf 7969795170742057713700) (lf 13892968591)) (node (lf 133602945179827) (lf 12080021528) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523139655) (lf 123157516910646) (lf 44535523139655) (lf 44535523139655)) (node (lf 16309182643) (lf 972882535221231672) (lf 16309182643) (lf 16309182643))) (node (node (lf 48932092846101) (lf 113260637044760) (lf 7231952430489609371686) (lf 48932092846101)) (node (lf 101717107859607) (lf 98966515908636) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348761) (lf 123159664394326) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067180221) (lf 134148203995216) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269903) (lf 1135009371618508858) (lf 828760193340211250) (lf 1269903)) (node (lf 33539064504365) (lf 131948912050216) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010280529) (lf 747678908379611156) (lf 70925010280529) (lf 70925010280529)) (node (lf 3211529) (lf 801715505831755784) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 7453331363877431509012) (lf 22541666230281)) (node (lf 90068884532266470469812234) (lf 8265042144118633463824) (lf 990910671452045392) (lf 90068884532266470469812234)) (node (lf 44535120453701) (lf 117655797940268) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177963) (lf 1004400584847409194) (lf 16175177963) (lf 16175177963))) (node (node (lf 1543675923) (lf 3457393) (lf 846766895268331556) (lf 1543675923)) (node (lf 29140480991253) (lf 138546787123224) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523123217) (lf 927851479636181056) (lf 44535523123217) (lf 44535523123217)) (node (lf 16913440948) (lf 1004423675799896124) (lf 16913440948) (lf 16913440948))) (node (node (lf 10537361547) (lf 13087506460) (lf 882796791798988838) (lf 10537361547)) (node (lf 35737953558569) (lf 9298059818845317169180) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 1008923972329013334) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872510601273245884) (lf 1099008064269221996) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346513) (lf 14362894422) (lf 8117540267814424346674) (lf 4362346513)) (node (lf 95507501207548606221221916) (lf 16107044904) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 876647) (lf 122605479264276) (lf 876647) (lf 876647)) (node (lf 3277083) (lf 846751502105542664) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138823) (lf 3375401) (lf 1098953083654373384) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 1135039058432458864) (lf 1062950674377605176) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 819754091852234796) (lf 1564847) (lf 1564847)) (node (lf 7449927719) (lf 1004406082002976804) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885902347) (lf 3293521) (lf 6567788577942053109796) (lf 2885902347)) (node (lf 11142328850567594852366) (lf 1134992876326060056) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13490495625) (lf 123156980039726) (lf 13490495625) (lf 13490495625)) (node (lf 62129856946257) (lf 1004406082942500914) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004497941) (lf 3359103) (lf 972867685371740196) (lf 29139004497941)) (node (lf 134702859460787) (lf 810733698323644444) (lf 134702859460787) (lf 134702859460787)) (node (lf 120410953375891) (lf 8043708267617806041160) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615707) (lf 1098986074036666436) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832345243) (lf 113260637044780) (lf 828755795293700138) (lf 14832345243)) (node (lf 12416630964) (lf 131948911886376) (lf 12416630964) (lf 12416630964)) (node (lf 68725718605853) (lf 860278797419986952) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 7969732104954111623176) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 8707601874500905631764) (lf 10000343173)) (node (lf 56628540203047) (lf 79169132494864) (lf 8707836083671761879100) (lf 56628540203047)) (node (lf 1459221259681833026) (lf 900822184887795756) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1884360) (lf 1062954526426628132) (lf 1884360) (lf 1884360))) (node (node (lf 85771571773572) (lf 3490139) (lf 7453250307880231714852) (lf 85771571773572)) (node (lf 1466419) (lf 102258474057752) (lf 1466419) (lf 1466419)) (node (lf 14832722117) (lf 123157382692916) (lf 14832722117) (lf 14832722117)) (node (lf 7852679219) (lf 1099000916571226162) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838675991) (lf 89619861864464) (lf 7305676356389798494246) (lf 5838675991)) (node (lf 9002857884217955877012) (lf 981870486713892892) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 131955220676686) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 1062960575552520266) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221199) (lf 1008906383028650038) (lf 891806190077001770) (lf 221199)) (node (lf 102816351084699) (lf 837769590141796392) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 122604673957896) (lf 1826911) (lf 1826911)) (node (lf 141304157569248) (lf 6936741458422261956616) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 6936804515414115024916) (lf 10134560903)) (node (lf 1333096278779019272) (lf 837748699823554576) (lf 8707836088069808390212) (lf 1333096278779019272)) (node (lf 127007486189767) (lf 1135017065582231596) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722712109) (lf 105014501179430) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 44532435656713) (lf 3260771) (lf 6936804524210208047140) (lf 44532435656713)) (node (lf 8929061901273753084066) (lf 927841584031383576) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523106831) (lf 900822184887844922) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867109) (lf 1098983324787834936) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 84628054252196339615170568) (lf 117660831105048) (lf 8117396146029278461990) (lf 84628054252196339615170568)) (node (lf 135801968418983) (lf 102265050841116) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769417) (lf 123159932829786) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304224719037) (lf 1004423677276291154) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564823) (lf 119857706909760) (lf 7231970451485188653106) (lf 1564823)) (node (lf 68723570860077) (lf 13422362664) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095471648) (lf 860285395295158292) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375377) (lf 7231952413996934955016) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79790579942186610048679940) (lf 3227975) (lf 8117414150532183326740) (lf 79790579942186610048679940)) (node (lf 129205167022219) (lf 8265069165716397735952) (lf 1099008059235991632) (lf 129205167022219)) (node (lf 44535120453641) (lf 1080987063388209196) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 891817740988891178) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 3178869) (lf 8707709969688055742500) (lf 3422740499)) (node (lf 33538930286613) (lf 109959216431128) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192777) (lf 1135017065582231616) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 891820484734795844) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 1080953531236483100) (lf 8707773021182350671910) (lf 14698111123)) (node (lf 66524279136297) (lf 123155772080156) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357961290) (lf 122605479125012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007727) (lf 6789068426640514777096) (lf 1007727) (lf 1007727))) (node (node (lf 15100813469) (lf 15033172035) (lf 7231970454783723536440) (lf 15100813469)) (node (lf 139100906021045) (lf 1080981565829988392) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 1004423673115541524) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 8707709954294892953608) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 7969876220142187741192) (lf 155653)) (node (lf 319523) (lf 16913031292) (lf 9002857885863061717048) (lf 319523)) (node (lf 1135011022429913244) (lf 1080987063388209192) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925283) (lf 860278799299035172) (lf 1925283) (lf 1925283))) (node (node (lf 79791760605869320014209028) (lf 3162443) (lf 9002902902068126203924) (lf 79791760605869320014209028)) (node (lf 8633913991695749628042) (lf 138548129792016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933703852041) (lf 6715425586424339398702) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449731119) (lf 93464864358442) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 3375481) (lf 7748515306650433257508) (lf 10403094675)) (node (lf 33538661720085) (lf 113257751363608) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716465226540187664) (lf 14630469696) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781943) (lf 107758515519556) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 113260637044776) (lf 8117540261217354580006) (lf 1286173)) (node (lf 31339638497305) (lf 9298167905236374257692) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139035) (lf 105015977697340) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105595) (lf 9002677715489687502856) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597579) (lf 3260715) (lf 8707854069482969071624) (lf 1597579)) (node (lf 11074289796) (lf 79169132363792) (lf 9003074058645175894072) (lf 11074289796)) (node (lf 11806492703664705568800) (lf 981883680853491756) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892551) (lf 1004411579561197604) (lf 1892551) (lf 1892551))) (node (node (lf 1663115) (lf 3277139) (lf 7453232293481722200100) (lf 1663115)) (node (lf 11745419407) (lf 109955994943512) (lf 11745419407) (lf 11745419407)) (node (lf 12175328519692063694914) (lf 819754092523339828) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194349) (lf 1004413779524010034) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182836931263069331460) (lf 3506559) (lf 8707809048879858073636) (lf 10182836931263069331460)) (node (lf 103916265447573) (lf 1008892084880736284) (lf 103916265447573) (lf 103916265447573)) (node (lf 8929206034056095482002) (lf 123158724870216) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 1004418178912763974) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719763613) (lf 123156241842220) (lf 7305757423382114566186) (lf 121508719763613)) (node (lf 67624059232299) (lf 11677319208) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101305051) (lf 1004400582565707784) (lf 15101305051) (lf 15101305051)) (node (lf 8658067553) (lf 6789149491433807593480) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1613957) (lf 3424567) (lf 747678907372978196) (lf 1613957)) (node (lf 100617059360903) (lf 900799095143497744) (lf 8707755023276515573828) (lf 100617059360903)) (node (lf 13490495621) (lf 524332) (lf 13490495621) (lf 13490495621)) (node (lf 7181262891) (lf 860285396503117862) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956871) (lf 3293533) (lf 9002776810074652622884) (lf 9731956871)) (node (lf 92484965266054652776169490) (lf 123151745122328) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1941707) (lf 900819985864589366) (lf 1941707) (lf 1941707)) (node (lf 16846332147) (lf 1004411580903374904) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642887) (lf 89619862323216) (lf 8707628905994274553894) (lf 14429642887)) (node (lf 30239992635415) (lf 6715398554930970476572) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 963883578008715342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329235005) (lf 118753631862864) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614215221262) (lf 13087752250) (lf 972870983906623530) (lf 86441664369572614215221262)) (node (lf 9224227824150619963546) (lf 100063611633704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843423) (lf 1004423672310235144) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 7748398197666958622728) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 7748461254658811691028) (lf 11208417415)) (node (lf 58827026571307) (lf 9664200720) (lf 8117540278809540624454) (lf 58827026571307)) (node (lf 118211393151111) (lf 14362001452) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 1004421475300212774) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10035389081661512728584) (lf 3244397) (lf 7969822192339821985828) (lf 10035389081661512728584)) (node (lf 33538930286643) (lf 1135009369000722456) (lf 33538930286643) (lf 33538930286643)) (node (lf 1071978770998051014) (lf 113262180548666) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936101522781798452) (lf 1004411581171810364) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3959660571) (lf 89620666974236) (lf 7453331373773036159014) (lf 3959660571)) (node (lf 9076653869361651925142) (lf 10469507100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 15033368672) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664395965) (lf 1004423677678944344) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214830105) (lf 13825065027) (lf 882803388868755506) (lf 2214830105)) (node (lf 35738221912093) (lf 981897974504865832) (lf 35738221912093) (lf 35738221912093)) (node (lf 1013431976714764448) (lf 1004406080929234964) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178773) (lf 7969822176946659196936) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3260709) (lf 8707754990291166740488) (lf 155659)) (node (lf 1368227) (lf 1008926174237950042) (lf 7969885253729721565240) (lf 1368227)) (node (lf 1564735) (lf 1135039055815114792) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1004396186398179364) (lf 7852630117) (lf 7852630117))) (node (node (lf 900799099506311300) (lf 3293515) (lf 9002956945263654748180) (lf 900799099506311300)) (node (lf 59927477723173) (lf 85764591550488) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512069) (lf 100067235512366) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 990896932791222314) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 3539321) (lf 9002893903664964468772) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 16107044888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 63228026183699) (lf 16912449600) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872528070710259515448) (lf 972885284470063172) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478020867438799962132) (lf 123156241842216) (lf 6936777505910978658346) (lf 10478020867438799962132)) (node (lf 66524816023593) (lf 102258474057768) (lf 66524816023593) (lf 66524816023593)) (node (lf 8191345281055680184474) (lf 122610311200831) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 6789140484234552836104) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409359877) (lf 3506477) (lf 6567779561946705330196) (lf 1409359877)) (node (lf 30239724216359) (lf 6862891436130552741904) (lf 891816085681651772) (lf 30239724216359)) (node (lf 614467) (lf 100059853537324) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 90166329475108) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537279627) (lf 3490135) (lf 8707610890496253411364) (lf 10537279627)) (node (lf 8781505959233624260750) (lf 123151745089560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 99740291233317385788735498) (lf 9297996781644673400884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974509) (lf 1004418177570586674) (lf 1974509) (lf 1974509))) (node (node (lf 85771907383428) (lf 102265520676922) (lf 9002983975657512042532) (lf 85771907383428)) (node (lf 103915996881045) (lf 810733698323677212) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426780905495) (lf 963880279473832008) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846250203) (lf 1099000917913403462) (lf 16846250203) (lf 16846250203))) (node (node (lf 14832607389) (lf 13087653934) (lf 8117414162626811232298) (lf 14832607389)) (node (lf 94905178124558541550600218) (lf 900818886352863272) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 1004406080123928584) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 7453232278088559411208) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1105927) (lf 3391803) (lf 6936741465019331723284) (lf 1105927)) (node (lf 1035927981061849222) (lf 1008885487811002384) (lf 945863679390908484) (lf 1035927981061849222)) (node (lf 56630687948871) (lf 8053588012) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943819) (lf 860290894061338662) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706443) (lf 3440993) (lf 7305712384087305895972) (lf 13892706443)) (node (lf 92487031319406406267060242) (lf 98960341893144) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1941725) (lf 100063611715638) (lf 1941725) (lf 1941725)) (node (lf 16577880243) (lf 122607895183416) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945346057) (lf 100066497314840) (lf 8707664934791293583398) (lf 48929945346057)) (node (lf 101717107957927) (lf 783712105122873372) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 8855446074954330406990) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 129755190755408) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564833) (lf 1008913531397734458) (lf 8707836073776157229098) (lf 1564833)) (node (lf 35738222026797) (lf 113254932676648) (lf 35738222026797) (lf 35738222026797)) (node (lf 1843297) (lf 860277698713649172) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 9002776794681489833992) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3195205) (lf 9002839851673342902292) (lf 1122313)) (node (lf 58827831894059) (lf 7600959357463881646096) (lf 8117540281008563880010) (lf 58827831894059)) (node (lf 8486466154191170060422) (lf 983084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590572) (lf 1098983323579875366) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187977) (lf 3285391) (lf 7231970443788607258660) (lf 1187977)) (node (lf 33538661834789) (lf 117653516058648) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092016033906830) (lf 9298140900131284402234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554908754100) (lf 1004418178241675324) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 6107389979) (lf 89620667170844) (lf 8707709970787567370278) (lf 6107389979)) (node (lf 35737953558581) (lf 7600959364060951412764) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687688) (lf 16912449656) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345000124) (lf 1099000919121363032) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214797329) (lf 113260637388878) (lf 9002920932959310135346) (lf 2214797329)) (node (lf 68723570810925) (lf 14362001448) (lf 68723570810925) (lf 68723570810925)) (node (lf 843877) (lf 1004413777510744084) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 7231970428395444469768) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 972852292208951304) (lf 1204357)) (node (lf 29140078370853) (lf 123158389522528) (lf 945857082321141816) (lf 29140078370853)) (node (lf 516143) (lf 11677319212) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 1004403882979688484) (lf 7852564517) (lf 7852564517))) (node (node (lf 1138699) (lf 3178833) (lf 9003001981259928535060) (lf 1138699)) (node (lf 1433647) (lf 927827290380009496) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 11677466670) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 860288695843356722) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7969903257133114802212) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 117655797940248) (lf 134702591025331) (lf 134702591025331)) (node (lf 12470512453668770955282) (lf 123153356161088) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710125068344) (lf 1004423676336767044) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10478164998020239958036) (lf 102265520603180) (lf 6936804527508742930474) (lf 10478164998020239958036)) (node (lf 12416630964) (lf 360488) (lf 12416630964) (lf 12416630964)) (node (lf 1810525) (lf 738665109907603464) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 7453223270889304653832) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 738671708118220820) (lf 4630683653)) (node (lf 56628540153895) (lf 9297861653864642740240) (lf 990895278289190972) (lf 56628540153895)) (node (lf 1663171) (lf 1008906378532012076) (lf 1663171) (lf 1663171)) (node (lf 16108011720) (lf 1004421475165995044) (lf 16108011720) (lf 16108011720))) (node (node (lf 1187973) (lf 3359067) (lf 6936741473815424745508) (lf 1187973)) (node (lf 16107552912) (lf 95660598984728) (lf 16107552912) (lf 16107552912)) (node (lf 14698504331) (lf 113261777895476) (lf 14698504331) (lf 14698504331)) (node (lf 7986913395) (lf 1062954527366152242) (lf 7986913395) (lf 7986913395))) (node (node (lf 98966516703364) (lf 123156241842243) (lf 6789167522324991524902) (lf 98966516703364)) (node (lf 6936804533563976614036) (lf 927827290380140572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 117661569302606) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 972888583004946506) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 927841589735833654) (lf 882798990822244394) (lf 270351)) (node (lf 103916399583387) (lf 1008905279020367912) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 1004411577682149384) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050865) (lf 9002758780282980319240) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617368583) (lf 3522875) (lf 6936777493816350752788) (lf 2617368583)) (node (lf 31338833174537) (lf 819734301314039824) (lf 1098986069003206724) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 1008916274136809516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 891817740720455718) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842263877932630150) (lf 3539297) (lf 8117369123332002562084) (lf 7600842263877932630150)) (node (lf 102816485367955) (lf 963869282075574296) (lf 102816485367955) (lf 102816485367955)) (node (lf 61028331806795) (lf 131953610063926) (lf 61028331806795) (lf 61028331806795)) (node (lf 9224480056519836713138) (lf 1004421476508172344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338296188937) (lf 1335320) (lf 7453313359374526644262) (lf 31338296188937)) (node (lf 135802102669479) (lf 9297969746852769595420) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882121) (lf 131955757547606) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105067049149) (lf 134155384815696) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564827) (lf 113260637044800) (lf 7969822200036403380274) (lf 1564827)) (node (lf 33539064504349) (lf 8053588008) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287299617) (lf 1004393986301149204) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 8707664918298619166728) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133852274697) (lf 3342661) (lf 846758099175309332) (lf 40133852274697)) (node (lf 90068884532267569981440010) (lf 8855337954478412857360) (lf 1062968266563715152) (lf 90068884532267569981440010)) (node (lf 48933166964805) (lf 1135024762163740716) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484331) (lf 860288695306485802) (lf 16980484331) (lf 16980484331))) (node (node (lf 1812111379) (lf 3482023) (lf 7748479277853414228004) (lf 1812111379)) (node (lf 64324987412517) (lf 13422362648) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192783) (lf 13422362688) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 1062954528037240892) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 981874339434151964) (lf 8707745999584586399782) (lf 12550643867)) (node (lf 35737953558553) (lf 113260167282716) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626206978123) (lf 1008926171352268890) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 1099008066416705644) (lf 1056887) (lf 1056887))) (node (node (lf 6509830161) (lf 14631067738) (lf 9002983983354093436978) (lf 6509830161)) (node (lf 95509714830349899919687724) (lf 983080) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 942183) (lf 1004418175557320724) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 7748479262460251439112) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 8707809033486695284744) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 702640708586242064) (lf 1098979471933440056) (lf 88255274414894044227608610)) (node (lf 11806208975238779568160) (lf 837768490630152236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798631) (lf 882795691482013732) (lf 7986798631) (lf 7986798631))) (node (node (lf 5033517067) (lf 3342673) (lf 6789149506826970382372) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 2953117720) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14564270217) (lf 131953073193006) (lf 14564270217) (lf 14564270217)) (node (lf 70926084186193) (lf 882810542271004722) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 990882084149657636) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 85766202261532) (lf 99517816152213) (lf 99517816152213)) (node (lf 1089990970954113218) (lf 8265069196502723313736) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 1099000917779185732) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 1335340) (lf 7748461266753439596586) (lf 121508719730843)) (node (lf 1515702) (lf 8053424168) (lf 1515702) (lf 1515702)) (node (lf 68725987057693) (lf 1004393985495842824) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 8117306057544056471560) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11074084997) (lf 3326259) (lf 9002749779680795328532) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 9664004112) (lf 9002983988851651575868) (lf 88858040197222780681601030)) (node (lf 1459205866317692932) (lf 12482723884) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1966280) (lf 1062972118612672548) (lf 1966280) (lf 1966280))) (node (node (lf 1171471) (lf 3539291) (lf 765702101975515172) (lf 1171471)) (node (lf 32439284441139) (lf 4295327768) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906463941) (lf 12080578612) (lf 15906463941) (lf 15906463941)) (node (lf 7986896947) (lf 860290895269298232) (lf 7986896947) (lf 7986896947))) (node (node (lf 5838921751) (lf 10939924496) (lf 7453250308979743342630) (lf 5838921751)) (node (lf 9002857885867424645268) (lf 1008892084880769052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 13825409102) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889492573) (lf 1062972121162809418) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 778267) (lf 1135007172595253302) (lf 7969885246033140170794) (lf 778267)) (node (lf 138001260044443) (lf 100059853537320) (lf 138001260044443) (lf 138001260044443)) (node (lf 794719) (lf 945860934235734024) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 7231889363602151653384) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 7231952420594004721684) (lf 11208302727)) (node (lf 1333096278779002888) (lf 102264245534736) (lf 9003074065242245660740) (lf 1333096278779002888)) (node (lf 113812943986823) (lf 13825065004) (lf 113812943986823) (lf 113812943986823)) (node (lf 68726792478765) (lf 91265841102886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1224996691971784712) (lf 3309923) (lf 7231952429390097743908) (lf 1224996691971784712)) (node (lf 8929043885775664726162) (lf 12214255640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556295) (lf 12482773050) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 1099000916973879352) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84628054252200188107210760) (lf 119857706909720) (lf 8707691956389057855526) (lf 84628054252200188107210760)) (node (lf 135801968418967) (lf 8264979100320919928860) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287234073) (lf 131956025983066) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224653501) (lf 1062972121699680338) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1826967) (lf 123156241842240) (lf 846774591849726002) (lf 1826967)) (node (lf 68723570860061) (lf 1008916274136809512) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471083827036192) (lf 1004400583371014164) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3408145) (lf 7305739390291907379208) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760533807327459983364) (lf 3260743) (lf 8707709960891962720276) (lf 79791760533807327459983364)) (node (lf 837765199679471754) (lf 8855364976076177129488) (lf 8707854113463434182744) (lf 837765199679471754)) (node (lf 48933166964745) (lf 123153356161068) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211023) (lf 891806191083634730) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422773267) (lf 3277173) (lf 9002857874867945439268) (lf 3422773267)) (node (lf 64325524332597) (lf 13825064984) (lf 64325524332597) (lf 64325524332597)) (node (lf 53331750363153) (lf 13825065024) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 1004411581708681284) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 1134996726765027356) (lf 990883183661285414) (lf 12550627467)) (node (lf 66524279136281) (lf 131951865233436) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 105014501302310) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 6936642379230459625480) (lf 974959) (lf 974959))) (node (node (lf 15100813457) (lf 15033983072) (lf 7453331383668640809016) (lf 15100813457)) (node (lf 139100906021021) (lf 117655797940264) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 1062954525352886292) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 9002857859474782650376) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 8707745983091911983112) (lf 286725)) (node (lf 352291) (lf 1008923975214694486) (lf 882806687403638840) (lf 352291)) (node (lf 138551150198940) (lf 123153356161064) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499207) (lf 3195211) (lf 9002920916466635718676) (lf 110510650499207)) (node (lf 33538124898341) (lf 8265105194513416765456) (lf 33538124898341) (lf 33538124898341)) (node (lf 12101460469257547055112) (lf 6862999539014284247086) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16175194347) (lf 1004418177033715754) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3424633) (lf 7969876235535350530084) (lf 12013707411)) (node (lf 64325524299813) (lf 14362001432) (lf 64325524299813) (lf 64325524299813)) (node (lf 12396716473473078771728) (lf 15033172032) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577650871) (lf 122608700489796) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237069845) (lf 1335336) (lf 8707836071577133973542) (lf 51129237069845)) (node (lf 66524279119913) (lf 1134992876326813724) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855819) (lf 122608700391487) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105591) (lf 6125057697579801018376) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335443) (lf 3309867) (lf 9003074032256896827400) (lf 1335443)) (node (lf 98967120789636) (lf 9663873040) (lf 7305793462074738245692) (lf 98967120789636)) (node (lf 1597507) (lf 1008905279020367916) (lf 1597507) (lf 1597507)) (node (lf 1892519) (lf 909832139095752740) (lf 1892519) (lf 1892519))) (node (node (lf 11476787339) (lf 3293523) (lf 747687703466000420) (lf 11476787339)) (node (lf 16040452263) (lf 327704) (lf 16040452263) (lf 16040452263)) (node (lf 12175256455500754599946) (lf 100067638165556) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194349) (lf 105015306485810) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626131) (lf 3539327) (lf 9002956954059747770404) (lf 99516339626131)) (node (lf 134702859493557) (lf 1080949679992406044) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 13422755912) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 972886377539240006) (lf 16980598971) (lf 16980598971))) (node (node (lf 12684861589) (lf 10939727916) (lf 7453331375972059414570) (lf 12684861589)) (node (lf 32439015923739) (lf 1008901980485435432) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218715) (lf 860288693024784392) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 6936723444023752441864) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11074183301) (lf 3473719) (lf 8707610881700160389140) (lf 11074183301)) (node (lf 819750800901554310) (lf 927820693310373904) (lf 9002902928456405270596) (lf 819750800901554310)) (node (lf 109964384813188) (lf 117653516058668) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040960235) (lf 1004400584578973734) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745239183) (lf 3318163) (lf 6789203550022498926628) (lf 11745239183)) (node (lf 92487031319406406334308386) (lf 131948911886360) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15906611397) (lf 927841584031465526) (lf 15906611397) (lf 15906611397)) (node (lf 16443662547) (lf 909832140437930040) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 1134996725959720976) (lf 9002776811174164250662) (lf 14429905047)) (node (lf 65424633258023) (lf 6862972507520915324956) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 8265123242996786741326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68726792364093) (lf 122610042732624) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 963872585778118714) (lf 1062942977796210730) (lf 1319067)) (node (lf 9224227823600260169882) (lf 102258876825640) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 1062954524547579912) (lf 1827035) (lf 1827035)) (node (lf 3285391) (lf 7969759126551875895304) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 7969822183543728963604) (lf 13355901063)) (node (lf 32438613270539) (lf 1008885487811166224) (lf 8707836089169320017990) (lf 32438613270539)) (node (lf 8486466157489772093634) (lf 14630469676) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110016824881924623630630956) (lf 990896932522786854) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1225023081257508872) (lf 3260781) (lf 8117396144929766834212) (lf 1225023081257508872)) (node (lf 31339638579237) (lf 109955995140120) (lf 31339638579237) (lf 31339638579237)) (node (lf 999912930287337614) (lf 123157785346106) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250566708) (lf 1004413780195098684) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 6107144219) (lf 89620667007004) (lf 846767994779959334) (lf 6107144219)) (node (lf 9076653869361651826838) (lf 1008892084880932892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 138553498501216) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104127525053) (lf 1062968272133914712) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 2214830097) (lf 13826023502) (lf 8707746006181656166450) (lf 2214830097)) (node (lf 68723839311917) (lf 1008919572671741992) (lf 68723839311917) (lf 68723839311917)) (node (lf 9445746397716005191840) (lf 882810540257738772) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277077) (lf 8117396129536604045320) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 909801896888844296) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1080987066810892384) (lf 8707755016679445807160) (lf 1400995)) (node (lf 532543) (lf 819750793317302316) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 860285396368900132) (lf 7315693637) (lf 7315693637))) (node (node (lf 109960357789828) (lf 3342667) (lf 8117540251321749930004) (lf 109960357789828)) (node (lf 1351112876580225060) (lf 85764859985944) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 110514274869385) (lf 8043600166933097791534) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 1004423674591936554) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3187075) (lf 891802891542118436) (lf 12013756563)) (node (lf 103916265447603) (lf 983064) (lf 103916265447603) (lf 103916265447603)) (node (lf 12470512453668972421186) (lf 1008923970718318656) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950812216) (lf 972885278027612228) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280084) (lf 10939727912) (lf 7231925411090868355114) (lf 85837127663781805736280084)) (node (lf 66524816023577) (lf 4295327784) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675162) (lf 860268901815189512) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 6936714436824497684488) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 6789140490831622602772) (lf 2483101701)) (node (lf 25841275035655) (lf 702640711002193936) (lf 7969885255928744820796) (lf 25841275035655)) (node (lf 680003) (lf 900819985864507436) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 122606553006116) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187979) (lf 3178841) (lf 9002758795676143108132) (lf 1187979)) (node (lf 16174669969) (lf 131948911853592) (lf 16174669969) (lf 16174669969)) (node (lf 14698537163) (lf 12080119860) (lf 14698537163) (lf 14698537163)) (node (lf 17248952557) (lf 972882534818578482) (lf 17248952557) (lf 17248952557))) (node (node (lf 98966516703378) (lf 10939293760) (lf 8707854084876131860516) (lf 98966516703378)) (node (lf 134702859460773) (lf 819740897712635932) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215052822) (lf 8265123239698251857992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 111057050402890) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939732) (lf 1135006070465912884) (lf 8707709972986590625834) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 927840484519739432) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 882810539452432392) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 747672310303211528) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1006706695) (lf 3440955) (lf 765693305882492948) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 1134986279256424464) (lf 972885277557784644) (lf 8486322024707295297670)) (node (lf 98531217821735768226848834) (lf 138546787123244) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 1004406082137194534) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 3473761) (lf 7453286336677250744356) (lf 11745222791)) (node (lf 102816619602099) (lf 900818886352863256) (lf 102816619602099) (lf 102816619602099)) (node (lf 129757137682628) (lf 900819989085880374) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846315731) (lf 945860937456959544) (lf 16846315731) (lf 16846315731))) (node (node (lf 31337759285257) (lf 102265520603160) (lf 9002812839971183280166) (lf 31337759285257)) (node (lf 101717107957911) (lf 6715425576528734748700) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 1008919574282502222) (lf 53332287348809) (lf 53332287348809)) (node (lf 139105067245789) (lf 129749620613200) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826977) (lf 1080966176089964602) (lf 8707854088174666743850) (lf 1826977)) (node (lf 35738222026781) (lf 524328) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555800657) (lf 1004392886789505044) (lf 53332555800657) (lf 53332555800657)) (node (lf 3350935) (lf 6789203534629336137736) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666164743) (lf 3227973) (lf 7231970434992514236436) (lf 22541666164743)) (node (lf 90068884532267570048622626) (lf 109960827043856) (lf 8707836091368343273546) (lf 90068884532267570048622626)) (node (lf 8486466157489704943750) (lf 16912449580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 1099000915765919782) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1319057) (lf 3375473) (lf 7305757420083579682852) (lf 1319057)) (node (lf 33538661834773) (lf 123151745286168) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412361) (lf 1008908579166224442) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443654324) (lf 972882535489667132) (lf 16443654324) (lf 16443654324))) (node (node (lf 85232590957988797898440714) (lf 927831143905607708) (lf 7305793449980110340134) (lf 85232590957988797898440714)) (node (lf 31339772813337) (lf 109961632350236) (lf 31339772813337) (lf 31339772813337)) (node (lf 15034163400) (lf 8265123247394833252438) (lf 15034163400) (lf 15034163400)) (node (lf 9445872513899808129212) (lf 1062972122370768988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362346521) (lf 14362001443) (lf 1062947375842721842) (lf 4362346521)) (node (lf 68723570810909) (lf 14630469672) (lf 68723570810909) (lf 68723570810909)) (node (lf 876645) (lf 105013293219860) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 7305757404690416893960) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 990866690986868744) (lf 1335429)) (node (lf 24741763391493) (lf 1135030262339436640) (lf 972878680488017976) (lf 24741763391493)) (node (lf 1564859) (lf 1008901980485435436) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 846766894127480868) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3211601) (lf 9003074038853966594068) (lf 2885804043)) (node (lf 25841409253391) (lf 10469212184) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564270277) (lf 113261375242286) (lf 14564270277) (lf 14564270277)) (node (lf 16040714415) (lf 1004403883919212594) (lf 16040714415) (lf 16040714415))) (node (node (lf 1220629) (lf 3416479) (lf 8707773020082839044132) (lf 1220629)) (node (lf 103915996995749) (lf 123153356161048) (lf 103915996995749) (lf 103915996995749)) (node (lf 102158438020456222074355730) (lf 1135030259721961536) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2056315) (lf 1062957277017636932) (lf 2056315) (lf 2056315))) (node (node (lf 10537361557) (lf 102259078152236) (lf 7231952432688632627242) (lf 10537361557)) (node (lf 12416630964) (lf 117653515894824) (lf 12416630964) (lf 12416630964)) (node (lf 68725987057755) (lf 860277697908342792) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 738665111048454152) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 7748371182666264117268) (lf 4630814725)) (node (lf 56627600613383) (lf 79167790317584) (lf 1062952873400860732) (lf 56627600613383)) (node (lf 1728707) (lf 100063611633708) (lf 1728707) (lf 1728707)) (node (lf 1966310) (lf 990896932388569124) (lf 1966310) (lf 1966310))) (node (node (lf 1286289) (lf 3391835) (lf 7231889378995314442276) (lf 1286289)) (node (lf 16107552912) (lf 98959536521240) (lf 16107552912) (lf 16107552912)) (node (lf 129207314800843) (lf 117659824472116) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255348851) (lf 1062972119552196658) (lf 8255348851) (lf 8255348851))) (node (node (lf 1237015) (lf 89619861536784) (lf 6936741474914936373286) (lf 1237015)) (node (lf 9002857885867424759972) (lf 10469343260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 119860592590926) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 1004421477716131914) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 778273) (lf 13087719478) (lf 7969876238833885413418) (lf 778273)) (node (lf 138001394393259) (lf 1080962874132037672) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 105012487913480) (lf 16980353181) (lf 16980353181)) (node (lf 17249050849) (lf 6567806576947399835656) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3178813) (lf 801722102901522452) (lf 4765048839)) (node (lf 31338833158153) (lf 100065222246416) (lf 8707809066472044118084) (lf 31338833158153)) (node (lf 98531217821735768159698950) (lf 1080973869248479276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 909832139229970470) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187857) (lf 3162467) (lf 8707664933691781955620) (lf 1187857)) (node (lf 133603213615283) (lf 1008905279020367896) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523139599) (lf 12214796342) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007157) (lf 1004423675531460664) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846089) (lf 1597464) (lf 828753596270444582) (lf 48932092846089)) (node (lf 135802102669463) (lf 837755296893321244) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106505241) (lf 14362280022) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719085) (lf 972892981051457618) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826971) (lf 1335360) (lf 8707691962986127622194) (lf 1826971)) (node (lf 68723570860085) (lf 138546787123240) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095537232) (lf 860280997248581652) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293449) (lf 9002812823478508863496) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40134926016521) (lf 3162439) (lf 7748479269057321205780) (lf 40134926016521)) (node (lf 102816082649227) (lf 113259361976336) (lf 1062970465587003472) (lf 102816082649227)) (node (lf 40136939708425) (lf 119854821228588) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980517101) (lf 860290894329774122) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422724115) (lf 3506545) (lf 7969840206738331500580) (lf 3422724115)) (node (lf 64324987412501) (lf 963880277192015896) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412305) (lf 1008916274136809536) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147507) (lf 1062972120223285308) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698127515) (lf 1008895937198424092) (lf 891803991053746214) (lf 14698127515)) (node (lf 66524816023607) (lf 117658213859356) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398212635) (lf 1080987063925211232) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 6051198663690790535176) (lf 1056863) (lf 1056863))) (node (node (lf 6510092321) (lf 14631329882) (lf 9003001997752602951730) (lf 6510092321)) (node (lf 95509714816837451367415836) (lf 16912449576) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942187) (lf 972882532805312532) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 7969840191345168711688) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3506473) (lf 8117540244724680163336) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 79167790186512) (lf 8707809059874974351416) (lf 88255274378863047984037892)) (node (lf 11806492703664705601592) (lf 98960341893164) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 882810541331480612) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171595) (lf 3162451) (lf 6936723459416915230756) (lf 1171595)) (node (lf 11745452199) (lf 98959536488472) (lf 11745452199) (lf 11745452199)) (node (lf 972888033719779464) (lf 11677925422) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1657395039200723052) (lf 891810589130145842) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10182836931263069331474) (lf 3408255) (lf 1062939679261327396) (lf 10182836931263069331474)) (node (lf 134702322573477) (lf 900805692213231644) (lf 134702322573477) (lf 134702322573477)) (node (lf 981902380672499858) (lf 8855365006862502707272) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 909835982755938374) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805813397) (lf 1597484) (lf 7969822195638356869162) (lf 10805813397)) (node (lf 1515700) (lf 138546786959400) (lf 1515700) (lf 1515700)) (node (lf 1567320846489067610) (lf 860280996443275272) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 9445859000902036996286) (lf 8707601867903835865096) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 6272640663966070390804) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 810727101253910544) (lf 8707854098070271393852) (lf 88859811084653856798556166)) (node (lf 11953940559313576148996) (lf 1008908577555300396) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 1098983323445657636) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3178845) (lf 7969759141945038684196) (lf 5301739535)) (node (lf 63225610018867) (lf 109955994976280) (lf 63225610018867) (lf 63225610018867)) (node (lf 1663173) (lf 138550545711156) (lf 1663173) (lf 1663173)) (node (lf 8255332403) (lf 1004406083345154104) (lf 8255332403) (lf 8255332403))) (node (node (lf 12282159251) (lf 13087408144) (lf 765703201487142950) (lf 12282159251)) (node (lf 1499191) (lf 85769960390684) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 138552290541646) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926889492541) (lf 1099000918181838922) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 188431) (lf 102265520652346) (lf 8707755008982864412714) (lf 188431)) (node (lf 7010609527555859234970) (lf 900819985864507432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 1004418174752014344) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 7305676339897124077576) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 7305739396888977145876) (lf 13355786375)) (node (lf 1400875) (lf 9297996761853464100880) (lf 972886377069412422) (lf 1400875)) (node (lf 127008023060679) (lf 1008919572671741996) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 945860936248999974) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10035389081661512728584) (lf 3342691) (lf 7305739405685070168100) (lf 10035389081661512728584)) (node (lf 8929061900174174208146) (lf 1008906378532012056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100948774286038799349235726) (lf 1008908577555349562) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 112434676557187077582389300) (lf 882810542942093372) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 84628054252200188107194376) (lf 123156241842200) (lf 9002839861568947552294) (lf 84628054252200188107194376)) (node (lf 135801968320663) (lf 9297996768450533867548) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769369) (lf 14630715482) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224522429) (lf 1098993770618060882) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1564815) (lf 131952334995520) (lf 8117414167024857743410) (lf 1564815)) (node (lf 35738221977645) (lf 109959216431144) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890961569) (lf 860288693830090772) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457297) (lf 7453313342881852227592) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605864921497911300) (lf 3293511) (lf 9002857866071852417044) (lf 79791760605864921497911300)) (node (lf 1053944579064422562) (lf 119856431841296) (lf 9003002018643323879512) (lf 1053944579064422562)) (node (lf 48933703852101) (lf 1135030259721961516) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584210991) (lf 909832139498405930) (lf 7584210991) (lf 7584210991))) (node (node (lf 5570256915) (lf 3309941) (lf 7305793448880598712356) (lf 5570256915)) (node (lf 31339638464533) (lf 963883575726948376) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 1008919572671742016) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880279) (lf 909834889686761540) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 10939105320) (lf 1062940778772955174) (lf 14698111115)) (node (lf 35737953542185) (lf 10469965852) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 105014769737770) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 7231790284410349322248) (lf 974943) (lf 974943))) (node (node (lf 123156108116112) (lf 16107724912) (lf 846777890384609336) (lf 123156108116112)) (node (lf 139100905971869) (lf 1008926169741606952) (lf 139100905971869) (lf 139100905971869)) (node (lf 1892515) (lf 1062972117538930708) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 7305793433487435923464) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p33083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10cc2344523886e148a2a1c5c90a8515162e485448bcf17142f353a18d164a2a2c9c5c70b25163e2e3858e8b1b171c2c645918b8e16422f2c5c50bc9178e2e285e28bd317142f4472188661c829b8c43726e14d8610793608097082c02552c38b924b0a982c21126094b4e20c92d28cdf0834337533da67a048a9cfc8cd0fdf24243f7539d8c4e09323ffc7ff03894e6e01a8440a7334d3422053978c6e4e562fe86ec903b242440e48ad91a622b2422c90910894e4e3718441044e23fa9c8c0f717894e3e15080a705014e363f488fe8e4301a4318846e819f0844393872105c1032e06780cb005111062148440a71716f43d985d88a4310dc29047fb90d21fea9bec1f726f94e2639383c08bbb09e41e044478b7a177201fc03f088d1a26313863a8d0f1a24343860a95b32334483c909120d2a8656c938915460ddc5505389871e0df45de4ad987220dec1c68ad8a70f189c31b5385807602229c1c83510d54e063c3878f0ed12f16214803502424d3422045218da61482570cbc515c1117e2e4870308be1522290c1130a414dfe5fa8b0f00e62a0a9bec5bd0f66176498b9288a6f710d432a860a999b010495943c3882e0f0a5e2cccd07160dd45e24ccd97aa0de46664ae195c22ac41b98af0a6f304242915377803a02229bac5c90b8a15a20bec2e1005209dc0be83c4a6e7017412653718b8e172428e536f8c5e18ac3cf42c984120b22674cb7f19d20f3c685536d886e0424290536b8e4e0f0a984c7b526114da621b85208faf231c3eb53678076023a9b2c433092218942355363841a189c12443c5882e0f129b0c65501560a0a9afc7a10dba1d229aec20500a2090a9adc6950d22182a2f5c7b90bd54d662b08d2aa6af15642a985571a654d567dc904b02a2467a3e5c42d0c8a1f2c439c207013a09ca021c20b0085110e3078442844f231c439404b8096089a9a9c0f900660c2c96292bf02411fa646387e8a6a31ac4354879e84530e443714043808608a29a7c7650de54d3643a87eb90b61faa9a5c04b04494a36318928ca693189c990534791ea23cc35144238f4a103c0fb83e708454d163d38420a68716f43d785010bb54cd61058333266910fe214860f087d4d0630687430cd94cfe9508806a67b20d43f2533b8866172c2e4846ea67305440905337813a09c241ac90f10694cd60238226a2a7454c12b82552141454e8a9825321b9497699a86150c22497299ad10b0c1a4432999d33324a6184c93d53338c1a183c92a5331822614921a4c41306914cbe018843f00fa1f4e3e9886ca623103c988532d806210fa995c43300c6034c2375329869a4a32993c55316214c9642e882f923a20ba991c8cb0fef245c3fb53218e461c84305424b841a092a946c20d25194c7e129911ea63b06ec071531b82ce15fa274c5cb01a613a298cc5bd03ee4c442ed931790ca234646988d0a62b010c112531388260dcc988c1f708494c3e02092a500514c3638f816d07554c2e20b872f26131a1c3cf53078b8e105c398879ea60b1b4c08982dca5d317e4974866ca6070bdc07b8122a603187c02b8454a5ff087c97ec07f25f720243e9c9110fa54be60768088a5ef0c1c1468222a5eb439491182e306160c1c17a906724024754979c10725e301040d3812aa5df1c9c3cf52ed8f6a1da2472d2d910151f0e3e188e50cd14bae3df886aa5d3238448788d6a5cf1d0437252e58c8219a2971c203060e0a1c11152e18852110a96fc0bb032e067c0f152dd887e19b496dc86f25b3240c47240eb834203ac05d52d7860e4b563a186e48f8f1f1c47e86e4a5a71c1c0a38364910b2214487886aa5a3006c009808ca59f06a409652cd8c2600d422152cb8d561a943cf52c98da21cc416f52c781f2048a962c6150616088a961c707028e151a960c123257f20343f3c8ed0fcd4af609d86fb2577057438992b98fe2234c48552b7893a024295ac41302721bf41a587131082247448241358e4a163a097c135002a04ba959c0a30175024e105820f1f110246049801101214ac62e285ea8cdf189c1a98065049919ae33785ef0cd54abe952812aa55b190433652ab8862125c22352a981460a7c14052a78256008495280ef01754a96082810303c513a634b84e88ee70a2c86047718ee21e143b9528784220c8494348198b9613a23e7c7cf103121fe463887e911b0a7c15a4821911a2082477c7830d46246c48e88ee90ef243c44247bf8f7e21da951c6430c8242ea950c90f104146ce3e08886800f001c001864304e122963218641236521e63e388a490731f1c41c47c18f8221e294fc431088d1f2e25487cb104d223648788e0902b244440a4133820e04ca3e5c7cb11194a7681990dd064a43b2409c90f102508961058224a53720dc411c90310454a661058228a52f039c94ac8cf0fbf23d43ef5293828205140145291828604fc014528f8e4a05dc2c7528d80d20932945c5c7095e13a2944c40f08450f4e1e98cdca50f041c36482dc87330d341cc421f8406087a8e8d287251247428e9d1d325160b9417c90d0a517477417390f2a5134a2487e82e723c14a1e94382fd05ca0be486c528985d60c0486451d1a3a24a1e94382f1060e431a943d0eb05da47628e8d0db23a20bd490251d3a3a6438c17691fea50b018403281e2a5070104099443d885210f2940c1f70841) (ReplayFast.packedGroup 6 0x1e143c494318b2250be0e98818a85b1fe4429542b808202eaa14c1d30b21209e3e48826a84f07ec9f6536780be4d9aa12c0c90d16116427553dda7ba1092a11d31b01114ce699c85d8a8430f94a06541f8fde2184212541d9ff645b412990faa8371fdc0c85419807604c2a0bc6010ddd4f56140827d0caa4f52a0ac45d09d5504e14491a8a82316c42f4540f83f616cc9f6540da512502e0c887f910c9502605f80e2a80f4f8422053ef8cfa02fc3f153a38f6e4e8a0b9c16527dd05c60b8817300514fbe1ee93eea80b04e40ae540383c60d6415654018f0e1e3c3b753ff8cee1dba9fec6ff0f3d1b36366879ea7f71a1414d53f990ca234422353f782ca0f3c0c853c987d24f229fac59d27e71e942ed53f182ca4fbe38e83aca7db1ee42f453eb8c9609fa9f4c7a727cf4a243a588ed10bd4f960f993d69107220c46753ab83ee4eaa9cfc1f500ea1574223939f02b94f8e3db85b127494f864088874a7bf20bc3ed53dda73a05729edd29106cd4f663988592a7af4a249d780e2a7ab06042c849198ff624629e9c16d0e3e0eb29e8c627279f0174125531da63a06429e6c62704954f2e09d815ca7931e9c94453c782ee16429e2c1670b364f0e38d857ea783239433653bf895e13a29dec1fb0b6617a29ddc1810e6216429dcc45909cd4ede22c84eb0f2e15229dac1e927671ec494453b18b5217a29d7c7e110c94e8e2da93a2a75b1ecc9445323a64606429d5c7b325124c5c2ed53a981924e829d3c165032123e643388f8a74b07f42f447ed8fee1fb247bc8f7088d4e8e0fd85e8a73b1fc44325393a63602329b9c67d0d4523de46888f6a6a71a1414e53498c4e4dca9a2c6250c754d0e43c8870a67323b4465533783f64ac2997c2271001011e0239298a65b2364464531b80b2016c0f153198f92200294bc501252e4d0a989c1c511b91f8e07186a10fc623e2984c68b09d54c0e01c80bb00360222973c613272517e647e85f8a5c711642a452df807a4a6296ec59d0bb14b5e08986d305bd05f6108817ca54f010495352c580824b7a95ec42925b94ad6106939ca55310a499752818ab24af2570c02d26712a861be92b4924f183497349258c2a4b5a491c40f2631177620d85dc92431c8c98447cb813a1f2a48fcaa115c124761069348922f103c9a2491584064d4a221c42908852446214932c921f191499b49098b7e4c6a481c033258923d630a92e291a71ecc98940eb807203aa463c035260522ee10792a8858b0824162421b8406086a212c40f08490a6e20a829a84df081c1374273840e09ca13ac20704e909c61038270895b10b425645db8b7a176a227c42b089d115621584548697104c1a54241840a090211fc205047d08f6102823c84870814121429d882a0a72254c42d095108861018220843b080c10e42238406088a166c20905990b2e10482ca858f08241634869881e4a02210c40f0841107e207841e883b103c20e443b885210ea289c42f0a251146215845088a710ac22944578856115a287c42f0a1d145e21785168a2310bc288457f8b7e15fa2bdc5bf0af51fce43487f290cf21a4433485590d22152419c86910651f8e43487e2838b234c0e247f991a61fe2449c8d31125216e46988ba8fc3234c3f047f191a61fc2007c85b001d204642d88108fb3216c3ec483d90b620f23e4c8c70f91231646388c49137231c44d48a7918e229a479c8f511e5220e47a8882906323d4418483f921220fa455c90911552206484888091db245c48a48b7922e22da426c917109920ae48b882a91b3247446c47cd923a1f3245ac91d116922a648e88a891232474448484b923a212a420c91d108105be476816e91fb23b447e48c391da230a459c8ed116521664768858909323b442448c19206230244cc9031131222648188889163244445848979222225a402c90f10091ef648787bc913f243c44f478392461e0a48dc9270f05237e48f878291bb24943c148db92421e0a46cc91b0f0517e646d85f891af23642fc480591ae17e2401c8df0bf1200646e85f8838b200c0e247fd900207123f9c80503891f363fe81c482df1fcc0b7400f8f9a003a3e4c7c9001d1f163e2800e8f7b1ef400752f78406183497b43ab88220eaa1d6c411075915f62df857c8a5f170429744df8b86137a270c5c309c1129e21684a6895710b425544a5885a129228ac42f0a2917662de85d88baf16f42eb538f841e4e3a9c5c1f727154e2620b9388807f10c401f41358b8e04d22f5c5c50bd54dce1069372a6f7083c9bd536b882e4daa9bcc43726f14ca63189328a68707d49a153118f664c42439c64510e54cc63699330a59b10a496652c984224b22986c41126194c062159300a51f16bc94742ad88360ab2276c5cb09d909f6107827c8503083c140427f841e09fa2c5c5c70b1512e621a84b889cf172c27344e58b961392275c5cb09d50d8e20c836286cf10641b3436988320da228ec4370a390f1e20b83c68783105c1e043bf882e0efa126c20d049909261068248849f08341274283841e0a0a16cc21105b10b7610882dc8a4b10dc292451f886e147a123c20d048d11b6219846c8a9717242a545498b9215222a3c5c90a8d0d8620c836086cb10641b242e184220b8216dc21105b50b7e10882de850b083c142446f886611ba235c43308d5119e219846688d3)) (q (ReplayFast.packedGroup 6 0x306c2658e6b292a12fc72b802f1b36000c72d84a909a63954247803e9837392472894c71c92394498a8e0518360b8c25f8e57098e3744721d49f0512390a6e8c6110446239495644c79cc6399c2638dd118361d043a393669c9b106c1584e49a62a381401b8617098e3744a5d8c1b05c64b8443a8871102223f41108223293a393419283311c9239b41c694ab0dc5023e02f808ea6cf39341988e6c9cc7398c2648e509cc7396ca5f84c71ba24c547028c1b05c6185c01b8223101e089c220847108e6120472a93671b35397e0ab80809c8b017c2364d7d813a191425544c79cbe4c54702803318360b8ca5b8e672986201c407880d106a1fa447e81230242131ca658e6d1afa39343b283271c92054ca628e629afb533472f94b71cce530c4038835101a23f460d82e3262a3814019880f0fd2048c09084c7299639b4a648e6b292a202c96c94bf297635f420b840d08360f3c1f486670f62533c72483151c8a0b1435f86bd02720d2c4228c930cfe236aa67ce5f296e399ca618c1b05c64c547028033101e1fa409094bb082e10641ba8cc2a99b397ca5b8e672986201c41a880d11fa306c17193151c0a00cc40787e90246048426394cb1cda5324735949510164b64a5f94bb299a39341f4866ca99b52ec60d82e3064e0c6c7248e4506ea0b22a65d4bb03d2306c17194ab0dca1b8c1f487a7071e39342108e4910c20c3c4228e451ae60b22a64d3151c0a00cc72f8c1b05c652dc73394c3101e1fa409081232976105c3b094c51cc6054c72483271c9a0f3c1f48ceaa98b53146cd84c7262a381401994b71cce530c407822709324b8472854c5a62a38140198e5f18360b8ca5b8e672986203c3f481210246201c41a94bb029e392419383151c9a391437583cf0d660b2a263d3151c0a52dc2638e66a98752fc98a8e050066306c1718223098f185c3088e51098e39aaa5fd3151c0a105ca4e949f1c9a390c1448e6b29731d9c0d68406a96f4c547028203083652fc73694b72972240aa5bd4bf1cda52ac98a8e050c2a397c0198c1b05c6203c40687e911fa52daa5fce5f262a38140198c1b05c653046cd94bf1ca2531440787e9024604840c5814f298553166cd93151c0a00cca6293151c0a1844a63c4cb1cd5531698a8e0518360b8ca6254bfa982366c98a8e050066306c1718617297e203ca62c2230442527412b94c39c9a0c9c72454c188365282a5fd3151c0a185c01994bd844e4b82a5bc1230dca1cd4a5b54ad830a52b2a5dd3151c0a106c62294b9a93e390c14494a91cd552de0c284170316101c72654b58d8e1baaa55c6bb2956391272fc0f901ee397ca588e44a9671e8455054b1882e1064a57c1130da60b82a56c735080d52ae20b84190d661ae417081131cbd52a635682b2a94f012495554958c86525472154a5a5b2199a94dc003000a09cc94d82caa93b4c54702828d050e5272a51c83312351ff641887fca94303b4158549f882e106ca47549d9cd6390c9f5c41708364faaa4dc6bb01ee526c164883b106a1fa447d822984520482a4dc37906f604849c686e2a933069c20054978d920b6aa4ac417083618fc32082850156395aa49c1a9250552460198121257f4afc1104d318a624db268ec6c10202144a642c1090261126624c803e983732147228d1d1835347e47e880c990b010c70284191a3e306e20c841b1a62321420b8ca318360984721948f814609f2a46c6ef291717f431d5489893600fa698c419072a34c4724948906e60de45665489953e0dd45d5548788320e52698cd1d1c8a10646988e051a3f0b9c68f4d319a3a391420c8d311cda0bac68f4d319a3a391420c93351ba20ba468fc3951c91347620b841905b60b64a1d86c9002a374494c8e6d0616381253ac4110e3a2362539c7b127c929b653a8a6d1a3a13e45394a6d8a0213d45364a7594ea347c27b8d30a90b4f8410f46cd8da21b32a41c71d0e955206831921d0616438aa3fc033043551f63dc93a4a8f707f42f552fb81024bec11054798fa610f2a3bc1810e62163a061c0c3018a00a2a08c7b7282151d69d78424a8e71c141b4547183f6179aa37c1fd256150260fa84f7281151b61f8826127e151ae2ce8190a8c3185c220542d82ca0f74a1693f0a61f028c107930ea6b33fa40a8906aa6af166c6b3532383d6059c2cc93230bb135ce1be81390dfa0d2a589c5591aa52be66b98b1715f215545894d73a6ae4d646b94b15a8c22c3a57bcb1515ed51a659d8c790b322d0259dc5970b3a2cea58ac55d1629519e0a3854a9a5b07c40ae4af7a8ce34b42af8af6a8cf15442a98afa962b156c2a78b14a8cb1bec387410d822204340f154638aba349aa30c55b15e9517e0f783e30f4e0e04210545d882e05d40f1541581a21a2ca0a545b82ea0f12a2cc17709661642a2bc7af0cc21c6c2cb874aa8ab1a5c06984eaa7a70f3413093d2a8a7012409853ad83ee09841e6871f02da4eb41d6884d909a217aa28c0a30c960a02a27d325053551360fb93aca8971b2437753d5896a06049ea83c4a85b50b40c8531d83ce1f843fc931ca8934a5407153ef8f5e07d49f75447807202eaa22c0510481510e03a815ca883194c141543f8076022aa1ec13b038950ee08382d8a873051c2a45437886e10d42c644b5896a05fc2c85433895e50ca3f6c7ed031950d60bd81e2a867) (ReplayFast.packedGroup 6 0x203c406880b254220d43f492d9178e21641b580f7007e10341d1864303120b2c162826f04e61cfc39c86bd068a08b414c82970136237408e81c503ca05ba413c0f7006600fc10284170832106c9f58e79050e0e8c26289971856304477f8239013a209c4394bc7a93e39e20c4c0f7007e10341d1864304de09cc16583f507ee0b143338299052e026c35e86bf0f6206241a2931296b700dc30b8b5b05c6328a1f9c00d059505be1d1885907e607bc3d3842510ca21740e288d901fa026c38d816e823b0b8c20b8bc702392ea620d8ba89993185c01b8ca38836321e96a8ba98442088c75e82b096b7105c5d48ddb05da32ac1d18b5a9753105c1828cab195e0f346114b5ba93e375a42bc8671219208e1d18c871046328a3b0c57f1e1a386470784190ec2215c15e83cb19912b766768cf10b322d7a42bce19082e33741ef8c3c8ec3105c7868e190afe383c70f8add0ec2527c70583a30832328c01f841b190e208e1168ba88ec3383c3b08dcd1c92384c1958e3f0c2601041718e190f2a105c3c683a3104603c442b812d03521db46754857882e1d1471b81a916b60fa466e482387461aec1658837106a208c47d86e50e6a1d0c3a28e3b1c6e06a4a638873098a389a3b0c2e31c32383c0e681d5022e0ceca5e8185035e215ca4f8e0b051638ec3b08e6c90af215c39a8ecf07463934375483d859620f44014e4d806a03dc7264e6d806a03dc9f58e0b0dd60e8c726c6b3267a0b2a42bc0f71c9a38ec9f587611c161bac1d186b307ee0b2c41a88569c9b03dc726863f0c8639b2726c60f1c99533e3d6870f121a219c21254cd8f5a1092a65cc2b171b30441168b8ca97b386420b949f1c160e8ca5e8b5b07ca3372a63c417298e2d7c1f38b56a98f105c1f283f119c152f620b8c3c9e1b15fc70f8add1c26383ca43841705c60c941938dcd1c7e03dc01a86bb297a23fc3f48123030a3c3420354bd8c2600d420b86e50e6a52de20381851ebf048c3f3887125c13c3671f86bb0c2600d417187350dca52f447f4055840a025c02a800e880b0cc42024f0980823b6e084812c9d9f382ca658ca58c021baa5a7c4170832328c65283cf169d39b6a658e0a99af15cc28a4add9c1e00fc1a0841915ba33241c78cd695bb00fc1a0841915b91f3e3e788749c9b00d420b92e110ea21bc3f592d9024619b41f483dd19b93926a4f8e0a9bdf089c966457f8afe4c54736431f882e1064364831f05b536be409823e863b105c20c831d287535e624a846c8aff52c415d803f0afe17c430b86150c223c247248f1b1e2e0b8c18a831b06424fac7608edf1bce39e412880331af20a1ca3f8807101e227c3f485130242149c0a9814f1e1a36bc24e856a8aff15fc7264d8f8c8619a261cd2e125b619a25e3c3e9178d15fe61c857e9af303c47af4c398832247a36fc37d071e33222bfcc390dbe35e46c780372962105c20c8def1b063b3c2bf8edb0d920b6c171949784424b56a5e880e8aff0c2c2bf8220a59f2fb45f88553154d37be20c839c9b1f035c01f80ed1b1e37bc0288dc9890252aa6bcc03f04a635e40768d8e9b7b105c20c8dc89af300fc1298dbd061635e26dec0ed1b793726364831505b536f620c8da71b920c541cb4d79807e094c01b94b11d7a088c0768d790afe36f275ed49f007e094c20d80ed0566367c35682891b8d30e636f94b1057600fc6c48f091bce00cc61c8e4d25aa4b3c2bf822104a63af22bfc6b901f210bc01f8205081a201c407880d113e1fa447e85130a2a4b1c09086e30dca156437d813b0e36166c0b381e50f421c4c940890b00a2216c0e287bd013215fa967c0d700664b3c01f52d581ae0aec61c8033007e392478d83151d824b3e1288221101e1f5c7468ebd81da36ba746c051029e01ea61cc2e3061639225d0c6b925a91b7ea58803f082e1064943949728761acc30082e306260c647468f091e363b0476f94cb085e094473c8287043a201c407880d10161f5c47e92d9298236bc01786df1dbe0a1c78d841b056e1a643568ebd1e2d1b7e01f80511026105c20c80d700f62e8461c8375071e30ac1e886de987300fc1028417083230b461c826d847609b44024ba1807e106c11e837517413af63a186430ccd3a3620c841728760c4c171841b006e3a34480881104425284a634e8d8832105ca1d831906260b8ca4b86010d6617f408382bb0082532ca5b86e51d7a39dc3a292cf1d193af620c94cd123e3af2a66c03711ea203c113844108e2522aa5bc037007e52dc1288221101e089ca628440a997105c20d827ea993010496754c7807e09441298da6a98b11c431d48e591ca19a2a61c153024152fe8d984a8a977004494f54b788323b6c9438e949ebf03e420b841929620b843648f5ea95700c422087d300fd52761be838f1859525e20b8419292b041c1705407827651949b3d2b902b14bee1b98cd69cdb106448f839d1c2539ae47e86e29ccf00cc0a7825725f5398e30086ec9cb7004400e81309caf089c4884e55a80e0882728c2270881392620b84191e36525c74e44c7882e106c32a80ab050900fe263803e9c8719142544e058f7a201c1104dd18abe35ba43ec87910f9366e30a82f50441306e51183771449131e20c841b26c500fe7248e51262a38142658e6b0c225254263803f10ee2384721866c807f392472893151c0a))) (q (q (ReplayFast.packedGroup 6 0x41ca6ec0410261395601b8e54a9b7028c14054d98c9622eaa6bc1a726d5330666082e705f23a6a660cebf05da3a5a56acad519822b5a56ac5510abe2b52a6ac05d29a700e497c54d1869a0b6aa63c5c70b96029425c54c1808a4a7aa5ec29f05614a5e0fa9296a9733dd47b887471df152de1c08159295b4e74210549786464a62a33c1010d8220f2a27c021002604b2a06c59b27f716746ad47fb8ff6246a9f8c6b90dc54f9e171812ea7af0b8c09843d589a63dca11cc3d504714e3641a82c69d4f06147534eb5835617142e38eb4a6d70c9420547678b8a171c3b3534f8c960a0a9a3ce070e42389299ec4f71c5d4cee0fb87b3084a4c5c9c5450d8f7a143440253319abe35942cc8b7ea63317142e485669ca317242e58e50a5df204c12052d58b92172c73287211e514afe3258678831315cc0c4529b8d92041c19082de904f185c41348db920e236a79dd29b0b8a172479d8d56a53717142e488549ee7015c30f84529cef1ae473b92c69a8b157c6a24f3b8aa635926e6c5c90b8e147c9b8801d0bfa4cea589c1f1117b1eac2ec88b995b21c4a456c6fb0e26242c48288ad11b2137429748558abe2c4a02ac6bb0fd6184c21482f7118e03dc37286e303ca059c6e682cb0592166c2be83dd027222e445e884510aa1fcc6b9805527e137462e285c90b8e15646e84f0d8c8215cc2524ef58b92172c77a47c78f8e21c277fc4f51ab93bd602f848f08d13b6614a80d705613b3e2e285c7170235842cc8d669d8f171c2e58ebd8156195425c4eb58eca16e2753c7350b713a8e00d80ba9ce317142e38e709d3317242e38e049d2b00dca4292e09d23041c0984e77a71a1b9273ac4f703ea02fc9eb4e7196122c2c2cc8a969cdb03049fd4e51892637aa726c5c90b8e39262cb8d509c7f17246ac48b18ac622c44364e3781821a14a274e199c321092713c7b1083d38669a38862998315646604e0b8b92171c7054e0f8d8e4dc2705c1090a3d381621b93308ecf1d9c0d585b8807b00f41124dfd86160882196c32d008d37ae02f84689bcf0e3c2128de390c2241c3894ddf97022de62cb8b789bb71cc40c083c495c70fa41ee8ae29baf1e9c38d93e6987319043078c389b9b1afc38e82ca9b430fec9b54ced8f6a4bba675c10d26d1330e1d08282994f1fa445381210ab2144a651c057047d324e3138996991b18942354c89875e0a0a643c7250b1530463a28b8097831c0c3054b5b853e092a4d5c2f520ad265e1a6824c91bb1c1ca334827806e088a134c10105da0b2c13482228587209c2f8821d100e4a8441a82c2904f0b1c94d8839101a086a411c321289520269a192e08d7b0884120881510111606363858126f10b0e16382c50bee0034139423987ba1b92119c4172971047608e82390466379a134c835100d08ce3b0857f1d3a03dc179803f082e209c1a08ec10466208c35d82c31e360c9c65542338afe3a7401f882706823b04a4f8e7901ee0bcc20b841b1912324c19382c31e36185420d89ab082e324c019803f182a1af413482670465208e413949f1cf200fc20b822d0d7a3c6c193882319551af601986150d7a0882413d49f104e39e211cc11d0ec215fc11c4233840a08cc11a931890071f3442e42c1864e4d3a136c339080109ae0f4940c8473527c11c8dd7293e39c407b82f30c2e00dc01f820504da39d41358e910d761af416089028d7b105c407880d0fd223f409194ad0dc90b0630b803708360ac475e82211bde203a136c03f08320d041288bc084d7106419383968473185c01b803f04da08e46ed8eb9061653046d082530442203c72894c11b421204753423984da09ac35e82c104da1af411c841b051252a47b942c181ee185c01b8429007e081420b841b0d764b544818221104e08cc11a822d1926099c134931884d71af470086bb104e200c6f58239051213146fe4239904e00fc20b841b187a3054160826b0471200e30b8037007e19149708617006e10a4102886b10ea2014408823504411af617a82f31c0109b630b8037082e200c1368ddb11ba0b8c970887510221af414484030ec637f246ec03f082e106c41383411bbe0c9c6558c8910470984611426d813a185c01b803f082e106c136882305e603dc4138341047232241938ed90ec652da11cc617006e10a4102822d04723812413c4170832106c6618c8d04c230ca411c617006e00fc20b8eb50ec6100c17183271d2a0944a4b48039006185c01b8ea31bd60bcc07b88231e760a2414248238c2e00dc01f84170ec6100c2038327030a208c7634803900613146fe8eb50c2e00dc20d82f3190d208e0918251257d200e30b8037051209b46ed92d50d79062608081888d7b185c01b841904460b8c17383971bbd09b61448617006e10a435e880305e6088c13688069007185c01b841925c221d4408822305fe0e5c74a46bd8512185c01b82e3050b4b5411141898d82145208ec7610afe047474c8edf1bc600dc30b82f31752203c113818908863bd20c4c0370c2e3a646f182f31752201c21493eb1cee0624136c03f040a105c20c841b194e32ac64482c304d9062620c839d066905be01f8205082e106c11d823910061ef431f8095050904763b0857f16b604742bf8e9d05da00fc20b84190836527c4118e78823b379c0198e9d05da362419a88271e2e18441468ba9100e) (ReplayFast.packedGroup 6 0x577aa33c20928cd57a60e883c6abcf01fc3eb883aabcb05d41fc82cf0785578e106821106c5578632794daabbf0fbc2ce86dd0e1f1c3c2ec55dd916e237aaedc6210c6d549e31086348d271a4ca9355d987de2cc2aebc181080d575695c952aaba731b4561856118a55746020812cab9f10dc2198542ab9b084421b86d30c15569ead38ac2ab970ddcaa655c9a5860e723bac55d18d11c5694985488e231c543ba8710a6bf1b745fb4a47948e13bc522470f919a232c48388ed0e1e1de49af55b38a9256cc2a14919814e0a023a4c59303a2152a0c7c71b02ce1d2448c818ea6734ce4a4155c7ab8e0e3c1c18ab6ab8f2af41c48c1eab8b0fa459e55c38b5e4f1a9b3d3670e1d570616792d2ab7f051c1b455bd966e046c61149ab9356448481a82f721a156ee2a98bfc82b304ec0ac55b9a8720e72adbc59d07d24e2aadac565287156ce0a08522aaaf07441b453a783d60f649d347ed87be555a0acc11b02b114be37d852e82b307943f681588bf317e437255b18b4e1642ad7c4ef2aad56b601b92e0a52b4a5480c55ab8776078aad4c6fd06fa1c4aad3c55f18d952b60f7811b07c252b40ad55a5821e078aad1c5270ad9115e30f8456ab43051c1b3559f806e08826d7cdaf100d567600e808aa8d700dca35559b805e00dc7de54a5a94a202a94ad25308ee498206fc1f50ab6111c94a80de9947187c651559983921522acbc1c9256155be8da91bb08ee3f0a639d56f18e50d2e420834aaaf3043cabc5485916e217aa35d48528b11fee27a8b98832b0ebc19c4193832606c40ca415f8b7a1feca35415b82be06cc0ad559586160a12ac9c3af080d56460d6840aab1f0194126558d8aaa2c1aab6c0a12ad9562e0d684ceab1316ac3b45587ab0e5624242847f1f21562688184831f2d561e7cd911b0902441aabdd57b1ad156160c083c6ab0701a4125435380ca0d4aac0c051295555fe0f7957d9bc61082ab3cf972ace440aabdcb0d0abe358a29bc0670a6e11b2abcc3b105bd2c56a318b14aaef07c42af86fd02721eac22388cd2aeb1fbc422890714fa056417b870eaae7157ca7e4c7b8abe31eaaadc7ab03e2157c2234ea380223a8a1b6d55b186e0db46265563a1ba558c7c65571875e548aab7c55f0ab231c2639cac918fa154c639556d833202ea095c041025555ae96d844290ff205c43f930086a70d4c1265569aad255ac7c884751f2555ae23e848321fd555e0fb9556aad33e6c88384772221559e23b910eaacb0c64969556388ee437a441c883088d55860168f90aabf2414486884110ce0d2c0d98420aabb0ed4141555b86e20e0c6165559889614ba9c5d38b262e21a2aabc7b327f221a2095c1a70256555601080baaaa7043429255518986439aaa7c55b117322e4223554d8dfa1c4a997d32f2599552e24a805f19191f4e3e9891091b7236c38948f1920e23c2aa4c6dd07064812aa3d4e100fd551614a94daaa871aec07b82ca963b2f5c1f88b1caa830a5411f553f81ee544aa33c42f28cd09a6360826899d7383c675549b8606526aa03c559280d4af630792bc9d1b09547464ba186122e82733c2ff1ccd4fbe27c93eea8d707aca3553d58e624f529cfc4fd273d54ee307843a92b707ac4ad551d8b325472a7fc0ed288d521e01994fe99db105c6764e4d8656521a71fce4d1c7d4d5e2cc9356a8c7157ca3154598c2e54ea9d8c1fb276116b62d69458a79307a49e453f583d64fd22eec72f0bb9243e103890e9207080c48148698f6621a2a9ec0c926114a3e2e3928eaa7700dc22055398806102c0ba83c6850b185c14255378c26120c22054398e0e50e2a9ac49d0d11402e31086230f3d34be36483150ddd2d6e3138b5a94fb1bf41a445a98b52509a538d00b1a5e29c427b8d1a94db29f4536553382ee163a921c1fb0bc9402e80584fd09e6351a805ca8909de29e2802c2ff06063e826a6c7970f221b54343446980ce11a2545ca8b090211ec9214a8ba01611cc8024a7d94fa2a2c27984ff1a992a2e53e8a7b09e22a2a53ec4fd09f613bc53e553180c6078a67fccff09e633daa97c0c10d0a1382923c1f9018a078a4d5c9ab05e60c2c8f849ab9356422a8f1d24705ea478aa96c6cd05bd54ae0f7815892b716642ec495992b2256c305552983d207cc0f78a1c9417282c2a98a12aa4f1a3c30555258b4a12bca1985e9038e072c2c88791103150860f587b32841248e3d98922850b00dc142552381460a0aa90c7890f221da2a1ac5c72869547e5ca8073149154760b381eb03214fde0f493f6aa370ddc1ba8b16aa3323544339310aa2f00cc1858e76aa2b3cfc7638e92aa271aec164551186160bdc7084cd781f2335aa87c5291a3954362208911006e3662a85c4f518a1542607c80f71d59541e07b82f31789541636486eca58300cc9608220aa07069c66654ed866253b2a80cbe317e213d45f94ddf9bbe2dea197c32f008522a64548904a9ff0bfc11054fd8f564c8aa7dc327073d53e6a7c8e11060a3a6aa7cc2f305de386aa7bc29f04f953d60008440a68f17242e59346a9e71d8c33c54f1834e50aaa61c0f92985330e41a8209100a0b2c31f8cc2a9df0ca496f54ed834e04baa75c3290095347e68f8220a9d300cc09054e790de4b6433254e5865606a409754e38b92172c6da87211b393a461898e90a9c3204c3e854df8626)) (q (ReplayFast.packedGroup 6 0x4d8415652438b66490ab49c1f32511224e4499288a947170c20a868529460a72b48d47501c55a3e0f99618ad1b07ccabe4603886a10c43018679099d32ae363851c87a717f431a43cb87a632ac61183cb187932ae1ef83cd19550f4e62283d3195d556606582b68aab1bec2aa9558ad1717ec33c5689811a016402f84ea94e713e4539568788ce11b40318818ad0b017c0465683871a5862351c6490cf113c633e84f10d45584e3199320824b38dca26411f824a001408f4d178bf618da314c4330c512e165c28d16aa2f1854a8b4e8d805a3a325d0c60d17413c260d48f08aadf1964ab755c383da584a689c7a91a2556c639295b0aa6f00c4a9b55a18e4a570aac1c7072b41500e31895828b5b1cb42d6450d885e143241ec2091079329e07c8ca6999f106ca014cc583d258625dfcbbf199e0dec1c68cc48a9f153c5ed4ccf999e0dcc67c568187160e3458746298c52182ab3fc7ab0bb1355e33292db0875282e332889711c5258642a8d571ac925664ac8a0b12c125664ac895f0ab2281a4acc55f0aa225623bacac30eea314a639cc73158530ce619822d18295736ae692c2acfb13d469e855f15f959ee22c94389a9f15646a756799a0e2d942cc8d048b5f4de42d78edaacef4b84b3ac59f118323044374e558c2e39523fdc7fb173559ce01a8037206958feb1f8bdaace313bc6214b17871a2c5ab32d6652c4959be8b48ff704a643da5dfcbcb17be0ddc5df4aa597962f7c1c78aa4ab77157cadd566d954e2fd42af8bf0aa171904321919898af315ca858c54acd731044918c54acd30c541b45667971e2a741c78b9ca63f599c874931f1f3d599eb33931f04a23ecab33cfe904a6457298fc25704aa42b261dd17f263e40623fdc7fb17252d765ae8c3aaccb23e4b0f46a18d424ecab31cc45267631a2350c8f90d41390e04e8e42acc3311459b83cf1879457e12b825322bd597e12a90aeaca7594c1ce565dabb61e743c8879b0f2e4d42b2dc05100a6428ab2cc0f91789595e41393e128b1588619e9621066d595619e9653869a0cea315c62b049559462d58182ac9f45741449134ac77094cb1d564d8d761b92b25c367123d592635c86e4910b2214254563984a658e2b23c79d0f221e6c3cb93512a4d59167f290e504a64562b20c6e90d0d58b61e7962c8a9f153c2aa855b17f1455e8ab96452c823e5ab22c25504ae429a8abd15721c6094c7f05643873a0c3cadf564184a23ebab1fd63f0ab61574558563f955a1584603563d86ee2b6ab1dc05125f958e6028963685530aa45fe56378c224bf2b1ad039029e439297ec02f25fa0882b19d10b23720a1c9155631850e48ea441c211110558be029805122f129a601a92e68da71b4c5344f7f80663dfab03c611044155be307925c987730ec5b352959f720a247c65177a32e0a2486e4d2180a601448bb49cd879e27325accb5916c231041ec8cda8aaf155c6904a999532581a66fd56f252a0a24ab34c3b99be0f646244b5996b20f941e78c3a96b32ccc1e68b58ac5b05941354cc786fa331a9b3c37d26cd58ae4188e6cac0f497cb0356198f5a586421256298df655f2690caf51a42349ab13c1f72a3707bc4af4cd9aa3633641c78adea8c7185cac04b15962a518c58556258f621092b11c61728d51a863d886a0a7f34fe49885621820e04b2afccd0b2bf22baa478c8f10d3d30fe0fb87b3088e4c5ca264b5d987e2d741e68b3cac3f1ec434f561d82a2416a6abcd570aa62c3aafec7b10d3e23e49d94c3f87ca0f3c61f485590aa57f45854cf1815e02d49484abb87ca0f3c55d4a99a4be07bc0f48a98970b2e141e883e916b92e1667883cf17093366a8d8cd8ac3728b45354a7d94fa06e41d5545f8dba5864a2f4cf389ee33cab0cc8570e214b7602b824094b71e842af92dc945b28b451783dd14b5585e374833a908f20c44234a2d87a20fa45165615860a422ab09c1ef03ca28baaccc1f7088d220e441802891731eac37d85511171306e0d081fe94d3044c2914a59ab324ac252ac6fd06ee55f222bc05708ad022e01c808a945728ac60d838f06fa2952515ca6914560dd452c539f838e17a206fc7ab00ea13f49cf81bf01bd33fe67f8a66a8c72c54a3185611a4956963a383f68e931e443cb8748a673167499c48838f3a1e6c08595a48913220c24444218f5a108268bcb6719be0f7468b561187a22d62b07c6c905b9583606484e68f970e8c3e54d138f561eb4689557d8f5a55f2b05c0c500d556363079580a5ff00bc97f557f8f5a55fa92fc1f703d607c45494d218ab234822abd25f0aae15846ab525fab1a2c3a545ca8b202a493c23b925eac1350e457b4af9818a050c03543ef959a2a4c1f78af295ef2bdc57c4715ab9e1c52b03caef03ca2d9aaf9c60f295555261f19548a81707a41f0940b2be55816050809f03c5580e02280ba85b3043c1d882d8ac03018c2354bfd8c9e0a022a7cc070a9e2ff2affc0a903c557f62a88b06a8c7518c6b255cd828e57341b455fb83a60f1aafcc55f1a0d57be1c795ee8e1f1b743d5870eabef14642d5858eaaeb04e437e95749127224c43255f589fa291aaf9c1e907c21082af8c1f509ee111aaf7c6fb0ac2378e0f789178f5a0fa46f18916a6cf04e437e9366abdb0e0465e55eb86ca0d8c0a1824aabd357a41b455a7ab4e31a2aefc7a103d6) (q (ReplayFast.packedGroup 6 0x16fc2dd8de70d1616c41e986ea8a3316fc2dd94bb256251bc0e481cb039a146453f54bb8b7e15342b295251612348cb7a8d5ea50b178c971856525094b8e2df85c12a4a3542793c6c50d8e54ca722c1810e620f0a441c7250b4e1e7c0e685e890af109442b870c8bc31e3c29d94ac8a93182437543d3ad621b1c36181db0a8d07062a481c111060f4c2d285e28a3324fc49e8d710bc21e5c34985190a8d1786394879f10321bfc25b860a837b06f43bb85e09107220c2a483d30382170c3c387852b9e391479392e30bca071c0e485910b1e117c28c89e30966182a971c3d30b4a1522793c3d30a9216940e085491c8a1ee42e185e503fa346469d84ff14ed39160e088831c8a3bee3c4878725c539160e083d311061e1cae78d710a921ee431a4d718bfa17fc2318a069107170c2e08d3507a654942a4d6e7110617042de8d711c8a5b9c0e085c10b7a1522722d6e707a607042e085bd086e3914b7388830b8216f46b84e459aa614644fc8a068a9315246a94d7188b2354a0bdc17b005134ae25985ab0cea133a441d6e70b7a220c6924a078d26139427584b703b25af43054883940e0f4c4418519086e07046958d71253e12bc00b869309c935c66b88f0f08e63c9a6b8c47908fe3bea695d52711070f4c0e085c10b7a34ac2578883297618947228d70a97717042de8d2b07a612bca5d88838b8216f444154bb8c4a52ec2364a0787a612bc5034d719ae23c3c2408dc09ae3121423f8db0940f0f4c503859303a628266b88818940f0f4c2e085bd2dd6281c50487910e52189427256eb83821524a93c4630c7552b60e984e30b2515262a2854303b21e5c27543d3ad825b8c2a481c107a6151c0e492b10f72150cb7584592ded15260e085c30b7e1e1c3cb92b10396152440c8d368a9307041e98787256207242a284330e061bfc2df96eb13ea549a1e9d6e303825b041e985c30b7e152422c8d368a93170c2df94ad0392072c2a4879709d634daa56d2b10f0e1e242a494ad2dd517861f4826a87a75b04b7681c10b761784a37947b03fa1e3408683d30a451786b6081c10b7e17842f187b91bcf379c69145e1ad8207042f092b1039a5bb42df85bb1a465bac53f84ff2e021a2c6ae5701886e1b3c27588190a3a148c23184b1004e182a2f0d6c12dda16ec3c4878d0bc21ee4b75810d09d6147cb7bc4630c695bb60e085bf03964ac43dc8d232dd603246f355278962182aa17c4e509ce1e5ca14c1d90a954f6639285929ae31a2ca93488389ca58343458a8709fe35c23a4c4e509ce1e44a1446d58b1616343c8942e88cb06049ec41c1838216fc2de8d5b0382170c2de8d392dee0704b7685bd08ca139421989f92dfd119634587910f2e5bdc0e096ed2e0216f44fc8d2513fa358c34984ff0a322a043a485930daa032423281c702fe02d444157018b8616fc2de8d3913f2356c4fe84592dfe1d2428c8692addb0704ad8c5c10b7a354a0e0c1c12dc60704a9296eca73f1edc2d3939f2b615bfe27288190a62118c0e987290b255bf63a484e4adeb5bbc5f74de794fe13fc6ae47298e521cb430541c183821694b7a4917871e245a0e0c5c32dea0704a928d3c838315342b28de72dee5bd49dd877f0b8606dca928cfd15fa33941c781c12afa01d41e88a7727c634fab7dc68b1031379e693877f036e1ddc57a8de719e95be630a8745060e5922b7bd6f5095e5bb4b7a84af0b8634f4b7a96f70b7a12bc2e18d38adef5bd4257854d0b86159468c8afd2dde2f8a942c63d0c76189494256f58a9a1dfc2df81b70eee357c5848de71a095bbe03c96eeade7032427556f180924a7ab77c39103815bb62e185c11a694aee312846683831dfc0db81c10eee4aeab75c5c30b7e34dab74c017004e04b2b73c5c30b7a34e2b72c29f28055b8e2df85c11aa15b4e2e185bf2da55b8644c887aadbf170c2df809d0c8a12b26a3c5c30b7e17042de8d6f08b2351ab6ec7b728dd2f0637f8bc0917f5b1c45f96ccadb7225c44356d9803a04b2b6bc28d26815b560098088ada721ec3df888910d6129c0018440ada306a4a1552b781da4adab67c05d16b55b362df85bd2d971d042cf56c9813e029440c56c78b8616fc32084a4913b01fc3ec889cad8b11c4a6056c38b7e170407c8510917f21dc45f56c18b7e16f46ad56bf8f72178a9c6c05308a1199e36082c88957190425542c38e861834333421b84a20d0410d82c3100e17dc9c6446b80d211aa942c7b90d1617a40e584ea849f4a14127446b8c6211aab5ec7030a9151061db9440ad7717ec31d56b98d9a0b6a658cd2919621b7469346cf8d9e1b2c3cf56b78dfe1e7c367854aad6b0c8c02156b3913221bab58c6c50d861e7ab57c1e707e20642b56c727078d0f16397865507895aae0f996a987ce4a22b53c1270252032ab52c1f3079a4a229a9c0c126a53b562e58cb49da73b5476981e2ad471ecc0fb842510c2241c37d8712a7f31ec40fb84fb27f14e761c5939cad43192ca9140e583e60392b4fc6fb0ab21c4ab4ec7af26e54b8e22c92e3295b0764275547583e601cc072d47501c94e760398d2d273a4c42297c13b0ab214baa21c1ed2885111e3d7844691831164a2a444783ea14042234085871e4c42000c0850002020a2d0c8c10b41516e1fc945a87030e04a56569ba01618d2b4cd35f17e95a5e10682acad2b) (ReplayFast.packedGroup 6 0x172c24692ba811b14ac78a8f4b097e3ce4269808d0b963172295c08d0c2e14ac6e286950a921a64488946b10de094c96c8e690d5a3dbc6c786691d1e18fc45d45498a56371434a8617011a51ac12993871cd114ae07685491e96172caa58f2b00da185c01b808d1b1a17142e485bb0b8e1b5479c8ec7298e1314747863f1ede4af4220886b10de1efc96c8d8f0d321a7434d8a6d093a3d943bf885709ea2a1c54485290a561c6caee857a90af172caa58f2b1ee65354734477f811a17142e5929709f2317a36ac5491e96172caa588831e551a3e00d96d482334b646c7408d8232221404684ce82330464a28829510ae371436a808d1e2a185c14f8e6904a60144488886b102608fc30c86298d5a18da08cc8851e72215c6e286d5011a3c5430b80370852080c2e485cb1d1e0a24143809d0c8a3dbc7798f4b0efe2444269886b10ea3cac3ec87211cd218a4028868f295602043de82e301ae04640958dfa910b3b1c7478289098a3dba42bc5cb10ae552c79548578daa023478a8f4b10ae3dbc2628f391107134ca2c886b0f7e21dc7b98e690c4e01741258e43053e3a3a42bc08d0cb20a247478ec7099d1b5604685491e291a5623885c90b9611dc95d8f2a8a93172c7a5847309023cacaa58dc4811b5b147a58045011a3cac246929e811b02342658f6f051a3bcc2a484bf1e721844269869529da37ea34acdc500a6399c76b83271daa34bc1798eb28a9312fc79c8e0f1eb617242e58ef509323cac7b284d30a5234d2046cf710a923a3c14482871ede3bcc04682e306160bd46fd92f31d65023674784c51e72191404e8f4b1ee217242e586951cd21c8479584d30daa00e4076805d011a11c43bf849b1e291dfe44294588dab3d2c2628f3909a618541098dc508f6132c78a88852a191a567a586290d1e132c78a468f8b92172c72a847108e612047958deb1b8918a61298dc50b271ab42bcc0ed057115267b88695061615243148ec71e7210b42c98615014615e43478eb30efe20d466182cb0c321b541d094f71cd11dfe18580330c2a201c11088570efe22ec73448578c2a0c2c019880704421f942a485fb0efe39a414f93cf1b8a2b847b28841892e1a223bfc25329123712347c0a3061600cc7638f39085a164c30a82031d320ebc7ad828304fa18fc2fd829f1cd21b5440287e5100e4b1c110818504a61a3a36ac5c90b96187c795848d08cd15e60518f710d2a0c2c01985490c520f247638f390b2618546c685c50b76172c78a86d51d663a641d78f5b269e09f47b78443053e21ac43a88711cd2227c3f5881111fa144c28a92c729d2088437286e3027615642bc957304a21e844568d388dab1a547b8830b0066152431485930f261e2c36a8f6f0ed2110c4358875106a1fac16588c70742061420346d586164d3c1d082cb1bde20ea34acf710c2a18a46fd86d50d291d2630a8d1f2c911b5632580a3034e22ec26594ff28563d2c7348f151b8a035c02882531b911a567b886291bf63b1c2c986150f261e2c7b787690146069ca7f936b1b8a3b5c267802f0602095ca5396071eca20343858e6a8d1f53fc6e246298f261e2c779876d051a3dbc2f0c64b0b531ab433c454981f203dc2a445938d761ae42a4ceb31d323d6a28cc0f90d72145215ecdaf043d07061b882bd0dfa1c743d086dd038213fe482870c88c707ec2f541c19082212c53e41bd88361a543cf41358b8604d40de85bf0a32118c2e08d410aca346c2a68d4b16025bbc5f241358a32118c0de85c30b82164c0de85c319fa118c28c85e10b4a07042dd813503f616a49d193b102ee15243c2878d286e163c28d853503c602e405b9558826b06f42e181351a7a14642a681bd03821b5c2e181b709fe2a541c7961889ff14642a681bd0efe170c57e8d3f071e378a09ac4630bc207043929411038e57dc37785bb08c61edc28c85e12822071c09a853311064e7c21a93e3037a07042e189e31a3229dcb2084ff1a7517862b585188b27159469a4519837a170c2df8d37037a170c2e085191a6a070436186c70d8a151c0e885930986163a28cc4630bc21edc2d385e2826b169c09a44c7a56214642f2417f90464b4a0bdc17f02f5118eb7381bd837a131c23181c1286614663ac86ea898f06f431485bd0b7e14642638d11071a2ffa263c4c70a3216fc2de8d1103821b5c3bf81b70eee215a314c7b708c6178637581c08a33131c2df85bd1ae9131e23181bd03821edc37544b783fa1792231c4b72dc606f426387b903821b1c2fe87890f0e118c22c8634898f5b0425bc4b72a4a56c225bc1bd03821b1c3c487850f0e118ca56928a88c750a427541bd838206f428c84b70d8a1b1c231942f08b25b04a568a0888c706f42df85bd1ab6070425b8463037a597436186c90b7616f4b589307083200fc2638d7f1b02339c66983a3068236141608d82896f14640de85bd0c52178425b89f90d2612bcb7f44b78a3218a42f081bd0b7616f44fc84b68bc310dc21a84332df912de3498d71140e1ca430584b71032077c2f0879e8c5306f4b604463837a16fc2de8d5b0a3206f40e085bd095e1b543a484370d8e118c4fc86290e5250c2314c68f0c511466ad881bd837a4b8a1e9c491268906f6a5d92b10392072c9db83d3266e4a142ca85bf16de348c67a85a7037a34a21e9d525250a146423880d70382))))) (q (q (q (ReplayFast.packedGroup 6 0x12262ad84888c8f191c324879e943f157c09c837d1a5926be1c48baa92031c1cae648ff87ca28d2442c3592b551e565be8d091ac656dc6b541418282172408687952561210e202882582264b0a410c6c70a451e563c385468f1b31ec563477f916e210a0a4c7b70b62178a079c14901e653a21f9c3a307e609ca36fc0c92df5160687982571fe5047e9cc811e8aff15fc2c08a3700f2287a2c0c07700ea2a722bfcb91148a01cc55f44058e0e56fa1b6c4592de50cce028831c863f1dfc390431d84aa397a18bc0ab0caa0a02134c6cf0a45086e17a8307061641520efc1df05e60c148f041dfa0fe0bb482c41dba75e03820e6c82110e505be1ba9404809715fc7b385811c66012c777949f1d120a24308826903b6105c0ef81cd03aa10640b781a71bee00cc20187350a5623ac408822306da0e5c769416f84d2105c02584011ddd012e10d80fb039a07541e4804b1bee0c5c0b7818b10490c5e26481ae82df09a40b78b4f007e106c5a1822d163505be0b7804b1bee0c141778e33063e3aba0b7c04b1bee09a420b841908363dac18485811c6600cc30a83171752201c406881111fa15fc7b38743174232b44d78ca919163d5ca588eaf01ee1aec1d1816e862f0f2410d80fb0f2a1e34264876c809709a410d80fb062e012c7194317843603ec412821b01f6105c134841928763abc1768595062e32fc3a38332862f086c07d83c90f2a1e34265876e82df05bc7444269807e076c0ef81cd03aa0b8c1348eaf29623d5c4428f63062e3bbc36f8df7063a0c4c1908e331da63dac12896f90c2a2404408840504391b7e18b8eef110a3d8c1348eaf0f2a1e340e681d5022e062c0d786df1c660c7c7b5876d18211b7e1348eaf29623d5c4428f63062e3bbc0c580f905c600fc0ed81df039a075401981230fce1fa440688ff2df23dac6de8ed304a21014a3f431783aa09a475794b10f2a22142c78f63039a1e342f38f5705c600fc0ed81df08320c5c18d8319061e38cc7b58df71da6185401980f904a21d24a4892c10b36167436f8d74910b086c26480fa84d309a45ff458184364d2c07d4269981e09a47778405007e105c20c841b0746532a202c28d050e16047b34269807e076c0ef81cd03aa09a47198405064a3b4c1a082510afe3d9c6158289181d15fe10d84cb01f5101610d80fb1bee09a471982e3080a15fc1938f6b1206203447e83330d76086c07d8927104b13247b1457f9c6600fc0ed81df039a075420c8ed306822212202d49f1d1209a4719821b01f60a24199426983b6077c0e681d508320c8c134433389963d9a134c91f1da5086e98a84390afe086c08e83310809086e4128e33178e3abc77782ed06663d9c2bf80370c2e10e401f81db03be07340ea841b023a514474483a3050e09a410d8f571da61b1c19586f0904b38cc5e38eaf1dde0bb42bf80370c2e0ccc7b38439007e076c0ef81cd03aa106c39a811d28a22ea4744880d07460a1c42c826904360fdc7ab8ed3030a042419592828aff15fc7b54581a7d63a222bfce33178e3abc17a8cc8880b105ca4c433388720ccc2bf8eae86672eec7b5949f1d12101441288390b0238cc1998c8f85c6010a199c32f1dde0e8c01f81db03be07340ea804306660ca46fb8ed301ee0d041624581880a4a84403949f1d12183c01b8289191e088a202cbff293e3a243078439042600dc144811d191e088c4068859080a06140d381a91dde3d8c1d195a4880b527c74482890c1e00dc647822310164b6421c8213023a2eec7b5852b05121cd42028eef07461d1c13488731ec63d5c2c08f34880b105c2024c8f8872084c08e8bbb1ed6076c0ef81cd03aa0b9c7268ed2985710645c54bbb9776303ea4f8e8897772eec5ffd3151c652f1e21c857e9777105c20c8289050a0b8c18582f51bee50ec7574b8d8b924ff22a0c6cd05c106d62a0846e81cf0ec417040e181c206d407347f3882604e43f94b4583a20f0a580c7a702ce166c1354a73817e29ca54ac70106ce0da4169839e951309543894a87ad1618da1ebcdcf2a2239020e0c3d70381029e13e80a72bfd29f62b2863c94ef1b4c46e4a098bfa18da503c15b03de507a482c7070ad5199e0808666915b17fc31b48838bf618d242bc20f2d2d1dfe961928c8dab50e4a0195828d2b106c3dc868d0f3d10361688360874f1894246863a84671eb409d95d52d3d03ee11980fb0efe4c5420b857f023a527c74e8e7907461b52119c77f262a387c3ca878d039a075420c841b0d2a3b7c08e81a7293e215c73c828904c23c5c5a284c504663c4c2c885e9191e166464840fb85c61dfc98a8e1f1b1200fc2068419083615fc74e8883181e30b408e949f022e39e41d183a7052e3b7c1928331034e3b0478d8b2f04a2185435d81e9043a063440387f5106a1f3407d82c8910b09445c548838afe3a7498a803f06823b044418edf064a0472441c77f07462f1a3bfd315023a1dfc01f841708362e3442bc03f082e1a5476f857f034e3a742008341064a3b023bfd315023a106420b8c2b0d2a3b7c98a8e1f007e1dfc1928ec104a22eea3bfc419082e30ac34a86d5a9323b7a34ad3151c3e0a341438f1727d639e21a5c861120e0e3c3d5969e8367156c3d5837b045a5534aa7890503660d2a295c6430cd9023604693151c7102362958f150a92023479545498b92) (ReplayFast.packedGroup 6 0x22b4157893c869726a445682af12620d2c4a182af127625141c6931110c2241c49b87b304220834b4f855f1282572c20289388697083410789a9115a1a3415681d903a624c44548211069626944ee895f11a6285cb5689cb14261eb4b52495f935222a4456820d0d1a083c15680bd03b20d2c49889dd03e621943f0895f00e603724a9d6ad0801234e3d396aa869713dc4ea8211041a234c202836113d20dac98889ed0696254a469c9d5136a254c46988610fde01cc50f89ec81cb02fc07249b793be1ecc50d89cf12f61674b1649ad816e101a47cd61f11f2389a4b8c9f912e216644fa4931935224c4456499f82ce09aa4b9c97312ce0f3c4ca4973879a0f944b54957880a15aa49fc99913c20f6c4df48578422083c1df83c103a61e4442b49318046005c157940f0175232e2ff863a916b0e2ca3a48a981a61a5c42b48a7816e0ac23fac1f70d411f4e3d18a1489db060427647cbacba0db2348c69105591c3e2af870e8e9709042fa82c68db7185c240963a8db300d4309949a8d070f0c1df865329b510de0fb84f50cfa10da340d69f115214ba303c5531b0116ce14f82b28af72a2c2d9857b08fe11d480445d7850e1f2a2d9c57b1ffe11e4801457b88fa1214241924089db08441078731078d137e2ce874a89bb13741f183e11701137665f83e916a512262b79438889754a420e44378f62386221ad0df21c2134c87144338c261102218d0e524420a248cf44278fbe218c20e44118f66137a0c6d2951fd104e6238863881ff1f343fa818c804b1e942ec4019803225cc00c813901fd006601289c5086e10d423289d91402255c1c78019177627dc2cc933a803300644fe421b80621f4a00cc01901ff232c0128a01086a10dc20889c5140a11943d089f70b7e1c6c69a80ff13ce13b410d89ad13fe19fc47740ff940a16cc21a88cb086210cc924843311962eec5008a05086e10d401289c508ca27dc4fe85970bae232445a93c30e3615ec07f85bf0f42104469a88d90d061a04498842709121b6c36c8805100221ac453843b0896144a244c8cb0c0e1bac4cf443393fa2eec50088cb140a10dc21a8025138a11944fb85970bae16fc3d088c90e36104469a88d90d061a0430386eb0866137449f926313b207dc50087a11262109c36d86d9100a21ac21d92e10062122249fc4310866490248bc6db0db24cba465c02514022eec21a8437026a10444e28a0508ca1e844fb871b122e27f449f89e7136e25cc4659322927f13b449f8415135926de27b8ba8922f28142d9c5b312e628042088bbb12ae079448b89d88baf1eac2eb499f886a49aa4bcc9072b5123363c7876c91970fc44cf4025804a23342d988ca919b2334465c8cb12e523364fe89b717fe23344fb859712f126de2ca8979919a2eec4fe89d907a24df249fcbbb09da321c10d89ad127e27fc223867f265923360128a04919700945028185086a10dc46585951856166c4fb94370b16071c3c285e891970f7450087a102ca09ac4ec4025940200945e3816118f6165446589d90f5a0f3c13548cb804a10dc94789728aab07bcb12402580320092208ca01086610dc466402593ee009450084110cee05b41d08431086a133c2ca8d710b6e27643d6897904d510465008bbb082225cc6c1859911961fdc9d3899e882319dc21884350b6e133a012c9ff13ee27f45088025127e321c208867d13cd10465088025127e280421984370aaa13d420888cd8df61bf45c844118e3e16fc2088bbb11b22324acc89d88aab321c4f340258e3e16fc2088a011776111c46485550df600922aacbbb088e23242df8a01086610dc4f988dd136e1bf4012c8d90cfa19fc6a089e68033009400c93a327c602ea26fd5192b31112e4648891119a22ac2aa844b037e137a6c1c7ab12b5360609d952a9aff0e141c88cbc9aeb1e94b5593172be1352e1c695b6939b0fa45804979939a25e269ac40f13b12eee5dd8d4b14012eee5dd854d1a6a27ca6b8c5b712f1352e2ac89569a8313b44d64bbb93fa2eec4ab4d35ab9e1e1c21984372b2e1512404c1d70f3d062601b861710120622696c6172b3d223e0ba83be8a2f17042df8516801f003c44784ac9a3f185c74a41398b6e04e268dc02f0c22239410f4b45859e0d8c1b0878f168933260f796189967183c4884cad8c2e087a654d2eb08811f4e3e98080992315cc6be4c8b8c3e4b72643c433086a58325e3c435086e4f62301c1f501c5176e0fa94490bb516ce2d98602843710cc21a8bc683bf086c0ef4a1986aa093250ac661290528465088a150f5e2862508c7a90f56284263dc435086e321a615c9730b3a27f2608c7e101c113b634b8433086a034c2764c0f83a207240d747738ee648fc8d6828921f11dce6078773225d303e143828d239d2ffe0bb9436827304e44b94bc78d1613924c4d40927be39b209cc13913fa2624301d40f0c05262609c93a313f904e64ec8957177604e405b893f273a26225ddc55f140104e62198437027204ec5c84ba9816e24fa5c8c9b711ba27ca0cac19506792d3e5c78b9f173a55245c44b43a5c247ea58fd21d22420be491c4b1b96360c1c0ef4b1b963640f4178902c96370bbc18490d8959f2adc2ae8c208b0f1e7c2c382688ab72b3c2b0855b15ad2b3e659855f159d2b1eb598504948b56dc58f4649859e0e7a0d9c6fd0365)) (q (ReplayFast.packedGroup 6 0x9447d1494981c60a54a544947841a084449d4945801e0f244a7894912a20fec27681e912c625742cd8dd69287038c14a8211041a17fc10783612bd607443c783c713a20e444a7493d86c257ac0e8878f078d0dce071820b041a083c116837312792506071820b041a083c4d98951045a0de449e493f912e141249ed64f213924ee202839c926b0404498c6c10599244e00783c913f24df44eb480983aa20221b8c1eb06e124261e48b1a91a700dc656462d8f6656620dac62d0369039e08780e68d2b171434a440d827e1032453c0a32881224609a8df0911f04d47824851826a36e2418c1351e911f4e09a8e5c8e7b04d4765471d826a38b238bc1351e9d197609a8f2e8a5b04d47a04415826a3d4a1dfc1351e450ea609a8f448197006414a80e3019501562df805486e31e9499c418f8b36063a1a3c3712ae90ade1c7957e853711c4afa42998d8e33aa14bc1e514b50a4e3d695ca83770e24abb41b185123f1a0bbc78f06d105ce3078664819312fc24684e4801f26d405b800e802f032440c400f802e003c9f1841482d704d4742415f826a3aa207ed44d264a0a7200bc01701fa0844107800f271225cc4cc40fd802e26944b381eb0422083c0079389132a059407e820d136a057c8a483a912ce038c4cc944d10ca217442d882f26a6266c06488ad0dbe12840b593a1134505ae2cc890882bf26644bf944d052e219200bc0fd0422083c007938901c6008c00b82611396057c0b5828901760844107800f271222b4356895882d7057c108820f001e4e24071826112d605aca2689be82d7082c8798211041e003c9c4886510be1fe4415951d0526272432c87250b561dbc3da9433139e13d44e0415f8422083c007938901c609844b583e5137d03f607e8211041e003c9c480e3052a08344cc89a512fe0ac415989730f6644dc4488931045a21747dd8993105e101473689a92a7a266a07ec211041e003c9c480fd137e25cc20a820f0422003c9c4815f130103f607e83d9082a038c14a82b302be260c4c6944d275a21744c5882f1cda4ea44c2415f841e27da07ec41512ee038c2968211041e003c9c480e30bfe25b44b9944d10ba20bc4b28e6d126225bc7dd953d092a18ea007c0e3052a0ac41a3859502be267407180fd28fa003c13089c2801f18144ce8679001e057c4478947041e46bc33089cf12f6277c0b9884d279103f6007834702be251c4ce80e302ee06c413080fd02d506c64b5859d139505de4b6859d13b903f64a3800f068e0a640af888f01fa26720b5c00f02be223c4a3899d0c0a083c33c91af0cc226dc50740fd81c61e9c448885d105e212c73693a9138251b44b7400f8c0a16a40718295041e267444780b7077e098415b940f068e16544a386092352003c4ee893b0b2e173c4c489db235627540bb868b0e2d003e071899d077e0984107888f23520a5405b91af056e503c4a383470e7a1974108918d0e3a24f42ca860913ce219442e87e1105e212c73693d3075a06ec0d8816101fa05ac14d867b001e173c8d589e313ea1c5e9d084af09ca072c2c68d31035d003e107820b216a08045068935128627ac06e84af005e014400791a6877f057c4e14347868e038c14a88a6868f057c4478947133a038c0118017068e25ac13080bb01da234c4988964868f057c4478947133a038c1078717137e09840b2946d235a214c428884b0ff220c448996af0fa624ec4ef83bf068d1c5e0af8947133a038c9e4885d109651b44e143bf89861b7a1a3ce6d13a9057e44789470422083c27683bf128a05d40af834713722c044b44347927e084410783c10f0a0efc0ba84ed128e1c5c2ca93a505330d1c2ce82988e2f084410783bf02ea2674071815f128e1e9c0b083c10e2e223c105820d04d625044b2822d12bd25069f481ef129124fe108820f077e05d420ac023002e02ea1a3c9750b2e25da14cc59b1419057e10789451366223c4ce820b041a057c4a080e3045a260a0afc211041e0efc0ba896d128e13b44ed859b128a26cc0e3816107821e1438b888f01c6105410684cd0bd2477c8d6916b13ba0d1c14c87a502bd223e4a3899d0422083c1f383f1127e223c4b64947933a084410789e1128e0f341f289d3111e25f24a3c9e9128e2674071820f132227cc11689bd128a274c13089f7926203b47dd49f3933a082c302820d041e427c89b82890b5245b24f4ced901c5279ea2696931285276609a8ee8938b589c4ee81f112a126d60718295056126a600f85ff1af12246944944d2a350a5e0718415042208341168297132610144d0894b0b8250f2296c295056513862e1889114ea1f3429684e092bf44dc144909e92b3038c105820d041e45b487d91af01da09847fd825313012516108820d041e0f041df878f2aad250689b909f051245b249ec0e3041a083c13083db226d24e613089809263082c106820f226e094c85a48d381c6083c1ed82611f7522d612a90a8915310142b448578422083420286090c0a17fc4ac40e381c6261a1a5c0d70571038e49889a90422083410788ad0d1a0ab405e81d303b20d2c4548857134a27740f980e30fbe218c4698a172d5a272c1e6841d06d60dcc1b089ba90af22a41a589a9115a275c106820f0d1a0ab405e87b3116a267449c885707924f9249cd3e5079a253a49bd017223a094c8be48a99352) (q (ReplayFast.packedGroup 6 0x259c2cb8a850b9634fc05f93271a1a18b446787df0c05259e2e38d6107ce34124a4c96312ce252477549678b8a31a24a4c4f912ce25243c985c507da0f9c1ed896b0ae625a465d8ce71d8e516a4b5c5c50b8e34424b3c9630b2a073c0eb81af1c163d0a4b1c4f90b2a073c0eb81af1c1602dc2e285a112c63bb463489671acd258e27c80b70b42252405885c50b8e356c2b98969098a258c3a087451ded25a62e28c691dce259e1f38d0692c716542e385cb098a12e465294b8929317146b345a18b9616842cb8d3f09ee2a122d0c5c70b9629fc27b8d3689f316540e781d7035e1e4c3c5876d0ede132c99a8185016e382c39a84c50cee16842e2865909f225242e4895f0ad225524afc5c70b963bfc69b49498b8e172c7988f430ae634dc6ae93ef14fd13e60eb8595039e1e4c3c5876f098a06bc70585c50b8e13e47988f430ae6356a27cc1850b2a02dc3c9878b0ede19dc9ba84f88b4316542a685a10b9e13e63c585c50b96358c4a484f91a7116867988f071e8638bc30b80370ae61684970495d9dce3a940d382f31bd9256671485731c61255679b85731eb10f5e2e485c71c163a6465583d6831338d47888eb11eb2062479b49519d620bcc71a494f9ec20c2c718494d929a380c6e782f51bb92536a888ebb05e639024a5cc090dba301a4a4ca8128e228ca1c4c38928bd169e2d393a491f30e3447c4947ac222d824a2cae315220f4454944df8f460fc433084de928713dc27c8d62928300e4a114901920224f6a0194388aa324f44a08b050aa22bfa4a0c5531a8924f66a18d4f160524ce0d092b2925f041c19081308a2703e4289492d8c261d043e3844292570b8416e830f1bb524a61859052923b1c94ac44917827652da46ac09312fd019e033953090cf060439894770a420f0a0bbd5e5059e08bc0bb408591aa219c0424913a1fa0bdc864487f81a200a242bd40309d211aa41ec093130517fe2ff86270c4a01ac014483b8032060a149c7ad05260ddc37e955e88cb51dc261846490730124642472990fe322a00cc0190e5120de00c8bc082f700640bd4171803205c2414c0192d4d1f2600c93da8f8b0064b094693803233c2343c0190d25198e00c8d4c81870064061460b80324c3a304c01926b5141e00c868682fb00640be437380322472132c019264108be00c9290845300649494029803200a210bc0190c15082e639821515aa32f2100c30311fa1f9c1144017895e005a049c025133901be012820d0422038c1168993080a268414a85ff129601bcaf589a70dea15640078025134e0f2415b899880df0094106821101c608b44c984051342252c00783c9052a0dac15982b11332269c13281ef2c51009e30792a8804b26d4012839f01c60a540078211041e0acc05b86ad0802102c27682172d5a4f8c4a0816106e626e44b489bb0b325082012c00f0792038c14a8211041617fc10782e300de0acc158869901ae024c1928327004a08b4013828f217a42c481590c5105203dc41795130c7639b441d847111361412013c0e304c20094117822d0462003c049836b052a0acc15880b700de0f24108820d01de009c100840504ca141c4e2860909da26fc4e3962913a118264b889128a0f504450142658a9a51ec42b4201801e26c41fd89bc804f038c14a82b101da098c0078327064a0acc4a482e30e6a101c27685070402009c2a6947b10ae26cc3e4896884030844105820121ae44c481d80f72a2620e47cf802d0f89009e071826104ca003c19282e30c120844013820b0cc6245c41b902d28ce20f481b4917801e0c9c17186090422009c10590d928ce449c41ec9470a4920de108820b040217fc3a0881b21a6434486a84c9098618ec86586df219e124448b90cd09a627b240dc0f70d7620f2283c929125e27344994025801e024c193832506d6038c14a82b101ae0acc05b869900de252417182110416083410782592132426c85690a7205242bc40f881b04ca098407b86bb0c1a234441782cb26a603b441d8837106a3e1c3f4889b25b223ec57085070cca249c92f8024812701bc4a480e3041608341078093213a4264130894312820dcc1c5894c8127038c14a82b1016e2524007822d01260fec2768217128225a44de87c9939a26e210bc0e3052a084410685ff041e24f2049c0e3045a0a5415880b700de252400783c9042217fc20382172bd61bd43e493e310ae024c130894f137e0adc4e840938416083c859825501251f2607182952941085e071820b041e25044d8894d04c20e2c859406f81c60a54158821912920b8c071800f0422083410780ed12a20c9419380b700de1f247ea90271f663f2c7c182170d7608c4116826504c203dc202892b10791f260718211041a083c1448fa31f6e3de47e6822d01ee1aeca89883b106a089c47d92cd124e3ef42648fc8842f038c3048211004e08341078fd5204e3ecc7e58f830d7608c4132826101ee20f4a33892d203a13b4292406f801e0c9c1928219042e0b8c0718211040208342ff825312aa09841318289128a46248a6904700de054403c86bb01ee461c165883b0c76089c3e48491092e2444215916e92ab084410685ff041e40fc8a3913301ee25548a0863b073a11c424b833f2272544c72b883a92ab05444aa495184160834107931f0512254412982572c9d2546106820f1f72) (ReplayFast.packedGroup 6 0x1384377832902da04f43c9878b0b2a138437783270ede19dc31e8471065618dc3138dd505c6381c019844d023f3cec08f44e1809204f42ca83ab8bfa180431b86770755047e0b68d2f0fca012409e85950f261e2c08f8121064e1f9c3b788710cee10f49c38e52889b01242e285c90b9615a47328721093e1a22024c16d027a16543c981e103ba1e2c0e781d7089a0124a448499091612f46e18df9029e3b4ca758d2f1c6a2544129811f1cca0c9c9ff9386897b17142e48960894705440a98da889330364738448b81b217142e3848a864717142e492ce80930124226816d1c1e04f406c85950f261e2c2e285c90b8e172c097833112c21dbc25e832312aa34da245cb2317e216645f7444d892e4c621fccea51d56134c75043d782da165437786010757531c26743238a924aac79b8f4709a63ca20b6c78b0f26165409e816d0ed104f606c813d1d9d05b632c80d90b2a1e4c3c585c50b8e172c09e8ecf0eda19dc1e4816d16f62dd45be84f50cfa1fd4b3c416d8f261e2c2ca80d9027a3b3c3b683c90cee19642e285c70b9605b42cc81eb1a6e257c6ae867d0d4259e20b6c65901b204f476787930f1616543b685c50cee358c2e585c51a7219f41e48d0703d257f209ec0d90b8a171c09e8b7916f504f62e285c72819047e06c85c50b8e32ec65c859916a503662e285cb016e03641eb816d023e32ec65a8a5309ee3cc208fc3d7027a05b479f811f017213e418583031c52525c764416d827a0f5c08f80d90172180c0c28ec7098a531c25f860125324dc40b683ab064603e474382891eb90eae06c859501724a6409e878b0f2613143b480b71c7a38bc72087410b420eaa191c0350c2e56b443a87eb02460c2ca8a82891ee905b678e8f0b1e3238843a09516827b13e419783d701b202dc1e485c5027a13143b186f11e6238a436485a112ba32ea09ec4f9065e047c06c80b70c06172c09e83ab06460fe4226816d1ea229941fec4f719f905b619185cb051234341e483fd19ba299467e871f02da12641d643f989f20cbc1eb80d91c52505ca6343ab87ae047c06c80b709f20f240c285c50b8e172c5408d391ab6359c2d183fd1186339c68388e70e3e05b453983ab1c5238f4a6384bf0c7e05cc710413d89f20cbc1eb80d90c060f242e287351cc6531c7148f3d027a0a2465d8e812ae225721ebc48b07f2036405b80b90b96128c1eb8cb514a64a6499e44a389160fe425080b70b8e172c25189591a6e4cf453f44a381b2010a245c3f9023e03642e285c71976356c2b9848b07ae010c4a743d780860f5a245c3f9094213e4707832f12b10fe605b84f90b8a171c1fc83231ab50fe61fc811f01b202dc30184f90b8a172c2ba857707561134245449990a61f84a04448b995e08545e7444d87921ecc2268cb51cea294a226c3c905fe0bcc434886510ba1f84425930d089a502454283fd14b9113669f83fd19c90eae1e48a811976359c17f82f307fa339c68383ab03e6213420e43f981b2180c2e2813d129232ea09ec0d90c06171c2cb844c823f03644b1860309f2171c08f8df5027a0cbc6e783f91bda15cc226ccb9042a2fba1fccec7098a37641448dfe86470f242e385cb1a6e29fc05f84f71a0a1ecc9f2413d92c6047c6fa80b70b8a171c2e5813d1bda15cc6ad8d3714fe13dc6f9413d92c6380c2ca80b70f261e2c2e284c51bfe1da46f987410b42359a08fc0d912c602e42e285c90b8e172c74c8cab0a3a37346ee8e030d6618046f48209298e4a642158ded129a373c65b8cbb197232d430a8597089a128c2fc40d9816e180c2e285c90b8e172c08f80d91ab635446828b091a6e29fc2a98d74823f13e41ff80b7079217142e48d671a1a35642d09327187d036606c84f903ba0c9c3cc831b06ca0fe405b83c90b8a17242dd85cb0b2e2a046838ce71a72354c6698b0b03da103c3d3969302da02fc09e880281b317142e483230ace258c08f8d7b064613e41fc83ff016e0f242e285c90b8e172c24e84911b2637cc6f485a11502341c6738d391ab6354c6b380d901b61e9c2709692823f0c8c24c811f006a00b424b89671b65047e24c848b064613e40c2811f092e250a08fc47105c617242e392cd0c2621d408f87eb02464b1c07887e50a3e0c3c768849d029e36fa4a1c48b1e0e13e41ff80b70b8a172c2d08a811a72359c4a187410d5a3c624b3cd87064613e41fc83ff016e0f242e285c90b8e172c7288f071dfa16845408d0719ce34e46ad8d531ace1e9c0f99693017e138626984d902da138442e4499a6320c8a245c32309f20ffc2e285c912ce1f9c43884990ace11c4245843d1e39126601a802d1e3a12646e5496792ce0c8c27c83ff05c606142e285c9024600d42b3848b1e39259e2e485c701e203e428f8f60891702dc2e285cb097e122c79f8f551e5a16842698d388fcb17242e380f10a3e5422191c4f912ce0c3c19182e312c606142e285c912c23db46fc8e351d6200cc07b81230fca20d41ce833f2a25259e4b181850b8a17244b093151eda37e417185c90b8e0ce471a8e050c2a00cc7ac8e77258e1ae43a087e50fce3da444f8871098a132c66b92e11e01258e0d384f8929308545f8491783de245a301c5c509f231a41e485cb18ba31143d980b71cea292227cc5c709f225243018c6f0b2e319a301c4f912c6252471f8eeb016e)))) (q (q (ReplayFast.packedGroup 6 0x47e74c8e72808f011c0e796b526ea12f408f82e30092023475881d70fce37e20ebc1d71eda0c2c71a41d7839e012404682c1008d073e0e7804703ae126408f85c50b9234bc4b08eb083af073c08f82e303ae512c6d241d7839e323c023811f03ae34bc70841d7839e075c17282530a9a011c08f82e3009202342e485cb1a5e1bbc723948b0e42132424f42e58646075e0e78047023e34bc9ba8eb0839f323c08f82e3009202340e78e411d763be418287e71c05073e2e285c9039e075c2b48ef083af073c08f8e9b191e386c1858de5020e0b8ca0c81d683bb017464941d7839e012404681d709923b820ebc1cf191e386c6d684832a6e21ac4098615023e3a6c02381d7067e0d3472784f900a208f476c94aa83af011c1718394810300bc02882530101073e647830703ae38841848dcf023e384402381e105ca21ac3df81cf1c0e324c00881dc85cb047c70882e300920234a9b8d99007606a409941cf991e0c1c18481e1039e075c6e781dd0a9a004401d86771c4a55a427041e18b8a17242b48e3483bb323c18383091b9e047c708810727ad075e18383091b9e047c708810705c6514a0e7cc8f039e38c47b083071dd9073e2858e0f1c16122a0d5ce991d75011e17282e3039e3b740d58ebf060e0c2470a80471bc106ae17281cf1dba323c70a830b035637820e7c2e50b92047c74b82e91bc2075c0f081dd039e4dd476986c905c6012404685c50de21d9475f86a125be128c57583df18e50ba6172811f0b763a5a08fc2e305d20bb49ba80430b8a172408f42e985760b8c17482eb008653e2175c2e905e60bdc15d82e505c607840ee81cf03ae1e6417583651dba38549ba8ed3089a392c21792b4889b0b9417192df1b52383c768844d070a3b12226c2e30cee10be0089298870b11f42bb42eb85d25ad408b82bb00920bac04642e985760b94024808d05d206ac6f096b505d70b044a641ab809202340d593e685d34dd425e8ef085cb323c172937505d215d2172c2eb06d60b8c024808d03ba1e6417287e706c90ba6024808d05d6383c174836b03ba17243cc85cb070a1d9c226842f05f20b9475a8eed06ce14a43908ee4885f0bac707838505d21d9c22682ff0b92172c21787211bea14a46f447678b9609541288e311b3214a4aa58e24870b0ba41bf83850b922bb2226ce310a524d1a174c2e905d7113417585bb820e0b8c024949301190bae17585bb1d750ba69ba8049011a0dac17181dd0f320ba41b286c90ece045c35087650de11d9e1b5879903ba0ba41b28049011a0b8c3b387e71b9d1d9e2e485cb06d61e640ee82e906ce1c841b286c905c60be43788049011a383c2e487651de23b94776852917d90ba61748e0f0b92172c172842f0e424d243b38df91bea37a46c9852902ae2aa23b3c2e905ca10bc9a4836b1c1e172417f8e351c624d1c2518529155110be6ea82ff1c0d0ba61b582e30092023421786a1089a1d9417482ff05ce54146ee42e986d610bc3508049011a11343b282e31b9e0ba4a828e10889b113472083031b9d113617f83011c0510be1b5879903ba08ac1b3820505c6012404685c50b8e382c17282eb0fca1134a53880306020be47b08ebb1e5a3c7477c842f020e50ec30f861703561d9c16e83af0b723dd43598e930e6a190c14492e890070b941758049011a0b8c70887e7820e524a3f2c36b0f320774115836705ca12f43f242e586d6012404692871d6a330470882e51c351f967b683011c691e6e17b93908f2720d4333478b8d5a2a1a38fc2890a551a86350871f1bc20be46f2471f85fe0c1475f46a19c2a373c17d8e1a8cef17242e585a08c07054c5e245bb86023842175c2eb05ce39022d1c2571ca91686312846e8aef14a4270887d1a3915d671a82ff1bf111e623c8dc308f63d1a2b3ce051e491526313863888f311f423c8dba8a3f17242e592ba89f3393c1298dac824700d4091934d087913862949300841717142e4820b2cd9126624e93188917171c2e4894d1c0a253c6fa444d8b92172c24892ba87af185417a964c82db05b471843ab8b92171c7528e051e650ca6a7f8db4831317242e38eb71c0a3d720b6ce991c2104f64a38b72823f258471a40498092122a06ccd2d0c2e4f84ad64049827a036408f86770c6e18f431280490931047e06c811f045605b409e85950f2607743c587990ede06241b383290662113448f8da8865301241eb4189831205b206cc3ab01b1062627083270ddd03660b680491c1e04f42ca87930f1617142e480d926ea53bc2708d2f0dde0c9c3b78961098a062206cc5cb2a96047c01e822b0f3207741b3804901b217142e3967906520e3497d432984561e6c0f08ec31d9a3b1470a84730c2e56b443587bf05660f541568ec71d91047e08f8328875704f42ca86770092036426780a529fd047e0b68049027a165408f83ab0ddd047e08f816d027a16543c981dd0f161e6427c9349270e0d9433b831b0edd13e608f81dd0f32592c725411f82da04f42ca87930f164dd4a7784e10dde0b8c193832b0ede19dc9c3863d1c0e375473284710066047a194c32929c6367422480490d1212669ba849e86530ca40b681dd0f32113499a882306ca12643139387049a092400d80d9055e50aa24cce4b04ae381a226c1e103ba17142e481cf03ae4dd424c89611bf2053c769432982da) (ReplayFast.packedGroup 6 0x287a305c30b2cad0dce1b986a284031bc473186c30d8a080433c45cb8b96180e301815702a240ba301cf8d02a63dda2e5d6351f350876308821c80cf2f942cb8bea808f011c03345c9808e508a2e3c0471281171602396b88b77011c3234587808e161a134c04704d115de0238884814f011c0534541808e15020dec047037915d602396b68acf011ca964529808e5a6a28fc0472c09142e02386ce89f3011cb58424f808e093a25ec0472725126602392468917011c805442f808e4d42209c04719d90fe602386cc8757011ca2e4395808e182a086c04702190dc60238cce8653011c98d42eb808e4b12174c0471241082e023936e8403011c96541e3808e4c2a0f0c0472549077602392a683af011c3cf41ab808e078a0c4c0470d9e554a0b6c047032e4aba091c47b09a6014c44e8504823f011c106874d0eae19d49b78216811b1bbc6d086ea80ab173cb3a843a809317cc254404789320154023842f0072012404680ed05d24be2023c1d70c2e011c25e842f0b9637b4aa58de92b5a11cc269886b0f7e21dc1ea8e431baa5b3c6ec405583ae01543079315009202342668e3c80ab12f40eb842f0b96552c02a84730aed01562e5842f2a96126425e81d700aa017498a8e251c5210ec269886b10ee390c5ad8e0c80ab172c217954b023e01542bb411fa62a381a02ac499262a12f40eb8e2908764bac1ea4047893201542e5842f2a9615d425e80471e7e3cb426981891eda127468c4047a6ea075c08f85cb085e552c2ba8035008e10f443588750f7e227c3f581231e6e3c84a6184e12a1e3b2472c81dd1d49048e02381d7006a047c07c8575087a21d43f5881110d620d409185cb085e552c0b694c303123b14a778e25104e082c19383151dca0e54750418983ae047c01a8575087a21ac44f88770f7e12f429484d30472144a0b6c1d7006a15d421e886b10ee1efc9ba85cb085e552c25e8f2909a60f547218e652d9e3a2a08fc0550b9610bcaa5857503ae00d425e8047023e183c21f886b0f7e21dc24c816d1c1e3c9479984d307aa190411c84a91cc2062400693492a6a3ab41a684f90c063b420b6c49903ae00d42ba811f087e21ac02a8f3f1ec205b40d5411f80aa012404681e10b76047c70784c11eb9078602a857503ae10bc0f08f611d323aec0b6886b28b200f4720416d81ee12f402a85cb085e552c79684d30aea011c3df883510ee0f5411c8e6f02da0b220f0c5cb085e552c2ba84bd1c1e3c9426981e110d61efc43b82390402062475642398bee17d417541e19c1e15d40eb9459262a38c20c4c0f70b9610bcaa58f250aea12f402387bf106a0f541648e6102db0cfc9a4411f8b76383c799405580aa075c3098575006a142c220405582da075c3098575006a110443588770f7e172c217954b097a0124046820100aa062475084c107560fe41ea811f2d9e391a02ac1d70c2615d401a844110e223f443a87eb10d620d40f0842f00da011c2e285c90b8e1aec17280f70db2544c46382cb14d21b94209823903ca1e8402a92811ba20dc46b7420190ee1efc2e5842f2a9615d425e8049011a17242e382bb1c0a062479284c107560fe41ea811f2d9e39820b6c1d70c2615d401a844110d621dc2e5842f2a9608040b682070c860ca424c83f9897a17242e383ab1c860fe426985668653075c3098575006a110443888fd10d620d443a81e10852011c35d82e501ee544c53486e5100a104c3d0823500aa3744550416d83ae184c2ba8035088221c447e88750fd621ac41a8047009205b435d82e501ee231c16586e503ca50b20b6c20103ae184c2ba8035088221bc96c887111fa21ac43b87bf0b9610bcaa584bd008e047c76383ab0c8205b433286e50d3217d431e849d0a3e134c175c4a90012114a0b6c20103ae184c2ba803508820124046874305d606b408f886d112e21d440881d7008e05b441386610b9610bcaa58575097a01b476383ab0072028c959832901ae122a0b6d31502d908060eb86130aea00d4220887111fa21d43f5886b113e0784217806d008e03e435c92c72c925964100851314d2079439d9280823f047c74345bb809202347ba84c11e7d13e67b68e0f1eb10c8e1c796a283c310bc01e84f9064607822bbce25007a10ba28fcd8b03ae184c43888fd10ea1fac43588350aea00d40238f290a3e3c9474c8ea10d760b9402a8dd114d115d60eb84bd085e17242e5857489f312f40eb842f0b92172c27c857588e211cc23f8deb26ea3ca227cc0471caa075a25ec4bd09f23d1a285c87510e21fac47e851e89f313e4285451f83ae00d40238049011a17142e392c71d4e5922285c4bd26323d1a27cc49d085d075e0eb9375097a3c42251cc1f2716309a24cc04909860232217d375085d122e2698504889b07c437d88bc885f12f4226842f03ae3c42217c42f1b864c5471a80470872127c22492d508f3094c72a444da62a38d46e18049011a17142e58f4708f2203c2458a6d089a011c696882704a639943568f69051252f4745448b9e8e4c5471a8dc3008e012404680d709923c4436d86891cc911e698a8e351b8610bc0178049011a089c26494611e2111362648f10885f11c428f84791e510e561ec86c105950d9624f86250c6d0bae7768e991d350ba600d96d085cb184c3cd42c189ee2f320ebc049099202320e7d38706d1)) (q (ReplayFast.packedGroup 6 0x21f626184b910fa4bb4aeb427fa62a2bb431284671602119c558839f073a0c3c13f4b01a52a560c5df4aed9f4617347df83d526023f0429384c31f92173c2b68fc6804f0f641ed931515da1d8485e911f2206081c321828b21e61a2430780ed262a3e5c35880d7214e014458b91211602189401394ab22ae0e7c55883252236054481a4b01a14e035c887861f16012c5ea45863b09161d443754b019f2e429c028860f08522444a55886b22ae20141cf86bb061e4342576c0ed055e0f6c576925320322c040268051279a45fa580d31501ae1a2430b9019187652aa576c3d9262a03b415783db11965aec06b8a9b051218448da8aed280644fc57fc05115df094ca554aed85120a348d491b51d06184498a80ed153603bc35886a901d20abc06b953d2376014ca55825704a6466c89f866f0c4e4d8c1aa851f129e12640eb887d15c70ee42678755080d1b6617281510db10f6ea60931507b203b49a283da95ab1cd43324ab18a6e0e7448289da95373f0c1448f9687b7337c1ed8a9b155211ec87f828923612aa67de82891f212a6e803847b24890f6e2408473201a3e4c1448fbe87b35aec15794da879b0f641e68b5707b62daa548c419042e26e41fc95ea870b429c8688f97221e0e1488c4a8b8e0e15a2541c4d312f929d6319820f0d621aa45ad83550036283413e490188321c1c48089f58ca6075a4f9d02104ae44aa235cb1715dd09ee80c8257223d029e10783b7073e029c1678a0d0f1e26e41e1827b10450ede0538419076e0ed44fa43bd8832051c38381ab077a075a13fc40508d650e2053c41904fe029c32989f294e72a7c5518383156129b63118708879b0f341f38b5e94d7251454d43d987ca0fc41ec8ce094c71ed43b54a6189f20fe419d496f87be0fac1f68b6a924325bc490830121152976a2794f0815302a4aae4a5b864a04aa16dc3af05b61804a914a578abe32ea529c9b906d1291e3ad8994948b195c10b4983941a101a4a4c949150d12660fc8199016612644c14a3ba60a27f24a4c9490c6d28be2458636943f189c378898294371ea43894a198c26185cab79130932b13e4377472b878e1cac4ca4a1789f21bb250ac2cf080d284e1b08363045e1e3c4dc80a50cad284630b94aa941f1c9420349a5934a3fa2412c82525a5283620b81d71397078c4e54a058cae20da501c483090a481a4ffc78f13fd26c64d880a69403418c90a921d240e4b349a185128b7716ec33c43b78ca60eda4ffc657137127f6398958493f300e4ab685c693ef398c33c46758cea26e24e7c0af016e00a42038179139d27d60d589f386ae075a1dbc3b704fd27b6285936888db011c23649eb99362d2c64f94fd193127a637882468ebf1e3c1d983688eab1d543af47538ea6279e4dc81d693c7018412649e1a1d6431c17b902e93bf02cc4c149dd83b2276e1b3836913af0c3c1cf454f8a9e2f2c5f08a4517b90b061608a3a93ab1534b0449d3841609324e8c35503ad273e16a83c693971cac10b4703971a1c0c10b437d99960df468a41c1950a294c5418a57038229724e4ca7f0b2e2a124e3c539035527165bf8d652b6e35b24cac72f042d054e4ca8f8302a640824e1c10d26d11d7e3af81d6938306944dfc5df03fd26f6a2a8ebc93770ed40cc840693731c143808216936f00640bd85908ca319440eb49b383ae0f1c1fc870893630ed40d549a98ea61d740eb49a78da21cca4afc95f134e3fbc2398fec934f11ec240922686fb0df457749a5a416120490d499382ae264a4d1d1ff1fb212048fd49a19f72466c2409196933b07ec2b7468381461a0c13e499baa7e4e0c2194999801e1ed43e2876a92e318bc50c48ff91fe25c24cac157029e42424c9c14f20f126467ec961d24012626b648720849f08ac01f81ab045e093a4c1c24d02e208bc0d5497fad760a0a4bec60f12f72b1c488497799fe13bc53141af83a6072c0d749758346066c0d5497392e60f9c1f28b8091ff0f9c47f49739a1a0fc45b24971945e0fc4535496f924240d2232c0a30caa4d8423284b892db594c1cf496b963a0f941f38b2a92d35b8428249678d564e1a4b1d2050616416a49fc86d09a624fa45ec8bd2471257e9168ff308ee48a24aec75709f1256654a839c92ab43c426990ee86070c0c87e4951820e00a24a7c0ef01d206aa0dcc1b90af92536132876892870064442429b8536250a2adc55b1979163e0bd858e92931d4c245458b8032162a4a3c18b0e8e2d52490c2ff060644821bacd0106ea3342279c7470e8a49ea14dc29b1242314214dc29b09e6317a4a1ca471499250631d839f073a188cb34492189ee3152489c615006637f2473c6110c2a425a463c2290a891676463859d09de2cd2463cc49167a31f456295ef18e122f61859074913b122c31d48858ca212e243ec589097121a66798a6090a700642c8484d88064742425c2f305fe4752411c1790051200e9038153210118b609f811489f713ec3164085810a556a3f3cddb0da51f960ef891320611e8624091528f3f20dc38a479b8c2e56b23ccc0cb05591d9e14f83168de3019403081aa8db300cc219887111fa21ac41a80f70d761b641eb94b30591144e35c8512810f016c043805905d51b6630b95068d9f184c9cd46cd85ee54fa351c8c7269a10ca350c197035519de06993088c8f157c3d595a92572) (q (ReplayFast.packedGroup 6 0x97c09a8471262a1a6406b8f911f0e36547ca860f085e1bd449a8f93057e0ed40ba8f8f087621b4437889725b21414284866509aa1e9439c83e707e21e0cb158b48926b0f542698968913b0a343088299293e0abca47831701da1b7ca6d86530c7e0004238869901ae24d444e849128f610bc15f83b502f206041dd8175127e2ac4b1c91db05c60bcc8379493099d24fe23880d722d24584488886d10de225c96c85090cca173c39a85b922d52276017828d0c220abca6d86530c0218fca47949f08e21a6406b849f0d6210bc44e8ab12c72094c02882e300fe1f443ea87bf10264b645638665244e1cd41d78e6323c5227607780e9005e0c5caf0931501ae24fc56a917122c2048c44e915295ab014c18b897d09a657cc8b28257113a455249fd4db0c02523ca4f820f15aa458a49ac28d0c220a64a4f82af291e578418b80ed0dbe0e84a6d86530c0218fc00084710d3224fc07486b101de10bc15f817903020eec49a83b528b23fb249ac0a3293e083c435886f106a4b64332873513763f4405a802908c229b40c4833f126a3fd215fc0ef057d24fe14682af29b6194c30083172bc2527c238869901ae127c49f80e90d6203bc2178b1b167a015c58e4b3d90d62254a2c850509a6400258ec61f062e1efc40983d508aa2b1c7f8852704a229b41db8fde9637536c300948f293e083c7f78ad5876a253c29c869314d924fe7d48fab1f5a00dc49f843e8aa3134c2a84299800211c498a80d7053203b454d8ad5220642f414590f3214e014430789112be621ac8ab883529f60e741cf9121067e0b8c187832521a254fc81a4ad5851246d4558913e85330abc0008471262a035ca4f94db291e578432980ed0532440c8538f9700a203a435880ef085e32ccaf9886b22ae20d41ce839f06a20cfc20283b705c61a0c86886670302062488c4299800203b414c4ac78c3e11546458527067e29b214cc28d0c220abc18b86df29b6194c31f948f293e11c434c80d705322c6c0178ac72c72094c02882e300fe57cc3ea9229016e4b6456a840a958f527c157948f29b6194c18b86df051a2c6c8b38ac7076a10bc02681b5129d2c6e7f983b5085b03bc21782bf929e011c0da4299851a184410182af29b6194c31f8317291e527c23880d7093e0a640178d21158e58e412995f300fe492491492410fa210b41d7861f102620148f282bf19152b1e14682af2bc24c5406b917322ce57cc07486b101de455c44ec3b707390a6610190031fe63ebc804842928b20ed41d780e901de10bc30f886b129e3f4c40285390d761b0480d829920250f6e0179145237e470c129812287b32c5c7d9900d0c8a4042000d4c100010dde349839c84ff3e4c7cb8f891f0e2b1c7ca40018d120002013c391071633e2000d34504fe4c54000910b01da3e7c01886b1215a0f648618761004e0abc1ed96bb01ae54f4889861f06ee191488b80a5098612e444e80b727aa2d6487d46458c8a2b1a1bbd0ad1f3e014498f90e917be2f2c03f837714174bbc3e84001a68a0002465ca0b0a09000613f83db07b2009c4659315216e0a2c8768643214203b455486b10ec2035ca9e90ff0c3e000444e8ac722012276b5d80a5097202dc4ea891d0ea222724eac40b080e0c3c4fe4001a142014486e9153177e2f7c5e5833f071e0904a70800091974c543b093450c1e1ac435480ed11964c5434c80d72a7a2c6c4be89112cb657cc954886b10da21bc3df8835112e4b6428485cd163a0e741cf89d5167a2d5c321828b0cca2d4c349894096a727545a9895521fa1d045afc4c321f12d5e85c90bf2b464c025a9c2e3067e0c3c19284050ada44b481c953f21a52cf65a590a9061e10142b64b1d8c1e244443587bf262a2c7459e8b4b04aa42cc14590da96974264145909e967b18ec24586230ea2285c198831b0b960d8c2b68bbf0a4e427498090de963b2c7412a90b321d610d43218b2b95de554258ed099215e428c3218aef09a642ac26190a496375aec98a8f931f123e1c321828b158e3e3c7ca80a5098612e405b8f9d15de3e8431d862309164c1c3a8840695df183c3a08d56958f027426994bf07a909fe344827e9257134c56394588d7b4684143920284ff4d1406b931507b60f6413f86bd005e080c01382af2d76522ca9e962f16362bbc92291b922ea10ac1298ba300fe2f6413182610fa2134c3de8bc91026492c0788c8b014a12e419f892b13f92bbe30b86d915de1b6e8a2828722d91b66a7d839f05c60c3c19286db229a411c8c486bb0db229a258dd62f005e01b498f8bdf00fe2f2c3e887d9102621d458d924522ea482c1bb8c8a9637185c48846bd8d1209fc076900707b60f6458b82871ff64d1430b8037262a403435e899b873a0cfca7d839f204e0b8c18783251faa266c7c146bd9f66187c02b8fe9263e2efc5ef8bcb067e0e0c35e4b1781da3f2a13fc68904fd2c0612b83012c6d2b8e115803f09322b8a13fd34505120a3434c96bb11960f6c1ec82af004e03b4acd827f01ae54f407480ef160244e4b1c825317be2f2c5d18bd90f5a0e0c71b841e96030a2406b897d156200fc89d8aed09a644f405284b9073a02d4349943515f200a2558c05115612bb6144913b2c9e014c12b95f29563094caf9427f804e0f641ed869901ae3ef47dd843f10d621b43df88970a121414268868904fd) (ReplayFast.packedGroup 6 0xe7c1ce902b13fe0c940d48a0d079a42d2037d31500020a6403e808308e254f411d90b7214243fc3229101014a01bc041823b262a0a6403e90b72142000423890ff0c8a4404052828b21da187c053806d093e596ca9e80d70d321ac435487610c66250c217823f016e26b420087350596497418d8331064e432c819915321ba0d045058e8c85970b8c14590ed2142187c2158643040e199447087bf1026201498086b30a4e29b4563833f22a6095412194fb061e4a74130910d1036432a11dc001014e01b424f8083262a596ca9e80d70d320a6403e86b10d521d8409a863308e210a4307897d122257cc954886b10da21bc01287bf1026225c96c850903e208ec0528943085e1bd416582070c860a2c33287350f4a08fc4d68b4b1c2e43bc12a861f09b6136498090db100a04ec1ce871906ae4c4c0b0894e847f029411f42cbacb604d470490992172095430f84db260242cc09d839d067e0d5c121894f1cda05843fe423b8d32183c488886d112e14242e6965b2be625f449f8255086a0e7c1ce81b50516255418788a8836b42ec49a90b8814f020c98a80a701da3e42053d315010601f414c800108e21a6406b81b501da029c248823b1f350b1e0528633128610b211dd53b10da225c28485cf09863e72053d31501da3e241458f8f0c86029405387610c6611c4a9e849f1f2608ec037c6050422038c03784b904c227f44c0423baa7a1ac435480ed014a1a644a1842f016e08ec11fc2c7129e14e411f427f845e29b211dc60f01ae101c39a866511c223a43df889b2602142429385cd0ad106d630793150106029c3b0807d053200043198471254603b435486b11f1209fc14584911f1e51ec7cd81b5047601bc41e898f131a13b43d685cf131602dc4cf896484770e840768f891f2a027436f8429040a28343c782bf0cae0ec410b8f8b0d66142c7cc8101087621ac9508835100a09d411d82cc836b4c540768f89036a038c0378938836b1d8436f80230d621aa431981b5085e07163e289ac836b1e3c15f86570332085c41b840709f211bc9c0801d2ca1008e077801b004602b428f8407036a1f1421740a781da3e1a041c28d0c220a2403e8299000211c434c80d7010644e48d180ed2b363ef4b1c825300a20b8c03f87d10faa204c44c92d90a0a134405b80af0802102c39a86650be618fc4529445098612e419f8a3b28ed020e144807d0532000431984710d32035c01b945910ea21b44378811112e4b64282850901062ac405380a5038a12448a085cf0986450a0e2c28d05122ac489b803f0d32516443688970a0a1344435883522762bb402995f3004a08544a1839d29f60e7c217833f06a2451c19291332a7e40fa053c28d051244dc2e686110d3244f432084d30cca44ec39a84912282173c8a181ad08160b8cb038257038a593a041c29901ae1a64000847128b221b444b85090b9a21bc96c8875102200dc146828900fa4c5404180a7092a12447dd8fc70b9e3f240d684c305120a347dd86110d323f0432086650e6a102c171960704a206340e2c9d50b71029e03e82890106035c000847105321a64a2c886d112e1414268850910de4b6443a881110d61efc01b863301da367c7df849f0d521ac449a93010a9a3f0429380a5038a250c053842f047e0b1e0e881792c160a3e05a8028847f253c1e3835d13650716a2c8875102200dc108806f107a263c7db8e551b360e0c0fb9618814f029414486b10d520a347dd8d9f0c22000431993150d32029c4a78199080e1cd4332863f042e13e443e40a7816e0a241468fbb08020b8cb03825106ee0632041c0ed1f4501f644e8299041e527c05182af291e578418b80ed0dbe0e84a6d86530c0218fc12f80010c6611c498a869901ae1e0c053849128f607148838e1d21424404358842f0dea0afc0b083b502f20eec0ba90ed219601f42f885ed24ba1834041915304aa0b2c2e7823f221214141638895206620d4177828e8597142444a8835051e0f7c1f58b66847f441c2e9823f2bf10b1e1959492851f0b1c165833f020229b429d9104847f0f94988886110ba241c417870d1cda2d32041c23f01062f341f28b208107135c041423f97a20f94592408380a204d423885d5047e205c3eb807f051e020a11fc051288a08fc1a287fd1cd901f68508051062e44042489107041e11c4416915304aa01f426a88cb07ce0fc45b1407d8dea387409a847100fa142444b88e30cca1cfc27f407d8dea38742489107041e04d42e984ff0cca238403e889f02a2154c1ce90331a3a24049b6910489ff1d0c39c83e707e2236427f8b6880fb11c447088e9106a1f5c03e802b000a00b4014903308c24db45369105067e24c2416c47112d61cd433288e90fae226c03f80830a120a3e01595bb08c200a20e2c0010922527c157948f062e1b7ca6d86530c7e097c23893150d32035c307897d122221b4437889725b2142433287a5085e1bd415f8161076a05d44b480512be64aa412a81f1038a1d1c1f383f116d2157c58941c5826a0a3c8788e1721ee20b426b814d038925a6852909f09ae1ce41f383f129462d22053c2af062e4c5434c80d701d21ac407780a721fe428449a9100814f596c15783172bc21a6406b897d2be624fc12a8435073a2be405a80a6927f428c26990a48f070abc18b86df29b6194c31f948f293e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c9b186332a7a083407e8943098610bca3e8a8a836b4e0c16640fd855e4f34032822b007e253c35886a9003a006c3199363041a029e4ff880900fb283400c80b7030501860308023045600fc10680010c664c5405182a900fa011424b947b01d20abc35880ef11762d6c9b1948f077a093c300801d016e132453a8a0d0aee0ed4a0095d112c21bac81c8335225243dc8e8894680fb008c05182a900020184115803f08e24c5434c80d701da03a415786b101de2d6c24f9363291e0c5c1de86f1016e0cfc53a8577076a06040c4807d014e15a49f18972814f3e3c876895512f901f68818f9723a6434488c860f036a2442030c023045600fc10680010c6601f41579363279a006c00e806500c21aa4358894f016e12fc4ff8809141a20ea030c02300fa0abc9e6806100ca007400d804d26c60cfc000863327a20a34144953d045600fc1068471262a1a6406b80a70d521ac44a780fd128610bc1aa835b13721c0438384b30a4a08ec1309197231e095c173963684c30a24a2c95f310d6085412b88352316199c8ce423b85122aa494a8fb71f8a081ea2c82e7036b4e0c33340fd841a035c4ff880915c63eec8d191a51506469a053c2af279a0184032801b009a18cc9b193d1051a1844144822b007e0834238931501ae46d454d91a92956095c35486b1129e466c1aa880912862b8a03ec28d00460834000863308e2035c05182a900fa011424d849728f603a415786b101de22ec5ad9363291e24041278601009a29d450683b5099250043758961247a48045808ff680fb01f4157831680fb01f401180a305520a34308822b007e0834000863308e21a64076849f01d20abc35880ef11762d6c9b1948f0aee0ef4300804d003a0194378833f14ea28341d583b503021494053802f01ae15a4ae885cd27c61424375889703be21b497e82571685029e06b8b1b1fb23f447fa8b3d05ce1e4a03ec023000218cc23880ed055e2d6c9b18a7500220abc9b180ef01d208ac01f948f0aee028c146820d262a01f412783b523a647fc2d192288047008c25f80fd000211c43198023008a126c1d380a70106125ca3d93150d32035c0da828b047609840a6820684c342a48888645222908ee1458b4b046343c432290ee840f00043198023008a126c1d380830d52125ca3d81250c0202bc3cf8960836b06d484c40fd800218cc011804509360e9c0538083092e4c5488d90bd0d521ac414590f301fa071425f8124838b00944c341258c66085c32b87c50e5e26b207ece2b07f2142c1c240a7851a0a240008023092e51ec1d3953d0936011431984710d32035c0538083038a081c07e80e3107a00944c281251319081e25f9137234a24d48d340fd804612fc00080230936125c1d3947b0512029c319804501060714238869901ae081c07e803f1cfe24d473d4207a38246f449a914081fb1ac435480010c6603f400080230936125c1d3947b0c66011404186a90f1e195c41b8960838b471489f816984a659b2053c28d0512000401183a709360114157863308e21a6406b807d01063efc7d18935097e3f02041c6b10d520abc107949f0146536ca478601141a01bc4a7960b104501f635886a9262a2a6c7f98db7041e028ca6d948f0c020ed4506894f00df08a413f4023814e4c54041876100fa0a6400084710d32035c037849128f6008c85b91070c860a2c876814d018205a42688505112e238cb36915329f655bc88686650e82130c884416980fa4c540418761014e035c34c8001053201bc0118491220e42dc14590ed28f6053406084a10c8611241578471058e066426191090b9e142444b88e302d2454c0e2866529f649720e2c7350e82102c193910c82d32f445928be7180e2e9c3d681e9112654ba0a6c0e3107a00944c782610f5a26344c080b70b9e13b44b2899f13150306000849128f61ac43548633018203f62178a0d0389030698a89ff2cda0e748a94023800201bc248947b01ae1a6498a829900fa020c05386b10d521d84157863308e2183c4be891109a221b4437889725b2142401180a501fa190c145866501821cd416389431012053487b85cf16bd0536052860f0852124423880d70332101c20583a103020ec417184b90c0202d44e7804d08c257cc5368a1329ae0c9c4b089eb215240e4869912d0462206a07ec0d70d3211c4307891110da225c2848491262a42fc2e784c32181008e14c80d70d320004238860f014e244443688970a1221bc96c886b10ee25f4018842900de124498a807d01061ac435481350c664a8c33287a50476081c14580c100462d2c8788e1721ee014404e84d509ae35f42ea85cf25521ef438d90f902a205340b4903126263c2430e850d21e90306071883d004a0304342958d01f9008e06b9315000211c4319829900fa020c05386990d521ac403784910476183c488886f25b24a8c332873510da225c284886b10ee4a844be84d1006201b43b0827500a257cc95482550596283401184070166069c0cc85cb129e0c76117839c85974c543c782bf13fe195c0cc839d042e102c87286b309f20b8c2af92e721d509d63d28735214a42a404e84d71afa173c38d90ab035a101c1d08a0d04ea1bd4a51423b8c1e244443792d90d324a8c332873510da225c28488750fb200c484c90bf00a20c742e795f3255242cc860802502a2) (ReplayFast.packedGroup 6 0x5ee0bd858c8597503c2b442c792de2d441f38b54857f02b405982a9883208bc01481ab021e0da214cc39d05c20cd213fcb091616165c5884275845a4d4a133c7ad2c59098e1d989ac84c313e437542199afe08641bf838715e1086610c8cbc848327146854239a81e15ba10cc391071a2b32103c4190d5e1a9c338875280031ab400041b5951a2acc55189cd155500960128f9e83131b6c856416996960a241469136804b00947e5414da32a436c1449202824b12044be412386ce19241b440fb891215b2060c0c11f120a2c7c740c185120a347dd40a783c25742030c5fd0dd500961438ffa804753042bd4001804600040309315014e1244a3d80c1004a00040308023262a029c248947b225625840008061092a008c98a80a7055e500c248947b01824c7c23080af016a00a4421839c818359b489540a780c2029c0008061092251ec24a83a7004603040b490068183035c98a800108e2008c0308495092251ec07d8123055e030418b821901ae0004238802300c2124430b80fb2b0251ecb369186824730ecb36927481f700dc98a800100c2125415780c1062e1244a3d802308e2408458b82871ff659b44cd931e818300040308495074e008c23880d7018200fc07d81111b8d030606b800108e2008c03083a7092a1b7c248947b262a048c09284cf0b2a06240da8287018220f4012814d26fa2632060c0d7000211c40118061074e048c36f8189040e02d405784910182035c0008471004601841d39315092a04940888239009a098211cc00100c21244319846f0052210c1ce891f2c9d062605a80af01ae0004238802300c20e9c07786b10d5203a4157849128f618cc10794db291e180450682bf02f206041dd8029009a11840c48a6d067e08e40b4d17502d2496a11cc61728b20444a55886b229a460c10a87928183030492d4207836a0a1c36d8111245506d68dc8111228904969298c3b28c645fa091c00108e2008c03083a7092a03bc35886a901d21b7c1578203092251ec3199019200e40448108429006e5164435883510ee02dc05780b502462c5c143809d1afa3fec0a68571024a013400e8461008e1ef40c48183203a0ec40808fd4824b11bc0148843073a247c7f4412381de1ac435480e9092a18cc10794db291e180450682bf02f20ed40c083bb00523fec7ea846105da29b40c4833f0cce4072088c61715fd018601180010c6611c498a869901ae54f407680e9055e1aa435880ef00c2447c71d8f9f2226014c088820d26c64f3419f801b003a1bc40919117097e250c88580b7085e00c41ad87071372435c259818303120e8489281010d8206d421e412389a60cfc71d8505112a1efc41a887708a608e472185f3218612a4a478577001a0e8416690d68223008c98a8061215a444c88f800108e21a6406b8935222e12fc98a806100460abc06b8699000211c488f9113215a24d488b83172186029410280ed1f3e014c2158e3b0d621aa4a9e86332216127c01880b7016a130c8978123004a4c7c4a18377085e253cb05823f005203c4088810f224a435c21e86c110d621b444f87bd112e145413382630a1216645a341238062014ca3c807e81fb58c48e64083a38e0a1c91b407d92264222030c2af01da54f4011800108e21a6406b8061092e51ec03e9363097e50e4041802f12c249d4933926f09a6048c2828257112a488443b8a751c864732041d019201a40442a8902080fb018425f80010c6603b403080450106008c238869901ae01f407e83db040e094c0924207a2f245ec0e2c4d30a0a5b6c721412581ae1a640008471004603b43198061008a020c03e80fd07b658bc017849728f601fc3ea88990a1204940e292670b9e132493441c588e21914b36926e824b45e4091917a81fb008c000847101da18cc0308045010601f4b17802f092e1ac4354931501ae498461d917f238e3d3493a807f050e07143e89237024a1efc28584e124e101f61ec901880c303bc35886a9055e03a4076953d00460004319847101ae0184106822b26c64f3401f833f009a006c03e8943085e0d541ad8707137212cc0c480fd005e09d490591e724ae095c17395e70ccd03f68038fe91faa081c80e407d81de0184115803f055e4f34378801d003601349b1820d0d621aa407480ed004600043198471262a1a6406b80fd048227fc03e842e848300bc19f822b007e1ac435484710d32523c1de8a750aee0ed40c08189048209d4922924b2416095c09142758c2e5164a55886b042a095c41a91d70cce487a120d2532436474c2d140fda0324034803892b2021018601182412c5e00bc15780d70d32000423880ed262a018407e831704c245d4922861f04a601fc3e88813288a0cfc48f839d2415090606b8699000211c401180ed262a018407e82af062e2c5c7d9900d200e0a1c30f8057006e51647fd886b10263ecc4cd931f1fd2090419f891e84c3185ca558219a63e094c36c86da81fb03f4017962f043201fc3ec887528b24914925893522e9086610c825322ea45e48bd84d312f503f67d9900d126a4042030d25324c230ec8bf90190c2e015ca55402380460184053c2af28050186011822b007e08340008061055e4d8c9e6801b003a019407e86a90d62253c25f80a6847742f414590f2814f18cc05340fd8046018415793cd045600fc00093d1093e)) (q (ReplayFast.packedGroup 6 0x463e8c17158a31c41b087ad03de1bec212886110ba22ac483882f0a5e2a2422493532a7a317a1c1cabb151d0d8663e8ac518e21eb40f7813b27b90d161e78b40859b2b2c1f48a8e8553316c1f48b3284eb0f8c1f08b4084ab16541e4946910ce5982127cc1518ba30cc9a9423f958209d455c40c5800203145ca41439f1e595c7f640c581da050c06282af00021a641db8fd90d5a480c11f934b074e436c129915126c61a2424b824e847f3f644d191fb0062183c21f886f25b2363c972823e849f50e41ae9200847f465418b91fc838b071412b8255213d07167c782511f4d050e0a18689028605641ce841901da031498a966f120a10bc1ce8419073e15bc2b5947d03fa10140a382d1059e147c4a785850336060a0acc0010a9a51ec3ba4143828608fc00088d5055e54f4319822b007e4d8c1aa842f059a00643e28a750cde11c4062839f02b20abc9e68011044a0074115803f26c61ac4354826104d259542a582cb0259056606280010d32035ca3d8159246648bc8d581c5246108fe98a80ed028608fc1ce8af90a9a000412780e901de000446a80af016a0aa2198cf7d2086094c81842638f5a107a127c6f5158631b415b8c44847f031407681432cde0004a3d815883031e3c5024159873a50e46394143a62a1244157940301da0314b37947b0002569a062c3bb01da1aa406281430002235415783b7047e093c19880b702c2102c20093e30826060454c86f50e0e0d741d881592afa0e1463e4159988e2af40ac8b30849f000446a86930086049454a83612af2253a11fc143018a03b435486ad055e000405b840b08024f8c20995a70dea0edc0218125068a08fc2ca8a47270106ce4a9840a824b00fc1ec825504a2365a062c3bb0286000446a82af018a04949a59489074e18ec344953d0c46455c1db83d9049e06cc3498366849f1ac4245934b0d5251ec9f194a704c2098c19c41b38eea06cc1a2412580020edc09241cd88f643fa092c0ed018a050c0e6812528f64f8c1de856a824b15bc3448124839b0abc9b180ed018a5aec356814300021a64127947d27c6503c2038c530742269498a94db09860f348ab87a113423f7c30781cd1b1d093e0a180c501da0abc9b1856f024b0004a3d8775262a5912062c6b10d521ab417181430002235415786990c6603149a59489092e51ecad383b721ca48847f29645005e18449b182231522202c31f87c2818b050c07681250c66000446a86a9055e1ac4548863f083211c435683b70706500c9e6849f0022006c062824f27c62a2c174424f8002235434982af152210641de856928fa07f4a07824f1362101c1dc84c30cad0e0e35680010d324c54149d31f079a183c33481e391d2089c48894591f190496157936301da18cc35681430002235434c80d7076e078c1ff93e30f8a569c0928293085e4c541ec4293ab4e0d1437a88371a5608fc1498c44847f0e0c9be8b13157904962b4812483c700041db82af26c603b431986b10d521ab40a188d503c60db41ed854d092215941a28c45271616542678317016e02bc98a840712860f6411f8a0c87b700041db82af26c651ecad38c3322b1078e00083b7055e4d8c31984710d621aa4356869901ae0d740928491262a54f400083b711aa0abc34c80d722ae4c7c1ec856904c21734a3e940f0b4a55bc2848407112e078c47182171b1e4b9416b8339289e0a0425c9198824b127c90b92092c8a48847f28125044a1344008846e87b300fc6d382531c250f368a98fda877b57044d643bb80022e521dbc3b7189a0e2c56443b7871a0e4455e43b598324d4c6304383989a4df463e435ba94a088a120c25704a23ec2103c84726a506ce0d9820704810a4e14981f706b61664633435b967e2954597434598920a4e60b8b99186a31f41168292836706cc2e8834509de310c6308a5518610d166208c5914aa30ba105c03f0415081e9c5967082870e0ca7d835b02860dac00088d52cba0e7420c820727c60d14383842f0f8a15ba1a2c54d0f6a15b43e28a9906890ec66138c25165a16642514385989a2cfc63b87b30b32502a1bbc46906ed0e0e1ad947b1532050c3da836b00022354157839f073a53ecb2e830f0832081c1b4835d068a1e3c3e2839d0d261a244ed43458ed2075c2ca86f5068a55f499d8c7c86b7050c1ff839e83c717ec300870903c506ce2088c2d188231345c781b31825050e0a182af016e102c203841706b651f4a3d87b90b4a0e742b587072c86500c46e86a9279a0074134435b828615bc1ce80b708160c3c0a1836b055e0da41ad4377a80651cc233435b86ba00046298c4518d20d6c20895af28d24ea42ce8c628483310499d8c548287050c24b947b0002569c1b58c4511aa1aa43588633016e101c54c8a0d0dea55f41204369927a10121aec0010a9a51ec639435ba71631120a1c39f0d5a03b4319835b0922050a15fc019085d050e35886a900022354157839d083203bc07483b7057e006c0a1960b06aa12644c142bf81d2106435886a90002235415793cd057e1e3c4ff823f13590d6e15780ed093e500ca3d830f00020e742028c73016e31a46378c4518da2e546a58b36857f03bc00088d5141a0afc203434598e631246238c4d089a2af2013c02715ce0e3457d433582460e72198c22b007e03bc4a7869313d10b36125801b1285) (q (ReplayFast.packedGroup 6 0x2fa446880b7277e2ca44ad8c028e035a649cb9222868f09fc02190e50096301c5568c0517a21c043d483df04c607bc9008861120e0d1c5e186ed17f21c1cac185b3054e467c4d4828924411bb648b830b28c9165e60581f1181a0fb4aef86dd0e1e2c9c91185950b2e1bb47938c008e07212c09790668e0330145da894b1812488c33089f724411b7e13f82b9008643943b192210512467c13c80b708011b6e3308bf68db3028c151c2a317f91b568cd921b0512438a0d8c25703611b1685f828b21ed194655b8073147d090612086508c5f457c87542dd8c0209e416e884c8a8b4b0c94685430a8a18bcac740dfa91a037a353d0e50d4e4882357cfe704a6456a353c289051a467c4539200826f1b1421740df826e086406f8b150d4d091e36a8247280609240a296bc8d4f010c344964481bf58fc911963f00864394326812b20ce0c2c65e8bb5175a2a7c06f8a388c73189431c4651916a3e6a2adc6610aa707dc33e95fc826f010c10c864d026e154c2ad86510c79154e10c8b150aa51a8e7c68fd9051a3fa2342d1d1037204cc33cc96321b519d655b8b8900f23082328d0e524020a3435692208aa7439490083072445043e08782de826f15fc7c68fd91fca3fac1838136877758942128d131aed0ace1dd82b1883609fe15982b0834b09fc2a981a48c9b000431e46498372308a1ddc3bb0c3b03b4048460582921baa118d0b50462427a1ddc3bb073d17f618396148bab22f487945d3807253543cc43bb81da0e742bc849b0d5a18cc35886a929a60164a6a89b505620eecb4a85d1859e28343c789b904f257ec34843fd94ca0ff468345c7a4a2595c88e45599a06342c2ac8aea8b6b024c4c345a7a09a410c838864520e50ace00082b28b4724243f2459d92e631bc62283e9166d16666b393271ab115de2a98d508aa30b4cb0b44b188b612c410b41a59c9235620cec1a5033a06aa2a7c00f034e5ba21ddc68f288e0eec267454b9a2e25243ae86788a8f06840cc81aa8a4b29dc2b44379a93a0de461b410f8216043a28ac01903ad136e26d87cc8a1b0e2c569411bab86046a282c64d0ca113fe5da8baf09ea2eda10cc21914e613fc1c795ec89ff26bc5ea418f82922a1a08dc11b031d13c620c89e689df56cc4b044ed87f61eea26cca090dd513563828707137212c423744b9867a285419c44a3a5d63dca244c3e919b511ae5bd8b770aa62a5a234d24f2cae446a233c68709d5009e0138aa487870b3c1e181238f1e048a166c9b90599113600a9376885b52d4961442b8cea59744d443f18f1a32021f5cc69149213dc62e40878036021a0dcc96f03710f8e01a86a287c3184438f4233871e08ca1edc7b109e10f663db85a687a30c54a82420b8456082a1dec7a926e508ce2ac82328647156419143bb8346066c2e343b7a39649948c292730c8a49b21d8c305060e41b21c4c3b72ccd095600089b504a90e0e490948086bb0ce4073833c866b0d7419a431f80d24d9418f437d97ea2f3c1c78aa686c3257c2a7435d88d60d161c583911a290cd65e88c07071e2ab2166d5e30f910abe66c837c821f043c0d542a98452151a13ac3cf19c509562838a448497571c56495ed189908fe28381d6845b1c0c0eb4207957e316462d8c41071230820dcc2752bb2313a0c5c7b50edd05d68b390f304a63fca0aec6f1049505663a1901a816702b40598028826f2b3c613400180020eea062cb3f07d2320a000c001188a0564a3d854d28fa1ab406283c9000204dc2da83b702ba07bc63696190dae298c393966082bb0f241c182af151e3314564413782b251ec2a680c5079200041db8385031605d415482cd00f207bc5038425022e21843f7881d120e057412e825b026e084c1158c6d2b7a598438887130dae1bd419a833c82eb056400083b703160e14a3d854d28fa165435880c5030a4ec456181ef084a218443287ef103a241c42d817518b6320c63c80790e221c4c503815d04ba1de4a8b81b882eb07bc21288610fde0f44629807902ba04dc61e841702ea253a0c5c00128f615941c28ac303de1094430890718da5a7c632415984aa1ac435680c507920004103818b076e02dc54c8159047e165499d822d16ba0abe36b824f8e4e298a11fc3c90ede1dc439386d72c3233a20c5c207018a000405b82a907b20b3403c855d0f660e2c503933b0822062c2778b41166a4ea459d42078d621ab406283c9000223541db82070f8a1dbc53185950dae569c116d33b158a332463e420780020edc31986b10d52031446a8385016e2a641ec842510c21fbc483824f040e08b499d839d08321c1c506842f00322cec1a28adc840f00041db80b7018a0f641c28a99084a21843f78907049e0b341b082af040e08fc1de839e849f000406282cd06ba0ec4127933a86c300041db86a9018a0db41b0835d26224cec43087ef120e02dc166824f07610ed61c5841084ab0004622422d80020edc988885d105e4cec062822d09b9093e3d9860703162cfc5a0874528c908b606282af00020954a12824f2b825982103c001076e0abc2a68c730daa509411f8c7d182e2b1461a8c5f045a081c6b9423fa622217441783b50abe08fc55a43b5983230dc11683b487b3571463f43bd8a9a0da41678b5d0abe33a21d8cb3907d231d2094c127025200a21c2c7ad0f4e320a1b0c35d055e) (ReplayFast.packedGroup 6 0x1ab435486b100e20b8c0378545000226d4025849f04fe247cac185d126560ab49b084e908de3a8c26781a30336011a085c4ef07f2042a2a2cfe521ca4564b22802f08e21ab491092172c0e201c40787bf044e10fc90483a7097e48341ea92128a770ab413f406fa62a01ba15fc6a90d6200044da82690a760afa0bec001136a180437f8a0d050501be0378960823326d40348721280613a426a8504819f0a7c13f406f819e1ac40be82b10d5213e43568001136a2c5413086330f8a085c217870700de04649468657097e127a037c0cf056200044da8b150d521ac40be82610f8a10bc38384f90c66085c31f87352cda1ab434c931f04fe247c0378657097e1512037d31f0e6a028c1508545136a1324022876f017601bc2a3454588e20f343078d568a2b133c0528884824b04949aa82890c050dee1c8837b15be288c27b8ada82fb2c5406786a90d620ac40be80710c66258427783f90d521ac41588001136a247c41292c30e0e14542914501ab06247a0bec2b1019e00044da80710d621aa458a89610c6605f411682170da213be19c80ef066d05f64b08b15019e1ab435486b1056201c4300817d03ae1414174872d09de123423084ff0a02562c19e4501800226d42a2417d8c02033c58a89612cda1ab435482b1000226d4038878f0e0e140424f8461251a151419e817d0caa065426781ad021505f64da818d0302130c0be8a8100e62c2a2a2c0410206049c05880288a0318044da83a7008a12fc32b80a32566231c2d693790da60ce227fc5b9099d126600a955486bb0044b6c42e1841a0c6402081e125a62624014410b86720d7417080150042042c4a780ba819f59b406796812bf10fc6145828d21650aee01880351ef5033e98a80cf2cda18f49c386370c4a0aec24f4387a62a0cf21a3c27f057203a415643458562040eae8944f020a040c4a7942a866b1af487440a7834e010495982b1014d0b6615880ee857713240be412d866e041ca6440ef834e010452e812d01d203bc0f0417da2ae173c35790e6819f18f40678153a6960d92067c0cf09b2033c31b86250c464e1caed88ad141218f415889612b66117c2a187250a3607440ec814509161d642c882b904fe0ab4055828e819f033c5854119853e091a067c153115a345cb3680cf12c255ec6b38661068a0ac4038811902fa559498f8fe90c4e091c2a292b52b1e01cc15281090022006c54084990259098e05284ce82fb4c7c90190e9048e0a7c14391a0823304942e58263051206549aa40cf82a604640be8a090c7a127c038833d008201c419e8337020e1dc42d780ce82fb054c68b807107fe0fec19a817d04c704942e582892a464d520bec2b10572029e07780e9014d033e038833712c2118496180cf02fa09fa0bfd52305590466456863d091a576c31b93870c46258422f81d904fe0ab4022811882a718dc312863d0996127a092c15326b10466051871481bf1b9c2f886e081930a5413f407181be05fc34c800100e2092c0928fe5057600bc10982632c8a1aa43569221242e184416c834700e613dc56080c902310d1e0008a48823311c4904849f08825b944378119233d0b6656280731499098e038824b024a0aec0bf80df173206ee0008a3708e2485c27b8b932c461aa40649208824b569c038c2190376010c038826302fe000406f82bb2c8a04943568a2115ae488490b828909ee467c568941516b506ee038826302fe2a7c10c812580020aec35886a90d5a4884146920102560b62038c2190376098c0bf80df008659b4038966d08e20d1c2e78ad3024a1a6410a90e70d621aa435690e90986132487090dd0c8254ec307886f25b2199439a86dd142e43aa1a3d0e3042a2b4a038c00115ae28a410a8f8d00e21aa43568347091a12fc272843516050d1e874847121ba10fc43888b312c2149c2b1430d860e47fa131c21904c6012c021817f00023f9415d86b10d521ab491086a7051a075c90086f502560b641868cbd00e60adc528430d97ea0adc5d542d9a0ce012c185884b24460fe43774263843205fc021966d0376157c65d855f000208547c68073150106eeb36817f0086000465e821526fe3e320bfc17f049606ec10995a7057506ee0bf824b0376098c54e41bb82fe092c0dd83f1061a2e6a0ddc17f0496037c23881bb04c70c340bf95a683772e745c48b9903e2157c31b95db270e18948ac920d04c606ec45c872884c72e643fd85012de628da0bfc26315a6010c0bf8d7f05b20c369c3964485b3098c52b8cbc84c705fc13182d91afe0e1c58c42d984c605fc10a957b0575098e10c804302fe085415d826301be0b6413f8b0b21c62154460967c85b305fc10a82bb04c62c3a15dc04321c9077607481dc84c705fc10a8263025e02dc15c42638086180a0bfc21901be09fc0bf8cbd176a2a7c5d58085064613fc4608bb282ff59b415c804321ca0d1c0bf8c0b155e2f4c2cb87ab07be098c16c886125ea20fc48386d70c121bb41868bfb05764b4a0bfcaa72cda0ae413f83470e121ebc021870105b24bd436b860920ce05fc381460984fe0a54071804321ca0c1442592010d921d6c3a886090dbe13c2381c1f10f5e501c5f642d983e2439497a86d705b2419c9b39287177a1c0c1ef81a724010b66025830510964804b0782d90216253a384c7af17aa1fb498884f510ca)))) (q (q (ReplayFast.packedGroup 6 0x15a413f82950d324c7c1e6860f0346045c6c788e111d24a841138007088103be293827f07920ac4356806f0d621aa41b88001136a05f408c82ad01de07642ba82170382133c25985050a66280415f8bf08383130c0d681c082330ac44da80ab099e56440d6811882fb1ab434c931f079a05f400082a11836229c4dd89c7085d02ae32a80ab128608b214ccb9d171e0adc54e418f831a063c018843d10d621bc40992d902e6483c651915c852700044da82cb2b22130c20382c7141905f60c681170c5e0a24321817c838300044da8255003213fa0becb2b02f9063e8bb920a82fb437c85990e3213a191487040db80de15a4356806f092218cc358847106e200044da86992b0609fc33b80db02fa1cd43e2876b031e1b5c5ce8b8f2d1e28da0bec3712b06036c15886ad0d621aa400089b50d3209840be8b4f263e0a4c31f8643106e045c506952282fb0ac4130833707f20cd206dc27f0a4e0ac4356806f0d621aa400089b50d46053405182a102fa085c13c8653085e1bd429c853305d6036c3b7876b132a0a6400a85b72565036e37582d7140207049bf83cb07fa036cabe4335800226d410b863f0d320a4c5ca414d866a0fc40a64379a63e0f3430794e7087d0dc62a6806e86cf07440e9806a863f1844472822285c33fac1858f7a85bb0df4b408aeb0722342a08dcaa717ea2f3c5918bb117de2fdc3d6935f09ba046a16bc337292a0cf2160ca6f1a4a13dc68c42bf8582019c27b89c88467529410f41e3800226d420b8a0d0f1e09541fc83c0831f4c7c1e6866b0c1e078a092c94514d62bcc1e78ae4822f42cc89a82531f7101be037804b0d5a063a037c11700de18f4000857f0712574c7f241178096049408b82b9099212da08bc12500960524222924300de23541c482b1091a4d2c3dc86a90c665afc13084bb057e102c2038a0d058e045ca278edb118e2b0c6328c6d04663112163c4b90672065416b818114d90afeb10868518450496025806f093e18940928637262a189413f82b100021ee435485eb2d7e4cdc0e58ea30292130c274846f04c2040c19e82c7055a4a3418f8825057d0b1e000827f11aa028c95996e502fa0054ac1821705ba308a09bc53f138501be03781258562012c09b81250d5a152a09bd3150c7a522c00087b90d525afc99b92b11d46072c13f81492b22101c52e86eb097206541704125809604dc0008125096d04de025827f052a038c98a82b10572020426187b90d5218cc0d684e91d460524264840b080e127c52e8261141a16840ca818080df01bc02581fd000218f42f2812589920d92037c04b00de118c15c406f80de012c2d8808080df1e2c158810300dd0206b5f82b880df01bc4b5837d13222a9a037c04b057209fc3dc85e3026e010c10c8ea3099202040378b5b01f902063518a030102053409283ef07ca0b1a040c6a325660a7c015931f079a10fc43a89730fb2264486d808122a104de15883870dd62824361813686c71a2c00096c928550b8695a82ac85834df416041b188c201aa038c62508d9012e03882b900e218dc31295db270e18f40d8804b2de60e2424f9217269601bc3fd40718d5a01c20ddc6ad057101c6038863d0362012c03880010afe0e247f24071a62a06ec313863700e206ec06781b100960b8c34c83891fca4884872919f005e091e30882230c8623920ddc1bb009606c40378b9d17322a745cb8323171d0906a2a827e837706c4025807105c606ec0678247052a11c41c48fe5244243948cf802f0c22088c403880f2542089c487843f242612fc90441bb88e206c4025807105c601bcac18b9d17322a745c587ab293a5534550864724424394485963911a2111c0dd8b9a837b13ac06893cc8363012cad341a380021a6446a80cf0146560c8ab817d042e18fc149837906f62b220a9c48b042d0466ac984ee80df0904b22404b823218f40a981a3099604640d195db270e22b468b806f00e20114025834701460b3448f41a382320d9431e417f8d2e0d8a025cd170096439491086a7086218dc1469523091613b49004119a62a0464344817e823305fc13f82a50d1a033c00089b500de012c35886ad0c6610c448f80fd1836068c000807102fe01bc06786ad01fa306c13f8431123e091435882a50d1a012c24f811905c20ffc2a3835904c20ce207ec1bd01fa0a3414491aa823306c4037807102fe033c356843108e2000417181ff06e2046472a836724b50466356811922550dc60de8e5501fa0d9e14491b6837b1b1489541b180e205fc03780cf0d5a10c448f86330d6209fc152868d000226d402589f3036242fc14590f7183604640d1c0452ada06ac1af822f085e28343e280b1080d046613f891f048a18cc35882a50d1a11c400089b500960b8c24f910705c2183c2e590392cb2448c285810d042e0afc08c417f834601bc038827f037a05fa1b1c0d3055906f602284cb0d1a00044da86b12d76522c10b8623037a1a9c48f840d059a0d9c1b180cb0142028c0e4837082ff09fc34681a3000201bc025807105c65aec2c88027123e05fc2bd95830a8a306c31282ad015211b20bfc027123e15ec5a2854502fd16467f290e52c8a482472a8481242d1516ac181d926561c141b341a380de01c4171854500021aa40d183a7136a011413f891f081a032c15680a3005208bc03541a38c66) (ReplayFast.packedGroup 6 0x137627680ed262a436426e945910d6204c3df803b23e213ec8a7962309de47ac1ea8ca323da0a5418b82b523260a2435691f889df03b424a968489bb00ec8f8847108e61372276c4ef0a0a3f5c27683a723d113b627d914f262a436412991f10902395417184ec8a0b13bc280c0ed09ff125401c968489df13ec8a791eb262a436482c91f109fe1ab48fc850123b214147eb825308f614a4403880f0f7e089c1ea84ee8a534c5486c86ad23f2184482c80330a3b0884285c2e3073d141682c84ff0d5a47e4280850385664762280d31521b2184427d914f23d6015c01991f104a2521c40782270a023f5ca4491e908e610fa280c47b1ccd13fe8f584ff23d214048f594891fae47c423d84fb229e015c98a90d920b200cc13f82950572328c06b95468a0313ec8a7931521b2094ca448fd689ff4c5486c905923e213ec8a7847309fe094c2bc8fd689ff00cc30b844110d6204c0648ca289f713eca6a8fd689f74e1c13f862709f618a48fc931521b200bc14f91930c860a2434c91f109d647a41d3863b092e47d41ce943918e61324b5f44fb8c4e09fc14f9193052a53547eb84fb0c5247e227dd31521b2476412b802f0c220a2410f8807101e4a84113890f09df47b498a90d9005e12fc8f891e9090210fa095c1a703ba04aa276c39f04324762275c60f0902046226ed68523d512f6a4491e8897700e4ab692d101d612f2259c6f1256912260a986ea866f0a9419b446f8eb21d3c51741538eb21d3c27c81528467184411943ed87da06aa236c287183904de09b81aa887b1ed43a686710d4a25740a942eb887a0baa231c55d09f511660008090888f0e2c21242eb8aca116477d82eb09d50ef63d784f511ee0ef221ec4590f121e5c2b28a58820706a408142818502075a151d441054510d6048806e8863075c1a885c4882f1d1c336440d8d82199c11a880088170bdcaa143fd86aa0922042cb8f173a2a740428b9885ab500c16a43f1816e040a140c65305010fbe26584c90ee10fb629a89c287bf282437743dd98e6598a1e7ca7725a50f3650c925c8797125ca6043c1a3920a2489043b3854e27421d8c4b908150e1e30987c6818b03141f383e5170d0df63588504837f06fc06e437b8512468a08ac9b50052045405d40d5813e03521bcd52915250ddeb1e8ae886eb1a34315430980e62baa0b8c5a1093d04960928073066904560b8811483ab0c241ba416d83aa05b202ac47f00a9046e08d956686e31e9cb5442ab8c9e0aaa108c21112a107e60fc89de866f083450f41818f2e06020b6c1c702d90c261c78cc6819b1174066410b821659fa151c2a303ad0c0e369851d0a461014152810c821707c408542ab8556246217ec30905f70cdc17d830320610bee17e82fb20790c2633c83b121d60c24817430d861a2c7c17e830121e50c3658f830d21c50cde17f82f9060241fa19ad61b145a297c1e78a3481a313a4a0180d085e31a1c40c42ef802a5672066c0cd09d50aa6a278edb05510bae0e592b085af1edc9d24123859e048c1e042d5880a0dda165c74d0eae28ba163c74d0eae14a2116c22d20ea48e417b91dc857f00c401a8f7681a3139c27280d10c5508b61169057061247c2116c2ef05e2422a09ec13d045a12241d083dd02790336066887e8577406c1299180856f1e1c4664299a20645cc129900285271ea44788a1a84eb33bc68a83cf170509564ab839c845b09d467d41cf9372073a103d2c92a6507ae57a8bdb00e629ba0e6d2c312c10706454839c83731f9ca5741a38baa17f489083092069046608c8668832b2dc427b8b6c831f09943b5417daad619aa08ec289209d046e08d81cd1f21046e23984811f25039e5b28d050b363432015c74101b5001e35682dd000e01bc13f83d328a9001e98a8007281e00ac097811d00023a8c03793650a9a1ee4354827f132a039c08d85b125da1c9c20087708237102c08d89a51346558c1468648823732c4103920521d60a3491240e7800e503c097811d00de1ee40008565031e001c238940f025e17340008699098616942d8840b02360f3498f91570c1e0aec21d886d112e140c284843501ce08540dc8c3923f9039e2058c2315a601cc351402b800e503c0008ea300de4d942a687b90d520ac413f810302fa15acac1802b099e17a405281cb01760ab400a84650a66161a015c007281e040c35482e30f72000434c84c30b62098419e833901ce0f241d9819505aa1a5415686f5019600ac0d189a51342558ca858289063d068e67a8a6f2d1a349a0bed40f0f7200042b2817d031f133c2f480a5039602ec156801513da11920bec5650c661ee42d8826105260cf2012c0c10049036e06d844282e7527c4fa9522809721a467b4007800e15bc0254119a5b6110208bc11717ae0f7c5dc411787da0f9c5d5410b83ea07ac50e4007800e01bc280856881cf040c08540dba5b605ca003d31505621ab403784910c661ac4354847106e200044da869901b60f2413f86770ad2001c39a87c5085e08b437a863f022e0a6435680070d5201bc2b486b1000226d4158822d085e14e45c6958304fe0a5408c87691382039c261825481cf09fc15882a104f206ac0ce80e709de100208cc6990e6a18fc08b8765099e19540c74117879a0de4077c031006e3e32003c6ad00de15a415886b10d5209840778b9500de)) (q (ReplayFast.packedGroup 6 0x9de13b95c306f10f8e29892ba875b01741c3c0ed27090a2e1459632809f1204016c6bb005a0e1c3678a690e761cdc43588750fd6013a172c33f0739059601a8386809f0f8c17281e5106a102c0b286cd01ee082401a842915c2161c1d6854b009e025c3de458792f2213a2bac5710a4515767fb90230e8640822a5c7f3121a56a229fcb0d15fa2bac21b8b0a811307a4a66404d809a0222219c0f100510e1e1c384328a6b4d8418b8e45137914a695088350d760fca1bdd34b20dd0a2e145828d06f50a2e85b828b21d9147627a955a8107020c88f411da112047481a4335866a40d40168f96894707c41de441988321c1c174445391fa2492223c80d11fa203c019830b0d72329c9f841038562040a215c60f25c903360f78446803f007c066416d83a605b21cac2b1072908fe325938e82f300040bc403f800226d4115803f0f6a08fa05dc0410176106e0cf82b10d41083e34685d083f308340fc40ab841e02aa1ddd311077506962e681a48607106418142a9add20aa208cc60f0231033600880cc86cb1894b43418f801e063a13bc1e503ce07a45124229857205e60768453257e08a40bc863d07de0d92114c17927d6083c03792bf08560e720bcd6a10bc209fc20d872702f21edc517417984fe09dc076841b045218dc05a81788453083c2b480b50451114e32585a927d61d343ab83fd891618a21e0c57900dd0e9e62e86611a7d0d2e1e0927a866b00bc0198f8083bf077c3d587ad19ed077e69987b319f1024619a8b8509fa04f2033d315207a0244849834b212e1474841806708a63e1424181df2c4614d482482b901ae0442048c3a721160d2c84b851d210614a4251843f10d61efc048908700ce4c5481e828920a214fc248908507aa0ff482480d7111914fe033863c89471474841803109450e9e28e9083211614a42298f85262a152c81e409180ce024424886388123422c842853f08a63e141a590970a3a420c294860f03be588c14483a720a202443b390488a97588c0efc25304ae077a1fec51d210614a42298f8500a64c5481e811107fa077e82481df20d914e623b8ca30f9e24421a5d31508a61474841908b0a5240f47c2834b20da095ca2c8e5510d60b8c17e82e710ee04ac2669095098a421c29c93bb075e414464886d3211914e6b5092d720a23244846434b9f0a019c28e9083211614a430b81df20920144129834b2955147626590970a7214742298f8529821234842805308e2019c9a5903d11ce0e9c1a592fe8a83125c0374539a982125c229806e8a3b114ca60849700de114c7c2934b207a094c0ef9048874f0a2428e905080cf422c29f84531f0a019c84180310d5a425c294843f10ea20443078541043e14d429c406780ce4d2c81e40678002152c828804509921ab405190970a8212fc843864108a63e1434c8d1b051a41fca2092ed01764f1c84a908b281e0e9c84282ab09a6019a2a5c5410d5a425c32184531f0a1a649a5903d0a8b0a2468d454188a63e142a0906d04ae14fa2a0c4531f0a077c82482530a7f4c5481e41df88a63e14106862704fe0a7c153938720a21ac43569097262a40f4017853f03be28341aa839c88db189c31441df853e414415282a70cde189c14a8e010a824c5481e854520fe0cec0ef846c8a8b114c7c29315207a00bc70085470c52100484b88e705c6190c1448223267e09ba29fc2890c8619bc70083a104fe0a9c152854102560e8c29f4541869a324c00e85410d624e1a29fc6111c0241fc2a38401080e0b8c39a93c104450df61be8d168a3b00bc067827f20920a541298ca31026201c28e45399f0a10e4824800704a6142e2858e548a6b0a2406790508a531204251cf8508a7114c01e903c88a703b427f845309a252248418617006e422c842945508e64f4422084a32091114e1598593212e5224841908b2a964214239809129aa4122048d06d006e185c220886b1026084c12896231caa322c14482e305fa0b9c19f905105b604aa024c8770f7e014c269804908a5021e01d80ed0122022415880868a0b0ae413f868d05590fd63d187b107e9105e01a8f5e858f10f416342ef8c1e105a045c2ef011615bcae8805b00b207ec35045038f3a1e243cb86a50b75139e2b886d289cb0a8413f406780ce2f9a155c4e50556139a27dcfeb05ea3f3a0bcc0e9129e05e42ff42fb85f627dc83e44bd84fe12f413b82cf0f2e1e44af443fd84ae2842105c78f0f0e082c1fe44ed8abe4cea25ec021002609dc3cc43118622010a242c63d08f71a2400343338c2a00bc1808257044104ae276812b01ae0ccc8f4847b09ba47aa23dd31521b212f47eb802f09f6453c129812b01ae01448f884ed066647a4a5391f5090a14a403f412b8256140c8f54333a62a436427d914f23e212f47eb8481022104ae276812b23d2529c8fa84bd1fae47c423d931521b200bc27d914f0a0a476419985298fa21efc1ea84bf23d9141626484cb23f247dc27d914f262a436425e8fd704a613b452d91e10ee20a343a38b9e825712f47eb91f108f613ec8a7931521b2094c2768eb91caa5164b1182e310d61efc09583d523c247b414684c523f1140e27d914f097a3f5c98a90d904a613b48f88eb90a0647a42408e552c460b8c09591e1051a06ec8fc450389da137624696f0897b12f427d914f262a436426e82510a05) (q (ReplayFast.packedGroup 6 0x358c988886511a2218445587b326760dc469d80b716fa256c6ae85950e4a12d400080c7016e2df407686932622218445587ef10ba2c346b481871aaa06c405a80290a36163a0d8c2450361061e2de81ef081e04ec303852f030e136a1b8c001161a2304a2a8d55089214bc6b4432383ee07bc5854293883a0dc41f28d6b27462df20adc001028230546358b9515861ec4066838b10c2218c3f78881103a23cc1918c5305260f6c03c8c5d04ba5154ae98449090e56540ad4323800231ac3d88ac3172a033443188f310ca1fe4430890703de0e2c063832303fa31b4b4f8c6511820ff42b284fd18ba1edc2f2839d0cfa16540a3961f09c20fe41bb859d02c20642191cac3071631a4561800108c22304632832318d911866348c6b086e3172149cac303de574cb418c6c851f55ec3ca41419a16038c64a864d000234243d48aeb0282156468186fb05ba1a04224828f1a0e515467e8c450cfa0a4c33093e31a190a3e57580011a121ea434084490b9a51542514141818e230427f839d028e128c0fe85652b6a05041de8461051d128e0008d0919fa128c57544ff800234244608cfd15d613f4251d5f90946341a27ec0ed0aca01ba218cbed05d62f8a1fec56528dd0f7e1ef82b58f6a0ad217ac3af0861079e2d887b72982125c2f1412b93c2079c03382f30255079e17a892882972cdc0f481e7148503fe0a5814f01fd0ac615883fc86fb0ac41be408b8562022a163c2b1058d04de158813682a70ac40a944898562122221ec2b1087911be158846e866f0ac419b43f185620fc2259c2b109650a8e15882a283bb0ac40ee4431856210c21d9c2b107650576158815c89f30ac4517426185620982270c2b112e902ae15880aa89830ac44f6410f8562043a038c2b100e10676158819c89770ac42a3448b8562298222ac2b10ea910ce15889f883f30ac40fc442f8562274a205c2b10de10fe6158894e84030ac410040478562011a1f6c2b10b910506158814084d30ac413443d58562159a1dec2b10a3d0e4615884f8871f0ac4245437b856210ba1bcc2b107f10436158810c86530ac419442e985620ba20f0c2b103c1075e15881d683570ac40d5437385620fb21b7c2b10f6a1c94245404b86de25dc025436f809613f467f433b8562065c094819f008d0cc66ae8d6b1a1227345be4325a56a001a18bd48b0dd50bee6ef935727f63582178c30100cd05be0f7816e85571e3c4e5421b864a0e7a0dec6e9042d047e15884ba822312c417840d1a62a0cea034d455062e0aaa02bc68b28aa06f2024c04920de5304024906f20ea0444839805700d2126c24b848d1efa41e483884d301a2132483d85cf023e5afc9c3411f94f62f9c0398b028223012425f906e80af012483784bf009241bca448057066241d4022806920e604442388497091a41e483885a709a64acc15584c9248641ec2e78be682230124a60906e80af0dec024c11f1efa535408f8f7d007a410c17d90710c3e015c10d903106de21ac3df84550a4e41d41ea90730092047c95b8f7c809341e427090770a420124b2b811105c61b1c3774049809241f4144853520990dbe01b8049087e41f217dc11f1efa01a427f421b823e3df4238861c823f086c08f42c980da01ba10dc21b00d20ae210dc21b20f2120c109803100da012483e860f0d321aa4358806f087e21bc96c82cb209a0a04198850a8437084c018806d009241f43079075090210fc43792d904361a6435486b10592095c198905b05024134165c2891b1d0a061588b5b053e006c105828085931ac4354804920fa3954b1182e30512413405182b500ce5a644cc824f12fd0ad615889948437084c036821b270e0cc210dc04920fa41d42408031087e21ac409860f00d2588c144904d0436124483882b5111a0a5429c90428437152431a888320861864a6d80512a81044610985a32cad01a683a80d70c9a03b47be8471262a40c4034906f0222086c821407f800218da034c64d01da3df498a9031005e11c406b848d20e2014c10d9043066201fc3e887bf07aa01a210dc001270d01a625f9072809341d435685790d5a132c837931520623df4024848120b6095c0349387208501a615890310c2e10e47be80510cb2003ca2c8e55043621ac17188130d5a012482d82fd13260dbc64582fb20e2124416340499efa012483786ad0a9218e4838847717b64c541984049a0de11c40dd817901da41347be806920e24c54164903120e6516404e886b009241d2164c2b1037603b47be800101ae11c4837931520620444821896706e62a1c16584c10ed901a6034811fa62a40c2034c2b120de11c40dd80ed000201a47be8179209a035c0889459208621ac43b84cd098a41ec8398c9120ee1b1c08f8a8680d33df406b800f00ce184c98a8911206221ac0888835208601a49469329067e41542d180af016a1aec21982c8837f01d43f887e1037e510a0f8c00116fa2dfc5918a9707221ea45b281ef019a2184483969f16ee07c45bd83790e261df4b328a7d06ef00045be96dd06ee2e021bcca9716460e440008b7d0f52033443089072d3e2ddc0f7854d0ac251bcb6e8b6f1df62e045ba867d2cca0dde3308b3683e32dfc54b8b23072200045be87a916ca033443089072d3e2ddc54b838f0abe07c40008b7d077a4fe45ba87cb16dd07560ea83771609) (ReplayFast.packedGroup 6 0x183c02987bf10d62442086c02f04a6087a045c005010e022c787847d1b61022e002847708ea3702002c087111e0014428803108ee0432002c0ed038621ec4448141019a00142968087111e26d404594b5058e224439a8717030e5b1c0b08830828312742388087111e2144018810d80a621ec3df888910d60432098c7570e9a0ac2086c5c30b7e11042f7860f094a1c5c262865c810f5304238849b10a205ac26584bf10f61c5c0b7865c800b001444780871146222426488310b86132c25f87171e1a1972043c5bf0b825b0c080851101e20334448804102620c840af40058b8616fc2e0808708ea0434288850f000a06da086c5c30b82228443c87c110e2113c22885ed29e9022e24e80ed0115021e043886b0f7e227cb61810c810f03342df85c103d25b0c08085110a1e00142f886b3088211dc0438d911b460c843774087810e2242086c3a90282043424e953501da022c6e941e991421f0402983a910a222843e081c3828254d43e941b7801617c4654845083630e3c31d41a589ba223a080c6c10202145a0c3c5bf0b7a00d4307967682df2224b63416b8b8617049c6415b80b6016420d40cd819a223c264815a819b056c20a80cd0e2e183498a871d006e4b8443588772d8e0586261865c82b7105406687171062056c44796cd118621c43cd80e282b720c40668717082a12fc45f865c8283170c2e08456826b170c2e0888710ee1f0443594f508a10436029885081d3185422340cd819a10542df85bd098a1334265816b0cba223c41896df111621dc461886b0b3e4b343cd874511221c7419689d881c74c5438e40cda8a205e432c81350f02170c2df81b703861ddc35684c509d2033453c87e31a910336b5084cd2775014e2e185c100a611dc22840c786820b9c3a540b5ad76522c00786eb2c8e054a057c3df0de502b60f99690802f0a5400b40578922125c02b849d000d01fe1bf850c802f05040ad8017174a01fc05683e5016e2c8a056c00117e62a9c5f881ef27662194468846317b6218c47987b1015a2f8ca80969c815b02dc5918bf111824efc967895b17dd01fe0a0801702b602b45ed8aa703de00045f987b117ea0b742b0962510c2218c48388f30e264f8c3be807e815b050400b8aa703de00045f987b102b62fd416e962510c2218c48388f32d3e2fb421883fd0cfa1edc03fc6db2c3d005e0ad814101c619340b780af00fe02d464d8b0b1ace0e2c2aa866110c623cc00b8d390cfa587a00bcb0b0716155442f882b1ace19841f380c728aa13a434b845b08ba128400b8b7b015a07e4148825f0559005e585838b0aaa219442d8d67278a005c6ad40b580fe0504071815b0c9a05bc05783230f62033405a83e501d209fc42f88ed118205842cc9457277e15dc58440e9828205bc05a815b00fe033443188f310be23b443288d101d24fd45888d3f071610da074c4f5074e34fc26f877b2c3d02d603f80e30282056c326816f015e04340c380e90169061e6508c9707ce156a086c07f02de19340ad814101c609fc06680af06461ec4460810d02c103363d880cd08462c420b0c86511a2176405b93bf05f5043605b846a816b05840c380b5118204341f393ab187e005c0d2410d962216641da40b5821a154c05a41878cf61a5c074810d0fea058633080b71701043605b859c81d313d405ac0b716e901fe05b814105ba0004071815b0c9a05bc05783230776218c4798861120e1cd407680e9021a02d42a6806f073a051c22f807e816b0504000815b0c9a03b40b780e3015e1cd416e832307762184483886311e603a408680b510ca234440e87b12d06286caa686d703e21df437b86f90d3e196432f865b2a420db429f816113f614744f2416182c2235c402881511f61b9410a838126ba09620b0c203040a0962086c2dd06461ec442a85692d06286c037877d0df61bdc37c839f0d3e27bc4f882e30cbe196c2fc40e982820b74071815b0c9a05bc0578c9f1aca03a44b0933b08224cc427a965d002e34f2074cd65118210dc69e40b58b2a050416e800101c6056c326816f015e0c8c1dd8861120e03a405a81cb02c2043426193b882c3165416e87b1000214fc0f885ab07ca09ac0b384ed1ab503a66b2933b124625843e5967c816b16540a082dd0002038c0ad864d02de02bc19183bb10c2241c07680b500de0e741cf931501d2043642a933b14361bec6a940e9acba1c1c96184551e1203a42a885ab021a148a05ac16f02820b7400080e302b6193405783230776218448387b10a9a15a499d954d19362dec66980c707ca09ac0a38160815f1ec416e80af2dba4e8c16b83d90aca07c42ca83e5276a09ac4308167120e357c584969f1aa102be07682dd015e02dc0f8859d03d24ed443287f9016a15342b28187160e58a45874187a76a218448381e9030e35b433089cd1abe5494b32867d1a79061e3d8969f030d02d60fe80b5096e01bc2ca831d032203a40b0c1610355061e2a685652afa35643be866111f105be326815b0002050458681ef071605bc1498d6910c21eb448393e3016e0cc42d284b70aca5a7c6aa416f80020504586838b1ac605bcabd841082df050400080e30c9a32740b78b0d071602dc147416f8002358c0c38cd52af60004586838b2622218448388450fde1ecc0b78d691ae61bf45444187800255ec0008b0d0716))))) (q (q (q (ReplayFast.packedGroup 6 0xd601a80332ac105ee46e8568821b0a2412340818102005e00b827e8103530424b84c902f60204086417b899612fc06589b52982125c2468045287205ecb0180a30302150ca2781b901a105ee058879f118e18042d686d326f20342086c0cb07de132c26494c10936125c2468045021a02c44b0806f136a09fc18e817b105202ea0bdc06f262a03440d781d501fa05ea0eac9b5019e01ac01482d1073905ee5618c6f14922e54039855c821b4c5406583ef0996132425f89b52982126c24b848d08e20114b10810d02f60bec1a292b31d4603443b98c9318e60eda086cedb021905ee0ea858d02f6189c1b341d5936e162c1ae810d8a420342065c9b52982126c24b8045099255b406592b309960ae431986b100de2534187872b080d032e08689b52982126c24b804504fe032c25d82b90c6601bc1a9831d01461412086c4bf008a55b426489b52982126c24b8021093253c40d0827f05720084319806f066e0e74429830f063a2a54181862c813b48dc3a0923481171264959879880cf20cc0454015a0c6005482e948900630f2c0374015a62a40bc033906b0b263dec00a869908720274018905b050e08a4825406780ce3dec24080150d32043498a902e821b183c7bd891110ea204421c803120b60a3408681f880cf005434c8578802b075400a906b262a027200ac0672096075498a902f006e00547bd848109d6588c31f82531176410200ac06720964c54817803703aa00e4277905f08e610fcb2b886f05c6005496c866b0e6a1bca0eac0672096028c21c81d520d64c54817828d20b600c47bd803901da03acab683ec83ab164c21c80672096043ea6c80070451019e21c9315205e019c144828720d6416c2c980311ef5019e98a902f006e0274835864300ce046204ed02f0b263dec240962304a611b4820406788e211cc9a2905e806307a404e904b021e084c82e803103aa41ac21f828910ea2044033882683ab07540f8825303f34e1c82041f1a0ba00c430b844110d60274825810f0426395409584cd20d221dc26290611afa32442b886d320c90276087821320ba00c4067904104a607a404e906b2d4239541d7812a83d341742409062813b084c82e843f10ea204404e41d5a0ba185c018806d0d321ab4003906b20c6120421f886f25b20b2c067904a821f01b4037905d065e40bc30b8031090a11c4248844120be21ac43a886f1026204496c810f2096075431393870c521a64165906a83ab417430b806d2082001c0868d17051253cc835410f80da033c820800704a6345c07fd54519450276817905d11a6395414480152095019e033902f20ba1e6c43792d907c21d0483484c320c240bc82e80152096190c144809d0f3621ac95080c904e1005617e812b05c60ebca9180a305b6180407f82df2af2043c00a813f07f224ca0afc1d502be0b820eacf8d200a3dda0e6c4f703a9070e93b874324f106de0378497000d0696a008131056d023ea0d808e832b00f40374189897612640ff81ab077a0ee45078182830f0c3c49d416f9172311a0b6c02f1efd05ae00089b508060aaca9c4161806605820b4d01b0e8240620b0c913101e1fa4403889f06161d2428c859b258d057e17f82f082af0ad437941518c264b820a0c0a3288d04de96d83e0826b05a40c441098d920c6c3774101832a28c207fc2a104f903c62a681cc81c71d343ab84f8819b00044da850681871d343ab843d09f1001600280fe8167001446d402d800a00b2027c005009d027e00288ee811f00143ff408b800a246a043c00511bd018e00288d880bf0ecc1ce40538536000462b404d8722085a002c00507520f4c02f400581c6018c428804d000a120c0a8805280c7140402f4005800a0efc447804d0b8216f4a608471091e21440a88563115e132c25f88770e2e5b1c32e404d912201340d2805f800a0efa026c54d000a033402686c7112201049b68063010e017c1de808b0a7a3b8c0d38eda80bf0334363936d00be26d408480410052396c0438f091db6179c19d87870e29022e06686c726da4c5402080050b860294051892f077a14f47118e9f1cfa175c78f408783f63b6a031c04100c6021c0cf8eda80c70334363936d00be26d40848041000a027c0148063077d021e06686c726da017c04381d1014202ea043c0cd0d8e4db498a80410a9a00142de81ab026e051429e82a9072a388c0d38e7d1dc60a1c634405f8212010476d854f032e067c05980c3028a06aa026c8910a9a038c026805f0906055ca2c886b113e021c00080cd000a16fc2e0852d077e1cf428881010c4a0caca7280f102be18d425b9283040e351a043c05f0906038ca2c886b113e21dc066804d02ae010400285c30b7e17044da852d077e1cf4288850f02021894195800d01e217dc359815f02da4bc4256821725360f1432e405f90a2021c00283bf092a017a043c0ed10a1017e4288005287e017c1df404d80820014026847109060efc0478850809b038c01b804d0a59014e2e085bd11625162026c5c10b7a158c2df85c1115e22cc44f88710a1e17c422040058116001404385c30b82223c1d487170c1e11d4029803901da10ec43587bf009a1142045c005010e170c2df85c1098a223c1d4865d08ea022c2f785ed094a46cc227408b8b8616fc2e096d3026a114400484a680a7022c043888f10a2) (ReplayFast.packedGroup 6 0x55c00b89b50c66062c06185030d5619cc026418b82ae18cc00b89b503161804098418b82ae18cc0a18153256e4dec26786eb0b62033c0db82590381055e95b8143090a18ec0a996bb0c7a005c4da8621291612240f58157272a0c9c1e893450a6a133a0abc6210c46104ca91415382a6005c0ab863709b2188c0c5415782a606c435486b104c2005c4da863302620ba437a81570d5a1c8c0f184190ad2503c16e801704ee4adc2a686d70126040c9bf94cf061229920f1d2b7000e005c2178011044a247c04981e307fe3a8a0f1c14d04bd06c635486b104c2005c4da863302620ba4356872302ae34bc19394010b62082c0e04153862e07ac13c84cf014a18f4b23815304fd062e4da82b90f8a0dea084d61915d5040e5fa9619179d03ee801814f2101038ea0082e8815f595c72a828d02e9024e0378143012502a6071878a812702a4261809281534c547c680af0206235405440af899e08ec35480af0d6216dc13040a981861e2a049c4c51fd2196426780a51fb6183c7f393151f1a1e6c43792d90152347c142809301f63f64182874705de0bb400a852b0c7e3f3c0208fb911760b3494340fba62a3e340848fcf05e600541f894f081534c547c68659031a0a343b3865526c23f6424281b701520424504808c8047008c31394c480730b740214023804611c401c86a901f5054e3568001136a5aec3da813102a64d140d8836f099e515444240fb8d5a0004b5d839f0316548c0b585050396504407d839c83170fec0c5403980464adc238803880471aa40114039a982001a011c02300721ab423881e309924d142bd416b8c4a000413f816b0a09078e3da80010ed24e043b888a700de14144ee839c804700e423896bb000226d40988625004500e635687b508e25aec00089b525a2522401c968903c604c40a981b106de221426741e380024b44356811f03c61dc213cc765016909c63d3969e84bf547c561420984060824868420b83ae017c10541eb8d5a06d600b82b8825f049c09741318d6204c2010c3d529a20084a20850482d305a480b407984b606d203ac1eb00ea01e403b8a2680eb28f403a8aa6807f00fc9c34259847634bc003424789c2511a075c03901d64be2122c127199908fe98e8864847711bc26c422d859e0342114c1272855085ea9180fc80cb569c032421592c20192088c11108cd06ce1cc80cf0366100415c83b90d620ecc1cb4211a23e595c929420da79252149e24207a77e09fa0e7c0a30545063e0c781ad1299068e1168311034504a668b81ce813b027491c4127816e0ae41cf81270656065c0cf80411d22069c00781a9016204a419d840b0d5a02042678535040a09fa09ac13508f20a2a102c68d0f3107c60d081f100dd078e2db944683171c9c0c58a630f6a00044da84c3071e054c13f827903c5080657785f7125907f63c282aa837303b49814013802606e20b6c03702d9007e00e801e83f3081420641f181da10ca0e6c0ed023d02ee51581cd055d006e02c805b003602ea0ddd21d240e5654871417982f206ea0dcc02101461e620adc49d036d020e041823b051a504a0a0c0390282540c0ad81b883d345cc645924083c34b0c0b841d58c66085a09fd08f24fe44a4aca925882631aa4026410f9a5233d45b789cd1a45040e09881030996043c7dc82871fb21d8c3c541039fd6040c7bd803300de131426684cb1fc23f7c7f38fdb02a221ac43b813f021e3ee209fcc911c863f8c26884d303aa3f72081cfeb00de132c7ed803702063f9c0a8887111fa18541a281a7033e065c7ec82872df21d147dc8fe30dca08fc35983728263084c171813f05c604c209fcfeb02be04fc183810725e23f62098c131040102be3568fe900023f6c00381e11f721aa434c8499262a3e340c68037048e0b8c057928302bd07867518b5a83ab12441f140eb8036004407580ed2ada0ca2016c2f7005907166258001148506e60078ccd0146065c0cf821100521a0c15081e080bb017497c419586161d0465f4143892e18ec03081e70add04e631281b8804b084c0e2846d0426071412b81e9027200940ca854908e207540a1419583d23fb47fe83010509009610985b3004904e612b8ffb042607140f4869902723ff4180819503e104e610986a90d62095c7fd81c503d23fb401b8627001e013431f80af032a04e2057c2e3015d075617381d51fa107c67f680370426050c123895f2dca3eea0f4c6270c760dac095413984260c7c0a186990271075636486ef08da0c84024803305c6189c00786c9042e18fc7fd86370d320c7c0cac0cf004905ae0bf9600823315bc58a806585923f940329489241101961648fe501da0ae435486b10d320b247f2819521ca00dc03292210c1e03b490b803909de4834239843f10de4b64165919f01460504034924302320a3490080eb0865046621f886f25b21a641648fe501da26d408c842b00a618fc90986332a464dec23286cb1419019616485931fc9010e98a86270c76189c0329387049a0d7c1bd86b10d5a2d6c1ac866f279a1a340ea8043041a1f14130833902d6053461141d5a70e0194313824d028e0eb4337806f03921ac42b481030bd106e62488536827f13ec7c6412ba9121502021c62700ca09341ac93cd05c619bc15380af027e010c095413f8c4e0194126813f05c653720c0c037057d)) (q (ReplayFast.packedGroup 6 0xce7c0903504a64112017c58123fd002613d921a800b448480d82572439000e002800900060acc9034003800646d498a910304a2033c8b94009800a2fd402992550012481c38592b7249d00261598005800a494c98a910300a6495430a9003005e00ec2fd86190c4a189c9208d2122e60a640198009052a481c15e8ca3051a204c91488070436244c840403ba62a440c801802f000a494c02992550c6e1a6435486b1007601748b9800700a209fc14a80672452086c8408913100e204c172823c80cf18541468743057a17cc119405d8006033c8da403ba006000c8da93152206095c14c8281240d00ce00194db236900268b99003262a440c19988071026000c8da80ff2481001600181792369000e00181eb24a5000e98a9103006600249148005240e0be408486430512184401d92a104e6000c111880b25b25b5a01dc8e12dad0016002900300ba049c01d400985b20172002c05d0066190c98a910305121844781802f0192481c12b821f100e203c95087d704e6002404a80970136019c91481a729e22cdc06b800500f5019e98a9103051200cc01786110192481c12b821f100e4a8404f864304de19fc4068859106a204c02e8f0305f20fd403391e5020e481c98a910305f200bc3088257043e203442c805324aa03c43a183f7030a4a0a033c2f904e6025c006800904de0fcc16280c706861afc033829c81e3481c98a910305f20f24017861104ae087c406885911fa49543a183f7030a040a064d315220600bc02e86430512184410d922901920b8c189832b0446479492a8529100d0326084805d043648a40938041262a440c017864311ea0c1c40380f10266479204fd315220600bc02e86430512027c12b920700a6495498a9103019202a407dc2e3025d032639a874329ae48a204fd3152206190c2a2405da10200cc321931522060a2402992551206201c95080c904dd00ce98a910305120e8408580530066481c02e809f249a4b5ca5780fb04ae094480194d522e503ee19f9315067a440c92a90811206203442488071026481c18081150726200c07d8111249e03b408f849303d1045698a833d24aa481c385924f01d203ec54e40e9893a073204fd31522064954840890301d2481a02ec0410066481c98a9103013e095c128900300ba45ca081d2290082495498a9103025a3b6c92896f92499027e98a91030512014c92a8033240e0c0410e880b25b2042c321809f06324d04914409fa62a440c144805324aa00cc9038301171100ce08594df00a6495498a9103051242044818033073a201c41a931502060acc14c4033a102014c92a810b07424c54881828900664934a578bf5067e4c54881828900a64954481880b25b2190c08583a10066493496b830f24520b0c3d483a5100e20d4a57810322e60acc80188131e06511430d86f9013d00ce98a91031206203447e880f0fd20c2c01986111742058496393f12452099c1878c1e8223535407d410b80a64c5488191e50216420401982890c220bcc111880d11fa201c41a83a324520e8492a86bb124e1b34928833f035a04441ce920682230dac136410b87460b64914410980a64952074c0e9122a493c95b80fa82070cfc1a686cd23c900160aa800481fb01cc56540f1850e14a201dc03b06ba4be2071d65f0c5d02363288b8880c31954348405ba9b6020a029c061001e013400086ad0d621aa44da8391011a0754029806f00b2195402d40c381d6053202dc44d0ba609fa02cc0010d1e133ca69805b00b2091a029c053011b0004007804d08690186026800f0781014e007812a803b07cc0fb8a4c801f007402994fb001e01340308633026218043024061809a0074a7d800f14120e7c1ce831502520724263401da62a007400095db1a2e28249c38d2f29f6003c1ce812903a200041a3808d2a4500fea4780fc803b01341b581eb003a53ec0298061073e0c5415c8633001e04c4071869905c60acc1ce827f007e1774061923b21ee3fdc017810d23560a7c264811081872a642ca86d70206030c13a87112c3204244858a671a1e1fc403993ca8187030c67440e38c02038c37540c38e222b6408540a98c220d6a030c0c30c4e4e1c1ce835500c21a34a7d800f015203c4a5a826506f502a602681490f720982030c061073a0c54a7d800f009a0da44b081490151030e0308315009a030c65281490229044615986010bf60c5402994fb001e00740268001093e09fc1ce84052656044428285a100224aca08ac93b12c1030ea7d800f01520184a7d800f009a06f40a486252b722582030c04d0dde1bcc363814901e20e6a029c63b00c2530430e863b0c4a01342bd80b5291a4c5417186210c4653ec02980c302922c52061d6bb03d6085c209863c80a7574c234814900a502d631d8625048101a626a849e803b0e7c193801d016a0074344832b064e303c4a0403f883210b200ec01d064e003c05480b7064e003c0f586e90b6e0694267837d00d10076193800f06560c54026848d088a522405b84c9097e02c460781af01521ba40d295a12b6632ac08a801d00d617fc132803e8153018465281310c6d00d601a9032809b005c4da8143009a52d406180a9099e16dc2d58499104102a60a1815302ae005c4da804d0d8e1954034c1d5057101360ab84910286054c026823b0152133c0348464809b) (q (ReplayFast.packedGroup 6 0x127416e80648027116400986330d5a126c24a803d05ba09fc33b86b10d52030c055805880271164002849d05ba0852004c2830a090016a0781b88007002400293150d5a00040298013012a068c00184390102019c26483ef00e62ee2001c009000a000498a8013012a007419a805303461ab404180a30d621aa4140869900060084150801b0506093c013802d22423e5c87990350e8600bc0b285f701b500be238811b2b0e04e4017896b00ee23fa017c99d075500b6001828d02ea0362013cc3b246e045c06882cf0739006e3568005262a004c041801d00a60024000809503461ac435482810035008600e80050026014c0048001262a02540d186b10d521ab4041828100b6006e31f96bb08e21ab41e68003066a1a64220887510de204496c801b0cca02bc02f401d85660022009c00905660024002821b04fe014c98a86ad00020cd4009834b023a007401d866f0c4e0a9400183cd09763a8c1268997067e4b8443588350d9a46448f7828921a100763568021018e0072010c00900a6000400180cb073d0076002800900261ab410d9315023a014c1a584390042275c00e4021800a4c54356847102d6337a00ec01d0d9d004e004821b262a0cd435886a900a61ab400084e5019e00840288003079a004c2388441003b4c54004821b1356082419a83c90d5a1a6443588751022006c00e822100660aec1008027005a130c80b402d906a10a40138fd31f5e403c35d86cd0c8208d4402402784a600b48a5401da2423e5c81a802d21a1006e88f927b187601f2009c0010012033c009801b00ea405200dc39f030e155a009c6a90012000435884e50042033c12a40098012001498a86ad00a6006c041830d0026025c19e8bb08027006c009805300121ab400384c9008a0fbc0408073013d006e00980eb000e06dca604013800a4c5435680cf0025002600293150d5a0024009c2dd0da9002600480670872033c075800680131ab40029315002600bc004828d05ba438a009c005262a014c18686ad0106019c34c80972ce60b74871921b243a02a48ff40058d5a000498a8053004e006c03d801d00da004c1868005147e0cf40d481b8802701b400d8595002600041b58923148501b600d8595003a004c0fa93f3119e1f7c03d8027262a1ab4a0480e100da01dc002836b0036165400989230b9a09fcb358c43118205bc6264005805e00143a18008803b01ec00d8595003a004c02993150002293c62787b31246176c1b5824b017e0cf463181a906c501ee00d859500260f249d5801d0d3209fc62781c50f4a130c2ed84e9017e310a00dc053000226d4356801b00f64bb43e2857e80f7006c03d8027000203f4527401b80f6014c356801b06d601fc3b88001149e03843ef886304fe313c0f993110112107203fc01b06d601ec00083c900fe293c62780e103e6109a03fc02700ce10e498a807f00a600044da86ad25da008c3e281cd1f2e406c3058f808037021498a802700f6014c35680010ee20c346148c4f067a2b2c1c58fe10036534a042d31500a6009c033843900fe0e0c00086ad099e029407f80e903e2511a03fc6ad0002098ca78407b80021ab4029807301d6097c0b4407380fe0272013c27f000228dc5c781f317ea1eb41c48425015a218443280bf11561f845c980e128aa11240428a9d0afe14bc1758b96803b0074356802300a600044da807325da48643e2802680e7007401180530e6a4c543568699172a019c26480c7087621bc96c866b223e49ec90d83010421007698a86ad0046014c3da87350026173400089b50d320dac491966b171e18cc3e2899900ce063c1bd821b26063a8c4b8967302fa30ea009d315002601cc0298023003a0e7c2d881e705c6171a039c01300a600742d883892431007601187b5000226d43568c491732293400e8c550c66266463e818f07920e34210823f166d017e890874321e5004e13f82dd00a6017c6248013281e1ab462783c9171e1a640e2800100e64c0c03d4013971e019c34c81c500a61a34000940f166e4c7440f807301c2097412d87dd04561fdc0098193288e565480d407380e62af202fc001018a017c5cc8a4d18fe1e9c08380731589017e3588053262a000405e80670872503c59b814b083a21943fc931d032606449fb81bb02ce29041598a4b0e62169402f8936817b1ac40008a37173e07cc3d39289015a219405e80bf263a2e4c59b9455284e4cdc09c84e0818b0224000825e81130e1435683c900a60004044940f18fe039403d850128a9022659b80c501120fa44328c11149d041e6248a4d03b6107a072cc49149a039462f4103824e0d1207fc2851f2d02a697b80a9101a17dc22940f18ad20852076c455033a16e206bc7870a661302054c28d0e8602a2064c2511f69031e21c80532665027e94c830d1771026e0bd839c812f03b40a0409583d60914041407f89e6070a033c067000601fc0078081025e01fea4494a700dd01ee80c81591fe5019e001934b0006522413f8003066a019c8ab8005053e07ac0298009070601ec03f919b04ae3f0a03fc60d052a0a2411188072542243c03f8257097e403a03fc4bf242101ee0298081206a438c7cb814f00a60e0c03f8acc80cf000c02ec05300a100861bc830f075e008417a405181020e7a01dc00106d6010c1528081097606ca002c0530009) (ReplayFast.packedGroup 6 0x4e13f80150016016c1a2931500021ab40098007053e014c95a83b10972053417e8674802b0d1498a8001123e086402984b8802709fc346806f008a2104041401182320044078400b801600c47ed400b801607ac7f4400b805a3f9c98a8f8d01de0054005828d0e8e347c009828502fa3ee418386990b66007200ac2d9002900b600a865909863f7c98a81a9007e3e340778feb0f3621ac43a92a110224bdc00580a71f7206340098873050a1cd41d082e30811005621c93150cb201540c680cf0cb201540c68f8d051a002c05180151fb6183c21480071f4a00fc7f5815f259a0364435802d1a2e32247e740559f1a00fc7f58fdb2b2a0052027d3ed0c79013603a800a80871e5c06b403f801e024a01dd31512d900be0f681be804f0d942bd4011803e000c3568633004e125c24e8565000e00ec021802f13c609241268011053e0894033814d007b12ec02d402f892218cc017403b804e15942488633003e00ec017c3cf0e0e00ba01dc0870005009e002806e803f00f401386ad0d1601341b5800f073e4c54159839d2cf6015c24f96c90076258400f804f0b2a06b4068834f059e13841ee80d3007d013e1ce9315073e133c05c84e300c600dc25d965512b1007e026800f00ae1ab401e839d2cf64c541cf801f00762584159849f05c6009c0018055099e12bc03182fb05a6423c93f912924fa47cc92c813f203e0a340274055840e16e201dd6bf0bd6072c26196fa803f18cc345801f0f6a00ec02a81d704fe25c427480d300c1015e02e804d807a1a2c00f94d300dd00f6356801b00ad00ae3568699204a3e740868fc8804f1a2c04a801f070e040c037401b809a18cc04a801b073e00ac2b480270a660344369802f80320dea015c39f0036013404a85650a420344013c01b0d5200ac013827e80571ee42b2940f00ca1302013c4910cee1aa41ce839f061e006c24b86330ad20704299814706f600641bd82a501da145200dc39f00561244026802700364adc0058999073a16749de817a80371aa41ce8095262a00ac358848b010a18fc02680d10002125c171849108e24adc1b5800311ba05ecb2a8351059e075c1be8653006a1a64a07801b00da50741188135063d00ae000804d092218cc187803d004e09fc1ce817b281e101c03d820b00b1009e3dc809a80372a9c5fa8bf7179e006c5f64025805e00ac012820d004d025608180950c664adca538007068a00e4020819f032e0ef419b815c812b040c95b94a708f502461d9842e806b06040b68034802f076415289da8013005c004408f802e0912034c5b500d1023600b808c8117005c12f4089802e26fa043c017017502162da81d48107005c045407f802e062203ec01701a901d600b807480f716d40fe4077802e0242039c0170a0901b600b812480cf005c1f54065802e1262031c5b50961017e00b82c080b7005c75140598b6a083a02ac5b509e101462da8a0c809716d40bb4049802e112a00cc5b5003100f62da8662807716d413240378b6a08ba019c01703fd00a62da8028805f005c519402b802e2a12013c01714fd009600b8a64804716d418e4021aa46193c0b9401d80a600747f580c91f4100768af80e2801b560c2b6400b80164c547c7400b9fe636ac0118fed006e185c0f58ffb003a3f640078ffd00163fe40a8874110e223f41eb8fd129be012418589272c92037c2fb86b30d6a1adc7fa802b02261a7434d80b30aea0152005c59500463fb47f981eb1ff600747ec800f1ffa185c01b8429042636ac2618ff10c82009406080a30db200842218fa710d621d4113883510ee227c3f58811004e01241858913005a3f44005800d082e04840f280330276144c7fa81130da6035c2c185a50b560dec3dd81d6801b003407c84ab09ce3fd2005cfed0852185c7fe82130182028c0108fa7006e110c4358049061621d44088913005a1fac43b8813040636ac7fb847f01e600bc2fa86b90d6a1adc13f82950016105c09081e5006700cc0b18099011d00ce32084ab0952059c26b808e8017003400580f50956090c2be877f069100be221886d112e21c447e88750fd621ac43b8641085220140b286e3046e1be430d86610e761cdc031808711921f6c45b802f001a03d407c857d095500be214841702421ef414b81e501320374284402d906a03dc36686bb046a330a013c617085204bca6f82e31fa23c2406c81f91fe90096aca804901f60a1200ec01d004a008c7f6830101b1008e10984cb1ff6008c06080a300a63ff4040802d09920fbc7fc802705ba08a47ec402d89963fec02980811ffa13241f780b71ff20774013c1950091008e7f980531ffa184426484bf1ff23fc43a092ad11d223ac46288110dae240c0408049294e20e47fb8ff50b9e15ccb654021819e030200ec0531ff9000601380210002007400185ab098616c42ca802304fe13a414d804b020229c41f2816703be09aa013c01d000200842d584c90b62126475181b9004e1244016839d064900b62b487b5000226d446e814708321494134837514a5009e01081b9000200744da87c50992130c751806f073a09fc1bd84e90e0e05c2010c5b7003b0074a6086ad00a61dc413f801d25da229c3da891d0a2a51540bf86310c7500763568001136a1f1402992ec803707bca668861120e09c2009c1370885001622c8013000a)))) (q (q (ReplayFast.packedGroup 4 0xab2005c007001a0c3c00182550002001c98a8003012a1ac413f805b29160194291810f080e003417183c9006a15341b5822b019e4ad41d983b900fe15ac0d588dd0bbe215c2508075004a00ac073804910c2219440e802f00f1000e344800b00061ee4b5f92b1266e169426484c30392072cb7d8001007a32342bd810e8007002c003800f000602d400680810af6189495d8c8d2c02051401e400d873e001a001c003016a017a005c007073e0e74007800b097a0b3c0688041011e008c091400b800e003c1cf8081073a002c001931500020044068800d0082049c04781d103a602840828183040a00a49d082d500d50046171800f06262c5401a86ad0d3201d402690211f3602a4811400d801e0e7c040839d262a0dac20280d115ee049c019807700e259bc1b0400b800e00043dc96bf25624cdc26481c703925aec1ce839f07861aa400584050986009c09e804c80170d441bd85a5134d001e009940f002209fc0378007001a0a7c152800a801b125c006400b8d1a01bc42082ac800f004c008827f262a01bc3568007053e0a94029809505ba00e400584bb2caa0bf40a6808c80230044009806f284e07ec1e5819b0029004648f8010802b12cc0034013800201bc98a834500b60054005801304fe1ab4029815b053e4ad41d8814d0115) (ReplayFast.packedGroup 3 0xc1e5800d0016001c00196bb012a003c00880b1073e0e7401d822d0011004600686a90016001c0018095001e1ab40088089073e0e7401d84cf01a20b3c9b0853a802300340058003012a001c00786ad073e0e74068834f059e0b441a883bd0356060c1bd85850b12133a006c00b000e000c04a80010396003402796bb2916003c1cf839d01a20b3c1a8837b0b4a1cca006c56f0005002e0018239000e0034187827f0002101c00581d303b2139415283c70ebe0e72005c0070d620e74005866f06ae073c039400b800e000c00086a90d6200440328407035602240059307008651da008c05b080e09fc4dd83b90122)) (q (ReplayFast.packedGroup 2 0x9a4ae4805b02e100060018007073a1ab400d800b001218cc00f80010d521ac402d840702e21c1c028400b800e000c004801f0d5a02c405c801b073a00dc24f800b2b1606640d084bb008e01f403480168017001c1ce839f017202c4093800f0076034402586b104fe0d4416880210409002602e80068007) (q (ReplayFast.packedGroup 1 0xc004801f0d5a006c1ce800100823b6c1ae81e08003000c003839f073a003c00080d105a6033416883510d5a006c00580090c66007c358837b0032) (ReplayFast.packedGroup 0 0xda8001000a0acc000c00b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33083 : (runProg 6 (evenMask 217) (s33083,get4 s33083 0) p33083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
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
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h42 h70 h76 h84 h86 h88 h96 h102 h104 h106 h114 h116 h124
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,Z6840,(R u1 Z3 1)⟩,⟨Z811,(R (R (R Z4668 u42 42) u106 106) u124 124),Z7638,Z811⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5304 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2534 113),Z6166,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z165,Z3654,(R Z7130 u104 104),Z165⟩,⟨(R Z1072 u86 86),(R (R Z4885 u42 42) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1831,(R (R Z5415 u86 86) u124 124),Z1831,Z1831⟩,⟨(R u63 Z2820 63),Z6320,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,Z7249,(R u1 Z426 1)⟩,⟨Z1303,(R Z5031 u76 76),Z1303,Z1303⟩,⟨Z2050,(R (R Z5730 u96 96) u124 124),Z2050,Z2050⟩,⟨(R u127 Z3057 127),Z6540,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4206 u84 84),(R Z7382 u104 104),(R u79 Z660 79)⟩,⟨Z1406,(R (R Z5177 u42 42) u106 106),Z1406,Z1406⟩,⟨Z2326,Z5903,Z2326,Z2326⟩,⟨(R u63 Z3244 63),(R Z6741 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,Z6876,(R u65 Z28 65)⟩,⟨Z888,(R Z4737 u76 76),Z7680,Z888⟩,⟨Z1629,(R Z5330 u86 86),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6196,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3699,Z7178,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u88 Z1158 88),(R (R Z4924 u76 76) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1871,(R (R Z5493 u42 42) u106 106),Z1871,Z1871⟩,⟨(R Z2883 u24 24),Z6416,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z483 u42 42),Z3883,(R Z7277 u104 104),(R Z483 u42 42)⟩,⟨Z1324,(R Z5065 u84 84),Z1324,Z1324⟩,⟨(R Z2133 u106 106),(R (R Z5768 u42 42) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),Z6572,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4290 u86 86),Z7432,(R u70 Z711 70)⟩,⟨Z1447,(R (R Z5211 u84 84) u96 96),Z1447,Z1447⟩,⟨(R (R Z2373 u38 38) u42 42),Z5978,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),Z6763,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3572,Z7056,(R u70 (R u65 Z66 65) 70)⟩,⟨Z941,(R Z4787 u86 86),(R Z7734 u104 104),Z941⟩,⟨(R Z1736 u42 42),(R (R Z5363 u86 86) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2706 49),Z6232,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3745,Z7198,(R u15 Z320 15)⟩,⟨Z1247,(R (R Z4944 u76 76) u86 86),Z1247,Z1247⟩,⟨(R u102 Z1958 102),Z5573,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2932 49),Z6454,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z551 79),Z4026,Z7302,(R u79 Z551 79)⟩,⟨Z1343,(R Z5087 u86 86),Z1343,Z1343⟩,⟨Z2235,Z5823,Z2235,Z2235⟩,⟨Z3194,(R Z6631 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z737 15),Z4482,Z7463,(R u15 Z737 15)⟩,⟨Z1495,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6011,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,Z6785,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,Z7110,(R u65 Z126 65)⟩,⟨Z1025,(R Z4849 u96 96),(R Z7780 u104 104),Z1025⟩,⟨Z1800,(R (R Z5395 u86 86) u124 124),Z1800,Z1800⟩,⟨Z2768,Z6272,Z2768,Z2768⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3810,Z7230,(R (R Z376 u6 6) u24 24)⟩,⟨Z1287,(R (R Z4989 u76 76) u124 124),Z1287,Z1287⟩,⟨Z2003,(R Z5662 u96 96),Z2003,Z2003⟩,⟨(R Z2988 u42 42),Z6496,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z618,(R (R Z4114 u76 76) u124 124),Z7343,Z618⟩,⟨Z1388,(R Z5138 u96 96),Z1388,Z1388⟩,⟨Z2262,(R (R Z5846 u42 42) u106 106),Z2262,Z2262⟩,⟨Z3220,Z6672,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z755 79),(R Z4550 u96 96),Z7587,(R u79 Z755 79)⟩,⟨Z1512,(R Z5276 u84 84),Z1512,Z1512⟩,⟨Z2496,Z6124,Z2496,Z2496⟩,⟨Z3397,(R Z6822 u104 104),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R Z6849 u104 104),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4680,Z7647,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1551 u86 86),(R Z5309 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2538 113),Z6173,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3665,(R Z7156 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1083,Z4894,Z1083,Z1083⟩,⟨(R Z1843 u52 52),(R (R Z5424 u42 42) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u127 Z2837 127),Z6330,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7253,(R u65 Z441 65)⟩,⟨Z1307,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1307,Z1307⟩,⟨(R Z2056 u38 38),(R (R (R Z5735 u42 42) u96 96) u106 106),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3068 u124 124),Z6546,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z683,(R (R (R Z4228 u42 42) u84 84) u106 106),Z7397,Z683⟩,⟨Z1410,(R (R Z5194 u84 84) u86 86),Z1410,Z1410⟩,⟨Z2341,Z5915,Z2341,Z2341⟩,⟨(R u127 Z3250 127),Z6749,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z7037,(R u65 Z34 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z4747 u76 76),(R Z7690 u104 104),(R (R Z915 u86 86) u114 114)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5339 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6204,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,Z7183,(R u65 Z237 65)⟩,⟨Z1168,(R (R Z4931 u76 76) u84 84),Z1168,Z1168⟩,⟨(R Z1894 u38 38),Z5520,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6423 u104 104),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z502,Z3903,Z7283,Z502⟩,⟨Z1329,(R (R Z5071 u84 84) u124 124),Z1329,Z1329⟩,⟨Z2191,(R (R Z5773 u42 42) u106 106),Z2191,Z2191⟩,⟨(R u127 Z3162 127),Z6584,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4342 u42 42) u106 106),(R Z7437 u104 104),(R u70 Z715 70)⟩,⟨Z1465,(R Z5223 u84 84),Z1465,Z1465⟩,⟨Z2378,Z5984,Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z6769,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,Z7067,(R u65 Z70 65)⟩,⟨(R Z965 u84 84),(R (R (R Z4792 u42 42) u86 86) u106 106),(R Z7741 u104 104),(R Z965 u84 84)⟩,⟨Z1765,(R (R Z5369 u86 86) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6246,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3758,Z7216,(R u79 Z335 79)⟩,⟨Z1259,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1259,Z1259⟩,⟨(R u102 (R u70 Z1968 70) 102),(R (R (R Z5601 u42 42) u96 96) u106 106),(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨(R u113 Z2947 113),Z6464,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z569,(R Z4050 u76 76),Z7321,Z569⟩,⟨Z1364,(R Z5091 u96 96),Z1364,Z1364⟩,⟨Z2240,Z5829,Z2240,Z2240⟩,⟨Z3200,(R Z6639 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z743 79),Z4494,(R Z7473 u104 104),(R u79 Z743 79)⟩,⟨Z1500,(R Z5248 u84 84),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6026,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3325,Z6789,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,Z7114,(R u65 Z130 65)⟩,⟨Z1032,(R (R Z4857 u96 96) u124 124),Z7792,Z1032⟩,⟨Z1813,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1813,Z1813⟩,⟨(R Z2776 u38 38),Z6280,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3816,Z7236,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1291,(R (R Z5004 u76 76) u96 96),Z1291,Z1291⟩,⟨(R Z2027 u104 104),(R (R (R Z5691 u42 42) u106 106) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,(R Z6507 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z631 15),Z4138,Z7348,(R u15 Z631 15)⟩,⟨Z1393,(R (R Z5146 u96 96) u124 124),Z1393,Z1393⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z5850 u42 42) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3224,Z6684,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z761 15),Z4626,Z7596,(R u15 Z761 15)⟩,⟨Z1516,(R (R Z5290 u84 84) u124 124),Z1516,Z1516⟩,⟨(R Z2504 u104 104),Z6136,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3418,Z6827,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z6861,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4712,(R Z7660 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5315 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6184,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3680,Z7165,(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4909 u76 76),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R u116 Z1852 116),Z5439,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z2847 127),Z6346,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3868,Z7260,(R u65 Z450 65)⟩,⟨Z1316,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1316,Z1316⟩,⟨(R Z2105 u42 42),(R Z5743 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3095 u52 52),Z6552,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4250 u84 84),(R Z7416 u104 104),(R Z695 u6 6)⟩,⟨Z1414,(R (R Z5198 u84 84) u86 86),Z1414,Z1414⟩,⟨Z2345,Z5959,Z2345,Z2345⟩,⟨(R u127 Z3254 127),Z6754,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,Z7042,(R u1 Z39 1)⟩,⟨Z924,Z4758,Z7707,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5344 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),Z6212,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3726,Z7189,(R u102 (R u70 Z282 70) 102)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z4935 u76 76) u84 84) u124 124),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u102 Z1900 102),(R (R Z5544 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6432,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z3946 u42 42) u106 106),Z7292,(R (R Z509 u76 76) u106 106)⟩,⟨Z1333,(R (R Z5077 u86 86) u96 96),Z1333,Z1333⟩,⟨Z2217,Z5783,Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R Z6604 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4422,Z7444,(R u15 Z726 15)⟩,⟨Z1479,(R (R (R Z5228 u42 42) u84 84) u106 106),Z1479,Z1479⟩,⟨(R u102 Z2388 102),Z5991,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3273 63),Z6774,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3594,Z7081,(R u1 Z91 1)⟩,⟨Z972,(R Z4815 u96 96),(R Z7750 u104 104),Z972⟩,⟨Z1787,(R Z5374 u86 86),Z1787,Z1787⟩,⟨(R u113 Z2743 113),Z6254,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3762,(R Z7220 u104 104),(R u79 Z344 79)⟩,⟨Z1264,(R Z4971 u76 76),Z1264,Z1264⟩,⟨Z1977,(R Z5630 u124 124),Z1977,Z1977⟩,⟨(R u113 Z2956 113),Z6472,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z580,(R (R Z4078 u76 76) u96 96),Z7332,Z580⟩,⟨Z1371,(R Z5104 u96 96),Z1371,Z1371⟩,⟨Z2248,(R (R Z5838 u42 42) u106 106),Z2248,Z2248⟩,⟨Z3210,(R Z6648 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z747 79),(R Z4506 u124 124),Z7567,(R u79 Z747 79)⟩,⟨Z1504,(R (R Z5264 u84 84) u96 96),Z1504,Z1504⟩,⟨Z2469,Z6106,Z2469,Z2469⟩,⟨Z3351,Z6807,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z153,Z3637,Z7119,Z153⟩,⟨Z1046,Z4863,(R Z7821 u104 104),Z1046⟩,⟨Z1818,(R Z5404 u86 86),Z1818,Z1818⟩,⟨Z2781,Z6298,Z2781,Z2781⟩⟩,⟨⟨Z406,Z3828,Z7240,Z406⟩,⟨Z1295,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1295,Z1295⟩,⟨Z2036,Z5704,Z2036,Z2036⟩,⟨(R (R Z3016 u106 106) u114 114),Z6516,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4162 u42 42) u106 106),Z7354,(R u79 Z645 79)⟩,⟨Z1398,Z5153,Z1398,Z1398⟩,⟨Z2295,Z5857,Z2295,Z2295⟩,⟨Z3228,Z6700,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4651 u42 42) u106 106),(R Z7617 u104 104),(R u15 Z765 15)⟩,⟨Z1520,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1520,Z1520⟩,⟨(R u49 Z2511 49),(R Z6143 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,Z6831,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z6867 u104 104),(R u65 Z23 65)⟩,⟨Z877,(R Z4724 u124 124),(R Z7669 u104 104),Z877⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5325 u86 86) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6190,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z207 1),Z3691,Z7173,(R u1 Z207 1)⟩,⟨Z1142,(R Z4917 u76 76),Z1142,Z1142⟩,⟨Z1859,(R (R Z5489 u42 42) u106 106),Z1859,Z1859⟩,⟨Z2859,Z6406,Z2859,Z2859⟩⟩,⟨⟨Z462,Z3879,(R Z7272 u104 104),Z462⟩,⟨Z1320,(R (R Z5054 u76 76) u124 124),Z1320,Z1320⟩,⟨Z2121,(R (R Z5761 u42 42) u106 106),Z2121,Z2121⟩,⟨(R u63 Z3125 63),Z6564,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z4270 u86 86) u96 96),Z7426,(R u70 Z705 70)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5204 u84 84) u86 86),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2352,Z5964,Z2352,Z2352⟩,⟨(R u127 Z3258 127),Z6758,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3559,Z7048,(R u70 (R u65 Z62 65) 70)⟩,⟨Z934,(R Z4770 u84 84),(R Z7717 u104 104),Z934⟩,⟨Z1712,(R (R Z5352 u86 86) u96 96),Z1712,Z1712⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),Z6220,(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3737,Z7193,(R u102 (R u70 Z291 70) 102)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4939 u76 76) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z1923,(R (R Z5567 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6446,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3998,Z7297,(R u15 Z518 15)⟩,⟨Z1338,(R Z5082 u86 86),Z1338,Z1338⟩,⟨Z2225,(R (R Z5819 u42 42) u106 106),Z2225,Z2225⟩,⟨Z3186,Z6616,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z731 15),Z4450,Z7451,(R u15 Z731 15)⟩,⟨Z1483,(R Z5234 u84 84),Z1483,Z1483⟩,⟨(R Z2397 u106 106),(R Z6003 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3298 127),Z6781,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3602,Z7106,(R u65 Z115 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4836 u124 124),Z7759,(R (R Z992 u24 24) u52 52)⟩,⟨Z1796,(R (R Z5380 u86 86) u124 124),Z1796,Z1796⟩,⟨Z2753,Z6264,Z2753,Z2753⟩⟩,⟨⟨Z360,Z3767,Z7226,Z360⟩,⟨Z1282,(R (R Z4980 u76 76) u96 96),Z1282,Z1282⟩,⟨Z1983,(R Z5648 u124 124),Z1983,Z1983⟩,⟨Z2966,Z6486,Z2966,Z2966⟩⟩,⟨⟨Z588,(R Z4098 u76 76),Z7338,Z588⟩,⟨Z1381,Z5128,Z1381,Z1381⟩,⟨Z2252,(R (R Z5842 u42 42) u106 106),Z2252,Z2252⟩,⟨Z3215,Z6656,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4528 u42 42) u96 96) u106 106),Z7577,(R u79 Z751 79)⟩,⟨Z1508,(R Z5269 u84 84),Z1508,Z1508⟩,⟨Z2477,Z6112,Z2477,Z2477⟩,⟨Z3359,Z6818,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z161,Z3644,Z7123,Z161⟩,⟨Z1064,Z4878,(R Z7829 u104 104),Z1064⟩,⟨Z1823,(R Z5411 u86 86),Z1823,Z1823⟩,⟨(R (R Z2801 u86 86) u114 114),Z6310,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨(R u1 Z415 1),Z3832,Z7244,(R u1 Z415 1)⟩,⟨Z1299,(R Z5017 u76 76),Z1299,Z1299⟩,⟨Z2040,(R (R Z5715 u96 96) u124 124),Z2040,Z2040⟩,⟨(R u63 Z3023 63),Z6532,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4176,Z7368,(R u79 Z656 79)⟩,⟨Z1402,(R (R Z5173 u42 42) u106 106),Z1402,Z1402⟩,⟨Z2312,Z5875,Z2312,Z2312⟩,⟨(R u63 Z3237 63),Z6733,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4658 u42 42) u106 106),Z7632,(R u79 Z786 79)⟩,⟨Z1532,(R Z5299 u84 84),Z1532,Z1532⟩,⟨(R u49 Z2524 49),Z6152,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6835,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,(R Z6841 u104 104),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4670 u42 42) u106 106),Z7641,(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5305 u84 84) u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2535 113),Z6168,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z166,Z3656,Z7136,Z166⟩,⟨(R Z1074 u86 86),(R (R (R Z4887 u42 42) u106 106) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1833,(R (R Z5417 u86 86) u124 124),Z1833,Z1833⟩,⟨(R u63 Z2823 63),(R Z6322 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R Z7250 u104 104),(R u65 Z434 65)⟩,⟨Z1304,(R Z5032 u76 76),Z1304,Z1304⟩,⟨(R Z2051 u38 38),(R (R (R Z5732 u42 42) u96 96) u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3061 127),(R Z6541 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,(R (R Z4210 u84 84) u96 96),Z7386,Z669⟩,⟨Z1407,(R Z5188 u124 124),Z1407,Z1407⟩,⟨Z2327,Z5907,Z2327,Z2327⟩,⟨(R u63 Z3247 63),Z6746,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,Z6877,(R u65 Z29 65)⟩,⟨Z889,(R Z4738 u76 76),Z7681,Z889⟩,⟨(R Z1630 u24 24),(R (R (R Z5333 u42 42) u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6199,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3701,Z7179,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u88 Z1159 88),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1885,Z5509,Z1885,Z1885⟩,⟨(R (R Z2884 u24 24) u52 52),Z6418,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R Z484 u42 42),Z3884,Z7278,(R Z484 u42 42)⟩,⟨Z1325,(R (R (R Z5066 u42 42) u84 84) u106 106),Z1325,Z1325⟩,⟨(R Z2134 u106 106),(R (R Z5769 u42 42) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),(R Z6575 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4294 u86 86),Z7434,(R u70 Z712 70)⟩,⟨Z1452,(R Z5212 u84 84),Z1452,Z1452⟩,⟨(R (R Z2374 u38 38) u42 42),Z5979,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3266 63),Z6764,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3574,Z7057,(R u70 (R u65 Z67 65) 70)⟩,⟨Z943,(R (R Z4788 u86 86) u96 96),Z7736,Z943⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5365 u86 86) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2707 49),Z6234,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3746,Z7200,(R u79 Z328 79)⟩,⟨Z1248,(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106),Z1248,Z1248⟩,⟨(R u102 (R u70 Z1959 70) 102),(R (R Z5591 u42 42) u106 106),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u113 Z2940 113),Z6456,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4034,Z7303,(R u79 Z555 79)⟩,⟨Z1345,Z5088,Z1345,Z1345⟩,⟨Z2236,Z5824,Z2236,Z2236⟩,⟨Z3195,(R Z6632 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4486 u42 42) u106 106),Z7466,(R u15 Z739 15)⟩,⟨Z1496,(R Z5243 u84 84),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6012,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,(R Z6786 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R Z7111 u104 104),(R u65 Z127 65)⟩,⟨Z1026,(R Z4851 u96 96),(R Z7781 u104 104),Z1026⟩,⟨Z1808,(R Z5396 u86 86),Z1808,Z1808⟩,⟨Z2771,Z6274,Z2771,Z2771⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3811,(R Z7231 u104 104),(R (R Z377 u6 6) u24 24)⟩,⟨Z1288,(R (R Z4991 u76 76) u96 96),Z1288,Z1288⟩,⟨Z2016,Z5671,Z2016,Z2016⟩,⟨(R Z2989 u42 42),Z6499,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4118 u76 76),Z7344,(R u15 Z620 15)⟩,⟨Z1389,(R Z5140 u96 96),Z1389,Z1389⟩,⟨(R Z2264 u42 42),(R (R Z5847 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3221,Z6674,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4622 u42 42) u106 106),Z7588,(R u79 Z757 79)⟩,⟨Z1513,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1513,Z1513⟩,⟨(R Z2501 u104 104),Z6126,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3399,Z6823,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3491,Z6851,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4686 u124 124),Z7650,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5310 u84 84) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6174,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩⟩,⟨⟨(R Z189 u76 76),Z3666,(R Z7157 u104 104),(R Z189 u76 76)⟩,⟨Z1085,Z4898,Z1085,Z1085⟩,⟨Z1846,Z5430,Z1846,Z1846⟩,⟨(R u127 Z2840 127),Z6332,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3863,Z7255,(R u65 Z446 65)⟩,⟨Z1308,(R (R (R Z5038 u42 42) u76 76) u106 106),Z1308,Z1308⟩,⟨Z2083,(R (R (R (R Z5736 u42 42) u96 96) u106 106) u124 124),Z2083,Z2083⟩,⟨Z3087,Z6548,Z3087,Z3087⟩⟩,⟨⟨Z690,(R Z4234 u84 84),Z7411,Z690⟩,⟨Z1411,(R (R Z5195 u84 84) u86 86),Z1411,Z1411⟩,⟨Z2342,Z5918,Z2342,Z2342⟩,⟨(R u127 Z3251 127),Z6751,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z7038,Z35⟩,⟨Z917,(R (R Z4749 u76 76) u124 124),Z7695,Z917⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5340 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6206 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3719,Z7184,(R u65 Z239 65)⟩,⟨Z1171,(R (R Z4932 u76 76) u84 84),Z1171,Z1171⟩,⟨(R Z1896 u38 38),(R (R Z5525 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u116 Z2896 116),(R Z6424 u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z506 u76 76),Z3923,Z7285,(R Z506 u76 76)⟩,⟨Z1330,(R Z5072 u84 84),Z1330,Z1330⟩,⟨Z2197,Z5775,Z2197,Z2197⟩,⟨(R u127 Z3163 127),Z6588,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z716,(R (R Z4343 u42 42) u106 106),Z7439,Z716⟩,⟨Z1470,(R (R Z5224 u84 84) u96 96),Z1470,Z1470⟩,⟨(R u102 Z2382 102),Z5985,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3270 63),Z6770,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,Z7070,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R Z4794 u86 86),Z7746,(R Z966 u84 84)⟩,⟨Z1770,(R (R Z5370 u86 86) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2733 113),Z6248,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,Z7217,(R u79 Z340 79)⟩,⟨Z1260,(R (R Z4951 u76 76) u86 86),Z1260,Z1260⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z5604 u96 96),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u113 Z2952 113),(R Z6467 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z573,(R (R Z4058 u76 76) u86 86),(R Z7325 u104 104),Z573⟩,⟨Z1366,(R (R Z5095 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2241,(R Z5830 u124 124),Z2241,Z2241⟩,⟨Z3201,(R Z6640 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z744 79),Z4498,Z7479,(R u79 Z744 79)⟩,⟨Z1501,(R (R Z5258 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6028,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3326,Z6791,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3632,Z7116,Z139⟩,⟨Z1037,(R Z4858 u96 96),(R Z7802 u104 104),Z1037⟩,⟨Z1814,(R (R (R Z5400 u42 42) u86 86) u106 106),Z1814,Z1814⟩,⟨(R Z2777 u38 38),Z6286,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u70 Z390 70),Z3817,Z7237,(R u70 Z390 70)⟩,⟨Z1292,(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106),Z1292,Z1292⟩,⟨(R Z2028 u104 104),(R (R Z5692 u42 42) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),(R Z6508 u104 104),(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z632 15),Z4142,Z7349,(R u15 Z632 15)⟩,⟨Z1394,(R Z5147 u96 96),Z1394,Z1394⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5851 u42 42) u106 106),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3225,Z6686,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z762 15),Z4634,Z7604,(R u15 Z762 15)⟩,⟨Z1517,(R Z5291 u84 84),Z1517,Z1517⟩,⟨(R Z2505 u104 104),Z6138,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3420,Z6828,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z6863 u104 104),(R u65 Z20 65)⟩,⟨Z864,(R Z4714 u124 124),Z7662,Z864⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5316 u86 86) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6186,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3686,Z7166,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4910 u76 76) u96 96),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1853,(R (R Z5447 u42 42) u106 106),Z1853,Z1853⟩,⟨(R u127 Z2849 127),Z6348,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3873,Z7263,(R u65 Z452 65)⟩,⟨Z1317,(R Z5043 u76 76),Z1317,Z1317⟩,⟨(R Z2107 u42 42),(R Z5747 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3096 u52 52),Z6554,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4262 u86 86),Z7422,(R Z696 u6 6)⟩,⟨Z1418,(R (R Z5200 u84 84) u86 86),Z1418,Z1418⟩,⟨Z2347,Z5960,Z2347,Z2347⟩,⟨(R u127 Z3255 127),Z6755,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3543,Z7043,(R u1 Z43 1)⟩,⟨Z925,(R (R Z4761 u42 42) u106 106),(R Z7713 u104 104),Z925⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5345 u42 42) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 Z2679 116),Z6214,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u70 Z284 70),Z3729,Z7190,(R u70 Z284 70)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4936 u76 76) u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u102 Z1905 102),Z5547,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2912,Z6436,Z2912,Z2912⟩⟩,⟨⟨(R Z510 u106 106),Z3955,Z7294,(R Z510 u106 106)⟩,⟨Z1334,(R Z5078 u86 86),Z1334,Z1334⟩,⟨Z2218,(R Z5784 u124 124),Z2218,Z2218⟩,⟨Z3175,Z6608,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),(R Z4426 u96 96),Z7445,(R u15 Z727 15)⟩,⟨Z1480,(R Z5229 u84 84),Z1480,Z1480⟩,⟨(R u102 Z2389 102),Z5992,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3274 63),Z6777,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z7095,(R u1 Z92 1)⟩,⟨Z973,(R (R Z4819 u42 42) u106 106),(R Z7752 u104 104),Z973⟩,⟨Z1788,(R (R (R Z5375 u42 42) u86 86) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2744 113),Z6256,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3763,Z7222,(R u79 Z346 79)⟩,⟨Z1265,(R (R (R Z4972 u42 42) u76 76) u106 106),Z1265,Z1265⟩,⟨Z1978,(R (R Z5634 u42 42) u106 106),Z1978,Z1978⟩,⟨(R u113 Z2958 113),Z6474,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z581,(R Z4090 u76 76),Z7333,Z581⟩,⟨Z1375,(R (R Z5108 u42 42) u106 106),Z1375,Z1375⟩,⟨Z2249,(R (R Z5839 u42 42) u106 106),Z2249,Z2249⟩,⟨Z3212,(R Z6651 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z748 79),Z4510,(R Z7571 u104 104),(R u79 Z748 79)⟩,⟨Z1505,(R (R Z5265 u84 84) u96 96),Z1505,Z1505⟩,⟨Z2471,Z6107,Z2471,Z2471⟩,⟨Z3352,(R Z6811 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3639,Z7120,Z158⟩,⟨Z1048,Z4864,(R Z7823 u104 104),Z1048⟩,⟨Z1819,(R (R Z5406 u86 86) u124 124),Z1819,Z1819⟩,⟨(R u102 Z2782 102),Z6300,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u1 Z408 1),Z3829,(R Z7241 u104 104),(R u1 Z408 1)⟩,⟨Z1296,(R (R Z5011 u76 76) u96 96),Z1296,Z1296⟩,⟨Z2037,(R Z5709 u96 96),Z2037,Z2037⟩,⟨(R (R (R Z3017 u106 106) u114 114) u124 124),Z6520,(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R (R Z3017 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4164 u42 42) u106 106),(R Z7355 u104 104),(R u79 Z646 79)⟩,⟨Z1399,Z5156,Z1399,Z1399⟩,⟨Z2300,(R Z5858 u124 124),Z2300,Z2300⟩,⟨Z3229,Z6710,Z3229,Z3229⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4652 u42 42) u106 106),Z7623,(R u15 Z766 15)⟩,⟨Z1521,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1521,Z1521⟩,⟨(R u49 Z2514 49),(R Z6144 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3446,(R Z6832 u104 104),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3508,(R Z6868 u104 104),(R u65 Z24 65)⟩,⟨Z885,Z4726,(R Z7671 u104 104),Z885⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5327 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2607 49),Z6192,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3694,Z7175,(R u1 Z211 1)⟩,⟨(R Z1153 u24 24),(R Z4920 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u116 Z1860 116),(R (R Z5490 u42 42) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2862,Z6408,Z2862,Z2862⟩⟩,⟨⟨Z471,Z3880,(R Z7273 u104 104),Z471⟩,⟨Z1321,(R Z5059 u84 84),Z1321,Z1321⟩,⟨Z2122,Z5763,Z2122,Z2122⟩,⟨(R u63 Z3127 63),Z6566,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4282 u86 86),(R Z7427 u104 104),(R u70 Z706 70)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5205 u84 84) u86 86),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2358,Z5966,Z2358,Z2358⟩,⟨(R u127 Z3260 127),Z6759,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,Z7051,(R u65 Z63 65)⟩,⟨Z935,(R (R Z4773 u84 84) u96 96),Z7725,Z935⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5353 u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124),Z6226,(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3739,Z7194,(R (R u70 Z294 70) u86 86)⟩,⟨Z1235,(R (R Z4940 u76 76) u86 86),Z1235,Z1235⟩,⟨(R u102 Z1955 102),(R (R Z5568 u42 42) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2921 49),Z6448,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4006 u96 96),Z7298,(R u15 Z519 15)⟩,⟨Z1339,(R Z5083 u86 86),Z1339,Z1339⟩,⟨Z2229,(R (R Z5820 u42 42) u106 106),Z2229,Z2229⟩,⟨Z3188,Z6622,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z732 15),Z4454,(R Z7454 u104 104),(R u15 Z732 15)⟩,⟨Z1490,(R Z5235 u84 84),Z1490,Z1490⟩,⟨Z2401,(R Z6004 u104 104),Z2401,Z2401⟩,⟨(R (R Z3316 u96 96) u124 124),Z6782,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,Z7107,(R u65 Z116 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4838 u96 96),Z7761,(R (R Z995 u24 24) u52 52)⟩,⟨Z1797,(R Z5381 u86 86),Z1797,Z1797⟩,⟨Z2757,(R Z6266 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z371,Z3771,Z7227,Z371⟩,⟨Z1283,(R Z4983 u76 76),Z1283,Z1283⟩,⟨Z1984,(R Z5653 u96 96),Z1984,Z1984⟩,⟨Z2976,Z6490,Z2976,Z2976⟩⟩,⟨⟨Z589,(R Z4100 u76 76),Z7339,Z589⟩,⟨Z1382,(R (R Z5131 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2259,(R (R Z5843 u42 42) u106 106),Z2259,Z2259⟩,⟨Z3216,Z6660,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z752 79),(R Z4534 u96 96),Z7578,(R u79 Z752 79)⟩,⟨Z1509,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1509,Z1509⟩,⟨Z2478,Z6118,Z2478,Z2478⟩,⟨Z3392,Z6819,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z162,Z3645,Z7124,Z162⟩,⟨Z1069,Z4879,(R Z7832 u104 104),Z1069⟩,⟨Z1825,(R Z5412 u86 86),Z1825,Z1825⟩,⟨Z2806,Z6314,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z420 1),Z3842,Z7246,(R u1 Z420 1)⟩,⟨Z1300,(R (R Z5019 u76 76) u124 124),Z1300,Z1300⟩,⟨Z2047,(R Z5716 u96 96),Z2047,Z2047⟩,⟨(R u63 Z3024 63),Z6535,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4178,Z7375,(R u79 Z657 79)⟩,⟨Z1403,(R (R Z5174 u42 42) u106 106),Z1403,Z1403⟩,⟨Z2316,Z5882,Z2316,Z2316⟩,⟨(R u63 Z3238 63),Z6736,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4659 u42 42) u106 106),Z7633,(R u79 Z788 79)⟩,⟨Z1533,(R Z5300 u84 84),Z1533,Z1533⟩,⟨(R u113 Z2530 113),Z6156,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z6837,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z6843,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4672 u42 42) u106 106),Z7642,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1549 u96 96),(R Z5307 u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2536 113),Z6170,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z167,Z3661,Z7144,Z167⟩,⟨Z1075,(R (R Z4888 u42 42) u106 106),Z1075,Z1075⟩,⟨Z1836,Z5418,Z1836,Z1836⟩,⟨(R u63 Z2826 63),(R Z6323 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3858,Z7251,(R u65 Z437 65)⟩,⟨Z1305,(R (R Z5034 u76 76) u124 124),Z1305,Z1305⟩,⟨(R Z2053 u38 38),(R (R (R Z5733 u42 42) u96 96) u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u127 Z3062 127),(R Z6543 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,(R Z4222 u84 84),Z7388,Z671⟩,⟨Z1408,Z5189,Z1408,Z1408⟩,⟨Z2331,Z5911,Z2331,Z2331⟩,⟨(R u127 Z3248 127),Z6747,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,Z6879,(R u65 Z30 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R (R Z4740 u76 76) u96 96),Z7687,(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R Z1631 u24 24),(R Z5335 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6200,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3703,Z7180,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u88 Z1161 88),(R (R Z4927 u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1892 u38 38),(R Z5510 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u116 Z2886 116),Z6420,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z485 u42 42),Z3885,Z7281,(R Z485 u42 42)⟩,⟨Z1326,(R Z5069 u84 84),Z1326,Z1326⟩,⟨Z2135,(R (R Z5770 u42 42) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z6580,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z713,(R Z4298 u86 86),Z7435,Z713⟩,⟨Z1456,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1456,Z1456⟩,⟨(R u102 Z2376 102),Z5980,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3267 63),Z6767,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3575,(R Z7061 u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨Z960,(R Z4789 u86 86),Z7739,Z960⟩,⟨(R u102 Z1751 102),(R (R (R (R Z5366 u42 42) u86 86) u96 96) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2719 49),Z6242,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3747,Z7201,(R u79 Z331 79)⟩,⟨Z1256,(R (R Z4948 u76 76) u86 86),Z1256,Z1256⟩,⟨(R u102 (R u70 Z1960 70) 102),(R Z5598 u96 96),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u113 Z2943 113),Z6460,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4042 u124 124),Z7305,(R u79 Z556 79)⟩,⟨Z1355,Z5089,Z1355,Z1355⟩,⟨Z2237,(R Z5826 u124 124),Z2237,Z2237⟩,⟨Z3196,(R Z6635 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4488 u42 42) u106 106),(R Z7469 u104 104),(R u15 Z741 15)⟩,⟨Z1497,(R (R Z5245 u84 84) u124 124),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6016,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3323,Z6787,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,Z7112,(R u65 Z128 65)⟩,⟨Z1027,(R (R (R Z4852 u42 42) u96 96) u106 106),Z7787,Z1027⟩,⟨Z1809,(R (R (R Z5397 u42 42) u86 86) u106 106),Z1809,Z1809⟩,⟨(R Z2774 u38 38),Z6276,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z378 u24 24),Z3813,Z7233,(R Z378 u24 24)⟩,⟨Z1289,(R Z5001 u76 76),Z1289,Z1289⟩,⟨(R Z2024 u104 104),(R (R Z5680 u42 42) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2990 u42 42),Z6500,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4122 u84 84),Z7345,(R u15 Z621 15)⟩,⟨Z1390,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1390,Z1390⟩,⟨Z2273,(R (R (R Z5848 u42 42) u106 106) u124 124),Z2273,Z2273⟩,⟨Z3222,Z6676,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4623 u42 42) u106 106),(R Z7590 u104 104),(R u15 Z759 15)⟩,⟨Z1514,(R Z5287 u84 84),Z1514,Z1514⟩,⟨(R Z2502 u104 104),Z6128,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3412,Z6824,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3493,Z6854,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4694,Z7655,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1553,(R Z5311 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2546 49),Z6176,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3668,Z7162,(R Z190 u84 84)⟩,⟨Z1094,(R (R Z4904 u76 76) u84 84),Z1094,Z1094⟩,⟨(R u116 Z1847 116),(R (R Z5436 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2841 127),Z6334,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3864,Z7256,(R u65 Z447 65)⟩,⟨Z1311,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1311,Z1311⟩,⟨Z2102,(R (R (R Z5737 u42 42) u96 96) u106 106),Z2102,Z2102⟩,⟨(R Z3093 u52 52),Z6550,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4238 u84 84),Z7412,(R Z692 u6 6)⟩,⟨Z1412,(R (R Z5196 u84 84) u86 86),Z1412,Z1412⟩,⟨Z2343,Z5938,Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z6752,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3533,Z7040,(R u1 Z37 1)⟩,⟨Z922,Z4756,(R Z7698 u104 104),Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5341 u86 86) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6207 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3722,Z7186,(R u70 Z275 70)⟩,⟨Z1181,(R (R Z4933 u76 76) u84 84),Z1181,Z1181⟩,⟨Z1897,Z5531,Z1897,Z1897⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6428,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3927,Z7286,(R (R Z507 u76 76) u106 106)⟩,⟨Z1331,(R Z5074 u86 86),Z1331,Z1331⟩,⟨Z2209,(R Z5777 u124 124),Z2209,Z2209⟩,⟨(R u127 Z3164 127),Z6600,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z4344 u42 42) u106 106),Z7440,(R u70 Z717 70)⟩,⟨Z1471,(R Z5225 u84 84),Z1471,Z1471⟩,⟨(R u102 Z2383 102),Z5988,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3271 63),Z6771,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7071,Z88⟩,⟨(R Z967 u84 84),(R Z4795 u86 86),(R Z7748 u104 104),(R Z967 u84 84)⟩,⟨Z1782,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2738 113),Z6250,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3760,Z7218,(R u79 Z341 79)⟩,⟨Z1261,(R (R Z4968 u76 76) u96 96),Z1261,Z1261⟩,⟨(R u102 (R u70 Z1970 70) 102),(R (R Z5606 u96 96) u124 124),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u113 Z2953 113),(R Z6468 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z574,(R Z4070 u76 76),Z7330,Z574⟩,⟨Z1369,(R Z5100 u124 124),Z1369,Z1369⟩,⟨Z2242,Z5832,Z2242,Z2242⟩,⟨Z3208,(R Z6646 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z745 79),Z4500,Z7481,(R u79 Z745 79)⟩,⟨Z1502,(R (R Z5260 u84 84) u96 96),Z1502,Z1502⟩,⟨Z2454,Z6102,Z2454,Z2454⟩,⟨Z3327,Z6792,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3633,Z7117,Z141⟩,⟨Z1038,Z4860,Z7808,Z1038⟩,⟨Z1815,(R (R (R (R Z5401 u42 42) u86 86) u106 106) u124 124),Z1815,Z1815⟩,⟨(R Z2778 u38 38),Z6290,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3823,Z7238,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1293,(R (R Z5006 u76 76) u96 96),Z1293,Z1293⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨(R (R Z3013 u114 114) u124 124),Z6512,(R (R Z3013 u114 114) u124 124),(R (R Z3013 u114 114) u124 124)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4146 u96 96),Z7351,(R u15 Z634 15)⟩,⟨Z1395,Z5149,Z1395,Z1395⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R (R Z5852 u42 42) u106 106) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3226,Z6688,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z763 15),(R Z4642 u124 124),Z7611,(R u15 Z763 15)⟩,⟨Z1518,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1518,Z1518⟩,⟨(R u49 Z2509 49),Z6140,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3433,Z6829,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z6864 u104 104),(R u65 Z21 65)⟩,⟨Z875,(R Z4716 u124 124),(R Z7667 u104 104),Z875⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5320 u42 42) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z6188,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z194,Z3689,Z7169,Z194⟩,⟨Z1129,(R Z4913 u76 76),Z1129,Z1129⟩,⟨(R u116 Z1854 116),(R (R (R Z5457 u42 42) u96 96) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 Z2850 127),Z6402,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z455,Z3874,Z7267,Z455⟩,⟨Z1318,(R (R Z5045 u76 76) u124 124),Z1318,Z1318⟩,⟨(R Z2108 u42 42),(R (R Z5748 u96 96) u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3097 u52 52),Z6556,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4266 u86 86),Z7423,(R Z697 u6 6)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2348,Z5961,Z2348,Z2348⟩,⟨(R u127 Z3256 127),Z6756,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R Z7046 u104 104),(R u1 Z44 1)⟩,⟨Z926,Z4767,(R Z7714 u104 104),Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5348 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u124 124),Z6216,(R (R u116 (R Z2694 u114 114) 116) u124 124),(R (R u116 (R Z2694 u114 114) 116) u124 124)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3733,Z7191,(R u102 (R u70 Z286 70) 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4937 u76 76) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u102 Z1906 102),(R (R Z5559 u42 42) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2914 49),Z6442,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3959,Z7295,(R (R Z511 u76 76) u106 106)⟩,⟨Z1335,(R Z5080 u86 86),Z1335,Z1335⟩,⟨Z2219,(R (R Z5817 u42 42) u106 106),Z2219,Z2219⟩,⟨Z3177,Z6610,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),Z4438,(R Z7446 u104 104),(R u15 Z728 15)⟩,⟨Z1481,(R Z5231 u84 84),Z1481,Z1481⟩,⟨Z2390,Z5996,Z2390,Z2390⟩,⟨(R u127 Z3292 127),Z6778,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,Z7096,(R u1 Z100 1)⟩,⟨Z978,(R Z4827 u96 96),(R Z7753 u104 104),Z978⟩,⟨Z1789,(R Z5378 u86 86),Z1789,Z1789⟩,⟨(R u113 Z2745 113),Z6258,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z349,Z3764,Z7223,Z349⟩,⟨Z1267,(R Z4973 u76 76),Z1267,Z1267⟩,⟨Z1980,(R (R Z5635 u42 42) u106 106),Z1980,Z1980⟩,⟨Z2961,Z6476,Z2961,Z2961⟩⟩,⟨⟨Z582,(R (R (R Z4094 u42 42) u76 76) u106 106),Z7335,Z582⟩,⟨Z1376,Z5114,Z1376,Z1376⟩,⟨Z2250,(R (R Z5840 u42 42) u106 106),Z2250,Z2250⟩,⟨Z3213,(R Z6652 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z749 79),(R Z4522 u96 96),Z7573,(R u79 Z749 79)⟩,⟨Z1506,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1506,Z1506⟩,⟨Z2472,Z6108,Z2472,Z2472⟩,⟨Z3353,Z6816,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z159,Z3641,(R Z7121 u104 104),Z159⟩,⟨Z1049,Z4865,(R Z7825 u104 104),Z1049⟩,⟨Z1820,(R Z5407 u86 86),Z1820,Z1820⟩,⟨(R u102 Z2787 102),Z6302,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3830,Z7242,(R u1 Z411 1)⟩,⟨Z1297,(R (R (R Z5014 u42 42) u76 76) u106 106),Z1297,Z1297⟩,⟨Z2038,(R (R (R Z5710 u42 42) u96 96) u106 106),Z2038,Z2038⟩,⟨Z3018,Z6526,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),Z4170,Z7360,(R u79 Z647 79)⟩,⟨Z1400,(R (R Z5165 u42 42) u106 106),Z1400,Z1400⟩,⟨Z2303,(R Z5864 u124 124),Z2303,Z2303⟩,⟨(R u63 Z3233 63),Z6712,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4654 u42 42) u106 106),Z7626,(R u15 Z767 15)⟩,⟨Z1522,(R (R (R (R Z5296 u42 42) u84 84) u106 106) u124 124),Z1522,Z1522⟩,⟨(R u49 Z2515 49),Z6148,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,Z6833,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,Z6872,(R u65 Z25 65)⟩,⟨Z886,(R Z4733 u76 76),(R Z7672 u104 104),Z886⟩,⟨(R Z1627 u24 24),(R Z5328 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2609 49),Z6193,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3696,Z7176,(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u116 Z1864 116),(R (R Z5491 u42 42) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2873,Z6410,Z2873,Z2873⟩⟩,⟨⟨Z480,Z3881,(R Z7274 u104 104),Z480⟩,⟨Z1322,(R (R Z5062 u84 84) u96 96),Z1322,Z1322⟩,⟨(R Z2130 u106 106),Z5764,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3128 63),Z6568,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z707,(R (R (R Z4286 u42 42) u86 86) u106 106),Z7428,Z707⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R Z5206 u84 84) u86 86) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2364,Z5968,Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z6760,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3561,Z7052,(R u65 Z64 65)⟩,⟨Z938,(R (R (R Z4777 u42 42) u84 84) u106 106),Z7726,Z938⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z5356 u42 42) u86 86) u106 106),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124),Z6228,(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124)⟩⟩,⟨⟨Z300,Z3741,(R Z7195 u104 104),Z300⟩,⟨Z1236,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1236,Z1236⟩,⟨(R u102 Z1956 102),(R (R (R Z5570 u42 42) u106 106) u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2927 49),Z6450,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4022 u42 42) u106 106),Z7299,(R u15 Z531 15)⟩,⟨Z1340,(R Z5084 u86 86),Z1340,Z1340⟩,⟨Z2230,(R (R (R Z5821 u42 42) u106 106) u124 124),Z2230,Z2230⟩,⟨Z3191,Z6624,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z734 15),Z4466,Z7456,(R u15 Z734 15)⟩,⟨Z1493,(R (R Z5236 u84 84) u96 96),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6006,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,Z6783,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,Z7108,(R u65 Z117 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z4842 u42 42) u106 106),Z7768,(R (R Z996 u24 24) u52 52)⟩,⟨Z1798,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1798,Z1798⟩,⟨Z2762,(R Z6267 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3773,Z7228,(R (R Z374 u6 6) u24 24)⟩,⟨Z1285,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1285,Z1285⟩,⟨Z1989,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1989,Z1989⟩,⟨Z2978,Z6492,Z2978,Z2978⟩⟩,⟨⟨Z590,(R Z4102 u76 76),Z7341,Z590⟩,⟨Z1383,Z5134,Z1383,Z1383⟩,⟨Z2260,(R (R Z5844 u42 42) u106 106),Z2260,Z2260⟩,⟨Z3218,Z6668,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z753 79),(R Z4538 u96 96),(R Z7581 u104 104),(R u79 Z753 79)⟩,⟨Z1510,(R Z5273 u84 84),Z1510,Z1510⟩,⟨Z2479,Z6120,Z2479,Z2479⟩,⟨Z3393,Z6820,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z163,Z3647,Z7126,Z163⟩,⟨(R Z1070 u86 86),Z4880,Z7844,(R Z1070 u86 86)⟩,⟨Z1827,(R (R Z5413 u86 86) u124 124),Z1827,Z1827⟩,⟨(R u63 Z2814 63),Z6315,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3847,Z7247,(R u1 Z423 1)⟩,⟨Z1301,(R (R (R Z5029 u42 42) u76 76) u106 106),Z1301,Z1301⟩,⟨Z2048,(R (R (R Z5725 u42 42) u96 96) u106 106),Z2048,Z2048⟩,⟨(R u63 Z3025 63),Z6536,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4186,(R Z7379 u104 104),(R u79 Z658 79)⟩,⟨Z1404,(R (R Z5175 u42 42) u106 106),Z1404,Z1404⟩,⟨Z2318,Z5891,Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z6737,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4660 u42 42) u106 106),Z7635,(R u79 Z793 79)⟩,⟨Z1536,(R (R Z5301 u84 84) u124 124),Z1536,Z1536⟩,⟨(R u113 Z2531 113),Z6162,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z6838,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,Z6846,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4678,(R Z7645 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5308 u84 84) u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2537 113),Z6172,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z174,Z3663,Z7151,Z174⟩,⟨Z1081,Z4890,Z1081,Z1081⟩,⟨(R Z1842 u52 52),Z5419,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u127 Z2834 127),Z6328,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,Z7252,(R u65 Z440 65)⟩,⟨Z1306,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1306,Z1306⟩,⟨(R Z2054 u38 38),(R (R (R Z5734 u42 42) u96 96) u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z3063 127),(R Z6544 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z678,(R (R (R Z4226 u42 42) u84 84) u106 106),Z7390,Z678⟩,⟨Z1409,(R Z5192 u124 124),Z1409,Z1409⟩,⟨Z2338,Z5914,Z2338,Z2338⟩,⟨(R u127 Z3249 127),Z6748,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,Z6883,(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R (R Z4744 u42 42) u76 76) u106 106),Z7688,(R (R Z914 u84 84) u114 114)⟩,⟨Z1659,(R Z5336 u86 86),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6202,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,(R Z7181 u104 104),(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1893 u38 38),(R (R Z5514 u42 42) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2889 88),(R Z6422 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z491,Z3886,Z7282,Z491⟩,⟨Z1327,(R Z5070 u84 84),Z1327,Z1327⟩,⟨Z2189,(R (R (R Z5772 u42 42) u106 106) u124 124),Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z6583,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4306 u86 86) u124 124),Z7436,(R u70 Z714 70)⟩,⟨Z1464,(R Z5218 u84 84),Z1464,Z1464⟩,⟨Z2377,Z5982,Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z6768,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,Z7066,(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z4791 u86 86),Z7740,(R Z964 u84 84)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5367 u86 86) u96 96),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2727 113),Z6244,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3756,Z7215,(R u79 Z334 79)⟩,⟨Z1257,(R (R Z4949 u76 76) u86 86),Z1257,Z1257⟩,⟨(R u102 Z1967 102),(R Z5600 u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2946 113),Z6462,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4046,Z7306,(R u79 Z557 79)⟩,⟨Z1356,Z5090,Z1356,Z1356⟩,⟨Z2238,Z5828,Z2238,Z2238⟩,⟨Z3197,(R Z6636 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z742 79),Z4490,(R Z7472 u104 104),(R u79 Z742 79)⟩,⟨Z1499,(R (R Z5247 u84 84) u96 96),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6022,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3324,Z6788,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,Z7113,(R u65 Z129 65)⟩,⟨Z1031,(R Z4855 u96 96),Z7789,Z1031⟩,⟨Z1812,(R (R (R Z5398 u42 42) u86 86) u106 106),Z1812,Z1812⟩,⟨Z2775,Z6278,Z2775,Z2775⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3814,Z7234,(R (R Z379 u6 6) u24 24)⟩,⟨Z1290,(R (R Z5002 u76 76) u96 96),Z1290,Z1290⟩,⟨(R Z2025 u104 104),(R (R Z5689 u42 42) u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2991 u42 42),Z6504,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4126 u86 86),(R Z7346 u104 104),(R u15 Z622 15)⟩,⟨Z1392,(R Z5144 u96 96),Z1392,Z1392⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5849 u42 42) u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3223,Z6682,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4624 u42 42) u106 106),Z7595,(R u15 Z760 15)⟩,⟨Z1515,(R Z5288 u84 84),Z1515,Z1515⟩,⟨Z2503,Z6130,Z2503,Z2503⟩,⟨Z3417,Z6825,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R Z6856 u104 104),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4710,Z7658,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5314 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z6182,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3670,Z7163,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z4905 u76 76) u86 86),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1848,Z5438,Z1848,Z1848⟩,⟨(R u127 Z2846 127),Z6336,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R Z7258 u104 104),(R u65 Z449 65)⟩,⟨Z1315,(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124),Z1315,Z1315⟩,⟨(R Z2104 u42 42),(R Z5739 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3094,Z6551,Z3094,Z3094⟩⟩,⟨⟨Z694,(R (R Z4246 u84 84) u124 124),Z7413,Z694⟩,⟨Z1413,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1413,Z1413⟩,⟨Z2344,Z5958,Z2344,Z2344⟩,⟨(R u127 Z3253 127),Z6753,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,Z7041,(R u1 Z38 1)⟩,⟨Z923,(R Z4757 u96 96),Z7700,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5342 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6208 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3725,Z7187,(R u102 (R u70 Z277 70) 102)⟩,⟨(R u88 Z1218 88),(R (R Z4934 u76 76) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u102 Z1899 102),(R (R (R Z5535 u42 42) u96 96) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u88 Z2900 88),Z6430,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z3931 u96 96),Z7288,(R (R Z508 u76 76) u106 106)⟩,⟨Z1332,(R Z5075 u86 86),Z1332,Z1332⟩,⟨Z2214,Z5779,Z2214,Z2214⟩,⟨(R u127 Z3165 127),(R Z6603 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z720,Z4419,Z7442,Z720⟩,⟨Z1478,(R Z5227 u84 84),Z1478,Z1478⟩,⟨Z2384,Z5990,Z2384,Z2384⟩,⟨(R u63 Z3272 63),(R Z6772 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3593,(R Z7075 u104 104),(R u1 Z89 1)⟩,⟨Z969,(R Z4798 u86 86),(R Z7749 u104 104),Z969⟩,⟨Z1786,(R (R Z5372 u86 86) u96 96),Z1786,Z1786⟩,⟨(R u113 Z2739 113),Z6252,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3761,Z7219,(R u79 Z343 79)⟩,⟨Z1262,(R Z4969 u76 76),Z1262,Z1262⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5615 u124 124),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2955 113),Z6470,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z579,(R Z4074 u76 76),Z7331,Z579⟩,⟨Z1370,Z5102,Z1370,Z1370⟩,⟨Z2247,(R Z5833 u124 124),Z2247,Z2247⟩,⟨Z3209,(R Z6647 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z746 79),Z4502,Z7484,(R u79 Z746 79)⟩,⟨Z1503,(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),Z1503,Z1503⟩,⟨Z2465,Z6104,Z2465,Z2465⟩,⟨Z3328,Z6806,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z149,Z3635,Z7118,Z149⟩,⟨Z1045,(R (R Z4861 u42 42) u106 106),Z7810,Z1045⟩,⟨Z1817,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1817,Z1817⟩,⟨(R Z2779 u38 38),Z6292,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3826,Z7239,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1294,(R (R Z5008 u76 76) u96 96),Z1294,Z1294⟩,⟨Z2035,(R Z5703 u124 124),Z2035,Z2035⟩,⟨(R (R (R Z3015 u106 106) u114 114) u124 124),Z6514,(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R (R Z3015 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z643,Z4158,Z7353,Z643⟩,⟨Z1397,(R (R Z5150 u42 42) u106 106),Z1397,Z1397⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5853,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3227,Z6696,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4649 u42 42) u106 106),(R Z7616 u104 104),(R u15 Z764 15)⟩,⟨Z1519,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1519,Z1519⟩,⟨(R u49 Z2510 49),(R Z6142 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,Z6830,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R Z6865 u104 104),(R u65 Z22 65)⟩,⟨Z876,Z4718,(R Z7668 u104 104),Z876⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5323 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z6189,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3690,Z7172,(R u1 Z206 1)⟩,⟨Z1141,(R (R (R Z4914 u42 42) u76 76) u106 106),Z1141,Z1141⟩,⟨(R u116 Z1858 116),(R (R Z5481 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2852 127),Z6404,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z459,Z3875,Z7270,Z459⟩,⟨Z1319,(R (R Z5052 u76 76) u124 124),Z1319,Z1319⟩,⟨Z2109,(R Z5749 u96 96),Z2109,Z2109⟩,⟨Z3124,Z6562,Z3124,Z3124⟩⟩,⟨⟨(R u70 Z702 70),(R Z4267 u86 86),Z7424,(R u70 Z702 70)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5202 u84 84) u86 86),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2351,Z5962,Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z6757 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,Z7047,(R u1 Z45 1)⟩,⟨Z927,(R (R Z4768 u84 84) u86 86),(R Z7716 u104 104),Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5350 u86 86) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124),Z6218,(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3735,Z7192,(R u102 (R u70 Z288 70) 102)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4938 u76 76) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z1911,(R (R Z5566 u42 42) u106 106),Z1911,Z1911⟩,⟨(R u49 Z2917 49),Z6444,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z512,(R Z3974 u76 76),Z7296,Z512⟩,⟨Z1336,(R (R (R Z5081 u42 42) u86 86) u106 106),Z1336,Z1336⟩,⟨Z2224,(R (R Z5818 u42 42) u106 106),Z2224,Z2224⟩,⟨Z3182,Z6612,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4444 u42 42) u106 106),Z7448,(R u15 Z730 15)⟩,⟨Z1482,(R Z5232 u84 84),Z1482,Z1482⟩,⟨(R u102 Z2394 102),(R Z6002 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3293 127),Z6780,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3598,(R Z7100 u104 104),(R u1 Z104 1)⟩,⟨Z984,(R (R Z4831 u42 42) u106 106),Z7757,Z984⟩,⟨Z1791,(R Z5379 u86 86),Z1791,Z1791⟩,⟨Z2750,Z6262,Z2750,Z2750⟩⟩,⟨⟨Z353,Z3765,Z7225,Z353⟩,⟨Z1268,(R Z4975 u76 76),Z1268,Z1268⟩,⟨Z1981,(R (R (R Z5636 u42 42) u106 106) u124 124),Z1981,Z1981⟩,⟨Z2965,Z6480,Z2965,Z2965⟩⟩,⟨⟨Z585,(R (R (R Z4096 u42 42) u76 76) u106 106),(R Z7336 u104 104),Z585⟩,⟨Z1377,(R Z5127 u96 96),Z1377,Z1377⟩,⟨Z2251,(R (R (R Z5841 u42 42) u106 106) u124 124),Z2251,Z2251⟩,⟨Z3214,Z6654,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4526 u42 42) u96 96) u106 106),Z7576,(R u79 Z750 79)⟩,⟨Z1507,(R (R Z5267 u84 84) u96 96),Z1507,Z1507⟩,⟨Z2475,Z6110,Z2475,Z2475⟩,⟨Z3357,Z6817,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z160,Z3642,Z7122,Z160⟩,⟨Z1063,(R (R Z4876 u42 42) u106 106),(R Z7828 u104 104),Z1063⟩,⟨Z1822,(R (R Z5410 u86 86) u124 124),Z1822,Z1822⟩,⟨(R u102 Z2793 102),Z6306,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,Z7243,(R u1 Z414 1)⟩,⟨Z1298,(R Z5015 u76 76),Z1298,Z1298⟩,⟨Z2039,(R Z5713 u96 96),Z2039,Z2039⟩,⟨(R u63 Z3019 63),Z6528,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4174,(R Z7363 u104 104),(R u79 Z648 79)⟩,⟨Z1401,(R (R Z5172 u42 42) u106 106),Z1401,Z1401⟩,⟨Z2304,(R Z5869 u124 124),Z2304,Z2304⟩,⟨(R u63 Z3235 63),Z6731,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4656 u42 42) u106 106),Z7629,(R u15 Z768 15)⟩,⟨Z1525,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1525,Z1525⟩,⟨(R u49 Z2518 49),Z6150,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z6834,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3514,Z6874,(R u65 Z26 65)⟩,⟨Z887,(R (R Z4735 u76 76) u86 86),Z7676,Z887⟩,⟨(R Z1628 u24 24),(R (R Z5329 u86 86) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6194,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3697,Z7177,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u88 Z1156 88),(R (R Z4923 u76 76) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1866 u104 104),(R (R (R Z5492 u42 42) u106 106) u124 124),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6415,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R Z482 u42 42),Z3882,(R Z7276 u104 104),(R Z482 u42 42)⟩,⟨Z1323,(R Z5063 u84 84),Z1323,Z1323⟩,⟨(R Z2131 u106 106),Z5765,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),Z6571,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z4288 u42 42) u86 86) u106 106),Z7429,(R u70 Z708 70)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R Z5207 u84 84) u86 86),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5970,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3263 127),Z6762,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7053,(R u65 Z65 65)⟩,⟨Z940,(R Z4785 u86 86),Z7728,Z940⟩,⟨(R Z1735 u38 38),(R Z5359 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2700,Z6230,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3742,Z7197,(R u15 Z309 15)⟩,⟨Z1239,(R (R Z4942 u76 76) u86 86),Z1239,Z1239⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R Z5571 u42 42) u106 106),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u49 Z2930 49),Z6452,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4024 u42 42) u106 106),(R Z7300 u104 104),(R u79 Z550 79)⟩,⟨Z1341,(R (R Z5086 u86 86) u124 124),Z1341,Z1341⟩,⟨Z2231,(R (R Z5822 u42 42) u106 106),Z2231,Z2231⟩,⟨Z3192,Z6628,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z735 15),(R Z4470 u96 96),Z7459,(R u15 Z735 15)⟩,⟨Z1494,(R Z5237 u84 84),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6008,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,Z6784,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,Z7109,(R u65 Z118 65)⟩,⟨Z1023,Z4848,(R Z7777 u104 104),Z1023⟩,⟨Z1799,(R Z5393 u86 86),Z1799,Z1799⟩,⟨Z2766,Z6270,Z2766,Z2766⟩⟩,⟨⟨(R Z375 u6 6),Z3774,Z7229,(R Z375 u6 6)⟩,⟨Z1286,(R Z4987 u76 76),Z1286,Z1286⟩,⟨Z1999,(R Z5659 u96 96),Z1999,Z1999⟩,⟨Z2987,Z6494,Z2987,Z2987⟩⟩,⟨⟨Z591,(R Z4106 u76 76),Z7342,Z591⟩,⟨Z1387,Z5137,Z1387,Z1387⟩,⟨Z2261,(R (R (R Z5845 u42 42) u106 106) u124 124),Z2261,Z2261⟩,⟨Z3219,Z6670,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z754 79),(R Z4542 u96 96),Z7584,(R u79 Z754 79)⟩,⟨Z1511,(R (R Z5275 u84 84) u124 124),Z1511,Z1511⟩,⟨Z2493,Z6122,Z2493,Z2493⟩,⟨Z3395,Z6821,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z164,Z3649,Z7127,Z164⟩,⟨(R Z1071 u86 86),(R (R Z4884 u42 42) u106 106),Z7845,(R Z1071 u86 86)⟩,⟨Z1829,(R Z5414 u86 86),Z1829,Z1829⟩,⟨(R u63 Z2815 63),Z6318,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3848,Z7248,(R u1 Z424 1)⟩,⟨Z1302,(R Z5030 u76 76),Z1302,Z1302⟩,⟨Z2049,(R Z5728 u96 96),Z2049,Z2049⟩,⟨(R u127 Z3056 127),Z6538,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4190 u84 84) u86 86),(R Z7381 u104 104),(R u79 Z659 79)⟩,⟨Z1405,(R (R (R Z5176 u42 42) u106 106) u124 124),Z1405,Z1405⟩,⟨Z2319,Z5895,Z2319,Z2319⟩,⟨(R u63 Z3242 63),Z6738,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4664 u42 42) u106 106),(R Z7636 u104 104),(R (R Z810 u76 76) u96 96)⟩,⟨Z1545,(R Z5303 u84 84),Z1545,Z1545⟩,⟨(R u113 Z2533 113),Z6164,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3462,Z6839,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33083 ok33083)
