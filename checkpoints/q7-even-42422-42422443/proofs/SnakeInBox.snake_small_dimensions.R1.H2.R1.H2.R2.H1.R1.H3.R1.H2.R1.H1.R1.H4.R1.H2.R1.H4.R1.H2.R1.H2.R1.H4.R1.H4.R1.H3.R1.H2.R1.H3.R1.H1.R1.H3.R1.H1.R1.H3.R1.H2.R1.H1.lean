import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35495 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 111060607369290) (lf 90117)) (node (lf 417827) (lf 12080021528) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 1080976073238118458) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726093) (lf 108864469598278) (lf 15906726093) (lf 15906726093))) (node (node (lf 1006739467) (lf 3342709) (lf 91266445082662) (lf 1006739467)) (node (lf 1581231) (lf 117658213859356) (lf 1581231) (lf 1581231)) (node (lf 51133264076883) (lf 9298167932724164952142) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980549813) (lf 801722106659618824) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731940489) (lf 864790095440904244) (lf 909828286778523704) (lf 9731940489)) (node (lf 65424633258007) (lf 102266661453876) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725987057755) (lf 860288693293219852) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 8707745983091911983112) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1286173) (lf 117657408552976) (lf 8117540277710028996676) (lf 1286173)) (node (lf 1564855) (lf 9297996778346138517550) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 882810541465698342) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 828752501322219556) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597575) (lf 3162451) (lf 1062970468271489116) (lf 1597575)) (node (lf 56628540203047) (lf 837768490630152216) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886871749) (lf 7896134310629814681664) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 972888576562495562) (lf 16175194347) (lf 16175194347))) (node (node (lf 7453250302387237781643) (lf 1335363) (lf 909820588586516522) (lf 7453250302387237781643)) (node (lf 100617462112403) (lf 6863008536317934354460) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441748167) (lf 9298167939321234718810) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7231862342004387381256) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 105564055699520) (lf 891820483057057852) (lf 12013756563)) (node (lf 31339772813337) (lf 123157516910646) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053766813) (lf 90169886367780) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 8117513223126915891208) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084564) (lf 8855247882485865283600) (lf 1098987168515031110) (lf 990879889489084564)) (node (lf 1614019) (lf 8265006135112823734324) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 860288695843356722) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 93468420964394) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3178845) (lf 990882084149493796) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 112163071459352) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100949364644900102929465358) (lf 9298239982621621616704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 972892981051457618) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537279629) (lf 131952334995480) (lf 882803390479368242) (lf 10537279629)) (node (lf 33538661834789) (lf 112160655704092) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348761) (lf 860285394489851912) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 7231925392399170682888) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 1008926174237950042) (lf 129749620490300) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 131954281152576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 118757188690008) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 1098959682335047692) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 927853683088670736) (lf 1062970465587003472) (lf 1319063)) (node (lf 118211393151111) (lf 981883680853753908) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 107764957872188) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 1098976175546335282) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 1062939679261327396) (lf 13355901063)) (node (lf 1941645) (lf 138546787287064) (lf 1941645) (lf 1941645)) (node (lf 7584096337) (lf 1135026966556016730) (lf 7584096337) (lf 7584096337)) (node (lf 16846315731) (lf 1098999268176199772) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 12080144436) (lf 101160438956088) (lf 13892722831)) (node (lf 134702591025317) (lf 8265105201110486532124) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003542139091) (lf 972852292678778888) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732019261) (lf 882780298319200264) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1946378259) (lf 6862891436130552741904) (lf 891820485338775620) (lf 1946378259)) (node (lf 68723570860061) (lf 14630469716) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 909832139095752740) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847))) (node (node (lf 4362346521) (lf 9298140877041540218896) (lf 4362346521) (lf 4362346521)) (node (lf 7047012361) (lf 864791189650931766) (lf 7047012361) (lf 7047012361)) (node (lf 16040943787) (lf 107757508788287) (lf 16040943787) (lf 16040943787)) (node (lf 3277113) (lf 129752305074236) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 120956211920976) (lf 155655)) (node (lf 1466531) (lf 1671192) (lf 1466531) (lf 1466531)) (node (lf 113813212455051) (lf 1135009369000935482) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980517101) (lf 972886383981690950) (lf 16980517101) (lf 16980517101))) (node (node (lf 2885804043) (lf 3219847) (lf 828755796904312874) (lf 2885804043)) (node (lf 1974465) (lf 138548935098396) (lf 1974465) (lf 1974465)) (node (lf 64327672045651) (lf 1135024762163740756) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023543) (lf 891794099207192584) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1135006070465912884) (lf 101162049732664) (lf 1204243)) (node (lf 101717107957911) (lf 12080283700) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 891789698409218060) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975724) (lf 7969885227341442498568) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10478020867438799962124) (lf 138548129792016) (lf 9003002007648207601732) (lf 10478020867438799962124)) (node (lf 70922862567481) (lf 7084369478396991160372) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990819) (lf 945860936248999974) (lf 1990819) (lf 1990819)) (node (lf 3408153) (lf 90169886244900) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 747687702123823140) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 98961684070424) (lf 100617059360903) (lf 100617059360903)) (node (lf 130305886871693) (lf 963875879145603136) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943823) (lf 115461539381328) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 10939924496) (lf 93465468338218) (lf 9887580933094851559428)) (node (lf 102816619585683) (lf 7896044218846057807900) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441649815) (lf 12819005535) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985305) (lf 738665112659066888) (lf 17248985305) (lf 17248985305))) (node (node (lf 99516339626117) (lf 1080969474624847936) (lf 990899676335603772) (lf 99516339626117)) (node (lf 1405158271937314840) (lf 13691732026) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 139103053652125) (lf 105015709696056) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105535) (lf 9003001974662858768392) (lf 2105535) (lf 2105535))) (node (node (lf 270363) (lf 8855256889685120040976) (lf 1062960569982255178) (lf 270363)) (node (lf 1613893) (lf 112162266316852) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 105015306485810) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 93468421324842) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 7969876235535350530084) (lf 13221666949)) (node (lf 12550791339) (lf 1080969471201902616) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 1008919579919646798) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 115455701016658) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 112161126055964) (lf 972875381953134642) (lf 112710479093893)) (node (lf 64325524332597) (lf 1080976071224852508) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973385241) (lf 882780300131205128) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 9002812823478508863496) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 702640708586242064) (lf 990910671452045372) (lf 12282159239)) (node (lf 138001260109979) (lf 14362968150) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537232) (lf 14966489192) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657838145) (lf 8707601870102859120652) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 1135019265948090384) (lf 1099008059235991632) (lf 1269903)) (node (lf 1035941177349128326) (lf 8265105214304626065460) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 6375997500) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 101165002522680) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3260781) (lf 9002983975657512042532) (lf 13745036271623)) (node (lf 61026049810471) (lf 1135026961187029016) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078771728) (lf 963883575726997582) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007157) (lf 134153237332072) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 1671203) (lf 7305793459875714990136) (lf 13892706439)) (node (lf 1098979476296319140) (lf 9298239962830412316700) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 138003542139035) (lf 74773770788872) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329235005) (lf 972852292208787464) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959644179) (lf 7895909104260166680592) (lf 909834883848290372) (lf 3959644179)) (node (lf 68723570810909) (lf 123159664394326) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 945846088077295652) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 891789697402585100) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 10469212184) (lf 6510092321) (lf 6510092321)) (node (lf 7047159877) (lf 8855364996966898057270) (lf 7047159877) (lf 7047159877)) (node (lf 1941613) (lf 945863680263340100) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 107762072289348) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 972892978165776466) (lf 1106053)) (node (lf 1315106069256880132) (lf 14630469656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120410416439435) (lf 9298239979323086733370) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906676941) (lf 108858631249990) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403029131) (lf 3539325) (lf 990885382684377130) (lf 10403029131)) (node (lf 32439284441139) (lf 7084360458003596869660) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610181) (lf 1080987063388209236) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023667) (lf 972858892500008968) (lf 2023667) (lf 2023667))) (node (node (lf 5570453523) (lf 981886984287633466) (lf 8117513249515194957880) (lf 5570453523)) (node (lf 100617327796375) (lf 131953475846196) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 945832893937762316) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609204256988) (lf 909801896888844296) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10478164998020239958028) (lf 6862999522521609830416) (lf 972886377069412422) (lf 10478164998020239958028)) (node (lf 11806492703664705568800) (lf 837768492375031860) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 1098983323579875366) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 90169886441508) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 7969795170742057713700) (lf 4630585349)) (node (lf 819750800901554310) (lf 1080962874132037656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097464516) (lf 1135012667535818816) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040714415) (lf 122610042732624) (lf 16040714415) (lf 16040714415))) (node (node (lf 1206980094371930116) (lf 112161125957648) (lf 828760193340211250) (lf 1206980094371930116)) (node (lf 8929061901273753084066) (lf 9297996768450533867548) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571222) (lf 134153237332063) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999134936) (lf 6789167505832317108232) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 98966046916740) (lf 123158993854560) (lf 990900775847247932) (lf 98966046916740)) (node (lf 12953526453) (lf 131953878499386) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763637916) (lf 108861584040006) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2023663) (lf 801722106928054284) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 9297996761853464100880) (lf 115455700910160) (lf 221207)) (node (lf 112163408068740) (lf 1080976072835465268) (lf 112163408068740) (lf 112163408068740)) (node (lf 7986815079) (lf 97863514972210) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 891810592686915634) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 891802891542118436) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 117661435084824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998018190) (lf 119860458373204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332403) (lf 990910671653404760) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 85767544659996) (lf 1098976173398556722) (lf 1171471)) (node (lf 11363716799950966136868) (lf 8043708243428550230044) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 15034163414) (lf 909832137216704520) (lf 15034163414) (lf 15034163414)) (node (lf 16846315739) (lf 7453313342881852227592) (lf 16846315739) (lf 16846315739))) (node (node (lf 48932092846089) (lf 864770297587499024) (lf 120953259130940) (lf 48932092846089)) (node (lf 1126004372998078618) (lf 16913105020) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471083827036192) (lf 860278799299035172) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050817) (lf 828739302619283468) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564823) (lf 8855364976076177129488) (lf 9003002015344788996178) (lf 1564823)) (node (lf 5973270597) (lf 9298140896832749518900) (lf 5973270597) (lf 5973270597)) (node (lf 7449960491) (lf 12818645052) (lf 7449960491) (lf 7449960491)) (node (lf 3162419) (lf 1098979474081218616) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9003074047650059616292) (lf 9739988966106397196292)) (node (lf 11745452199) (lf 95667980976156) (lf 11745452199) (lf 11745452199)) (node (lf 102158438020455122562727954) (lf 8043744299713359953998) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936101522781667380) (lf 6789032397843495747592) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 44531361882121) (lf 1335380) (lf 8117450199120411656248) (lf 44531361882121)) (node (lf 1098979476296204436) (lf 105564793733166) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 138003407790235) (lf 1098983321566609416) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 1098953083654209544) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 95667175669776) (lf 990899676335702084) (lf 12550643867)) (node (lf 11658900734477227950108) (lf 131956025983066) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106994141370981130044981282) (lf 105014367158308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 972854491232206860) (lf 3244301) (lf 3244301))) (node (node (lf 12953329809) (lf 837755296490422296) (lf 12953329809) (lf 12953329809)) (node (lf 5973352457) (lf 864793388674187322) (lf 5973352457) (lf 5973352457)) (node (lf 13429788193594314408036) (lf 107764958167108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 107762072485956) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 990910675210174552) (lf 1597573)) (node (lf 15369412773) (lf 810743593928343576) (lf 15369412773) (lf 15369412773)) (node (lf 8634004080183119200394) (lf 1008918479602712640) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211023) (lf 111063492853834) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 3473791) (lf 882798992432857130) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 8043591149838238384156) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12544308438262711230532) (lf 8855419057754612645974) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16577880279) (lf 1098959682066612232) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 1135009369000796218) (lf 990893080071340088) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 13691699254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 76972794044428) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 990866690986868744) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682645) (lf 810727103401459728) (lf 1098987168514834502) (lf 121506840682645)) (node (lf 565315) (lf 918839889179967540) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 972882534281707562) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 91269397872678) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 8117396144929766834212) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 864793387331960856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 8855419045659984740416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084186217) (lf 129755190755408) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13758472331) (lf 105564055535640) (lf 97863514685490) (lf 13758472331)) (node (lf 1482805) (lf 8265006121918684200988) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 860277697908342792) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753998905528) (lf 765686708812726280) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1677910035) (lf 119857706909780) (lf 115454224498748) (lf 1677910035)) (node (lf 33539064422427) (lf 12885590080) (lf 33539064422427) (lf 33539064422427)) (node (lf 778331) (lf 9932890192) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 945837295004172300) (lf 1958079) (lf 1958079))) (node (node (lf 778263) (lf 8043645186436697161744) (lf 118754235842640) (lf 778263)) (node (lf 1630279) (lf 8265069185507607035956) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 972882535221231672) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 972875385979732018) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 945846087204864036) (lf 13355786375)) (node (lf 11476967565) (lf 1008919572671741976) (lf 11476967565) (lf 11476967565)) (node (lf 5436465169) (lf 981902380201885782) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 1062968272133914712) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 1134996726765027356) (lf 9003001997752602951730) (lf 5301985295)) (node (lf 99517816152213) (lf 1008892084881096732) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608357357961242) (lf 122604673957896) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 8117396129536604045320) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330573028832560988168) (lf 85771570872336) (lf 134148204068924) (lf 10330573028832560988168)) (node (lf 35738222026781) (lf 123159127523406) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714764448) (lf 105014366797860) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952545) (lf 945832893065166860) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214830097) (lf 1080943082922999824) (lf 1098999263142936668) (lf 2214830097)) (node (lf 7047094343) (lf 7084387493895012302902) (lf 7047094343) (lf 7047094343)) (node (lf 16846266603) (lf 891820484734795844) (lf 16846266603) (lf 16846266603)) (node (lf 3326259) (lf 9932767292) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9195012228) (lf 3539313) (lf 91264834306086) (lf 9195012228)) (node (lf 16040452263) (lf 105563585773596) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 8265123242996786741326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549875) (lf 630578719991365640) (lf 16980549875) (lf 16980549875))) (node (node (lf 10035389081661512712200) (lf 16107462768) (lf 7969885253729721565240) (lf 10035389081661512712200)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 860277698176778252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 7748515291257270468616) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627467) (lf 105562780467216) (lf 7969939303522319876164) (lf 12550627467)) (node (lf 516151) (lf 138554572243056) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 860280998456541222) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 1098955282677628940) (lf 3375377) (lf 3375377))) (node (node (lf 1335331) (lf 1008892084880637976) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 9298023806540972556346) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868452) (lf 1062957271447494724) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506497) (lf 108861584113734) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 1062960572666839114) (lf 155653)) (node (lf 1351843) (lf 12214255640) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 1135019268766662714) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091621) (lf 108858027147334) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1812045835) (lf 3252619) (lf 1062940778772955174) (lf 1812045835)) (node (lf 1433745) (lf 119857237147676) (lf 1433745) (lf 1433745)) (node (lf 48933972369477) (lf 9298239990318203011150) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547829) (lf 828743704423890952) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715085) (lf 112162266964020) (lf 945857082321141816) (lf 10805715085)) (node (lf 93694038668630720082395158) (lf 105565196386356) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332555816989) (lf 105012756185100) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 9002893888271801679880) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537051025421) (lf 119856431841296) (lf 972885278631592004) (lf 33537051025421)) (node (lf 1564847) (lf 918839888777314350) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 891817740720455718) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 90169886081060) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3227987) (lf 1098999265290518620) (lf 1204363)) (node (lf 56628003266567) (lf 864790088797028376) (lf 56628003266567) (lf 56628003266567)) (node (lf 112713566560397) (lf 8043708263219759530048) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 111063493050442) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 105564055560256) (lf 945849385739747370) (lf 1155085)) (node (lf 133602945179827) (lf 7084369465202851627036) (lf 133602945179827) (lf 133602945179827)) (node (lf 135804250415315) (lf 9298239996915272777818) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896665) (lf 7305649318299359805448) (lf 16577896665) (lf 16577896665))) (node (node (lf 14161240211) (lf 105558753960000) (lf 107757508788284) (lf 14161240211)) (node (lf 35737953558553) (lf 131953610063926) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218701) (lf 105014501736486) (lf 139103322218701) (lf 139103322218701)) (node (lf 2105591) (lf 945830695518486536) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084556) (lf 9297969740255699828752) (lf 972888576092667978) (lf 990879889489084556)) (node (lf 1630403) (lf 8855301945472603127860) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 882810542271004722) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 882798995385647146) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3244381) (lf 90166933291044) (lf 11074117765)) (node (lf 10994736881380318601250) (lf 927847081589604376) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100949364644900102929432590) (lf 113263388557390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194349) (lf 972892974609006674) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479126669) (lf 10940022812) (lf 9002893911361545863218) (lf 112710479126669)) (node (lf 64325524299827) (lf 963882480913006620) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401625) (lf 860288693024784392) (lf 5973401625) (lf 5973401625)) (node (lf 8389615675) (lf 7305712368694143107080) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 1008926176385433690) (lf 134148203872316) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 138551351017536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 120959098060892) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 738667308729532428) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 112159850397712) (lf 1098999263142838352) (lf 1319055)) (node (lf 127008023044231) (lf 1008905279020630068) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 107758515421244) (lf 15503777959) (lf 15503777959)) (node (lf 3260715) (lf 101165002358840) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 1098968476817162276) (lf 13356032135)) (node (lf 129753781928076) (lf 981902372551442456) (lf 129753781928076) (lf 129753781928076)) (node (lf 6510223377) (lf 1080987069562355808) (lf 6510223377) (lf 6510223377)) (node (lf 16846315699) (lf 1098999263142862940) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 12215148598) (lf 990893079265771576) (lf 11745222795)) (node (lf 134702591025301) (lf 8265123215508996046876) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439131) (lf 1004421473286946824) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558077) (lf 891787497708158984) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1946378251) (lf 7084252365015470014480) (lf 8707755023276515573828) (lf 1946378251)) (node (lf 35738221977629) (lf 15033172052) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 105014366961700) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 882782498147827724) (lf 3227907) (lf 3227907))) (node (node (lf 6509830169) (lf 8855446040869469945872) (lf 6509830169) (lf 6509830169)) (node (lf 5973352517) (lf 1008918478931623990) (lf 5973352517) (lf 5973352517)) (node (lf 16846250187) (lf 107764957970500) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 134150351650876) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 9932963920) (lf 155659)) (node (lf 1351717) (lf 13825064984) (lf 1351717) (lf 1351717)) (node (lf 129207314784459) (lf 9298140900131284402234) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177933) (lf 1004421477447696454) (lf 16175177933) (lf 16175177933))) (node (node (lf 2885902347) (lf 3375485) (lf 882798990016872490) (lf 2885902347)) (node (lf 1974417) (lf 7600842270470639566876) (lf 1974417) (lf 1974417)) (node (lf 64327135158341) (lf 1008926169741606996) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896951) (lf 909808497716707336) (lf 7986896951) (lf 7986896951))) (node (node (lf 3422740499) (lf 864793393975787578) (lf 1062950674377605176) (lf 3422740499)) (node (lf 135802102669491) (lf 117659824472116) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 909832137485139980) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 891787499989942280) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10478164998020239958042) (lf 6641611572038928285712) (lf 1062957271447568452) (lf 10478164998020239958042)) (node (lf 11806208975238779568160) (lf 918834391621746740) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 990896932522786854) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 945846091634065444) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3391829) (lf 801730897652367396) (lf 1089541)) (node (lf 127005875364007) (lf 963869282075574296) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629957) (lf 981890277923520576) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 115455096930384) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206973497100812292) (lf 810737552788455440) (lf 1062942977796210730) (lf 1206973497100812292)) (node (lf 133603213631667) (lf 8043618171436002656284) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 107764958093380) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985273) (lf 9002749773083725561864) (lf 17248985273) (lf 17248985273))) (node (node (lf 810733704834072708) (lf 1135012670153392192) (lf 107759119401020) (lf 810733704834072708)) (node (lf 106115288719541) (lf 113262180548666) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135030266232520908) (lf 12819005500) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2056439) (lf 1062924286098735112) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 7084387473004291375120) (lf 1098989367538090058) (lf 270359)) (node (lf 11953940565910645915652) (lf 963882482523619380) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369543845) (lf 97862910869554) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 1062942980480794666) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 882795693897973796) (lf 13221798021)) (node (lf 11745452171) (lf 1135012667535654936) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998051014) (lf 1080977173957705806) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679251) (lf 1062964968028889170) (lf 7852679251) (lf 7852679251))) (node (node (lf 13758472325) (lf 927831143905607708) (lf 990889780731052082) (lf 13758472325)) (node (lf 64325255864357) (lf 1135019266753396764) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288921) (lf 1004410478170505224) (lf 6510288921) (lf 6510288921)) (node (lf 16980599019) (lf 828737102253850632) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 9663873040) (lf 118754235842620) (lf 14429642887)) (node (lf 138001260044443) (lf 14631403610) (lf 138001260044443) (lf 138001260044443)) (node (lf 106389051217826615441096736) (lf 129755191083116) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105597) (lf 747674507984289804) (lf 2105597) (lf 2105597))) (node (node (lf 1564827) (lf 927820693713305616) (lf 8117540285406610391122) (lf 1564827)) (node (lf 1035945575395639430) (lf 9298122882434240004148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8255283307) (lf 115455096930364) (lf 8255283307) (lf 8255283307)) (node (lf 3457327) (lf 945857086750343224) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1140924423) (lf 3309933) (lf 9003001990056021557284) (lf 1140924423)) (node (lf 61026049810447) (lf 1080987063388209176) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 981897974504915022) (lf 1728595) (lf 1728595)) (node (lf 68727329300565) (lf 134148204068959) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13892968591) (lf 1671331) (lf 882806687403638840) (lf 13892968591)) (node (lf 1098979476296319124) (lf 98967723868206) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 122604674154504) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 990866690986704904) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 8264843985735028801552) (lf 9002920942854914785348) (lf 6107389979)) (node (lf 11658630518499585720348) (lf 131955757547606) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 942183) (lf 972882533879054372) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 891789699013197836) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 783712100156669976) (lf 10805813393) (lf 10805813393)) (node (lf 5973254153) (lf 1008906378532257846) (lf 5973254153) (lf 5973254153)) (node (lf 68727060930667) (lf 972885278027612228) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277117) (lf 945863683820109892) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 990907376675291218) (lf 1138821)) (node (lf 10773348927598900822020) (lf 15033171992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129206509461643) (lf 927853686309896256) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484301) (lf 122608834904134) (lf 16980484301) (lf 16980484301))) (node (node (lf 11476770955) (lf 3359103) (lf 93465468174378) (lf 11476770955)) (node (lf 32439284424723) (lf 918833290499489820) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045637) (lf 1135030259721961556) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023655) (lf 990873291009523720) (lf 2023655) (lf 2023655))) (node (node (lf 10109185075051814371347) (lf 1008908582051905594) (lf 945857083797553208) (lf 10109185075051814371347)) (node (lf 7010591510958326464662) (lf 138550545711156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492374438441861204) (lf 972882532268441612) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056891) (lf 909801898499457032) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 7084360451406527102992) (lf 990900775847329862) (lf 86322065875085)) (node (lf 12953526433) (lf 7896044232040197341236) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 882810541734133802) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 1098968478964940836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3293529) (lf 8117369123332002562084) (lf 2483134469)) (node (lf 1035927981531652258) (lf 1135006070465789976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990904631520952460) (lf 8043744292016778559552) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855513644349823500462) (lf 120952655151184) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940491) (lf 1008895936393117712) (lf 97861904072754) (lf 9731940491)) (node (lf 8929043885775664726162) (lf 918839887569354780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061472918) (lf 860264503768612872) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753999134904) (lf 765686707470549000) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 810733704834072708) (lf 131955086876784) (lf 108858631045180) (lf 810733704834072708)) (node (lf 105565532897460) (lf 138550948364346) (lf 105565532897460) (lf 105565532897460)) (node (lf 1135030266232406172) (lf 111063493410890) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2023647) (lf 828743704692326412) (lf 2023647) (lf 2023647))) (node (node (lf 221199) (lf 7600923328666862616592) (lf 1062964968028782672) (lf 221199)) (node (lf 1026932878448541828) (lf 1135019268364009524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 882810542673657912) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 909824991196430386) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 7969885242734605287460) (lf 9597689991)) (node (lf 1400997) (lf 123158993305624) (lf 1400997) (lf 1400997)) (node (lf 8781650092016033906830) (lf 123158993305684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 118760074444888) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 981874339434151964) (lf 9002956961756329164850) (lf 3154255887)) (node (lf 101716973740197) (lf 8265069172313467502620) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 909801897895477256) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 828737103596027912) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345598984) (lf 927820693310210064) (lf 1062970465587003452) (lf 10330428900450345598984)) (node (lf 1126004372998013082) (lf 13825114190) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 141302345474265) (lf 860280998322323492) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105585) (lf 828739304229896204) (lf 2105585) (lf 2105585))) (node (node (lf 1564815) (lf 9298086833846011674640) (lf 1098993765584797778) (lf 1564815)) (node (lf 7047012421) (lf 8855446060660679245876) (lf 7047012421) (lf 7047012421)) (node (lf 8255266859) (lf 6980100156) (lf 8255266859) (lf 8255266859)) (node (lf 3227955) (lf 107762072191036) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 801731997163995174) (lf 79174032212100)) (node (lf 11745452175) (lf 98966515908636) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222074355730) (lf 8265105228598277226574) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724904574675183108148) (lf 630578718649188360) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389073414974177288) (lf 688195) (lf 882806689014251576) (lf 10035389073414974177288)) (node (lf 1499191) (lf 13691633710) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1098953083654496264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 7305793433487435923464) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 98965710602256) (lf 107759119499332) (lf 14698127515)) (node (lf 1564735) (lf 138553095848026) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 90166933577764) (lf 1892581) (lf 1892581)) (node (lf 3260685) (lf 990868890010124300) (lf 3260685) (lf 3260685))) (node (node (lf 15100813457) (lf 864776894657298456) (lf 15100813457) (lf 15100813457)) (node (lf 7047094281) (lf 7896071256936496496698) (lf 7047094281) (lf 7047094281)) (node (lf 1639371844329750628) (lf 107759119622212) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3408193) (lf 1062957274131955780) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 118757188763736) (lf 1138823)) (node (lf 1026919682161262724) (lf 864786790262095896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8634058123378647646346) (lf 1080976073640771648) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 111057050402890) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 3506559) (lf 9002893906963499352106) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 8264952078723155656732) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 9298140915524447191126) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 6567779555349635563528) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 112163072270400) (lf 8707854095871248138296) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 113261912113206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 1062954524816015372) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 74773770665992) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 7896017190651223769104) (lf 945864780378947654) (lf 121506572181645)) (node (lf 581699) (lf 864790090139303988) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 972870984376451114) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 945847191145693222) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 882795691481989156) (lf 10000343173)) (node (lf 1400875) (lf 927843783054671896) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 9298140903429819285568) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695761) (lf 129749620613200) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321394720901) (lf 113254932439064) (lf 1062947375842558002) (lf 86321394720901)) (node (lf 33538930286643) (lf 8855301932278463594524) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973401685) (lf 738665112055087112) (lf 5973401685) (lf 5973401685)) (node (lf 140753864687800) (lf 765686710423339016) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1677910023) (lf 123156241842260) (lf 118753162035260) (lf 1677910023)) (node (lf 32439015923739) (lf 117660629778496) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 115461539922002) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 972858892768444428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778255) (lf 8265006115321614434320) (lf 1062968266563715152) (lf 778255)) (node (lf 5839118407) (lf 8855364995867386429492) (lf 5839118407) (lf 5839118407)) (node (lf 16040911047) (lf 1004421476508172344) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 990889784489246770) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 972867685371740196) (lf 11208351879)) (node (lf 15906201741) (lf 1080977167783411736) (lf 15906201741) (lf 15906201741)) (node (lf 62128917192783) (lf 1008923977966157910) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 1098997069152944216) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 11678277678) (lf 1098976173398753330) (lf 9731956875)) (node (lf 134702322573477) (lf 1080949679992766492) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608357357895706) (lf 945860934235734024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 828737105206640648) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210760) (lf 6420169578360718196752) (lf 7453376426261984362564) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 131955220676686) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005191840) (lf 90166329311268) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 990868890009960460) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346525) (lf 1134986279256752144) (lf 1099008059235991656) (lf 4362346525)) (node (lf 5436399625) (lf 8264979114614571089974) (lf 5436399625) (lf 5436399625)) (node (lf 15906726091) (lf 1004411581708681284) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 118757188632636) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9664798854) (lf 3178869) (lf 91266444918822) (lf 9664798854)) (node (lf 16040452239) (lf 13691486236) (lf 16040452239) (lf 16040452239)) (node (lf 1089988771729391762) (lf 8855419053356566134862) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662517) (lf 7969624018563054534664) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956877) (lf 16107044931) (lf 891813888269008952) (lf 9731956877)) (node (lf 65424767508519) (lf 131953073193006) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956382669815962) (lf 860278797688422412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 7969876220142187741192) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111115) (lf 13691387920) (lf 8117513256112264724548) (lf 14698111115)) (node (lf 516143) (lf 918833291707449390) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 860285396503117862) (lf 1876131) (lf 1876131)) (node (lf 3408145) (lf 972854492306014220) (lf 3408145) (lf 3408145))) (node (node (lf 303139) (lf 1080949679992307736) (lf 303139) (lf 303139)) (node (lf 12175328519692063694914) (lf 112162668970042) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104396091627) (lf 1098986074036666436) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522881) (lf 1062958373643583558) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 115458653700176) (lf 548869)) (node (lf 1368227) (lf 12482723864) (lf 1368227) (lf 1368227)) (node (lf 120410416455883) (lf 8265069188806141919290) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177957) (lf 945864786217418822) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885787659) (lf 3449251) (lf 1098969576328790054) (lf 2885787659)) (node (lf 1974447) (lf 123155772080156) (lf 1974447) (lf 1974447)) (node (lf 64327403610195) (lf 981902372551442516) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664461493) (lf 81372987752456) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805715081) (lf 1008905283517022260) (lf 972878680488017976) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 13691682868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 882810539720867852) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527069) (lf 891787498379329544) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537319477261) (lf 123154966773776) (lf 9002983993249698086980) (lf 33537319477261)) (node (lf 1581121) (lf 7600923345159537033262) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 909832139229970470) (lf 1925283) (lf 1925283)) (node (lf 3424531) (lf 882795696850763812) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1335435) (lf 3277139) (lf 129752305074280) (lf 1335435)) (node (lf 10847144907794593103878) (lf 112162266054680) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130306960629963) (lf 8265069192104676802624) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194319) (lf 111057654505546) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944059559947) (lf 13691543619) (lf 972870983906623530) (lf 15944059559947)) (node (lf 102816485367955) (lf 7084387479601361141788) (lf 102816485367955) (lf 102816485367955)) (node (lf 119311441748119) (lf 9298240000213807661152) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896633) (lf 738665111048454152) (lf 16577896633) (lf 16577896633))) (node (node (lf 14161436819) (lf 981890282822516800) (lf 945863679390810172) (lf 14161436819)) (node (lf 35737953542169) (lf 138550679928886) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890863261) (lf 105014770171946) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105583) (lf 9002956938666584981512) (lf 2105583) (lf 2105583))) (node (node (lf 990878240020267148) (lf 7084369458605781860368) (lf 990902974870585418) (lf 990878240020267148)) (node (lf 1663171) (lf 9298023803242437673012) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 882803389875388466) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 909820593149919274) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 963875879145439256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532717255) (lf 963883583645859918) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 990907379560972370) (lf 17248952557) (lf 17248952557))) (node (node (lf 13758505101) (lf 837759151358033948) (lf 891810589734125618) (lf 13758505101)) (node (lf 64324987412517) (lf 981896879422521372) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288981) (lf 105012487749640) (lf 6510288981) (lf 6510288981)) (node (lf 8255332411) (lf 801715505831755784) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 1080987066810892384) (lf 990907372917112892) (lf 12282159251)) (node (lf 102816351084699) (lf 13826097230) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 12819005544) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 738667310071709708) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 1008918476381487120) (lf 129749620686928) (lf 1564833)) (node (lf 1035945575865442498) (lf 1135006070466052148) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1108016365720617126) (lf 5369225276) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309867) (lf 882806691967041592) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 9002956954059747770404) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1135024762163740696) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 1135030265090900064) (lf 7583965201) (lf 7583965201)) (node (lf 16309182643) (lf 129755190755432) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 12483584058) (lf 101162049568824) (lf 13892706443)) (node (lf 134702322458773) (lf 8855446047466539712540) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003542139083) (lf 990866691188293640) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 74772159889416) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 7600761199080276983824) (lf 9002902928456405270596) (lf 3959660571)) (node (lf 68723839311925) (lf 16107044948) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 90166329475108) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 7969876222341210996748) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 9298167898639304491024) (lf 4362346513) (lf 4362346513)) (node (lf 7047094341) (lf 1080976072969682998) (lf 7047094341) (lf 7047094341)) (node (lf 16846250155) (lf 107758515519556) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 891820488291565636) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 129752305074256) (lf 548875)) (node (lf 1315079680977813508) (lf 688152) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 120410282221707) (lf 8855446063959214129210) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127590605) (lf 990900776048754758) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033517067) (lf 3391869) (lf 909820588183748650) (lf 5033517067)) (node (lf 131954281660560) (lf 6715425576528734748700) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076869) (lf 1080983764853276756) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 81372987916296) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 112162669617210) (lf 1098979471933440056) (lf 3422773267)) (node (lf 101717107859607) (lf 119858847760436) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 76972189941772) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606910172) (lf 8707754990291166740488) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 7084333429808762830864) (lf 1098986069003403332) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 9297978767246163886132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 105014501376038) (lf 1876069) (lf 1876069)) (node (lf 3473689) (lf 972867689398337572) (lf 3473689) (lf 3473689)))) (node (node (node (lf 872488965) (lf 3424597) (lf 7231925407792333471780) (lf 872488965)) (node (lf 127005338427527) (lf 981883680853491736) (lf 127005338427527) (lf 127005338427527)) (node (lf 121509793800333) (lf 1008911876090396736) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 118760074313808) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206980094371930122) (lf 837759150552727568) (lf 1098971775352045610) (lf 1206980094371930122)) (node (lf 133603213598867) (lf 8264979100320919928860) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 118760074371160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443449529) (lf 747672308961034248) (lf 16443449529) (lf 16443449529))) (node (node (lf 85771907383428) (lf 13691543636) (lf 1098986069003108412) (lf 85771907383428)) (node (lf 12416639157) (lf 12482936890) (lf 12416639157) (lf 12416639157)) (node (lf 1008927827197264028) (lf 107764958527556) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056431) (lf 1098953083654569992) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 8043618164838932889616) (lf 972892974139195472) (lf 270351)) (node (lf 125907840311429) (lf 981896881033134132) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099008066820014244) (lf 972882534818578482) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260709) (lf 97866467475506) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 8707745998485074772004) (lf 7231862348606289805445)) (node (lf 12550758539) (lf 113263388508184) (lf 12550758539) (lf 12550758539)) (node (lf 999912930287337614) (lf 1135020369486250062) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679219) (lf 1098993770618060882) (lf 7852679219) (lf 7852679219))) (node (node (lf 13758603405) (lf 85767544397852) (lf 97863514849330) (lf 13758603405)) (node (lf 64325524299813) (lf 927827290783072284) (lf 64325524299813) (lf 64325524299813)) (node (lf 12691792317210438565912) (lf 891817738707189768) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16980599003) (lf 7231952413996934955016) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 783705503086870544) (lf 1062968266563715132) (lf 14429905047)) (node (lf 855786745484361882) (lf 15034056800) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 106390194929471084095537184) (lf 134153237594228) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050865) (lf 801717703512834060) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826971) (lf 7896134284241535614992) (lf 9002984000946279481426) (lf 1826971)) (node (lf 8486466157489704943750) (lf 8265123228703135580212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 118760074313788) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 990893083024130104) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13745036271621) (lf 3342701) (lf 1062939679261524004) (lf 13745036271621)) (node (lf 11142328850567594852366) (lf 1135030259721961496) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 1008919572671791182) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 1099008059235991647) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 1671235) (lf 7748515317645549535288) (lf 7600842263877932630150)) (node (lf 9002839869819446395028) (lf 100067235512366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 1062954524547579912) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 74773770502152) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361555) (lf 8855139796094808195088) (lf 945863679390908484) (lf 10537361555)) (node (lf 11658900736126696767540) (lf 138552827412566) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 942187) (lf 972867685841567780) (lf 942187) (lf 942187)) (node (lf 3211529) (lf 909804095912099852) (lf 3211529) (lf 3211529))) (node (node (lf 12953329821) (lf 810733698323546136) (lf 12953329821) (lf 12953329821)) (node (lf 7046995977) (lf 8855446061760190873654) (lf 7046995977) (lf 7046995977)) (node (lf 68727060930661) (lf 1004421477313478724) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326269) (lf 972885281584382020) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 115458653880402) (lf 1204357)) (node (lf 10773348927598900822020) (lf 16107044888) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478226456770) (lf 112163071623232) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9298240007368016167116) (lf 1062958370959122502) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624254603) (lf 3383707) (lf 7305793452179133595690) (lf 13624254603)) (node (lf 63225878470707) (lf 810733700471226396) (lf 63225878470707) (lf 63225878470707)) (node (lf 12544200349672429731908) (lf 1135039055815114836) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2023639) (lf 81372988112904) (lf 2023639) (lf 2023639))) (node (node (lf 10134659219) (lf 1080966176089964602) (lf 8117540271112959230008) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 102266795671606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861148) (lf 990896930777956364) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056863) (lf 945830694042075144) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 918833289694183440) (lf 108858631127110) (lf 121506572230805)) (node (lf 17248559289) (lf 8264979113515059462196) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 882798991828877354) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 91269397708838) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 7231952429390097743908) (lf 4630618117)) (node (lf 1035923583015338118) (lf 112162400288792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062962225558880396) (lf 8265105220901695832128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1974385) (lf 12818645072) (lf 1974385) (lf 1974385))) (node (node (lf 10537246859) (lf 286744) (lf 972875381952970802) (lf 10537246859)) (node (lf 8929061900174174208146) (lf 864776895999770652) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 105013293678600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153056760913395896) (lf 7231889363602151653384) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 98966516703364) (lf 963883580894396494) (lf 111056043720764) (lf 98966516703364)) (node (lf 1531963) (lf 13691781184) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 111060607295562) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 882786900220870668) (lf 2023615) (lf 2023615))) (node (node (lf 778267) (lf 864770298930003984) (lf 1098993765584617552) (lf 778267)) (node (lf 125357547602052) (lf 927840484922605620) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274535) (lf 882806688410271800) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 97866467639346) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 891802893152731172) (lf 10134560903)) (node (lf 1400973) (lf 138552156323864) (lf 1400973) (lf 1400973)) (node (lf 6510223439) (lf 131955086458964) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 118754235899992) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 1008895937198424092) (lf 8117540267814424346674) (lf 5301739535)) (node (lf 101716973740181) (lf 8855364982673246896156) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398278219) (lf 105012487913480) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 7748461248061741924360) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330573015638421454856) (lf 1008885487810838544) (lf 1098999263142838332) (lf 10330573015638421454856)) (node (lf 9224227823600260169882) (lf 117661569302606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961569) (lf 860285396368900132) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105569) (lf 882782497342455820) (lf 2105569) (lf 2105569))) (node (node (lf 8191210140627507527822) (lf 981863889644453904) (lf 8707854113463434182744) (lf 8191210140627507527822)) (node (lf 4765294601) (lf 9298167918430513791028) (lf 4765294601) (lf 4765294601)) (node (lf 7181262891) (lf 134148203995196) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 108861583835196) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79174032212100) (lf 3482023) (lf 882796790993616934) (lf 79174032212100)) (node (lf 16040452267) (lf 100066027552796) (lf 16040452267) (lf 16040452267)) (node (lf 133605361377491) (lf 8855401038958056620110) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676543674628493180980) (lf 7231754255613330292744) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10035389081661512728588) (lf 14631067738) (lf 8707746009480191049784) (lf 10035389081661512728588)) (node (lf 31339772796967) (lf 113261375242286) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 105013293711372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852565098911132447113276) (lf 7453367386077380771848) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627475) (lf 100065222246416) (lf 1062957271447371844) (lf 12550627475)) (node (lf 532543) (lf 131956428636256) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1062954526426628132) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 76972793921548) (lf 3293453) (lf 3293453))) (node (node (lf 15101075617) (lf 927827290380009496) (lf 15101075617) (lf 15101075617)) (node (lf 7047159817) (lf 8265006138411358617658) (lf 7047159817) (lf 7047159817)) (node (lf 1639378441600868458) (lf 122608700686404) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440961) (lf 1098986071150985284) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 1098997066267263064) (lf 1204359)) (node (lf 1368103) (lf 927837185984806936) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1135019269169315904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 945866978798223434) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624369291) (lf 3539327) (lf 891806190077001770) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 8855247889082935050268) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 9298167937122211463254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 6789140484234552836104) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 927847087293972544) (lf 9003002001051137835064) (lf 12013723795)) (node (lf 1515577) (lf 12214501430) (lf 1515577) (lf 1515577)) (node (lf 139103053766861) (lf 1098983321835044876) (lf 139103053766861) (lf 139103053766861)) (node (lf 909407) (lf 1062924286098538504) (lf 909407) (lf 909407))) (node (node (lf 720662262378037388) (lf 8043591143241168617488) (lf 972886378143219782) (lf 720662262378037388)) (node (lf 614467) (lf 7896071253637961613364) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 105014769811498) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 1062940781457539110) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 90165322678308) (lf 11074084997)) (node (lf 32438747488267) (lf 1008908577555300376) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 8855446067257749012544) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 134153237332048) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731940485) (lf 113254932701208) (lf 7305793456577180106802) (lf 9731940485)) (node (lf 31339638579237) (lf 9298023790048298139676) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603545) (lf 860278797419986952) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056315) (lf 6789203534629336137736) (lf 2056315) (lf 2056315))) (node (node (lf 3691192343) (lf 123158389325908) (lf 120952453726268) (lf 3691192343)) (node (lf 67623924949035) (lf 119859653066816) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 115458653806674) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 81373256548364) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 8855301925681393827856) (lf 1098997064119550032) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 9298086853637220974644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 105015709335608) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 97866467835954) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 990882084149657636) (lf 13355835527)) (node (lf 1351821) (lf 119852807913496) (lf 1351821) (lf 1351821)) (node (lf 53331750412305) (lf 1135024767532761174) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880275) (lf 120959097700444) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 12080021539) (lf 882806686598266936) (lf 9731956871)) (node (lf 134702322573461) (lf 1134992876326518812) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825607806998102042) (lf 945830694914506760) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2072701) (lf 8707691939896383438856) (lf 2072701) (lf 2072701))) (node (node (lf 10330573028833030774792) (lf 6641530507245635469328) (lf 891820483728162884) (lf 10330573028833030774792)) (node (lf 33539064504349) (lf 138552290541646) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 882810541331480612) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162371) (lf 76972793757708) (lf 3162371) (lf 3162371))) (node (node (lf 6509830173) (lf 8043744265628499492880) (lf 6509830173) (lf 6509830173)) (node (lf 7047159879) (lf 9297996782744185028662) (lf 7047159879) (lf 7047159879)) (node (lf 15906726059) (lf 909834889686761540) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 120956211920956) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9664798852) (lf 3228021) (lf 1062940778772791334) (lf 9664798852)) (node (lf 131403384971431) (lf 113260167282716) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 9298140911126400680014) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664576181) (lf 630578721601978376) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956873) (lf 16912769148) (lf 909828285167910968) (lf 9731956873)) (node (lf 30239992635415) (lf 138550143057966) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 860280996711710732) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 8117450172732132589576) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698373275) (lf 113259361976336) (lf 945863680867319876) (lf 14698373275)) (node (lf 1581247) (lf 9297969756748374245422) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 860288695038050342) (lf 1925351) (lf 1925351)) (node (lf 3440913) (lf 1062926485121990668) (lf 3440913) (lf 3440913))) (node (node (lf 319523) (lf 1134992876326060056) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 963882482926272570) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177963) (lf 1098986069003329604) (lf 16175177963) (lf 16175177963)) (node (lf 3547567) (lf 1098987170662613062) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 118757188632656) (lf 90119)) (node (lf 1400995) (lf 12885426200) (lf 1400995) (lf 1400995)) (node (lf 129206509478091) (lf 1008908577555513402) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104396091597) (lf 945864779774967878) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033271307) (lf 3187075) (lf 7231952432688632627242) (lf 5033271307)) (node (lf 1581201) (lf 131951865233436) (lf 1581201) (lf 1581201)) (node (lf 51132995625029) (lf 1008923970718318676) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980596) (lf 882786899952435208) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 720655664502898824) (lf 1080962877555081268) (lf 990893079265935416) (lf 720655664502898824)) (node (lf 101717107957927) (lf 113261777895476) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 882782499154460684) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 7748524298456525225992) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569869) (lf 131951059927056) (lf 990899677141106756) (lf 51131384569869)) (node (lf 35738222010401) (lf 6863008549512073887796) (lf 35738222010401) (lf 35738222010401)) (node (lf 1990851) (lf 105014501179430) (lf 1990851) (lf 1990851)) (node (lf 3375385) (lf 891802896105521188) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3293523) (lf 134150351650920) (lf 1335443)) (node (lf 10847144912192639614982) (lf 927840484519739416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849485) (lf 8855365002464456196160) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194287) (lf 1098989367538212938) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559941) (lf 734172510832263184) (lf 990885382684540970) (lf 15944059559941)) (node (lf 133603213615283) (lf 837755298235498524) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804250415303) (lf 105012488036360) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577667257) (lf 7969732104954111623176) (lf 16577667257) (lf 16577667257))) (node (node (lf 99516339626131) (lf 1008911880586788928) (lf 972885277557686332) (lf 99516339626131)) (node (lf 1405158271937331252) (lf 105565599039546) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 139103322218653) (lf 105015307042866) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 972852293282758664) (lf 2105567) (lf 2105567))) (node (node (lf 990879889489035404) (lf 7600878292670588829712) (lf 111057654382666) (lf 990879889489035404)) (node (lf 1728707) (lf 927853685504589876) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 909832140035276850) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 93468421128234) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3342685) (lf 882795692287361060) (lf 11074183301)) (node (lf 10994736881380117200906) (lf 1008911876090232856) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 981897982155374670) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541484) (lf 990907373118521426) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537246853) (lf 864780749122306076) (lf 9002902918560800620594) (lf 10537246853)) (node (lf 33538930286629) (lf 1008918477186793500) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332377) (lf 882810539452432392) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255135803) (lf 801715507442368520) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 1135030262339436640) (lf 115455700910140) (lf 14429642899)) (node (lf 138001260109995) (lf 1671252) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 9932963935) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 738667311682322444) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 1080976070419546128) (lf 134148204068944) (lf 1269911)) (node (lf 963883583311200390) (lf 8043744285419708792884) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1621357445551800420) (lf 12818448444) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326251) (lf 891813891221798968) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3244397) (lf 8117540260117842952228) (lf 1122313)) (node (lf 25841409253391) (lf 1008926169741606936) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192721) (lf 1135039061183922288) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 129749620686943) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 12886237248) (lf 1062950674377441336) (lf 11745222791)) (node (lf 828761849185206420) (lf 9298167905236374257692) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510733373595) (lf 105012488110088) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 945830694041911304) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107144219) (lf 702640712344371216) (lf 909834882237677636) (lf 6107144219)) (node (lf 68723839311901) (lf 16912449620) (lf 68723839311901) (lf 68723839311901)) (node (lf 827459) (lf 945860936114782244) (lf 827459) (lf 827459)) (node (lf 3293443) (lf 882782499758440460) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 9298239956233342550032) (lf 6509830161) (lf 6509830161)) (node (lf 5436383241) (lf 8265069186607118663734) (lf 5436383241) (lf 5436383241)) (node (lf 15772246187) (lf 945863686705791044) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 909834886801080388) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 134150351650896) (lf 77978150488493595035746308)) (node (lf 1315106070263537698) (lf 14362001432) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 129207314800843) (lf 9298167921729048674362) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484325) (lf 108864469794886) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 3416479) (lf 93463857561642) (lf 9597722763)) (node (lf 1466419) (lf 6862999529118679597084) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 1135026961187029076) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 945837294735736840) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 927843788759089210) (lf 7969939296925250109496) (lf 5570256915)) (node (lf 135802102669479) (lf 123157382692916) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 945860934504169484) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 9002902895471056437256) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478164998020038606860) (lf 8855220860888101011472) (lf 945864778902536262) (lf 10478164998020038606860)) (node (lf 11806492703664705601568) (lf 918836590645035060) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315726437) (lf 1062954526560845862) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 990882087907852324) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 801730898994544676) (lf 2483101701)) (node (lf 127005875298439) (lf 1008905279020367896) (lf 127005875298439) (lf 127005875298439)) (node (lf 130305886822541) (lf 1080969471202066496) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 118753631862864) (lf 16040911023) (lf 16040911023))) (node (node (lf 1206980094170578948) (lf 864780748316999696) (lf 8117540263416377835562) (lf 1206980094170578948)) (node (lf 6863008549520194945170) (lf 8855274910680699322396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8191327264458147414166) (lf 12818645087) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248755897) (lf 747672310303211528) (lf 17248755897) (lf 17248755897))) (node (node (lf 98966516703378) (lf 117661435715670) (lf 108857020432444) (lf 98966516703378)) (node (lf 12953526455) (lf 123157785346106) (lf 12953526455) (lf 12953526455)) (node (lf 1135030266232520860) (lf 107762072412228) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 738671712144752652) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 8264979093723850162192) (lf 990907372917112912) (lf 778273)) (node (lf 125358017388738) (lf 1008918478797406260) (lf 125358017388738) (lf 125358017388738)) (node (lf 1892455) (lf 972875382422962226) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 882803393432158258) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3440993) (lf 9002893903664964468772) (lf 1105927)) (node (lf 15772115115) (lf 13690896408) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998050958) (lf 117661435084884) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 990910678095855704) (lf 7986896947) (lf 7986896947))) (node (node (lf 7526974222789667537028) (lf 89620667334684) (lf 1062947375842721842) (lf 7526974222789667537028)) (node (lf 11363716799950966136882) (lf 7896134290838605381660) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 15101272279) (lf 891787499385962504) (lf 15101272279) (lf 15101272279)) (node (lf 16980598971) (lf 7305739390291907379208) (lf 16980598971) (lf 16980598971))) (node (node (lf 963870385950048390) (lf 810727101253746704) (lf 1098997064119550012) (lf 963870385950048390)) (node (lf 1126004372998078634) (lf 16107798640) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095471648) (lf 134150351650911) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 7231952416195958210572) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237135) (lf 8265069165716397735952) (lf 990907373722501202) (lf 1237135)) (node (lf 5436399685) (lf 8855419039062914973748) (lf 5436399685) (lf 5436399685)) (node (lf 7315742763) (lf 6979838012) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 101165002719288) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1677860873) (lf 3285391) (lf 1098968476817358884) (lf 1677860873)) (node (lf 11142328850567594819598) (lf 1135039055815114776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222141603906) (lf 1080977167783460942) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798452) (lf 666609719791681544) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187857) (lf 688163) (lf 7969876246530466807864) (lf 1187857)) (node (lf 1098977826827436180) (lf 102266258800686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 138003407855771) (lf 1062924286098661384) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658419772) (lf 1062924286098374664) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 9297861653864642740240) (lf 972885277557784644) (lf 10537361547)) (node (lf 11658900736126696767516) (lf 123159932829786) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 876611) (lf 990896932388569124) (lf 876611) (lf 876611)) (node (lf 3178765) (lf 945832893065330700) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 819740897712504856) (lf 15100813469) (lf 15100813469)) (node (lf 7047159889) (lf 918839889582620730) (lf 7047159889) (lf 7047159889)) (node (lf 13429788193594314408036) (lf 990899682979577924) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 990899680093896772) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1098993767732379730) (lf 1335429)) (node (lf 12148056197) (lf 16912449560) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 963882483328925760) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 1098987168514957382) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3408255) (lf 882798990822244394) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 7896017197248293535772) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12544308438262711230546) (lf 8265123247394833252438) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023607) (lf 1062930885047582728) (lf 2023607) (lf 2023607))) (node (node (lf 10403094675) (lf 1135009371618508858) (lf 972878681561825336) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 105565330604086) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977997) (lf 105012756545548) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007735) (lf 972852292208951304) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 7600869285471334072336) (lf 1062958370958999622) (lf 88521223348365)) (node (lf 1153027620231119008) (lf 9297996781644673400884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 93464864358442) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 882796796362391590) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 828752496758816804) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1135007169977434136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464460) (lf 8855401031261475225664) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856946281) (lf 6980100176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479093899) (lf 548888) (lf 990889780730888242) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 7896071240443822080028) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 81372988039176) (lf 1777753) (lf 1777753)) (node (lf 135256306548920) (lf 7305676339897124077576) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1237015) (lf 963883583041880142) (lf 111057654333500) (lf 1237015)) (node (lf 33539064487979) (lf 113262583201856) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 12819005520) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 81373256351756) (lf 1958111) (lf 1958111))) (node (node (lf 188431) (lf 7896071233846752313360) (lf 990910671452045392) (lf 188431)) (node (lf 1026932878448541828) (lf 7896134304032744914996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798631) (lf 105015709139000) (lf 7986798631) (lf 7986798631)) (node (lf 3227943) (lf 945853788215459890) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 909817290051633188) (lf 11208302727)) (node (lf 1941675) (lf 963883575726948376) (lf 1941675) (lf 1941675)) (node (lf 7583965263) (lf 138552156323924) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 122610042863704) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 1080953531236483100) (lf 9002983983354093436978) (lf 3154239495)) (node (lf 134702591025331) (lf 9298086840443081441308) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033349713947) (lf 74773166686216) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250171) (lf 7969822176946659196936) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573028833030774806) (lf 1080943082922508304) (lf 129749620686908) (lf 10330573028833030774806)) (node (lf 35738222026805) (lf 119860592590926) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942040) (lf 860288694903832612) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105537) (lf 76971183144972) (lf 2105537) (lf 2105537))) (node (node (lf 2214830105) (lf 1008885487811330064) (lf 9003002018643323879512) (lf 2214830105)) (node (lf 5973352519) (lf 9298239976024551850036) (lf 5973352519) (lf 5973352519)) (node (lf 16040960235) (lf 891820491177246788) (lf 16040960235) (lf 16040960235)) (node (lf 3309875) (lf 111060607123516) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 909818389160493094) (lf 79174032212100)) (node (lf 11745419407) (lf 102265050841116) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 9298122896727891165262) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936101521842143284) (lf 7305541231908302716936) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10035389081661512728584) (lf 15033720928) (lf 891813886658396216) (lf 10035389081661512728584)) (node (lf 65424767508531) (lf 11677630510) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956933029675162) (lf 81373256474636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 882780299124572168) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111123) (lf 102264245534736) (lf 1098986069003206724) (lf 14698111123)) (node (lf 516155) (lf 138553498501216) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 1098983323445657636) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 1062926485121794060) (lf 3326221) (lf 3326221))) (node (node (lf 1008911880453062800) (lf 85767544340504) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12101532535097922191368) (lf 8855301948771138011194) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1639378441399517284) (lf 1062957277017636932) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473729) (lf 108861583917126) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 120956212019292) (lf 1335431)) (node (lf 30239724199943) (lf 1080959575597105176) (lf 30239724199943) (lf 30239724199943)) (node (lf 121509793849541) (lf 927847081992372288) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 972888583004946506) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 89620667195420) (lf 891806191687614506) (lf 13624500363)) (node (lf 102816619602099) (lf 9297969746852769595420) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 8855446081551400173658) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 738665109706276872) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 105558753935395) (lf 1062950674377801784) (lf 14161207443)) (node (lf 35737953558581) (lf 117659958689846) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733389981) (lf 105014367518756) (lf 121510733389981) (lf 121510733389981)) (node (lf 115457138689183988937637950) (lf 1098953083654373384) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117288054694580748428) (lf 8264952072126085890064) (lf 1062958370959196230) (lf 8117288054694580748428)) (node (lf 680003) (lf 8043645206227906461748) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 93465468461098) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 1098969578476568614) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 972867685371576356) (lf 13221568645)) (node (lf 58827831894059) (lf 1135009369000722456) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139655) (lf 9298167925027583557696) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242064) (lf 134148203995216) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 112709673787525) (lf 123156241842200) (lf 882803388868755506) (lf 112709673787525)) (node (lf 64325255864371) (lf 927853683893977116) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510288983) (lf 860280996443275272) (lf 6510288983) (lf 6510288983)) (node (lf 8389615723) (lf 801715504489578504) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 1008923975214694486) (lf 6979977276) (lf 5838675991)) (node (lf 67623924883483) (lf 123158187999296) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843423) (lf 118760074805336) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 1062930885316018188) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 9298023783451228373008) (lf 120953259130960) (lf 1319067)) (node (lf 127008023109831) (lf 963869282075836468) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 101162049855544) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 1062947378527305778) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 90166933454884) (lf 11208417415)) (node (lf 1941669) (lf 123151745450008) (lf 1941669) (lf 1941669)) (node (lf 62127843434513) (lf 1008926176989413466) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880243) (lf 120953259155548) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 12080930868) (lf 891813885987225656) (lf 11745239183)) (node (lf 101716973625493) (lf 8043744272225569259548) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733439179) (lf 972882532000006152) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 9002839845076273135624) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269787) (lf 6715317483540607893520) (lf 7969885260326791331908) (lf 1269787)) (node (lf 68723570860085) (lf 14362001492) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564909216) (lf 891802892548751396) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3187075) (lf 1098955282677465100) (lf 3187075) (lf 3187075))) (node (node (lf 2214797329) (lf 8265123208911926280208) (lf 2214797329) (lf 2214797329)) (node (lf 5973270537) (lf 918839889314185270) (lf 5973270537) (lf 5973270537)) (node (lf 16040943819) (lf 909834883244310596) (lf 16040943819) (lf 16040943819)) (node (lf 3211577) (lf 9932963900) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1138699) (lf 3277173) (lf 882796791798988838) (lf 1138699)) (node (lf 8781505959233624260750) (lf 10469670940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 8855446074954330406990) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 738671711876317192) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520417976457) (lf 837768497676632116) (lf 7748542339243313807416) (lf 88520417976457)) (node (lf 65424633258023) (lf 100067638165556) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 860285394758287372) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 882780300735184904) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618171440365453450) (lf 9664364560) (lf 9002956971651933814852) (lf 8043618171440365453450)) (node (lf 1564859) (lf 8855274920576303972398) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 105014501015590) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 801730903557947428) (lf 3457297) (lf 3457297))) (node (node (lf 352291) (lf 11677319192) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 1008918479200059450) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484331) (lf 909835982755938374) (lf 16980484331) (lf 16980484331)) (node (lf 3178821) (lf 111060607172682) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p35495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14fc2ad44fb8a8213ea27bc54109ed13d62a084f489f3150427c51eb874a47aa2acc53f0ab1155e29f85568abb14fc2ae52898b524a22790c2031e4148a62a19228834f08240d3523f870248fa97cc04910254bde0ab92f5909e1e2e442878a8fbb22143ee52f384920d327cfc17103393e5e7cb8f9ea5e306740b9852aa5df170435948638b4a218a976c5fb0c06162a975c2090d9e1b2415b40e381ce038c01452e98a6e1d242a652e38e92131c28692d924d64b8a973d2e7090a12447f552e7a022122c7f64f9b8d9a1484385447b874e11ea7cbcf9b09163e5a972c50d25994b8e0ed835925c305940c552df83ba215c0c5879d8ffa1e72966c1e925994b76367834e8aa314dc2a843b5807e0ed296dc6230c42162a96cc53703ba14342a64c398182069261bcc2f186e11b461c52d79d0a3a4c0c38e6ea5ab015c969c03b00e511ee332847aa5a305bc05a819ca59f1d34304870888f7049423d52cd8a6e1d242a6925b071d4b2e1d285e70b1548b6022922c86a30dfc1a847c78fde1f1a1dbc41f076d4b2602583b6a58f046c23e52c580764b0e09692c1803a01ca95fc5c10b7a1cea14dc20105354af61d3811b08f54aee3678350872f1d441cb52b9874e11ea95bc03b00f11dae069826e8b6f16dc32782ff0ae2089c3b5886086a70dfc1a952b586fe1b3c1a952b382e2068a955d2ab255d4ac60ff8085048118ae317862b0b154abe0ff8085048d157e3ac855ea55b4ab48c183e122bd4ab61f683d523394aae412876ea553011c09552a78e561c8435c520d873a175490692a0a54b00d479452a386fe195c32d834ea54307fc04682469e5316641d547bd8b32173c1cc81ff010a00d412387bd0755201642488049e4316ac025821a9dfb3c84794848b1df94a7e2be857f0db54a762ba85770db547ce2e191f2a5371cbc396872b04560c6c0e7827e845b1cbc396822d04fd113e29f80e1089d1f261be875b03ea0e5a3e0c75b0ab91ede3a8870c8eff119c0f387450a6e186c1bd80d3066a212c428889510ea1e7c3e488930efe21cc94c826f01ea03dc31f8641047616d40288085005a173c2c782470f8a1f0442488830ece216c3db800f0ae2089c0a0868b037a1c7c0af86bd06a54a6630d837b01a609b294bc74307194a5629b874508ce153a944c20305ca4a22949c5970dce17da948c8250f4d4a3e934874b0e754a1e3ad9286a51b023412247d1910e1f42945c20305be4a26023821aa50f14fc0fa855ea50b03840835283a50645d42ce91c8a507165c2cc9176a503162c33c8614860b0de4182527f89721304527525986ea496293ec30723e549ee25c84c114c149e604a8416a4ef05cc0b78416a4eb150c8fd802902da0752939c46708b62702938c7f124df22543e4526d838a074c083526b909a1e564478794a433486440b52698d961b242c552678bbe18ca11ac205046947ce10291f2a4cb0df41cb52638d9a1484386521b8a8a03ac90d5261812a106a92fc5210e1d497629b81e924b2153c92dc7f910a72154429525983d20e42363c6c702d60d0292bc54106fe1b6439d43b380920eca0d3c665024a0aca0d2c1a5037e069a925c571249617da109c59504251db63d488890ed949560c084d30dba14c235dc6cf0e751ade35d87230d6d494e3a68706a4a3219c3d5524f805a03c4055524d8ae2492e432888710b1083e0fd820e842b07ec0198214a49318ec923c5cd0be549160fd9243859a0852920c5cf0be5219e4418866a46f0b3437386748f7b48dc3de523ba47643ba91fc6a1029a0c5a91ec1fb042948ee882923987ca445a406c80d246f221c3ff52358036004c03b5233901a221c3d35231833604b2917c5870aee48b621683b6a457198c36c82b4a4531a840a684b0a44f07740de854d0f3e22544254135808a0eca097c6cd09ed01f609a8015025d01ee03e801100f5488629f855e8bf30e9491045f58bf2158c2fa5225a43a04aa911c5cd0bed48862f3809f0831487e2c586330cae1cea90ec117022a075290dc631089d1c462a2863108a50ec61d083b08e1f1c3c3908710a3df082416e91ee8f771514227476b8ed61eea903d2070f79486644a8870a42f221c406480987420eda3afc75f1011485608c8130a42710bc83048138742204a412c8870f791d963b2882490c710ac1db47618ec2218a3eac7650fa900c601680311ec5484640788831045483e1d083b4a41b0ffc3b487c4a41717dc904c80d240f221c43248138b4e0eda3dfc11902651da63b488128f6b1ed444487be8f67221c3d952058fa6480e44187c0a403046c09951ff90a247f643a877ea3f7051c0a58028a3f305240a28028a3ef1b340b984f6a3eb034c07b51f380c608da1c7c375071d47c604b827304a1443e16a8119056543b68878481091a43b2887d0ef090e443a8f7c1190cb60aca8f6c1c1038e068a8f5c16f02e6106a858d1eb23da42c4161910ca3db0b2415d90d0a3d742cc87082bf228544760e181c9034540e688e82cd2071479e1e983ed07d23c227afc3ef225508460fd82109e9b479c7a682bb058e40ba7a6d0b3057a40f27a1cf4d1e860b147af50e7a1ca18ec87351e988c2115c62451e7a16240dc16090e0a3bf01148ef51e5808204ca8f1c483091a404a8f0d1e1005a00bc79751e19cfe00cc73751df88460eda8eec1e90719) (ReplayFast.packedGroup 6 0x5949c253b782da05bc014538586c24e129dac13d02b54ece0b981a2a76321c431f53afa6ce03da9d6c17125694eae2a892f502b94ea6391872b0e194e9e2fb93a58eee21b29d1c0cd0c26069495981a30e1a1c3c0b793a18d964a249cfc25104c54e76367870ca7371a6439d53998c3e11029cbc6d306a2197e32f873aa72b187c13647a18ff2214c2a847698ed21e829c9c035015d4e4602c8074a71f1794128538d8dae0d4a9c5c6cd0a321c329c4c7a724791e0e069861b0f054d061b39340a6a70d849a953878a1e1d042a7535d86ce4d729c2c6c306854e0e3ac855ca703169c907537f8e864df61c7937b8de64de643f87f2a6ef20c424f537580de03da9b9c6cd26e305cc99b531383d24c4a985d30b0c7d4dbe2a892f502b54a5e3a2929725294db61fc8440a6d701141d853698e9e148c98653678f161df29b2d26f0ef14d8e1c6878f02b54d868fc8318a6bf0364221535d83b6143c9a8535b8db213ea9acc6050b154d5e05e80b300514d563478143093d4d4e0b2850f25bd4d462339312a69f035422183e10c814d3602080cea697186c99288790c7d1e763ce8890a69305ac26d534780ae08d29a2c6270c8d4d0e2d283aea6831d0c1c7533f82e613e299ec5c307954cee0e48106a673059c28486c109b54cde20284f8a66b166c999d2fb266349442fb526b83ba49aa98cd31908814cbe20480a0a65b101490d532b83de14942ae532982fa1b6427c479182aa1e4441f532783ba153a992c1db26471d1c1c753218a36157298fc7810ff14c262939308a63b1d241c7531b807a086a98cc3f9087149ae94a926b03194c5e42987cca62b1fcc1c753138e920e3c92d854ea62347f407b530f90e6190243cc7fb10f14c360f9855ca6174c0c2a8530983de15723c7c78f0ff14c1e0b386c109b311b426c53058a9e4c0e4298876a6030a1c03d52ff8eca200a979c6c109b14a5e379928d90fe2132940d29524bb47fc07b524583de48823e3c7c70f4548de21d8435080a14ba913c76710954836029805503a947760de885c8f0703d431f878310f13ca63128646913b035407b489b8e82143c2a648998fc60d0244bc1250cca0ad244ac011003a04ca3bfc37f0efd224e2d19280911f14dc91345b783fa16da446d2e71fe922262cf9236910f0dd492e488586fe4bca441c08d24190ede1d283b68ed70dec3b547c18a7e1f0243ac375252d21561cc8f2890931754946483d8b3e4912109c1fb04250a5e1008296841b07ec106439186ea0e42136c37b04d9090e0ff8242848f07fc123424583fe0912201c39d0805153e29b854e844f07f4113422583fa0892137c37b04dd0ffe1ce83fe86070de4181424183fe090214ec20105390a6610082988ffb0dd48ee438d86ea0e321c5c37507150eae1cc83aa877b0e6c1de446f873e11ba239c39f08e5136e29c84da888314f4220479f8ffa1e7a3fdc7fd0ff51f3e3fe87ce8f231ff43c847838ffa1e0a0dec85503791e6e42a879a903b215440e47ef90aa20f23c0c8550f011e3e42a878e8fdb1fbc3f647b18fde1ec23bbc7ef0eed1f663f787d8801f21240074833909220ca3bac8490ee9209e424882690e721d4439481b90ea206a405c87510151f2e43a87ca82272214089482d910a20b23edc8850fb520c6442883090ff223c4464837911e20da415c88f10551f9644787e490b7225442d4767912a1d9a41ac895106920be44a882e902f225440b47e3912a1f8a437c86f10fd211643788448fd721bc3f547e190de1f82421c8831085203e441880e8ee3220c3b847df91121f7a3d2c8870f491d76443875c9043221c410471f91321c7a430c89d0e3d217e44b871e90bb226c38f485b91261c7a2b8c85d0ae1216642d85708f4b21642b847a390c215c23d0c85f0ae106f63d181bc8f3f1e940de47858f4206f23b3c79f0379044e3c28112801f1d9c00747638ec6003a3aec75d001d490e0fd859724850d061bb834086870ddc1a144dd8a72137226cc53909b1127629d849c893f14ec24f44438a7a110a1fec39d07f910061ce840087f70e741fd4471873e11c22a6c5370a99152629b85488a9714dc2a548638742218a974c1e925d14b761bf92dc876b0e841da412f8a8204ba2afc53f0abd0e5e1be8396a45b0e8491652c987424b22965c20725954aee1bf92baa58f0e9c963527d8b8649f294ac1e725294bf63a49258a5431754950422d81ce08b293bc3a524ed49e61d29278a4c30e9493052fb8b360852915c20924551b1e1bb86c6a45f011491743b387420eca09ac3a1026947de29091f684ff0e0c13f421b8406086a229c54508a5477e1d291de89e7150427943af87420eba20ec3a50839105e1d28416882b0e9420a510f8412443a226c5450899112e2a2844a88a31514228431587020c5218cc38106310c6e1c0831a88ef0e9c23b435586fe0d521a7c37f069d0d361bf834c846f081411b4233840a08ca11cc205047147c610391f0855f082415742b384120aca23fc3a708fd11e61d384788463081411843cb87460f2a25ac543096912ce2a184b28963150c258431387020c4a18bc381062d0ade10482b68563082415842b584120ad2128c20704a10f361d183cc87930e8c1e443c587460f121e3c3a3078d10661d2841888370e9420d447d874e11f2256c543095912be2a184ae8ab7)) (q (ReplayFast.packedGroup 6 0x196495c54cf8dca488aa66c6eb298d532e19b8d92a993160c12854c5810a021c6c98d831bb91f1e2ea87c7254137c66f885950b2635726f8cdf10b4235c267dccfb171135465c48d5119f5375e2be86149b1336246eb4ccd87a60fb466654c38ec2171aa58c37f0702526e08c82b6a8c31ba433a4e0f89be11da6c7d46115fd36361608dc09b17004400e81309b130f846634d8586fe0e046fd947f1b4533ee67d8d851be2383ca2783d519cd024e04982509b0f02140554d859b0a361ca278cc69b0f33ec1e9944f1999361667d83e107da375a6c1c37f070636062f3809f04a135465c48381070635442b982329aff17541ff4d7b8afe0ada6a8cd5117111db63b682109af3167c7344d5187020e0c40480110461348e00787ae99f70e041c185c300c608e265ec5db24c12e2669194b11b022e2402488091a4652c46c08b8925f2361c6c1872f0e721ca42d28d8d0c8e363c383863b2986319a5c4d4b11b0235ec6a88b89006633ec2178d8f0b3635e4a61920b296236046bd8d51171200cc67d842f1b1e35e40e58d830e5e108c27c8d85005e32f40008d8b1a46100426a8d89258e15dc1da4b89a96236046c18d8b1712363c217842119f63614043949b0f5e1dd405781871afd526e6bd949b1aa12e26a588d811af635445c482b9298a33ec2118d852986531e2cd923d24a2488aa61cd832986362aa62cd791af635442cd8d831b162e2415c92fb0f56219c2fb94c38dd635faa60c075297f006c06754b5875651644034d839a46361ca5a8d831b0152f602c8078a96b361c691804910c6363ca5a8d8d0c7635e41d9858d1af635445c482b9297717cca5cc86d296f1ec410754b59b0e348c6bd8d5117120ae4a588d810092218c20f842d1b1e361467d859b1af200cc97d808729671e9c3d787ab242e1dd443383ff0156117c2f954b19b0e348c6c1c3cf07ce360c9ed8cbca95f4efc0c554ad810e52ae3d78775015d52a626f9260a94f1284a52c0590795528e04685d508015286043924ea93f021c057549d86b20d9c604549ba93616546c6549b9af635445c482b92479526640283aaa92f169c91654958e521cd4359549386fe0e04a48c1250cca0adaa47c5db0c29523601f8808a9171eb4a3cc86f0cdd35e62e794791af15226a41820ca90f10bc40454858002000c12392050539520e3d787750155364643886409af7348c5c4872f06fe1ca417282d91b2235ec6bf825f04a6363c3848d7929031b9c19b8b32a8ff196c158547d86b22e5aa3dc085015d51e61bf83830b921734128809f1b0951de36e8686a8eb0cdca39c5cf255d51c63b887aaa8df066c8f24a8f95222a3c1ad8a9ea8db15a42e3546b8b4a10ac1d7546989424af2a2bc03b28ab046c09854518b4e0ed25c4cb8928a235ea6bec86f0f592e26a2b8d5107020df4a2a8d7d1afe0e041be8b8906fe2e1c3978729066e0d6c1ac8d79171a2a3412b870d0a522e2aa2bd45728b535f61c0837d066635f2a33c67328cb2204a2cc7b1247935f6a2c837d28c235f2a31c659258d518650083231605517e1c0945d86fa0ccaa2dc72907021cd41be83330d655166a288d7b07020df4a2c8d5128ab0af4a2a5459a8a235ec1c0837d28ae364415f9454a8af4a246915455866635f2a29c03d0b52086aa28c37f07024fd4691544f87020e0ca26c0570461512e30d863ea8930ddc361885aa7ef070c0e493f68cbf198c32f54478d861bca09ac5a7026951163ac930ca887186c23286408abf07cc2af5441838e13ea9ccc0d927314fe60f380d527f21542a1fc0c303d6068aa1ec17d0db213da9d5c1e300de118c9d540db81b60374014543b8eaa50ca9e2c74f27894c7e98f8390a87305943618340a86f148ca1b47c183ea1f02a1bc74f286b184c386543383de156aa18c1f324414ef60f3845d27791f9e3ee87e6a85f1ec43d1542d8a1e2d9aa15d1f900520a8418b5429854a0d42a13c8730f315096230845515a93cee0c38f3aa847053425a536f83c64dbaa10c1e302b5047e091811f03a9507e01d812ca83b07841b28743064a0e32a0dc37f02e20752a0cc17106a54ed603793b4a82f142c26392cca82b18c40758450a65f05bc072932e860b050c1825413809204c2a08c3430fcb1f943f9540fa4e209b298ec1e926394dce28e9372a81b05c495d53b190b64ec2a05d1ff01e950260b893b8a80f09241a952278a6e130409f92270aa11e163c2878b02a54ff69fe8177055d50160288226a7fb069c9fe82b0a807075c0c554018d821bca3f4c7e903154ffe15a922b0cca13da9fec66309ed4fee395922b062d4fe6220881b903621429fbc0cd03391b1e14886c6a7eb046415753f3829a12ca182c68f06094fbe20293eea6ef4ddc40c53f182861a3c8ee53ef8e421c9427c93ed83921eea9f5c79d03191fa63cd87e8a7d31e2c3c253e78f3a1bc29f2c1c909f14f8e3bb8806a7c3091c028800f0f894f7e0f79382a7bb033495953db80b24ada9ecc03b02614f5e36b824f06a54e5e1bf9396a7ab00ec9068028a7a74834039528da51a15329e8c03f07614f3e3c587f507214f363048646a66f1b3499b53cb80764f2690e8130a78f05cc28d81a2a77709349dd53c58a4615729e1c1ef0a4a4e0a9e0c38f031a4efe3cd87f8a77b035407a53098e9e4c229ddc2a900514ee612492b4a70b) (q (ReplayFast.packedGroup 6 0x1dd46b090010836134c79e88210c9615cc6f7900a821f0e7c08780830eb9480ea0287530e7537be927800b08e60f6c24d83cb1ff135860438d608be7480c74b8e7f1d3239bc6f792fb0f561ea443387610be618ec74645f38b1a51b42f952038b1a15cc905923124064f04a42c3f3201d4f062ba858d0ae64f041f98f88a7834f041f98ffea8ef14ac0b98532a84705cc27d53c1883608443d383e109a6208432593c108e6126c1e583f31fed4f06325800b2781501634a84d0a78308443d78775249e1eb44378fd9059a1b9c3375231a40648c49e0921710ca49247c453c187fe10f41e483e11f0d48c62e6808704221e9c3d787ab242e1dd44338401249e02bc2fb84d30a0a060436e85312011482e1f98f36a4070fcc80643ff810e0ffa6f7c2cd1d0935de0c0853087ff17341ff4d758d9e1c226b7c5b52809359e1668fde9ac3493c8054d598e561c8c6a9c6850e1134ee35094229a2b021c2e6920b07fd343e019802f1ce9342e126817906992e1e08882c1053a2e1c91e4d019a02159410787a7104a1f4469d4d01853252143ea87ad0419002667f800905720af4a2f8d008f47168401b82108013340c3d180370b4248f43d388250fa221f468594db242e1ecc5c48d0105ea002414d856d0ad6192432982271a1e001c68a40099712002c0048111044e343c2b486591a2b4b1c26984009a172e2419b92a11a1634ec17a8d010d5a344c24684831a2a343c6a6c65909be4b1a69dc299052e15b400582469a5700dc2d083aa9a3f0d8433a4cf58b4200dc91e4be18b3e193491e829b170f1f443d34aab83b64f02049c0931a5526b638287ef8b461a1a049c09319e91e8e3568d1307d2345a2e4cb8903fa0dfc1c18221043e1e8c3ae85c909bb01fc12840938fa6222469680931a4e00dc2d082b9247a1eac43387ad0fd61e9c3e888250f62137412a8d2489bb0cdc26e8243048215b4370c00b0539137619b839904c2352c2e784dd048e002c14b44dd9712088417f82fd04ce09a419b8ca903fa0dcc2e782470f46022c32884dd0be20db41b8874703b6477226ec337170e0dac3a18b8904420bfc17e826704d20cdc9508d33195207f41bf83730b9e1bac37082470f46350c42e808b0ca61fbc0de8d3b09ba079426f8aab018226b25c3c37f06fa37ba43ec5a1006e52d2049c0931a4d209e2e785f681270b0441385a1006e3494a6c80931a9617242ba8583247a1eac43392930bee51dc6a6482785820dfc41347d39a3e22246ae8cf9170e1f4c6ac8d571aaa0e041be887d058635dc3568d6b1aa63584148835717c135866ae8d59058635dc3568d6b1aa63564397837f0e520df45f8836306ca2a9c604819b04c21c326a9c041090612346b38d6f0236066c099487d86fe35644448d551aba33e45c387d304aa354c413c33716011f5e5c481fd0e5e1ca41c083830cd21b9c3848b7d249608845c647d39ab2355c6aa82b91a3e0b8c6bb859d0c9a48c43e98d5329b2024c6ba85c910f91f4e6ab82e31aee48c42ce804105723564397837f0e520cdc3e981090fae04b40cd870b18111f5e1bf837d0dd235bc0cd8aa706ce2fc23e9c3370c9a0a743eb87d30fa2209c901887b1ac148c6020848b0926359c6b7811b2461358633a86e70dd235d46b792a11ac210a426984df08e2359aa54c42729512f7614e87d90f452e1e67c94f31aaa2e2417a831d06fe0e046ac8b8705ce09546a9833717ba53ac0cd8d6f04c21bac6ba54f39aaa0c746ac94f3170f0aec5c482f506fe0e045c3833704aa354aa79c68105d153ae1bf838106fa2f645ee83671541361625083ca91132224a7594f31b0a35dc16e8d1ea9e30d845f84d85911253ac6c28cf929e63574a7894b11a3d53c6a7885830126354c2e794931ace122c32582b91ab221f6373867510fa219c94954f386fe0e049fa8d1ea9e309846ba54ef84c21c22a76c87b0cdd53aea27825d19e953a61bf83810cb60b6c15854c18f660892a27c37f07020b649fa4d85911236142ce8d5d04ba34126c2c8891b0a513c6bb825d1a39513e2c9837f0702196c15882db1ae136161478d5d1b0a0b6c6fd4889841637c4444944f1a89398601c94c09c8b005401180ce9bdf0d9c5934889a9260dfc1c091ef296204649fa8649057239146828de7041e1eb44378dc1008237ec1308df7111212249188dee9c9b0d6c3374e4587020dfc9fa82b9006e51941c0837f27ea0ae4a58864923de524c7228d0f0ce63472049c37f0706024a722d493070247bc08c8e45006e0dfc9fa82b9296939160208e4d0082122c24992311c893936726848724623982a27d49306fe0e04a27803729d247bca5893f50c920ae410987ad10de0f947148e3d0ce7122c33954e9a89e0f9469b5499842252643d7544f86fe0e04a2782b9197b4fd46964429885232f2a27c20f1a0a0e0c1be87a90ec2513c66394e90c6a040414654e99712539e2da85c6a9cb00e4a71c10100e953661bf83830bba024aa27c3f31bc535461c1837d051933ee92885f29713354467d8b89085e1ce4394864707060df4a704b89a9b235445c4944f24da0e0c1be860b05195386062828ca9bf173c2e68d9d1b06388aa6ec3372909536e67e8d831a1553665c4944f0e721ca4a6bc38306fa49b4323828ca9ab004490747c58f8a1dd4a3d54d387060df4936828ca9a3) (ReplayFast.packedGroup 6 0x20dc3f95401823e11f29f5c0331aa6361a919c033015a354ea3882108357059c9f594008353536474c4191a46610020c7c18f035206420aec72d0e4a354a0acc15d03560562af6c1b1031557ae27d852eabd3017c11b55e7942a2d041918b22a6c707849b155e5885a0ec2af1c8970635578602a84b4abbf28545b284c716e9577628e87069d4f3a9caee83f107c63a82aeed04707d63a92753cea720b60f9c82455db82fa0d52aecc0630469309e613845518790c3602f830cabaf30bc3fe8c90a3cf3c9c8f38efa9e1f3c3c79683d31e05575603084a90795574e39687250a461c1aae8c013003601e2ae7c6ad0b5902c60f084cb08aa02c2ae6c05700aa0c6a9b7c4cb26dd1ed63da8224861b0c3411b55cb87a24142ae4c1e90161571e1e29594ab8b4bdc2a8449f8776127a974c1190565458e1f083ed22c51ff6974925b0ff902c63a487a10ff902b605880010159570e0b88350ab8309f431955bf83d60672acbc059079101c60178070a69f11949a754bb8b3652ea5c3c653170d1f1e1ce87c6a44f078c913400991120022924c59b2491551e042954697c30b145f04d67805a359a9d5c4cb27554fe622e93f8a76b077c9da534b8e8e4d2aac9d5972b25502e0f3940aab7b00cc10846bb86fe1aeaaddc2e328bd50e601a83aaa86f16649114d898b1e4922666cccd1b114d460f39350a60f141c983476d85be1db2687c0371a1d4f1e1b09438a70f1b3ca1b532183de4c829a0c1db26814dc60f793c6a66f07749c352a58a3a4cda8fbc51f26e1245e1cc92a4909307fc42447fd8e921ff22a0c54123ed2366add95bd122e0d6446c55bd86b60d9c46255bb921624ac1b088c6ab730f641f29044ab6f02142e78244ab6b137c20d53f38d424fca94bc50f252d466e12494fa9037153c40d84429e4705cc27b4f079e460fcc1ec8f069e47466c1ed8f2293a301841e349cf93a2273c22c846518fd273e4e889cf08ae278aad9c5df08392746231846108aa2742ad8c5bb079156be02e81d4938327044e28459189127062318455138156b6ad6846308c2271aad6c9c508ca318aad5c4c509962982ad4cfb905823e32ad3c1eb01ba0752acad5a72b52565c1f09594ab53569cac98ef707b23bfaad3d5a92b2e569caca55a9ab263bcaad3d59707e64572ad2c32d0465568e82f83db20a95656aca9172ab2f0f9cacb55a187a60f94828559fab3e0f4c1e791c6ab3f46841f29198ab3b16d4112559b9f620b147fe55999f7a0b14813559787da0f548ca559587e60f6c8b05593ab263c6c1e98f04ab270f941e78f0aa8b72c3c2628b088edb4a24a2d40718eda01c2004c0091a09564632f82b4ab1f151407081d4ab1b07840ab558b840a0e8c2e19268ab13076c0f281e11291561e4218822ab0b0d5c1ac8a9a952f0d5c1ac8a96ab07179c04f85290a42106a9a7c61901aa1fe43fb8781103a21cc9a780f6ab0318a42c5557f8a2e10149f7855d037e070c27c957d8e5a1eeaa05c0d308ce502c94a48878e92221aabdc0d508be1864221557983ea1d6c2ad5577813a139c20d55758e961ac2ab9c1eb01864a12ab8c1ed24c955be0ee818aaadb215c3fd92fca59316ac964556b85ae0acaab3c5a92acd538e01c94e2aad31a04584556785c2086aab2c02f2461558e5098a0f09722832ab0c03d00f1557e1709452aabb11545ad54e380ae538aaadc03f2a6154b6025952caab300f4a985389a8a21aca5eec1fb17ba1e940019388aaaf0b5490a555585aa04640208130aaa70c1c1585551808a483a945c5732515553e1ee83d31bd9553608c82d9056a15dc10d554b864a55260ab878f0719551e0c380aeaa8b028c13152518bea494497d5543857201f2aa0c5ab076954fe088829c9a3f0d7468f53e387564f8c057553d8fa20a62a9dc43f10ca485c1ff52c180764b04098551183025442a9cc5b500a20892a9bc65b05ba26b2a9ac1e90e920e4492d92e8aa6700eca98c05700f154be08c82b4aa5b16ac907552b809254a62d2920ea6074c0c31f55258b4e549a6fac5950429352632d811905ba0ad2675d52519d637d42d38d492a4f01249074e5796720c8c58e4ceb8a7e150c6758e56a90f01142d29486aa4b1c9c399950f0d61395e2688e56aa4704640238130aa43060403e551f827e078c26087412a3b4bdc2a64e138a861514a7e4ceb99d60f44709551b885e4be2a8cc42b0b4a0ecaa8bc01508f1545604f85e70839544e32d82b4aa231b74297550f8a7e150c2684ceb8a8615141f583c700b233aaa86d3790ddd526601b9498aa17004c20e55098cb61a1a9cac0d92729503e3058646a4b31d2492c80d90c3e503aa83c7470c32079422f930f072154163a28467252a1dc698186408ec702ac3b88762a61f4c3c3fb55038e4e1ccc35852a982324aa2a80c11b08f153fe2ed8414a9fb01641e354fb8db205f41a954f986ce0d8451c537d8e861b049be533d80c64cf2a7bc7530d711aee3a686baa67706fc99d54f58eaa4c32a79c29d240a51caa6cce81058a39faa59c0870b9a52caa5ac5f3075d51b63a986b127831cc432352318b2a0842905c695095940062f3841a9e7b1d4c32345f3808a00fc02580490056004c00885a70b4a0eb42f98b469bdf0f647874d6781e202c26b0c087015517ce2ba85f3204a409c7c88e951e7a359c97d87a70f5e)))) (q (q (ReplayFast.packedGroup 6 0x53bab97c2f12dda0ba2b96c709292e1c32b95c5990b2641b28c5c5950b3616848c557298b7a08d2255c4ab09f55c9e7438e8f09163a62b92cc2d08b6307ab91c0412d415c863258674ae3f2cc41ac8a86ae3b0144038468588ae2d6233ec6850cfa4b6ab7ec3592df95c6e59f8a8506b22cbab8cc93108c224cab8bcb4f08ae2d12b8ad0eb1da60fb488457138d0255d2b75cff107ce3a52b15d62b1d6a3aec1f28eb8ac5758ac1f996eaae1f5c3cb88ceed1dc20f94772570fae1e0fcc1f69122ae1f44ac1f3913ea4cf111493352cf84124b3ab7bd5b12dee007423e570d8b9a4ccab85c64b0cdd04963328124a9130214a4457098b3648f2b83c5a127d54e9e2e78085274e02aab6dc48b10f95a26b6d9688ae0b1cb4392870cae071d143b857019836118460c530f8e8e4c3c99256ff8a063142b7ec16515555beeb1a83e507b243a2b44d6992d115be608f8478adef1cc42dd964f2d1d5bd60f088be8e6f1ce439b9400a027404c2458fee984f059c281956e984b309c2308c24ade716549f556758e5a1cc4b3a56f18e8e0e42b77c7470c7d2fb65f6832314d51e863d092fcaddb04640964f6b87aa3daab75c3e721314c2e3a2930aadd307a43a4855124b64c72b73c7250e625b9634086b2adc71a0435a56e1880a1132b6fc7470c7a21e499156dd8382073c08356dbad3207840ed89f8adb35b641ad836715595b66607835915cd5b5e0628434adab0924a0c479d8d8605943ce56d38aee0ad23cec79d0de526fe4b089bead531ce439b85e104a25aa404b81d497df0d7c5f756d1937e0da44c956cf912e34eab66c511031525864b0896306c226aab65c03b022e04b2b64c35d06be2af24b0c35b06ce2582b63c1e103ae258ab62c5d70c295b0e09682e6ad8307a42a856bf8c261edab5ec60f0b154b3eb01802882bb1cb4967860902ba4b6a092c12508f95aee39687312cf70a7cb3d8350ad7300e403a56b7ad6e0d941b3895cad6f25bc1b189a2ad6b06fc2ae56b38e5a1c9438456b1802e009406754bf802252faa9fc64d2a7d5abe093819cac771cb4398963aad5b118422b8a58a51b143c94656ab853e342a151c67d05460ba2b01c7390e6e0474b0156a981365a4ab53cab917ea0d8461f56a5a1a20b0483156a3a07a42cc1629142ad43046c0964303827a0c0ab4fc5bb07995a7632d82b2ad37038422651918e5a0d44b494f09a3225a6c1f983d91e115a6e79383db2339464678b919107c246e2b4cc1e903ba078c4f95697ad2e0fa41fa8ee0ad2f44ac1f58eec957731041b48abaad2b452c89383ed1dd15a4e2f08250ad233c5c8b783ed23715a3e2dd83c4ad1b07cc2ad568b81ba052403256878ae65a1a5fbcc4115760d845fb52cf8cfa4b3ab22d64d2c892ac61ab836306ca2ac2b44ca4703ae2ae2b43c5750c655a162ef84188123024404781d4ad07004400980ecad03261422a897cacff01741e4567d853e4aecb3dc1c7062d39ee1f68e7aacf3008c09653078a221d042639306acdf59bc3c355d38c0e574ab17c4c70a1a58bab3bc1670379223e2818167111d570e15395c2aceb19f4333551d8a1a4c1a9afc7412a3920661dd813f09924d7c40c878b02a9583600f83c8ab3f567cb06567388ea199ab38d4fb0a5959be0b38766acdb15fc2c1863290bf07841b3851110ea1fd43fc878b0f36217ab35c1c1096159a618b8315029208d2b33c7410a1e4c1ab32c72d0e620aacb2fd65f063558de2889636acc704f497b566182ca0d740c5551d83c6131c285951ca5eb4bd42a6565f838e0d52b2ec29f06a157b6102820906294c1e0eb854d109e21343c5879510bf57b40ab48378a764c1c360883710bd1fa69e3836102ca1fa2ac0c62d2b01596e1538350acb314342a59657a5ea0552b2ac5252619594e39c8737243a04b2aa4c32503c25522ae2c13d03c60c84ae2554986c65522b28c0410259593e25884ad02960f22b26c3a7074612b2b25c209074e19942c5564985460c5a97bc4c703c64bdc96c5647a0aa0f54825414388b203540a15645a3f612cab21c2ab0ccd59060b9847cac1f12ccb0784acac7f4ae427d563da37245bc1e99190ac7713ec0e384b4ac73078c09e962ea6ef03640a1c14326ed58de378879d8f3a062a946d28d288d4dde1dd868f26ed58d688490f707a643aaacfd59f231a0f648b256338a424cfab18c023003a03b2b17d2f70a9558b614f923eac5742a41f69096ac53053418d562783ea4f1224ec14309394b7e96f854e963f04f409f8b1eac4b0cbc359562383c6077c4c25621a04e0f947fa561f9cf23dd41f68f62ac3b0164226561b879e412ab0cc7410a161532b0bc29f05dd58560df84f6a6ef4ddc221561388da1272b08d5a120bd1ff628783670ff9583e0a3847ca13b42741e99096ac1b567c8bb55a1ab42411ab05c7450aa1566e09e81568a931d142a45599ab323e427c3d59b1f0d4ab628c84f8a3cf4ab48f3560987da0f8482256079d4a411c1f6905e984b115c6125605868a07529f4d3e902ad4d8e3a19362ac0704840ea56018e8a11849b746df8dbe216aaffc17d02ea11f2afec14d063157ee26786b8a98353043d355f99e3a4714afbc3e1232d57d64d084591775428e24590a2abe73cac8c583d5233d57c61ef9194a633214c40e85490aa213f40d69318abdf076c1b38874a9b3) (ReplayFast.packedGroup 6 0xf9c1f283e3079e33a46578e551c22565caea8059294a1284724848b0c9611bc3b288031cd603841d5802b006a351c68c80ff196139ae03a802b0755398e6f98d2f87b237641f98cc927b634ba713c1011cc1144e29c853b0c961224289958708dd385eba1812c8a2714e429b86e50912144a6fec05929c903fe04880ff2d7131fe3738dc290ab14e429d848b0c9631fc42a4d4f8572515c6984cf38dca144a658c02901fe487263fd2ff08dd0fee29e85390b9a0fea40fc08707f905a60b48d4e88d314f429b881f08d203bc03b4841a42e21020b4ce6b02d25f44a938dfc82d305a471397d11bfa14f429c85a51cda17341fd8c7ba42e21946c44169afa237f40b4841f2f0105a6be88dfd2f025f4c63d8405196214f429b8e6d1cd618ec63f875302d20f643238cf326ee385a658ce6d1cc65f446fe80491cd618ec29e8cb11bab1d549954cb1ad4204b408b84f7025e1c84396864715aa31bc2888c8298f73754be88dfd08465f4c73680490a7a14e4735863b196231ec9e196792f3132c6be98e6d1cd618ec6ea85390a76102465897d5193132c6be88dfd1cd601241d08cb10a6a483c0b4857b19e65f6422383c1005201d4082921cafb30f6470b4dd5afa639b4731853d0a7214dc63c8e6b0c76327c31286470e9a32843758dd4afaf1d642ab57d58eb23ca2be9d7d11bfa01242d2842110115f460b48cf3079e4f6c70b416987e639aa038c05108ca01c2045c8250116091c0b4875c8537194c14d57cf8a525e0abe6c48710f95f2e2e68400af931d142a745f18dce165c2f857c7a63615cc9a3553d85ea083468087a70ada54f2be2c6790cfe5602be1c3810d2e1cea9acc5fd26b1400604f9000af7f018cbdf57bd8d2a1acab23c7590c4a15740e18450a1333e141628fae9d6b425484c83e11d695826bde96092c8d5f064b9806f14015efe2e183c8af7b3aa475083d31d455eee34e84b2af73197c15854678b3e519abdbc6610cba1ceabdac6570caa1ceabd9c5a90d0d36ee093812901c536e66dd8db903a91e863a381e908c21e82bd8c6930d22162a9dac1e506464f3c9da56bd8bfe5af2bd7c757066255c2976c75325da1a4433c86b2af5b186422f863ea63f079498f80f6af571e3cb7857a98e8a079c2338550af4f19e4aba57a58d2a12ca064c12901920692bd1c5db08395e861e2968f2f3f16fc39d5799af3210742ba85db241e10eabcec57508395e6e2b9821aaf3310dca948432a3a7121c24991d2af2f081413f55f5abea119422b8996af2b15cc907579380ba0f1abc8c35f06ca2fc2bc7c1e5071d5e36a38947aaf1707943a3934f071d5db6bb6900aaf0b5e1422557898cb211dab06c5812c195e1e03b805300b21142bc2c3cb00ba1eeabc1c6130e1d5abe0e181c9018256fcb57812901b55e0602483b0aeff178c20a577d8e5a1c8432355e3829a4fcc91495d92bc55dee340870eaef30e141465777a72a4e6440e87ccaeeb1d549104d239a460832bb9c35b14ed5dc6a3b95bf0a655dbe2d2842b0c295db67f483d31fed5d8e1d19762aed729e45a18361164d5da62808b60adb30d6c57456a7adb25a9a620c7450e823102bb3cb6f16ee142454257338a1a5ccabb2d0eb07d24422b1ad6352df643cc1e790faaeab0934baa55c18bc25702b95c5a12e555c8e0cd9722ad8f077cb6352a985b24aa2956c6cd2559592634d9648842700bc10957038b3656f2ae1c6d32b8558ce3669632abfb1a84afe55d98b8657623ebc5970fad4e8e29493a2abc30164af056e7ae06582a5c1cb832dcd5d8e2dd858aacaf078cb2b5489806652225c1c28b17055d0e00a801d00f12e0e396872517065d0abb0d69304c55d3653d974796520d6459a57138bbe10528cad19522ba0f748b9519587d20f448ca55b1802e007c03c54efa2960f94893537780b256c28dcc3d107d20f8c8ca50a5a0b63dc485296f323712e0e5c187312e25223644692e70906405a5c1c681050e175ca7795d12e9a4da439687250e16146420d8527050612dc2f4831d0c2e0cb426797612e2e2d3c53d974717062cdc59d9377162d5d8631694a52d355d3630982870e5a1c9438584fd096e17a418e86172ec25d8c5208c1b2e9a3062bb1d53518c621e40f08a52aec31cb4392870b09fa12dcb8095351699594e01d9652aebf0f3c1f291329afb35f433b575d8b4a0ed2badc15b0f1e0e2abacc5bb088a565ababc0572e51210e289884310015d560bc83529f173e4c2458f8aaea33c1c8c7d1b1231e0f8478a54ef851653baba3c1db10f153bea7797472ea61cb439297512e855d4e0f99284aea3175cba382830c6616ec9b4860f2e9f0ebcaca53038e8a4c0c2a4574d83c64c12ba5c5bd04654c163a293050c7d21e643c96f0ae8f5b9cba387250e5a5d0aba4c29f25b95d1e309831d050e1cb439287310d0255d438584b709fa5d045a65745897a2da2ba1c6810e115d06a9a8b34a3d347a45a755c18b7a5702b9fca09166a0c8c58c562f83ba58bab9ecb35110e2d32b9dd1051dae0fcc88b5695ad2e5a5206fc0df020d5ce643c9322ae6f39c41f68f4eae6b115c2308b589cef39dc1e98e7caddf0fb41ea91a090f321e4b774d7f811a35fa792c493090e3c92b99c4ff15055cc662a8c5308b6310a93fc59d20dd2d2693f8b489f973f147e8848b1f9553be340872d0e4a)) (q (ReplayFast.packedGroup 6 0x30cc634957f189d374e6e9853d0a7631dcabf8c5c9867342407f8169186615546534c3387ee1d54267853b0aba145c52884cf0eaa0fdc990855d0a2e370c0b4866d0a7630cc6ec8baa9b8714ec5614c3381fe0fdc28b83af099e12dc29d8c3306ce305a619c1b5035e06e4b668bc78f2e1e2c0aa83e71b850fde3aa84cf02d214e40da81af0e2a14ec6428c5907ee14942aa852315be326c3368bc71bb230cc1b396cd0f2a4c526ecc33124c9374e3a785192d6a4ab23f4c28f0fd135ce22587bb09420efc0e486d109f535b6b1d844a991b27542328c8c8da31b4436a858a99bb18943dd440b9ae6133c66e840b1a1205a429b8e5f1ada37cc2498c529adb342466e80ff1ad9372e2cf84890dd20b34b904d7399ba398c2058d0901fe329c0b44d698d9a1c2a66ec40b1a12397c29d85370a7a33742028d6918e6102c3aa94f518d24c844e68acf08ca144463a8c772ba61e226b4ccdd080a102c68480ff02d2133c6afc53d0a6e329c6364d3d9c220f3c6f94d3181c2114266ec40b07ee342407f81690a7214dc2678c8b194f397c249892f9be6202ea938d468f131d4c31ec6070c8d0fde25b8d0902d214f429c8535035e06e429d853718e2325c31e8c99288a591c312875913ba0ee42ae81c514c6321403781550f1a202c1fb848b0926391cbdb84768c7b14e429b853b192e53d423289dc881712dc68481690e3a14f429c81b5035e06e438a853b0a6e13f4205892f084e10946538c71192e154c292852315be326c5318cdd193211944ee975300ce05543c4878d0f2a21cc0c586e70c79337629c853b0a7a3ca46384ca98f9230ca653c53d0a7614dc28b840518e524be20585390a7631fc4978c5898ff14ec622c53718b524be27284df18fe102c27e80ff02d2154c28c851b074a14f429a853b188a24bc6278c5d1586103c3368bab2f62329cac0845103a61cea653c1af0a76199c14782a70fd22ff263fc40b0a7214ec29b8c5b18b2139c272840b1a1203fc29a85550aa60ebc63f8447088a32a4aea94a503aa329c6554ca98a6a16fc657873a98ff14d465797a0881731fc6b4840b1a12107c6f9440b899e102a252c48b1a7a5b2c66e440b995231fc2058d5f094a027420e81c9038e0e9407f8169199e114425383bf0a6e14e44a081cb0a6a322c698848b032a34f26afcc7f074a03fc0b4853d0a7214d429b81c1038607142aa894118f232a46678451094e0efc645848b1a7a0664698d28f0a5d333e3988445096932a668484a1079e3842252cc7f081614f429c85350a6e357c2528ccf083a31e420a801301321494b508ca903a9333e6af84a1199e074c39c8450999f31fc6af84a509420e9429c85350a6e075404c84cf128214d41e783e71a62333c08d93d49abf31fc68481691ae614e429b84cf191531fe2678c7e99d30f9c6744ca787ce329a63fc1691a1231fc26f8d5f1ae7122c7244d5f82d231fc6af84df0a7a14dc21285170a3a10146368c810916392c3738dca98ff05a429e85371ae6107c21285170a3a10146fc8c7f1901367e00b80270259361600996789ae703fc6848df31adb0ecc6a34d5f8a6e314a205cd5f0816103c29e8537099e31226b4c4cf0a7214dc62f4d5f8a7a14e429b84cf18f2101c62f4d5b8942137cada858308ed353e13895d89a5f0a0caec4cb787e632da68cc3d91bb134261f28d091a5d34461f98cc89a1303fc1da83f319cb549c65b4cd3838e12c265dc7550aad323e2ed858a98f70b3443e48418c861cea3afc0331079100e29e8539011a175420145ef8e9e50c21dec03d297903fe0b480ff0b4a0ef473383d907e63854677846980b200fc03c43bd8ae614e429b8469077a39541f883d719d23844acb875f0bde107c2028e5f0dca123c64785f319151d7e72a83f127a233a22f9c74f0aad0ef62348577077a1d7c72485f307611d7e1d893d1002a33a495c83db094238421dec5ab08d235cc2bb858d0a7a14ec1d685ef0846107c68c8e5f0066144c3728e4910821e9c3d787ab0ebe1dd443385f70bea15a42328d47015651a400383bd1c21210697d8d47057251522f7ce250b9a374c1fd44698b5616341ec83f307de18ec23488410bde334c6ff93db1a6917be32585390a760fec2f7881510221b9c3d8876508de11cc33680032e12356a420c5ab0ae632ec4208c7b07f6485c432924898f7334c71094a71bfd17be2e683fb241217ba420ce1d18f60fea2bcc3fb108232c2234c3ef07e60f642b997990af211a41d893d10022333c6708d8519b911a62b985ab197615dc1d6841f08d132ee65d8d5f1ada529c6b444698c763394684840508d134261e2959719c2128466e4ce59a12333c7068e070dca353c928446988d233846cf8cdc88d3529467284691c864b1c6a044698dca016431d85390a6e128468885f508d221b442287b10a2a4bec0c095431a79339672384a11ca115e631d83f307b215ec2bc85730a7214ec32585f30a260ec420f8ce51c1a0164acb846908121d94a728028af33108c9b555878d2a1ac2a72c10908e5515e00e812ca6ef111cb3f52ff90ca488a6e9d21710ca4a4c6e94e6d85aa01f2735cd150cda4bea07fc0ff02d1398e29d8c4e9b3f128423b481f8a7a14e440f4cf39a32096c6cf4cb18a7214dc679446f8a7214ec325846e81ff15ec2bc858d0ae614e429a853b1cc6) (q (ReplayFast.packedGroup 6 0x55fc202866909421ab45e3851f0abe162c2d184352d725c3c93296a682ef01d40e780bf0e6218b43148449096a0e9c32c8c05126501d66478655127a01d405f85350a6e332425084a702ee1eec202893118f20e946558df32f6a12ac3238df90c76318a1d2c53507ca392465784870e76139472f41778caa1cb403a8c8f1992128422284fb02ee05ec0df8dd3178e508c312862907820e8c49e80bf0cd21c640da81af0e2a14dc672851d0abe00a41fe9451180a012465b83a48abf251c46a8ca712250ff61d18029017e1ab429b855f019610d42d192652ec6196c1fe923f17da30f2677c3e51a21339649897c50a65332605f844d080a31e44994ca78a220d849f396cc991f133c03a4c798b4e0eba602c5a7241e005c2c546558caa01d249ec62d077e1142499cd3d07ca3462411c1950259195629c8537099e2dba2afcdbf07ca36d21d2c0bf0cb2196c32483a487fb02fc32c865b0c920e9431d83e507e60ff44118da50abe1952411c57728a2339232ac5390a76377c6f48d07022211cc908881e8abf14e429d8255290e377c6f48d95022211cc908840287fb37e4a288cee874b14e429d8e251b62392408884731046203c1fd8403103e33cc7334075817e14f429c853b0a6e01d41d287310c62157c324865b0cb224f42588445038e07049108a67099238847218daf022211cc411880f08060ff46cd807f2321157e3988629017e583c45f85a7241e005cbb143a5817e14d43dd845109660efc45f83a50b4e483c1d7801701fd12ae1d285a3191d01d625587bb080a25141d7807489675ed432c855e80eb11441e083bf0f76103c20283a5017e14d429b84b300ea162c63c855f8caa074425840758a6e005c49989310abe01d461944b3874a196426f858b0aae24c2255c945017e12cc32c87312c9a18a431684ab0b15251605f85a7117f22fc6f583ef1be522fe1f283e31ca912ce3988c05127912ae39685370966071c0e0922112621014255844c8967005c31287390e5a1cc429b84b30962111490789332afe25142328c33116622fcac784e3020210ca45fc5372afe47dc46a8209040e06fc9528355117e251c48984c9101524ce4988933286211944584c798da21cec3dd8699081e162a3cec57f0b020efc3ce4ac3836a06bc29d8c1715860d9c9a093bf2d9931ceabf8e6298db05dc0144c4f838e1fa2623c6952c9d1e76ac0844b08a2103c0e797bb0b1502fe3ce80be986730cc6f583e719c130ce1f883e3199130360e381cf2afa13ea602c72d088a510425849af8392111c27d493d895e12b40e7873108a124be0f5928491335dd434a966a871b4dec1c647e98d2a12c2205c523188d02fe05f8d09081519ae29e8539188d12963aa9430881739541f18df287ef00ecb5041698e4a1ac207fc4070b1502fe29e85390a7614dc20583f7017e325c63c80ff0942112cb4d862513be119464f40ff927a342407f81691c92122c4974475839e12d205fc66b07ee102c07f853b0a6e11d405f83a7094a1fa464e8947189d1fa6335840b07ee11d405f84a50c4a0e9c07f87e9180a147463f9719189d1fa61fb80bf127a342407f81690a7614dc2508c5b0a3a329a252c53b0a6e1eec22581c9094232749528c5a817f11d433583f7081603fc29b84a51ada0e8c05f87bb1ae607244a386cd09f502fe205872d09f6508c33583f708ea12946b683c1094e0e8c5e38dd3127a342407f81690a6e1fa423288990a3a27944a380be9133189439684fd07ee03fc38c81b5035e14dcb8c8533158e2ffcad695811706199c5d7828f2cc20d7444c87928fd3102c335862507ee11d45e38537194a147463144a5978e14ec29b8c9d0a3a316a23ac3f709a2102c23a8dd301fe0fdc49e866b186612dc29b8d6d074612946b980171226483c45f89311016147c46a44a581fe0fdc49e866b02d234242058c3309fa11d46e98d6d0746129c39694230fd21b7429984fb078212dc29b8465135e02fc00b891311aa483c40588be817f05dc0bd81bf074600a405f928500ce0ed42528df28fd3189439681af0a6e251460687e915c926be39681af0a6e22cc4b589af0fd356043f4866688eb03fc20583f70cd614dc1d384d1094211d4225969b0c4a56044598465128930ce5e38c0509421342602c44b089a1cb49f24bc789e613d439693ec8cd70fdc68480ff02d219ac6af480b8a222f1a335c53d0a6e0fdc29d8c731a1219ac2508d3d0f3b342407f880a8cd713f429e853707ee05a449e8c3319022964336866b081612dc07f81af0e2a31b428f8ad31ba630141b0879d178e48b49078049009633dc0158d351a4237fea5992fa9ba705f49ad4bc7836a06bc0dc8361178e062a636c53707ee14f46244c338a7a14dc1fb8d0901fe05a46af851d189124f61fb853d0a6e31b41fb853b0a6e321c6e98c3307ee102c07f8537127624f46498d730d9a560423a84f30a3a314a6e9c3f70a7214dc6454c3387ee14e429b8c8b07ee14f429b8c6d01fe102c1fb8c330a6e374c22583a3127635ca6e9c6250e5a1cc407f840b07ee30cc38c87150a6e24ec49e8c912b02119423a8c5313ae58ec279942309f6199c07083c109fa2b640df817b02fa0a3c9678c07278e02fc1b087e3250a222c1da86f30bd210d2627c4752b0130ce1fb853b0a6e321a1fbc40b0a7a14ec26783f71ba6) (ReplayFast.packedGroup 6 0x43c16a8d2c821f0e041bf80711b4652446f3839f021635744448033298a0e1c15c8b8903fa32ac1b98db3041a1e9c3d787ad104a1dd43f58241048e09a413385d30282087c17d82f9001e043c08482b70cb637ec1b58185037a21741c486e306d90dae1b880a906d61b8c0f291dc82830dfc1c08b1480e30e1c15c810b1aba2e2403881411b660bd410785631a0105060388387021635741c1837d028221943278033005e34140498cc704c204041718df7051a37ec2e786350be1193e1c382b9021635746f8923c82830e1c15c810b1aba1f440a085630ada48f4001829c80e30e1c15c810b1aba2e243d387d10c9e01c46d9464f85ea54f4001829680e31e9c0a0856300e105063e88825070e0ae408592af048e024c00582e3126a0a72038c31d0f4e1f444128387057232ac5c4837f06e60df42b685d10ba6173c14e82990016050408682ff0482099c5938071140a07843c2407186fa0dfc5938df704c234140858d5d19562e241b9807116620a2c4bb80f11bc501c63a3871f10ba21cc0de863f03c201c21c3c387021635746c6838717120e04a2f8db305ea2bfa1c3c37f070232f46d1410b9286368c4a38cab17120dfc1b9838106fa270c6d982f504ba341412f8253135e37046fb8d9317b20aeca3a8387071209a413387c30faa0a5c14c810d0216194432791dc93871db46964947928e250c6d189af84a6532c6e0494786fe0e0c57749458b3633ecb814943a89e34b249bc37f07020b5415749358c9a37ea499c2f51b4522fe0f081e512a91ed6b5e87088f3b2b0462b850f18a51c669d2947a8e2b0b7c35a467d8b3e5194b90466b8c9611c231ec5a5291d033e2118045019d158631e85630ac21ed4122463d8422161c3d38569104a09122c3d4c104211566bd4925b2de112ce0378154881759bc0ab40ff870618bc39d40bf83d603040d140758a7a02fc03a8539081603fc29d84cf18e102fe07f840b099e02fa1d3c0cd08750e962328ad4817f03fc1d385170f82102c25b8075017e19a438c853d036a06bc0dc87150a7624dc49a8c6918421d54a7a932b14ae273456784652a920e9463a8bb718ee19f431e43a7881603fc03a80bf18f2133c49994fd074d102e07f928700ea02fc33487190a7a14e40da81af0e2a12cc6118559081631f463585870a4a0e94568458780ea19aa205c0ff00ea14f429c840a8ab332ec07f44b381fe12cc3a785190aad12ce38a81af036a14f438c80bf00ea03fcbba92870cd21d542ab85170966304c62683a5188512ce07f81ef00ea14f455f417b82f631b223ac753281d103e9078049034903fe03a853d0a6e2d6203ac947128a251c03a87230ab2593425980ff08ea1c943ce8587117e5c642c5840f0f760384ad648bf8ea601d22c3c075096603fc23a87250e4202fc29b93ef080a47dc38087bb0d0e1d4c0e480e10eae22fc2c38ca508ca279245fcc9108ca275a2c3c537096601d445f8721017e19a438c81b5035e1c542c382dd2c6e0d44b5348bf95ca11944b54587928e35041f78d468ab312cc07f80750e4202fc3348719036a06bc38a853b0a6e15649f791f70e022b8464e8c870eae0e9461a45598a7612cc62240ff80ea1d5403a855908ea1c9405f85390a6e250c4a086a90ea6327c4a2846518be277c070893d01fe1eea2acc5390a7614dc3aa8c968a6b07cc2ac447580ea1d5423a80bf0cb216242c3857700ea1ca439287230a7214ec29b8c97117e251c25881c70382073c0a38a670f7610244d785390a6a14dc64584c919c24f546a049af8a7214dc033806f1866277c8ef96dc928f01d435480be917f14dc23a853918bd11d625980750e421c9405f8659117e101423a84f7038e1c8c29d853718b61aa425844b38eaa01d223ac075017e1c843928659117e101423a84b318fd22fe22589af0f7512ceabf8075017e1c043ad84750a36398c29d8ac318b911d603a80bf0cb21c94390872307fa26bc3dd84050d5212cc05f43fd88ea114203ac53700ea0ff45b1480b8b46185232ac32f2ae10ff632a84cf017e0ff4abf84b398f222fa1fec80b244207040778075017e14e429a8c8d0c4a12cc1fe480b80ea14e4267943113aa55fc4e1465580ea14e429d8c8500ea31ca2afc32b0f9112ae0be86d906a105de44887fb071d01d60bb80750a7614dc5b4417782ee55fc25580750a762942255c075017e55fc63c88bf264224cc1d394a50c5a370c29a80bf0d4612ac92b84b70a7631744058bfc89571b3428c873b094f07142ae43a586ce58da0bbc0750a7214ec53184c902ee4914a1889dd00de35049628ce082ef14e403a853b017e19a438c81b5035e1c54356817713ba3164995936915be326cb1b8367195105de03a85390a76119462c8c990c4a503a03ac0750386074c0708177074a02fc29c85350a6e250c4a089df0d2a119462f8c9f0c4a5ed439d86470b4617642c583bf1266108422543fd8d2a02fc258847d002a4e04312978718650e9e6778ce91be505de03a81c302ee0e96267922082ef05dc03a83a50d2a03840e981cf0a6a1cec1d383a3077e02fc29b89310da2168c32395ac874f12d4275844a874b05dc202844b077e0e8c03a81c9254a074c29a80bf2f6a03a407081cf03861c640da81af0e2a14dc34a92570e761b5460283a50962138421996b918650e961df83a3180a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c45c481d10e5e074c39481c5039610a4a8d82e325f21c346dc80cd0fad10a61b9802f1c9e0714394855b1b9a096c6cc833704160a3c397837f06fa396c174870b0dd20c745fc8c0f147e1d244ee43739c9e0714394855b1b9a096c6cc833705722e240e8872f06fe074c0e5953d1b720b8c72d870b0c9a20f42cf86e90f5a303c43787eb0cea14341b8425b84b600cc12a8d1286d710b41d9425b87060dfc6c08e1f04ae39642e68dcd0572166ca66923d1c9e1eac433825b2526396a12dc59b021a01c4a4b8d130b7234fa12cc64f1c59088e077828c821b088c72c825f021a35ac12c8dad006e16841118e591b9a096c1b9836b058248f43d387d1104a021419b8247170e4a842b68e411c3e0a7432c84df021211f212dc4291ad609646d68dcd0582088c72c810d0b4600dc2d083a9171207440e981c50396344c049825b1b320cdc5c3953d1c8236e432c82e30d0d10a66b582591b5a3734160810d006e16841118e5907522e240e881d3038a072c36e870506e6344c049825b247a36643d683370fd62e1ca9e83711c8236e40c0811b05c647921b9ce4f1ad609646d682c1021a00dc2d0872f039648f4be687af1c8234fc3ba94632a8e13e46c18d98821b35ac12c8dad006e168472d82c50c9a10a46e6883d0f5a21bc08686dd0cdd043612c8dad058a21f41118e59021a0dae12b8d98821b168401b883d0f5e20143de8e4f0f5a1fac3ba87a70fa2209412c8dad0c9a0b141118e59195a2e241b98085066e2b3c95792b125420a7417e82ff0ba2174c1338e1f021a0dac2128c331aed1ef62499438885335ac6898dcd0446396412d8d9904b236b432682c5006e168441e83370f4e1eb45c3882510de39049508e1f0bb610a4a548c3328c2393a12cc37f0702096415c93f51a7d0966a498e4104b25b6c72d425986fe1ef2111c37f0446396c12c8dad0f7b352469f42598f7a311412c88250f4e166401b8b81247909663de8c4504b236642cc8037170248f43d588670f7a028c1d4820b0126088c72d88271b9a0cdc3758b872542393c7208d4d1c3d2e063de80a30752082c04982231cb607440e981c503960af4add8db88f7b09646cc8d130f7a35ac6e68a37a8ea0b0441287a725f51ef61118e5b251234fa12cc7bd006a00dc68982591ad51ef66e6838306fe360470f82231cb6166469f82551a2616e41298d6a8b73021c2e682c125f64ccc3d387af242e1dd420080af09a60d84a318b871c81088e6e685b91ad600dc111848b1c82524c6d687bd0c9a19a42cc85e907322e240fe872f06fe1ca41c186e724861c243d387ab0fa2219ca1b8e1f1b0636642e78337159e1e941108b808b73088c2458e41292636b469f811b0926393c33485e91712074439781d30e5207140e587091b9a16e4689825928de066c6cc82df066e36e43ebc2f529d516e6111848b1c82373437394931b5a16642dc8e1f1b063664413920728e916e61118d3f091639046e680350dce1cbc2f487290cd21c24a498dad0f7a19342cc8399171207f40e881d3038a072c1c085cd010e50dc68a87d7249621ac21e82df0b5e16e43ba8db91c12565c05582f519be01bc51b47bd85863732111c59907320dfc1c182231b32360470f85cd0f7a344c48b87ff100e34fc3d88b8903fa30f46b5944f1b5a19343d285b51ca530f61bf838125f60ae41628c3c8f7b09646e68c7b1ad5088e3de82231c811ef63de8c431a251ef6a498dad0f7a0cdc6e64c439886311612e8d6a8447310c6b58c451b5a19340888223122e097468942238b9e16641cc8b8903fa1ffc41287a504ba344c04295b7044600d43ae4c45a89e34fa621c37f070221f415c82c51a7e30f69fa8dac9867122c2498e4109be393a611c7f9103a117c30c80d526da035422f87f90fee1e0443980f52f5a028c2f484369843150c9cd4c138cbe0ada5fec5770c2903e613b823481e703cc0d680f897bf0de409e879e97b3071c1a8482b8a9a1264415884c978f1d0c0b3850915552ede1ac932502ca50425b4c6d32cb52bfe25b928695df1b3c3db4ae18ae615fc3434adf8eae55c232ac7570ca92b5607597b728012b46294870e959f193419b829895870cc434086b6957f0cbc533c6970d71154626585508ee3186c3a297a908ce1dc2531c4e108ed193e2cd864e94af18b4a524a41824a34ea4eec15903c24f3a14dc111053527362ca820e9387176c20d49af94822f7c1908b98928f44ac89183d9224100260048cf89287081c1018262926b10ccbd1843a92670494a3182e890bb42647fa47d58b32164c2ce91da8f0b164c93f40a9806648f4a3880a88c9f00cc6ff45638b0a15ec30a4387840e5e5a17cc1ef2ee90a869f995d92bf9050634b8316821f0a84189410ba76e0672038cdc1070e0ae40858d5d17120dfc1c180711b26360412b82551bba37dc68285cd0b364beca62803326661ebc36e86e70eea37ec0578d2d03020d8417182dd29d624cc6d9407186fe01c419b8da3021e37ec6a48d2c821f042c03883371b4622246ae803307020dfca488de7070e0ae42cf883d0c961eb443787e11a5a0b546d9810f1c9a0c9a087c10b1aba01c419b8da311120e041bf94911bce00cc41e838705722e243d6886f0f4e2094325859f073e53140fe8e4d021e1e941108244821f0e0c1be823f15e101c61c380711b46) (ReplayFast.packedGroup 6 0xcbc1048205062a0c4c39183a286ab05f41aa46f78412081c96e46f58dee1c4c37a449f8e561c8c677835088870eec40b882f08861c6c24f4299844e15ac14c4e1189424cf26c6c4c11b19383635186a90e7538260cd8095269905a639881689bf71a4c2e2488da5ce223480e4077807e01da1efd1e71bf60f7c1f183d11e09381e1b28aca9bff0b14a334dfb87be3bcc1eb8ef687bf0f7c1f883eb22b937e6248848522f537de247848d090245fa650c5070a22143465043558412081c36c83549be737cc1b2836315b937ce5e28367152937ae5b18a7f16721ff45b34de99bd23b841f0912a9bd30f541e98eec9bcf4cec0ce4de3a69e5bc26efc06f263d377625a84d09b9b1d1c4ee4dc383c25eacac6478388ce1e0a6e0c3e121d136fe98b854a9b731d4c3584d958e92365224ec49d1d9d36d61ea83ed21f512761e78ed287431a3c24e401980320e820f8cd3b09a100863ab81f124c90066010801900f136ce3a596e48747070493243a187420e8caca47df8fbe1ea26d8c3ed213d36be0f580c3256536b634b83188a9b1d042a6440b8a72102a6d2d129091645126d1c4f31b3706fc390855c9b330784b78449d88da12726cad56d2d81364e22d8cde9b1b04fcac64d7783ce49726b9c29f05cd35b61b092e09ad703340d24d5f89023faa088c653022135761f791609a8f08ec1314d41a95e5e3a69fc1db02ce062a69ec6c10e861bc23f2c0870baa091a3ecc7e5278d07360e6873a8ce70c7469a429b8b3a193414d87d9110219ca69ac697062904460888337053a48149504d2d82e20d32690d63d079e0f948ce4d19858e33d2689c1fb0b361734a17923c95631684a4c420b84162ac2688c02f0b3633ec1084bd9853e0c54189872b17b13426280951e9a0f1d2cb714d058e561c22446c4b7111934060698cf983ce03d267bc1e708ce4c12679c45b260913de2689405096910a627b8428861f0c3c11b4cef837e4992674c1e7261533960f6839699c30cc43e44cdf8c324c2a664d14722a2121c8954cc7a396460424591d6997b4ef49b293948e2303ac3884cb7853e0502657c2cd206132b63308476991f323c5a6420b86ce082a558c20b156251f2655c511158d32a68869063058e450a653c32d2c59327e366847c993b32741668428993b3e4c1618f7e99375cccbb34c998e7613ac33a4c978e061bf439d4c95884a1eea648c4e902fd323e53d87fd16a132361ad944698ff1d2c63ec4d10d7131ee2df8695294931de22a8bd298eb0c941908b1698e7175c2ec873a98e3142c5a84c6d8ffa2562635c5a318d319643434c5ba03a3e341628fb898b31844300858a988b0c44b024c2f95b630bc64887fd1929310e34b8c3d8e961ae2608c4df0a5d2fde34185ac955f2fdc61e8aaf06ce304261ec3592db130ce0cd943a97f314740974bdd828e1fa25e5c65908f92e5e39887250d71104e0728412971b462cb95904d0b1e412a5c0c6790cfe162a55fc757157d2df6525835f14712b3e3a88d74954b3fd42478fee951f1d3c2918556946f02d46c246e1866e1b84123441388261eea48cc425291d2426382880a90c71894b4f481da96a0ec23fbc1dd0a06153a3f3c755099e50c23ebc6a12c511f1626f81248f6b1f14a3946c7849e1b5c1aa430586be0a4436387e706091c562f184e5083519d6bdb847c8b93169c34345b98cb2156e26f847c89ef0b141668fac88533f8c1608fc0814b03540ed83750a7a5bc4a8387f92cee1fdc43987f9103a1e043a381e52f5a186406a858f088203d42e680a50bee4824be5437386b24c921b5c32310f106ae28481aa85cb5b3c91f42598aea160c343410d9b9a043469f420b951e2ac4b648aa4821b0964086807104163c846b5425b819a068a105c37f04b20e049fa8dad021a01c4024820b0b4e096c7279519292e0edc72c8d131c3e166c01985b884b70434038820b25f2169c1bf825907024fd46d682c10e5e1ca40e281cb09fa156c172868704b619643758e4109ee3964a8d84211a26068c70f818709aa2a62172c10d00e2082c97c872f0e5250d212dc4fd0d0e2f145ea865909fe13dc5e8420b86fe09641c093f51b5a0b04086807100921cbc39481c50396396c1058e41023604cc12d8e4f0e16068c37480cd1765096e08680710416390408d8e5b0b3e0dfc12c838127ea36b432682c10e5e1ca41c1951928de39643848d130dce2e5c019883d146e24245c68b7d05261e9c3d885c91b31082e72d837f04b20e049fa8dad0582043403881d10e5e1ca439a838306fa11ac25882e51c9e546472c87090dce2e5c5d28bc517960d64236820b153e2f446c0942284b30ae412d8dad2926390412c8e4f1b9a34fca2782dd1ad6396c172cdcb0b3e52dc44042599b9a096c6d6810d00e2096469f94b10aee0daa12cc10d00e2344c12c8e592a3234fa12cc2591cb6096c6d682b9021a01c437385971a7e0124a2794b11ad615dc1db970d1c3d096612d8dad05720434038837f0702525c2d3865b29d2344c15b8d6b002a218c1db8e5904b2387a12dc7290e6a096c6b58d3f05ca1c5212dc2b904b60dcc69f820b9b9a366419b820b021a01c41d08b890e5e0dfc39495191cb2098c916922f0b36173ca4b85730af61ed472d8e530c9a1b9c2da891917b90dce69f8373085200cc68944299b9a096c6cc8337021a)) (q (ReplayFast.packedGroup 6 0x166c9254341a63a1fc43f18387044201cc1a086c50b6e19ce30988ea8b6f0824101902b00e61b740fc90bb0b36228492542ff871614dc143828911f222a43a2846705fd0bf61c3826704d214dc1bd833b05220bf43a481ad071f0a24473438b83d2079c0ee88c7050e229a0d6c7490e8a0636494816b9b3e241a0afc71302be249c46a8931041208143eb893f0a76076c103807325ba244c0b283870406184c13180a3018a22cc069816b0ff219cc1c5416b80e60e1c1bd8209040a1e6c0de818d026e1bba0afc7130412081c03992dd040606b40af838f0b02184c13180a3018a4c743fc87810b6e2314453816b277a234c95288ca8b6f057c104820700e64b740b28167115a24449de92a5121d1606104820700e64b74486816511910e3e4858165118d06b63898387071e034c0d688af051616da0d6c387071e034c38981ad114e0a2c37641ad871e4c743fc879b0fe21d240d68537031208142bd838704ce0824839826b040e01cc96e837b04ca009c2c08017121a0cf442d86892cd20cb40958f948313080c03982070c26098c0518188871f1c4c104820700e64b74101838f118a242c3a4890d0c26098c0518e4715561d343fb438f8e260e3a3fbc07309fa1c343b4c6cd119d0e3e039876905160e3c475476991ce1d24b4c88c30a6e01cc1c3837b04ca08241018205040e0a3498e86090ff2098c0de80a3026e5bf4377c31b09fa4ea22bdc57b051215ec0398387118623dc47c82870c361d14454846725321f34937885310e24a543fb863f09fa23d42f486cd0f6d16161ae89048af715ec49385850b6f16dc48d458580e60e1c10182070e9a0a2c30488af04c6028c65e8f29123915ee2bd8209040e01cc96e8387040616141ac88d50dde1d3414586091272098c0518cbd1e52232a377c57b0b0a0d64376c5b7119116162bd88f703d24c743fc879b0b0a23ac2dbc38f00e51616103820300e6182413180a3118605940c4457b8412081c03992dd122615ec1c38265051a0824103807325ba0e1c45682030e9a182413180a3197a3ca4487457b8412081c03992dd051624341c7c6131c8d0d56284940286870d042db834284b701d46e44073871e0d54039838703f223ac2c288e711fa239441c87430516391c36188f90bd2186c12d934103b64d2c3b487f10fe65b7c03a87e3289221fc2d886ef0b221bb212dc8fd00e6239c2bd88f704b607a49bf47698a123232376c39d0d864f1c9c286ef0c9a17543b494a28b0b23ac1aa8073070e0994146894300e6236447388fd11ca23c4461438f9c860e3c376857b83e6007c101857b0b0a081c00b828b1186030413186151c4201e408346ed80e60e1c132828d1186250c475438f86aa0e3c376883991fa0d6c47246f3898e54d2376c07311b20e1c10482030af61614103892b1216249c361835f0e8224b448086f304c617a4481828b0c2a24a430d89211c2a24949a48839107620d43c58873111618fc376845b0cd224741749573063a019c45c84c702b138560b9851f017d240e1c382651c820a321c7c38f120524b61c3826509fa1404492891b02e6250c725490380e6239a379c0cd12350e3e47e80731c861d0c1c787f310fe1bcc12dc38704ca230c47b825b11d607ac4a1828c871f0e3c98e96f48de71d0c721835500e6393437986f10406081c2f482631c92230c10182070bd2098c334838704ca0334060828d0c6a240c82090911c2a08fca5d49038cd20824101819b05de240c336892c9c9339244624e4d80e60e1c13286c10d8624444628173121a250c28f8e4ba87e0a32724c0cd1219390e47e83551c85391e1c382650406081ca7082629c8701cc0c088d911ca01cc47888e69c83182c48d48f1991a14444784c8da6821fcc43f874302ca080c1038c8d0b122aaa716ce1f08310d561aa88fc91bf4a8441292fe86ab0824103834d02e201cc46f8354978f00d4a3d46538ca653745c348df91ce0d9c461435580e60824103834d02e20d3c35e83550406239c47a88c303b614245e3858926fd01ce14380728ef703342b1c1ed276501ce144807311ee0e1c1018207115223e447e81e70c36119c2b188e50ef6230c0f6825b28161624982425b89fa140447a88eb02e6096a3bdc6c30406081c1b0850f02ca4a5c93585898bd255122b1c46711420e1c10481f9040e34b43bf9337118501ce039828911f222a42c4875b0406081c2b18e2d11861dec13187c108565c3a3bdc1d9070e034c051846501ea1dec3ca87c109fa145c0c6816711e9158e2b180cd11d516de11f85b68ac7080c10382632656158a2c4cd9f11be08240138203002e1622716c2030af6161410386152d62098a482c9051b3f5ebc10482030662367c1734cf3865a08241028d3485ff0de41048205040e42cc847907906760bf619e82fd05fe47724a0c50d124124ee46a8359122524e645788ad06b2229a46dc1e919e5233e467894111b62352467c93911a613fc46749398a06143449c48db8a0e24ea1c3c8db05060e1a6f1c1e50e8e378a712c1e52de13886292911c870f0e1c46d4e1f8a2e10721c3c3872c1a15ec00b920f00e6565270ec7550ab916262c48131193901ce00f801700e50e1e0758631070d250e066860b12853856104820319df455482082c5216d20be06693708b1316242bd86868e37184c06689428e27) (q (ReplayFast.packedGroup 6 0x98a393c7270e6624de25b86b89263117459b492d945e12e4515492b8c2614ba2a2c3e90a8924a61fa8cea924f086c0088234825700ec0954653866e194a48ec3f307b224746714545aa9e150c2a28ded1bb60fd4a7e8cca924b140454149218066519a335d7cb001619aa48ece131c1523de0f088f69237275428589e0922b0c8c5f149139226317c632850518a5244e489850b09fe3182281c50318ca317c2848ac68a07140c56585011589244e62b850118a1140e281850f18c12446488850d2dfd244656284ff1581243e23e86590d921c2a486c3b1075e00442b983c8921718c42a2838315a9241e33685110de1127e28c930c874753e44f8835b13e50cae195849f2cf60c5c39083a2920b1d5c1d18140920713142648a5290831914420490180724f4a47fc6830cf6162a47ed5d927e512be08c82dd026112b6a7d82b6828f12b40a384ae91f31dbca3d46b58d2a1ad247bc13f2a950d560b3835491eb40648f18fee8c831d1432048f181a61a62465c509119523ae291843691cf1d6c99548e580c256ba227c0e12ea6113c52b844c91c71d1499348d982fa1b64b2e48d781d200a20adc1b702b502ee05d95be91ab22cc1278d590b15234e06380b50f09233e32c95ff2575232e0b392f329b257ba464d5d924365efa34cc46703ce4a02256c4ad27e61a6415948c78d9a1c22462c7310e4a1aca461c1fb1a4523060249454917f16ecbcf44dd8f6656743ae826509b9006600c8b809173006462c48b380325af2458c01918091b4600c86d082f700640bd410b8032042a457c019276d22b600c96ae9157006497648a980325ec2453c0191b75229600c936091470064be248a180324d620aec01902b9227e00c93ba91330064ac040db8032036a449c019285518ae00c862a911700649ea485b80324d5a41dc01925b520e600c928e9033006444947f7803249d23e5c01924d11f1e00c921e8f7b00648fc4785803247ea014c0190051162e00c858a8deb0d9caf793790de9055e26381568f071984270847e804f19346ff4017804e005c0984769a47a1d8ea388d868e3f1d349e6471b880a0622389d5a31d511bbe336850b0de11bb60f0975a80e701cc21a41cd8396073211ec1dd0479088e26382228d8b123c6fc420b870a082a346c0e1192915460f185508ab307a42ac468b865a32da344c66114c519ce2ce87bc8c7b16843c2461d8eae37622dbc1e9117d033e04a80ce821f05140874585899e22622c0c4210c7915ee34897a688271d24620438f8c52104a1c5c119126d0dce03a8d38868301d46f2433f80ea335a19ec0751c6d0cee03a8e32860301d46b242ff80ea343217ec0751c750a5603a8e1a852701d4715429180ea38fa135c0751c0509a603a8e2e81c70064132838701c5099e30f8818847f077496f423d8e824a32111c1d72cb108860eb96cc83f30da4b3341adab7256820c6c1ff0f8d01ce21d851f0839001647580050e3601ca0c4c0e10f75009629080be800b230c01288a905160a1c0028209040e01cc96e818911ca239c47c81db06e61fe43cd81650e9e4c3427e818a83130a1c0398209040e4b74472835911cd009603980ef004a19cc002807303ea080c1038263278a5ac2012c0ef004a01cc002874f0406081c30482632d62148c386872d0c8d05ae3a7938a82bf01d46cb40d780ea36aa002c209040e01cc96e800502be035c489858511a9035e0af8287000a0824103807325ba035c0c484670359035e0af80d7000a0824103807325ba245446b835d02d506260af8287000a0824103807325ba0e1c101818904c6028c0c6940b035b22b4453835d1b3e22aa0c6c15f050e080c10382632d6201cc27e87692d7d06263a283870c360e2c0af8385000a01cc2f48613260a062446481870f05057e0af8005118e0824103807325ba249c06b8929070e080c0c682630146246c06289391282502a0c6c6131235057e0028209040e01cc96e820302be098c30988c906b224320afc209040e01cc96e80051276035c1c380a311860d641b1891511fe057c49c8261281613f4bbd415f8412081c03992dd018a243206bc0050412081c03992dd071e230c1ac88e4804b0e1c1328222800b057c4718209040e01cc96e88e511ee0e2c29b857b00e61b741c3837b0412080c0fc8205047e0884839902906760a5414880250c36187413580d7263a1fe40de813d1182182483e859b0bee492c436800528b1035e0c68205040640a403986dd03f20a2430488a30b6e41f2012c209040a088483982910af60cf419d8387047e23dc1c5853706f6035c012826f0f9a08f40de81ad027a0a2445c423d8f9a1f2c0de83010e3d0096039838701a60094309818992360a1c4584025840a0e1c2bd80d9040640a403986dd004a081c131907d0b3617dc432886d242e1ec46bf8cf5247a41dc83a802f019e040475640d784120814110907305260a542bd833d06760e1c11e823f11ee14dc1bd8749263a099c3fc87f101a6035c3cd885b0d1a09a483e8205040640a42cd88f7071601cc36e81f92496227c0c488a484d30814101902900e607e430982611e9600cc452876284cf4c74938826e844315ec1c3823f11ee0e2c29b80730dba0dec104820303f209a4133822105fa40ac17f88e70e924c743f883410b02059419f8613113e216c85d868b0b6f) (ReplayFast.packedGroup 6 0xbbc7cf82b6985330a46168a0d186234246154a618186067e99d819e94bf54d49088bea94bb297452f850114c148469089535027a297a90fcc5911fd48765098b3f06462c82908d5350dda297a8dccc53182a2d24a9a515f928604b2728c9d51ca1317e286850b151124464888c5f18a6141c5634dbb969a357653d850d168d34866dd8d5d1a42457c1ec91829abb46e41eb8d5ca41b0f8c1f48e34a4130f8c91c469d8d3a1712903c13f0dd948162d2948c991f323c59a52038a5e24d28fdc37f03a947e600280190e11477e3a686470e5a5cb28eec72923b71ce432351d7ae2a46768ce83f307ce43ca8cfc7232781467676683e51db546564a19650a323465c8ba83d323893a8e1f98ea2a0930f641ed8ea89e1b57e4824919f07e63c32824c3d907b63caa822d04907ae0f8c822518bab96411a8c0c005005145fe1c0858b1fea197cb34517b975e54d45cc5163966a2d345a2925915e545865a696e91669392629f8e4903a9451e29688c70a6502c64f48a79150a02c453e49fd874627f28a2c74d0e1144ce560865f05dd44966298887182944367c482cb201d434e7fa8316a17701bc4ac50b78876145ca8a50b39fea0c6a829cb2f0d862dda824d049079e414a84fc8a90d6108e697786b30d2e08e236cc6d92bb5415662c86da835b06b4b08961b20a942764ba832112953e3600d8f8ca13348fc99e5091958a4ae2204c4090f7532de3ab8cb6a0fb14fc1e54d239a4608c20cfc1eb033d3dae7fa873a9ec30cb447f86b29cef3d8473b83ed1ed541de29f83c6a0eb05a45cb88ff066541ce34b832d1b6541363a58a82a097143ca8f503192960c8c4ba502b86462c927b0cf611ece0f8473a4147834e051a2ecc5d90da6162a610cc210d3a162a61ad7bd09a125064a08a0d1852130461649419282131c25e8c34987713fc2858c3a9237246c27f850113b540a600c88c4a0471b44b394f4189be545279ccf351e82122c79c4c118a66304421a5017917e0f22809ced322120f8487b4ff58d3e1a6c2c54feb8bc61cea7ebd6570aa13f060be81d49f2b1a94355873a9ed33da47b183d31ee906a642e81a907da56627c6c023029d3df635386af0e753dee00287cb1cbd3d2e1f290dc9e9301c4780ccc507da37424a3c9472ebe44fc1e9912e9d771e144e84eb7a13a42a275ad5f322c63c041e98f0c9b633ad475d8db11d6d3aee1e983d51d753b8e7a48eed1dc63b927a4cf4922660f6c89f4f499de63b8e1ec83f31dc53d1e8728ecb07e64382727c8a90d6537a66f48e4f22413bce1f0912e9cf73dec73d8f649dc31eecbdf95949d5b5cdc7a949a993520c8c4de4ea19cbe1cac6d94e678d9e397a731c6970d650c3e2e0830e9cbf1a0472dc74b0e1139660e481c30341395639587210d65394eb038e531d420fcc8254e5387ca0f9c7544e51829e0752727d13307da3b8a156c2ad0b15393689684892249392e45488389c9312a41e34e47a9ee1adc2d188a89c8704640144e41820603ec0ea4e3f80a65872634c5a718d138ee71d8f490b1e3d1a71dc5950b363df271bd2ab1b0d38ce3688de49c631e1425a447f803a11fa70dc4611c3538be36884f29c5704740a74e21a95608325c2c61b0c322e1270dc45517d1384e37586e923913836a388e0a8ee71fac3b94d538066354c705c0331ac106462e681909c07261425f89809bff0d141314df9859a3f5a6fac65f056531de22b845519492b4e22b8ad297772eec22b8c769bdb0b3416090d297772eec2308bb889e313c46f2c5e3083913be27781cc9bb71bac2fa48598da213e2407c34b04a119ae04385428ae3165c2e6839d09aa192c42c8571101e1d94335417982f205d40144dd9ad0211642318b589b93027420d4dbba32a58f26d5c4cb08c636526cfc0db020d365ea7d8124885310a47c14d659a625e1a5adcb5b08c2115c4c28d3116b12d6e5ba898708aa34c45ad4d59898e0c943a483632a390cae14f832a8bbb4b2c2ee84349a73038c13f4d2380be016c0ea4d0d839249dc8f5862908a133ae08281d499c757f423d4cd9804604c266bc19303a9298e01d8a629997332c66b901709263faa66bc48709123fd2665d013204532f604d81d4996f1a5cb124c9983da3e7a13ec27d2d25325e2cd820e91cb2d5c2808b5c8a7f14fc4724c8d8a7e4f4a480c53f120122fe29f88be908314fc4204c738a7e3832630c53f2f71316629f8c72988b14fc64c46758a7e19d2620c53f192d304e29f8c44980b14fc9e44be38a7e304a07fc53f01fd2f2629f93ca970314fcb7c4ad58a7e5642048c53f01212b1629f97b6958314fcbda4aab8a7e5e82541c53f2f85298e29f922494af14fcad346bb8a7e1aea523c53f2405197e29f865e948b14fca0d411f8a7e047a445c53f111528ae29f939693ab14fc90649c18a7e4afa41cc53f10711f1e29f87c6928714fc90e473b8a7e1cea0eac53f03a9250652384b9148924feab1893b16c613045af493b898e5d1249cc00b000602aa494c755099e561a32ec57f0cba4d1c18d453f8a7e24a41f28cea9253543c7188ceb07d214fa48ec4c7179114fea87853f2a051c9ea418df48a8b0a2c4e04543a5f600cca41453f8a7e1ab42a2453f923a14fc2a1872709a237b22a2c91d1bda1514675491da8a2543c4948ceb123a38c2494c92919d60fbc66c473384e2)))) (q (q (ReplayFast.packedGroup 6 0x59b432f554d863a36b472b554b8f3a46e222dd21d2bce116ca075549a9260942aa2c69706360cb4b69931aaa7b1cd439486b0aa3f2ce4a5b8d9516c5547615a966d15a90c3e18793472eae4a7c39d535b823a4d6aa8dc6d10e75543e2ba825094cf1d5453344bb899212ec507550d86661d54a83c6970d61316e61696011419280e501831f140d312e5808c4b161d217642e8c5aaa0708ac6fd54f99606365458754f7ab6a160c2ad44ef89de4b7a8fdc121023a47ec15854e58bbe106aa6ec74b0d65533628b94f4a9974d1c2b9857f13821bec343528d8ea24a327f5c6872cda2b022efc5df1fd548b69168c5a938f25cc5888467161d27164e389c4a98b2d942308b62a9832d3c2308b4ca96f2d8c5b2846712fd52d66f295b315051156b568a5b08aa29aaa59cbc32a6a2e6a2f1c5df0bc63df2a58c4df08f149ce2e78e3698972c4c11e8a72938f49cc4e3845d18952e9e5d38bb108b62eba97ac1eb1f3d0f3e7f883cf1ff140be16182cd205d31560ac81e325e9314e6298c150f423152a57d4fd294a18b40c4425984b2202a2bdc57b0c564ab2a55c0051071247625e891ca953113422594150386073cb5454998d9e09425a4cb491699524e2f285e11f2952361c0869718b151f65d8899508ce2eba6ebc5731bad51c63078e4ea51f00dc947546f8e96393aa32c74b0e15518622885f89ed70e047b5544f8af622caa23c60f255951163a5909e8dab5a1420c84170daa3e52a20cb832d8950d65c18c40a05740ac5a14345868a532415b542f8d2e224a2eec57d0aea160c2ee4a4f96522cd41ad8b509207240c52784cb18a550b663b8c80a60f12946084f2f806a3cba947c0331e69318e5c185c51ef531265c185c5107127164e28c4908be318a058d327251e02c45039307168550ae61292e515a550969758e5e9c673df46fd8d311c65508639587210d61506e80084ab1b013046608843a9e8310d47a0843aa823387c21d51cd890e4732a07ca0b16360c8c59b540386b62cbaa00ca0506b6285a947d5c916422ddc9478a12a7e32bcc59a8b4f14120dac58c53ef83d606940ce81cb188241529f6cb2d16720d6c5b353e796722d9c1b38a7e95cb16549194ad3a84a2b4c57252ad8e964ab256ecaa715ba0d6c55a53e5838a067290fc6ab243d4f565438b7916ea08f459853d391321142275c72b0e5a1712270c4eb09c210ca564c29f21a51ff65648c1b18c61ff463353cf8a2e154c94f89c0a79b592445c53cba452049447e4bfd8b062ff29e4c1c10339241e1b489068ddf1d04377415783c6055a64fc6c9193d0dae0f0836a821700140854ebbac1a3aea32ec6650cb94f1e2cd8826a783196c2564e2d8bce38b2874c0472a991b4e36990e8a7770114af2489b83ba226a9dbc65b2ad5127e3a7849e920b0cbc4824e09884e3822912c66324494ece26f841f0aea106c011857708f9270610e89c0a73714ec9f84d4183b23502205c1d70815029622f80a486d7186c1b5408b83fe022a9ccc1e12a95236e30c88da98270e0460953978d42578a44fc209113d224eaf68892a71748fc115964a9fa30b347e842ad82ea0ab2552caa51fd9387e70f84349c5b027c716510da21a3f228c5d18b20b54e161ec83e51fc94d96ae69210a6c74d8c9b2836506ce2a6a819c2cd058640ca9bfcb3f26f72c3c1928a12a6f30c5caf687bca1a7434c1028312a6db006c11a536597420da455c536395ce30fc1b18bd4a6c330c41b48ab494871994aff8896914b57b44524a1bab92152c427884b0f16205ca108a1b2732290a7a5cf4b21c9245648a8a52855b00141568352a6b704840ea50f78f0a4b7c25a50e9854e0d3a72bce571419293e4818a4e87a343a487583d121ed4d664f48a73064a29e206dc00501b54d5e3a986b2a6972c141b28b5096672ccc9a5502ba056285a9a7d21d264d2ab6556934f17420d745fa534fab0a0d8c5ca4aad957256145564b33aed60d9c1ac8b32a6972a24bb98a78a6930a941a65251a4a20d3a1c6c1e106ca0e32999cba1145e2f545ca81e106b60e32993cb7714262d8c59f885f15092b1e6328ac710be314a1c6c74307194c96ad48fdaa62f1d0ca868874a62b1c3c463852ca60b2ddc5428367167d4bfe5878b7706d22a12156c24f055a0d42979cdf3173544c68988eeaa59736045b492caa5db1e142584acb8a8e2b2a973c20b2ed54b863c284a100c944c68a883e122614b7e08f867495971e74285850d15954b6ebb88c38a59f3c648b883ed237d4afe34a8c3c9843308439d423d86c208f27c3d603055d21767c383d110b94ab6454909f0df21cea955c6e71e3d4a9681f887d224d41560b99054a52f1384295528f827a4d8a946c6cd0e751e263a687890c0e1cb43865285824e04a40145055839607340b89054a5030d2456a527f83d6030c0835277a87e030c99d4ee99dd2452c1f9913aa4eb00cc3934e178076385a874c3e307ae43a2938c6210c4623fc462526b843a08cc4e0cb891381344e45f907c873b0e7468952698c8e3ca4ad9525989ca14aa47ec8fd0fad494615382ab066549261f08ea4a48b07cc08348af800a068c0d2803b115d48e6a168a7ea45f071c05087bca45b11ec446521f8d4a487a912c34902420ada6fac35302ea37d41a740098012024a908c3810f7a00a40ea81210635342663d86b29857) (q (ReplayFast.packedGroup 6 0x5d0cae895b100e6101444c80b1099e595472894b102fe37fc33340b189a214bc44182ee80e701ec080843b09fa5b5c1fc84b705060a2cae880671c3e304403984d1096a5a2409b8267143602c4a15932684cf099cbb6420b9242016403c803b04161a943558c590d5a56c42d1904f08d2095c03d8101093e0ccc3438c6b0afe48a4a52449f85161a943558c590d5a168c827880b094a03bc18e867b05ae487cbb193ef16fa127c1df893f214a406c1f28fec893f422c24f4b7d8d1a44fc89183e92149127e9f6849f14db1314b53492184161ab42d183b51a411a36a7783e31ebd19961f183ef1fe1127e8528267893e3092105c07b04ce31ec105957500b201e401d825705060404ba195d10cca1a34199828b1bae565ca52816903124e5ca7d89c28d1b129463d832d05de1a34490874b25d61c2a490c28b1bae565c0b481891386558ca47468da86a5dc2332c07b04161294133805900f200ec14195d918f611a412b810502020a2c077831d0c26508433283330d1a22bc490893f272e23f49148353055657fa490d0a529de4d8c2308aaf185e597c1a982ab2bfe2232346c613084a28f49cb94ae8ccb01ec0b48613094a016403c803b08d2095c082810101de5d0c15c832d05de1994457868d14da0adca488649111a4fb47ef83e907de2482536c07b01de040412b846900b201e401d8613020a22bc34695d12b6253ec369920311720efc49f468da14a406ca7783e51eca56645528a7e8ccb184c3468a3d1af6565a105c26700f65744357820b00b24c3426794af0796109438a88be8417199419984b704ce016403c803b00f60a0caec846904ae17a408280fd02020a2cba195b1063a13440a687d70942075453686172eb216ec5be820b0c2622ccb328b8329823f625c1cb7d09fa2c145c195352e024c0c60d4b8397fe0d5c60c4b7d999610cc6294a6d8d5e4a047be420b84ae01ec08084fd2ee228f41058a439fbe3f641f28fd2841717a403d828b00ce082c5218b7d14d2104c62a4a6997ea0d7c61f4a4386ae0d94a9a8c0e84172c0c10595351c2a2f345ea86c1266528f697a94fb0a5d19961338c7b0d5e316403d810501fa5d0c1968665261a133ca578e51084a55da332c26700b201e401d82ef065a0ae435784b700f611a408280fd05160c7426884a9094207549129017117e3df422286171706199439bd4771996314a332c2570bd201ec080828b01de56c418e8433117213f492885af1fbe3f641f28f551f0916be2568b3f1682118498144adaa6a2cbc1ad8b7684cf5d74133449f95a60d9c63b8c830f423202133cd21095a0cb403d8283020a03f4080828b2ba2019c35784ef0b5e2f2433286dd26d2127c4e1969b128e567c0d682cd0b3e56441338d7c8ccb01ec08080fd050612b435785af065a04149868bc90cca13bc12b873729f6232e59989468e6f01ec141828b00ce14c4212969b128e567c0d682cd25e6099e5838b1115d628045818b0b08ae078413346e388da232a332d30d291a0a2cadf92f526124cac9b8956b0c2a5a1c94e8a828b5f01ec07e8105050612b419686af09a213be34b814d1a76075452184ef2eae0c6a256cd2100f60a0ca26833304ae041407e81012e865744ad886af0d4e31642d784cf0cca31242bb860f095a385c44592b702e6415439b95e0895b0a2c18e82ef2ee24b6c25689c3024a5a6c6658c9c8ccb16bc26784b7066601ec141944d04ae0414080828b2e865744ad8831d00ce184c3328e17111638540b889472b3e4fb403386e3167e104c61d8c55140d1b8e37184132a6a13fc4ee850b14d11b8e3718a6d1b9a3292371c35b0dc6277451e46658c22184c26786a70d5e12dc145831d05de220c84a84331c6645343698665096a332c09b8c2f128e316c3d096a6a29b22642568934a12b0a2c212852f2d36553c2564883ab7e4bd40e39491096916be35786a718b20ccc12b807b0506041407e97432ba23944268930d0b5e453417781951c2d16be03d930d020a03f4ba18e510572095c08095d12b621844b2a94cd084a385c0bf83350da6162c2d7959f035a167cac887a90ec206b4acf859f2eda0f3c1f283d90b8e456c84a8457110531261458c490c29453614592251efa51042bb9687095a270c2264c1180e6304285bd0b70869452e8a6914b0c7644ea633cc0118360d6c6334ac7859a403a529cac714a55276a4e8adca89f2ffc1ad8c64a88f191c79496849f173e2c7c254258aa6546c2984db9800a36e4a3686910d262282490cf6322ee2484823415d8c1205743234c8d99962d1a616c32d2849299625c84c714c9305e01d8199032a323252fc72d04fd286e52f8c17143630b262ec48f201d305eb9295d694a331745288c17234b1d0c4ee4a8b8c3618645454111a35e429c8d28111219549eea81883890c7218c3234ab395662e6454983671765495e36d8f94a24b552c48888f4993b1e7464e504fa89e16ec956502da09e0b0c816508b9a16495c9014e078bfe511a64ed731224910a664e84289567381c60e83691565381e1b18e06992741540ce4c89992649ec6444f55a11652247aa559d9e6a56660c38feeab234a3c91e558da53e22faac2c6ff0df23daaac0d00124353216644850119094f260e393c8aafb579c22b940eaadb1d549dd855caad7113469886292aed558e2bb84acaa9f) (ReplayFast.packedGroup 6 0x2ee039954100e60ef403d8283020a03f401e820301760cccbe395d12e861ef4aa28a450255099e6f99361173504aeba1812b2eda4e141e740bb8d4e01cc1de807b0506041407e828b04be0cb416f8219289a318cab089d50176099c22697172ed9099e3578073077a12dc18e85e31a1a55dc13340bb80f60414039956113aa5d0cae8825f05060cb4a2686a7077a086463182df05a61abc25b825d04a6080c18e8435087638cc27e84e70e5a0d3c0bf96552eda0a2c4a384ad0175074604390a080e701cc0e8872907761ab4086807b286211d423497a5127d11d69068070877701cc1c083330e5e11d403d810109d2098c72f953d00e60e04199837f07060c7427784b70e72360c0c4828b05720dfc1c1806700e22cd427695d12e86319c12887470f4215f42c1944f2b2e133cacf81ad257221f42458a5113ba38141dd8a4c89d311d403d8257240a040414580ef00e60e0419982b900e217a46f884e907ca345c6b88d9d006a1da2274c38107064fc223ac07306fe1ce41c18475020213a41318d832dae13be01f95d12a1e483a274c07307061ce423a86110c2654f4039831d076a12dc080837f0e5201c427684e92caa2cca274c07109da17a41bf81c5039613a421281a3166513a61458739031210cc27e84e889db371c1f28dd089d30dfc1c184ad0b5e2e145a0447588ea0a32105c6970415136e34094211cbd13068f18d5f11e9127e3558ac124ad0d2e7f69011090e40621a2ca5d0982321214dc14d1a76075423e84e309da10ca105c62b24f505f621d843509ca3792041d49d15ba53c4618407380f6041407e81012e865744ad8820b00e61a94041817d00760b8ca999365066505f603994512e8601ec08080fd020a082c03980830d5a129435586a5050657440be833305365524131430fab1a0f2a14dc07b050623f408092f509560a6c21d8b491222406214dd4cb0636071c95d852e82fb5d0c03d810101fa0414105807301061ab425282832ba256c418e86810cf6098c11d94932a9223fc97a84ab0a5e11f421d9125127a458a041c2d7276e544c1848dff03a901ce105807b0506041407e81012e865744ad8807306661a5c041803b14c654cc3de8a4526ca0ad4a64826281772cfc2308b408107082c03d828302025744041874b04c61c242f29498810701cc199807b0506041407e80bb010648a40a693970cba57fc0ea408380f602ec252820b00e60ccc34b817d01060c7414d8b492a9648b4582429b80f602ec252820b00e60ccc34b817d0106040496d40bb841601cc199869702fa020c03d8283020a03f4145831d096e1abcae780bb029a133c27781d509421cda05dc33300f60a0c08280fd02025d0cae895b109a24c3405d8531053614c413184ab2d2609442be942485370c247e0829a817701ec986833305060404ba195d125ea146c14d95cd00f20c3c18d81c701750a6ebb08ad482fb01ec08280fd02025d0cae895b1007e0ed4014953126ca15dc4ea8dff0569020e03983330d2e082c03d8283020a03f408096d702fa020caba84a5087613f418e93070a5e48a444684e7080a0754a7e80b106122172041c07b04165b5c080843b00e60ccc34b8283020a03f4ae895b10d5e573c041851d26d252d4268893d029a13bc41c94a7199d020e03d810101fa0414141820b00e60ccc0be96d70876020c0a684cf03aa139c297408380f6082cb6b85e32b9e1abc25b8101050601cc199817d087613f434b97432ba20c7426894b10a2e387c1fc82f300f60a0c07e810101de56c403382631b020d1402c83cb00f222fc01586bd068e10a40418a95178a28a45cd8bbf06ce481a041c29b093e3ce41a580830e4e3e2a14dd0271f7a3fc414d9014893f0564500434b8f0e1e2c41a87f509b62a645cf95ef17a10d1669893d30e5a590a0bed6d725ea360413140b1978652cc2658a2880e701cc196820b2e860d1470b817d04160cb403983451c2e01ec252828b063a02c448187fd200e5c042308a52816301ec03984a504160cb41a28e1702025744ad8831d01621a541a5846908765b5c983852f2eb2139444687e90e7604dc39e84e90cca127a274c06716c64dbc506449f911a37aa1a5c6952416591401f93068163385c03d8283020a03f408097432ba239440588262868b01ec141810502025d0cae895b104c60d1401d888b032a00a40b880591b0210dc9e88d20868b0674058c34505dd01ce1059743016201cc0becc2d05dd02c635386af00f60a0c08280fd02025d0cae895b10076222c9ed8e1704c606540b88173261a5a4c87b84d080e701cc357832d041601ec141810502025d0cae880b10d5e12dc18e817d04cf01ec9868c8e82fb01ec141820b020a03f408097432ba214cc29884cf1ca213a40be97611ef902c697a9761016101ce357832d041601ec08280fd02025d0c039805908d24f6cb6b843b2eb23df427280b10a5e133c1e58e51253e0d2c13140b1a26630aa039c6a7041601ec141810501fa040414597432ba256c4039803f076a00a42b985750aee01544ea82670c6602c47be8e1709e2065421b4267889a101420f847d29ea3772058c32d0c663df491282ee80e71a9c357807b05060cb4a26820b020a03f408097432ba256c418e8bf72dae10ec2f18e3300e6594c0ca888a80e71cb403d810108765b5c5fb810501fa))) (q (ReplayFast.packedGroup 6 0x4c2c5a046d39642284c5ba8b3f027a370a11ec6010c22368425b816d000a095c12f85e9063a4c9c2098c5f2a6a281c5a18a7915ce08f40fc92f720963fd45938b03026e2cec369829f11b2585c18d88b9258e170c69d4ae7940e29e4b318b1695c75a9ca7d8ca115ce1414571493b865a24ea6eecf4323e637727a1d11d04fe37b66f6828c988b10cc6228ddc9d571b3c6304da19b422d1a6f6d33b017d36860b684b700e60c743098da10506547a6f5cb631b2a2ce26d0c28d096e0c7493b8dea82db0cc40b64c07891245b249dc2d51b2e332a487c345060a158e03e8cca868b40a40924305834a4acca97416d85020e54143816d1612301c2f486b10d2a280449d8ce882db0cbc1a283950726095c12f8261060a3aac214807d034605cc0b789c31d5610a403e81a302da04c40158173030233bc18e8da1121e37b2182c32f072a095c12f8261063a3d0c1be86b1284205a4348869528ca37d41588fed085233bc182856300f93d0e5068281050e17a425b8f42868b18043088395180e001484f430599120d141824c0785020a1c1c9807304ae097c1308c06a05b0044b945029a9f6225a7a1d4b716c62bdc5b296230cb9301e2f48c0699df40a46774ded9e8637b48164f4399923d0c81987750f5e48c4832903a980f0cbc25b8c0719d3271c5888b0f12e62bac30d8ce89d57365c665807d25664fd2603cc0700fa4acc9fa8eab09a25654b878e53094240a46f6c2c11bda0b3424390c2a05b40b4832c493090e4192755d70f296e40ba74dceab05863a6a603c429190e365c603508d8d5a4a1a845c0e314bd41a6158966d18c141561be84751932413ea7d8530a07f4c0405d5033a8f602bc043908ca06300d47a2502fa05e5a92814d03320d60b0486c4fed9fda32be81482c3195d40a686b82c120d13fb68a790b5058a40fa039c25f260201ca610c72b0e621cd46104dc98bb637227e0d1fb05652f4ea0a91f313b92ee64e78b09200e13145dc8ba1133e378c5e94f6793ba47cc3884f65891245e26cbcd972921322e45f858a990f3d947ec4c07999652da5f5c5a30d4a096462c904e860b2fac6438c07060a322a7b2cac71f113d7e9fd94229eab0aec1638d549e4f2c04539835916053bee77d8b029e1f2c045818b13161e0d6cb744efbadd22c3a73dd027202a122c7f84e759e1e5bbc8b283e1231938ce36884fa9c3f2d346388b469c0b07240e98d129bf714445424cab92f6118c5a64671861e006c00e8670970b2cd45a68b5114f62d1c1b392e495972d4453d8511168d28ae5658cab18c924865158b85124137ce3e587089bcb425c85190ac972b2e546764dcda6c6118c6294dc1961e2c1c4b9845d29f132f604b8cbc924328ac4904c7d8b9a4cd235dc11915a9104635d8c7d0bfa001472386050eb2393c304860b23ae190c14482852e7e0e046d68a8322fe2b040e381c1039e37ec3f7855d1c922f643dd86db08221c526dac6952bf5363e11683c698fb1aec3ac8a53099e5df479491dd1556565261fce7b187e39f41f48e74987f0fac1fa8f66893b30fc6da849c8f13148c3c44b95972a32fa251c4a31889218e268901709691aee63e87531b1e34d46d68697028a1acca89865b0d761fbc6c787531b5a0524afe88632b29363e8eb8c7d05121da250dc69314351aee6c786ba9b432c645048b4d16a204f49af8b469aaf355c1608da09b1f001431086232051360e59f836516ed357e3a980050cf219fc41d864698fb1d4c6af86972bfa31f26bed2710c8d35ee1df84d0983301bc0f3925d0aa1245648a8c189abf0a2466f91d70c165cfa686c98912f20d6c4bb4cfb895614aa66fc00524e23cf2652d03112f13276250968e991f01bc5034c75998a33c43738cec98db51e44344c67abfa13425cac5cf1729318e0cd934c98b725e4ae4898498ab25e44c28c6d1311314eb5b96d112c531264bc895906ce262261fd0f31b823b32617d34b16690576002874d02b930b60e7922e813302640ea4c2ba28a231cbbf4c1d967254d45b14c1183b22552492c50f1249300ebaa834f054a0d4c01481c7039201925ffc2852bb12fd62a591ff19f24ef40698af497df031c05a88a4979350045034b9f9a6a1da25cac59b19f648f223bcac508ed0afe5ca82cb057e3a6a5cacec9057a3aaa5c2c24f0b152e0e174949b05e12df603188a49497173c68847698ed2363a4fec59b24811f7e29784ab01050e8e1d189fd14960d6451f432986521f7c91e40df83e6037a4e8d7bf13a12c7699e8bd895bb1d649a24a63963a2ce418f8b0894a72e5c79e489ba6a6226a528cff506312746afe83c513a216fc18c4a4d930e252c4c2897d2c46337a4eec63113b9286e34a83ca94075a445018f2707ca3bea501c3f307ce460a4eec0eb04fd24869c6858a920702546f248fd8022515a47ac1c1072d220e7fa831490bb164c2cc911e8cef4d6c15b467182fe14fa2b2c6770aca19c23fed7ad243255ea3b6c2cd21c11da663a8a028e6f142c506472791320622332d1fd23e9197630d930a8b5f4d6c15a44ef8566069c5ee44e98eae4992256c899089511d65f182b70aee5b121e7d2f1034902ee05d8073077a0e04199825f0e5e397c0e2876d04ba072c0ce952d128e0dfc59940bb80e6558402c80bb2a8234821ddcbef1839080e5ca835b17a904ae1ab83651805) (q (ReplayFast.packedGroup 6 0x95c130860f0e9e1c2c395872d0e5e1b243e586cf15aa554c2e2801d14ba2c5e26783c694bb5d4c4ee828c944302fc0b680b100e6095c12f826105aa01345108a5c954b34e41464a5d8eaa157498681bf051a5c3caca808324fa0a948458352947f2d4cbc5897e944302fc058807304ae1d3c385872d0aba4c340e1828d04fe49f4aca40bf81621f040588257144602fc0b680731277020cb8740bf82da02c4039825704be09843078613017e01f42148ba8817f1d3c38586cd000a1f2c397872b05de3614a7280be82db02c43e0816c8ac70d845804477a3a628fa0b6c25702da24ec1a2856282db01cc12b825f02da01f466584290cc23c9cb87416d816232ec12f82ef02da02c4039825708ee28843aa84cf2a021b1452e8cc907da393252ecb332d6a0d3251fd17d09124632511c34f1b360d32510c47704be0bbc47e816d016201cc12b94fb099e288495e86c5166633241f08a231bae0fb4abf83c72241288e1e58de8944315fc1e58b331bd111de12f82ef016201cc23b84cf2a023bf44f083ed07e645c223bc25f05de23f40b680b100e6095ca7d84cf144215fc95e8b3308ed28861e58b33226127868ec91870916473a23bcda522a905b6058874f0e161b340b681251cda332a0b6c0b10e9e1c2c366860f000a1f2c12b816d0e5e1cb4199807d2536332c1468477099e5a320b6c0b10e9e1c2c366860f000a1f2c36485ff0c2601cc12b825f04c20bbc963816d13c202fc6c2841a817f23f4396872b017d1b167928ef909123c0a0b6c0b10e9e1c2c36486cd04be0bbc963860f000a1f2c396872b0c2601cc12b82610d8a361447e89c3017f02fc267816d0b8a0f1cba9878f9ece0a320b6c231019309dc77040bfa5364c3414640b184ae09840b680c90162288405f8aa5068a288c0d28119147e2d8c58b831d06662974914878e962f48ac7914a3f84c206941c5811904ae28fa511c0bf0162288c5324ae7978a14045e04aa584ae2a9469680bf144203240b6807304be0ccc34b957516123fb4b4b979118620d5c6044aa5817e2884058825f14d22a4e03e842894d32f0c54a850f1752184c5e249e19bee27842498f6493c337dc8e69184928313fc2858bd0891b2eb427f8bae817f03240588941144205b412b831d06660e042468345111a37dc03e8119147e2a4c27f850b14d253ec0b88c3b194602fc2ac89e094d3142c27f952f0cc62ff47918a6918760d5c6054a938666095c2f48b1694ab09fc1464a3f8e9651949d6872d15a912364a0825704be2a4c5528d2d040613fc2858a5514d232bc246848f098e426c8618337147d29a65d28bd717a228cc70a84c70ab2268a52acbb314aa131c6574203840629a41b28357181d2a9612f807d0852243a549c6972ae92886058826114422a4c16a81a514ca0b540d28b729527288415c80b1019205b412b8a9314ca34b45528b6309962832571cc57182a0d6c5fd4aa584be4fb4952478f9852321497e878f1b19299691c8b62949b1984627834c9447184c57380b0944302c40648a2105aa2a94249848d2039288605880c902da095c12f82ef152628840938129065a2b8c511850b14ca05b418e8257019202c45108ae31446142c03985e9149a01cc8f991e6944724fc0b68a2295c7095c18e816d019202c45108d2d04c247b44a080732f4a47cc571850b2b56095c2f48a4d949a49dc5a84ae394461234247909b21860cdc5974a23863a1b4a510c94118be2b8a4a0c941091a123c8964941a29e124c89340b1944203240b6825704be0c7451183330d2e02c46778345061212c45c28c45183a25041b28c88988b24fc8a44b8584ae0d1425886132371288e51080c902da01cc12b82611446069416a8d2d15264fb45c24ba18c1e17fca224a2380e603245108b8502da288c9f34b85a2923bac1f5912894475084a324a2184ae03243628661170a05b412f831d152631141a28cef0406331c2638a2114660d6c511420384062e82622ca9304c231140d2825701921b143308b8502da0c7416a8ca1198e131c5e44cc7a15e54d486a8337164d3286549825701921b143308b8502da31c65bb9403167d311612b80c90d8a19845c2816d15262cca330d4fb024a1982362ccc70d8a462424191d0970b45248aa849122512a4e2ff860f01920014a22490f921e14342858a930c262a7a487ca9b0a222f543098bae8cc30d3c1a686612bfd03261308b8523da0694064860f1b4205b403982570d5e1a9ca328f9b0e5a1b249638ddd28ca1b2400287cb065a243c94d8dec970b032430984b702da0c745a68d5d2e812dce3098ae792221b34a3240c99b4212dc0b6825704c217a418e80c915ce06945c28b73162d297e8d791c3091645c2487d11d034a0c1c487952f03d6506452f828c970b03246d084b702da0c743698b73966a31c4a9a4ae7819212dc0b68b84847b54d457340c99b4212dc0b6807304ae09842f4831d047a06940648b17188a54d46ca84ff0a162dcc2199277080a273a622c1a5162e104c503831d24ee4eac4bc4b17863a284c5bb8b75167e07846cc87f50fb62c5c6968b2f20a60d6c98b866d065a2c3a58bc31d051e0b54587866d06ca0b3a064c261034a47b425b807304ae17a418e83330192049c35786a70da649dc1468a4d070609e48f98c44949b0a344ee8d39139e185c5268d9503ce) (ReplayFast.packedGroup 6 0x324a2e80b10e061bf42ff86dd019209043538073000a095c12f82611efa13ec1c283932b2a1af445f8445089257540ea817b099e4c2428c83cb00fa006c00e91e102fe0cd4b878e532c5602fc10887a70f5a20943f592a106da2e146fc916a82f71c0c37e88bf2baa112430785ff2ec6134425083c10cce05ec9d68f8689f70324120833282f7184c03e852d09f601340bd452785020cca1f1c4c7144909ee81796a28483032413d8241050254341208283050209ec06480b100e6001412b825f063a149c1f194212d2a280ca0c820384061a8626584c514190f8e03e85330a5e4cb45dc89cf190d0906197827b04821294146424184f601cc064825704820e8e49f8a02871b0fc41f183ef1dfd09ee1c080b100e6095c1c6827b0aa6133caca933d13ba0f146c78aaa84f70e341418281096e0e0406480b100e6095c12f8261063a13440a686a10d5e5c3caca8e532c5602fc43186d304f60e8c4ee89cf158e37021d1c27911920e8c541427b9ca6343c0a682650702161c13b80eb04f61f5c4e786bb2c3e0cd4108929125611b4e141828118821b4c13d858690c701cc058825f1ca65c3c25b80c904ae0c7403e86d30a5e53ec59946d38c2656b456394f88b0f06640ca81d4871b0cbc1c684d100e6098414692452ea603742c3438d899e0cbc350814d070203240588073000a0984146933b2b2a12841c6892f01c224f403e84fb2ee214bc30884251c6513ee30986fd188214b466784fa871b097c12b80730162032413086af291a5654aec87d709420a3499d86a1029a0e041c695bf2e1e1af451e92e68d7b1bf462088bf0c650e3699d80ef096e13f42f4831d00fa04640c08a572a3a218c9d686bd1ca602fc3698c2517761154a9a838d28591b4e72992332c3d0e8e27284250a550c3e3eb8345245109069cb8661245108f60098cd881930cc4058807304ae097c13080c90da608f4212830f05720a341329695187e394cb158d0f017e21f491e80850f4e1ebc3d688250eea21bc4248245048251ec8b5856d1a3d0c3e130823d00e64cec002830f0c261b4c064825728420d4c0419694847b02c436980c900e6095c11e94212d2a11d4a0c8ae2847b08f414680050da6149a11ec6d3016201cc0028261047a0e8a446cadb156a079443c46d3819202c403984b70da6184c27e831d111a149460e488da7ce5c3a23ac4750a611b4e06480b100e60014130831d111a1b4c6eb823d051a0e0c45685552b2a5c3caea8bc11f3e2b8a456c4b709fa3072446c0c9016201cc12b86d30a6253ec49d46d3863a01cc05880c9096e13f437e87030da60a3460e83830d4e3df426780ff0c62571a369c0b100e609843538bd08af73f9c79a87e51f4514864da89db06ce259a23ad4fb010503260588073000a095c12f8261065a03244468475032a049c0948a5d0a420a341c18527178215ec21280a124363aec1ef457b9bae05a41868d388a4302c412f8257065a0324446847503320014094812700e609846cf447584be095c19680c9111a0b5403984750c2650841a79695046e280a23ac25f04ae0cb4064888d016201cc0028475051a0e0c2938533284205a43aa873b0d2a1482293c3830c1e17fc2bd4475819202c400283a397421294299423789920e8a064c32d057202c4039800504ae097c13080c9030208dc212852509a20c3c14683832436273c23a91e105de365c7c58f391bca02fcbc6923c88eb06540948a5d174a2f02187c8ad24fd08de06484750d4e1abc19682b9016201cc12b825f04c22ff4187828d04ca0e0c62c86150b1a149c8f082ef1b2e3e2cb938e7b247a1e9c3d995391f2e08dc13c85551925149e23a826100e602c40648dd7061e0a341c1800517825754aca430f800a08f60f588ad020d032623a832d057202c4039825704be09842938425061e0a34132823d23c20bbc6cb8f8b2e4e39ec05f923d0f4e1ecca9c80c91f2d08f6212828d243612dc19684fd063a23f411e8587962e5652064c27901910c3e19682b901de49b499d830f05de365c7c58f39291258aa187c6af096e0cb427e831d05aa23f41a6823d099e145c18795948a4f02c423a832d00e6095c12f8533099e2b54290cdd711fa0f2caca44758d4e0cb40588073000a095c12f82610c262f142c384750a4e14840ca812914ba1344369828d070627745e094ff174b02843c246d384c22f422c3cbc523c20bbc6cb8f972e4e3e2c73d8051017e16d41f6858700e20994a1a828c88eb1bf4309860f0d4e1abc002826105aa2f44146838301fe20e4459967508ea133c28c950088eb1344811852c847b1b4c209823c846f095c29594fb1bae0cb4002825f043a0c3411b8b89174a007423a82ee97f7167ca45923c97a349b4a1a488d85de365c4464bc183322f025d2c53328ee06645d24bc5843a2e24a1a8c4104f20a325e0c195174b29740ea4b85970a0f941f38f12970b469c1f68f1096e745cc8d8848b238d2b561778d972e4e39ec1f983ed1fd1297645688a70519288671e848b1c5123de2da85868cc74fd488785af8cc650621a4c1d5069216ba385c7bd063518f63668cac817f18f42cf8595231902c605f80b103de387205fc0b1197602c43e080be82db2d9c53f8369161102fe05f816d016201cc510870b04ce12dc2678b39141a2d9c5b28b0916be1cfc47b470b800a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x452486a91d520ce472c2e786528d8f115c5f34351800a0d443638ae8927724ec7c446df8c6e1b7a608c5090a1e2dba1ddc1d7182104ae09583ba97eb079c5fa4147a7e6051a622cc59191511764b98b0708ba2c3a498d5351261023e04780ec987f56244f94925924a37ec5bb4c3b8c4e5ca207fc019115203fa449d10721d6121c88140838e46020a117c22f112512c68f684b09863360c5874bb3975e2ea42858bb2946f28dc63149e18bfa0014322909e88ef11dc4f04bf3950a131c4f44bd5972629ea5e6ce330a5d26c62ff88a918791b1636289b105920b1c8354b018bfe51c2573cb0116260d6c5814ab7956e0d745f9480b90161aa43518c5892832b9c4a08bd50a0a2f32616c0492e5d30a68c98f1907c246fa4d4c9a912ad1c0e2ff870328e1235667988d493af00144eb4c219eaa355a260c4b7098100960b980248c5f18bca814c1d865a50ba05bc0b7265d09063168240982b1d546da4c0f86fa4a32606c0c125e913c604e84f09817082472144dd83fa13721a1c7170685302600892e097e3132c7eb48d58d2e3d822b8c4890ae11bde37b88d486f30de49cd46538582194a5f5d04523152f469c595fc978b1d2c8fc4ae795ce2f0a5e0cc2d14a12ee60669650974b3f0c0c38f3283a302140e84ba1806638825c9cb9320112e3e0f781a28b5f046497485af055d0c5e616831696f756044ee4adb82a23a3204cc0991f1a270a557c2b30562048495a4a498e9e14646b440999b9202644e1448d891a2ea24dfc48b2e4126c682082cb22a925be5d98b9906b62e3a2bdc96f0af63e0c1648f9292df3f0c7e88f8092cb1c8c610476d8eda32a416482cb20791db6654876d206d1b1681c90e28bb317641a9457b858e0b2c7f145218d8a3bf2156c2b3055a0ac21d2c521074a375453743a58a42098403985a514de108421586130eaa32ec2ae83b5241e133c0e180110092113458b831d1dc60e9480489db0af61ba45c043a5874a292496b43a5874a259422b8ba092c32abc23289bf12c226c41ac896e8f1f1e3c7744a6fa68601ca524c3f313b30f6c7fc436b944a2e2c5cc8b7b06d62ec2487ca6f13f60d9c524488d9dce03c47ac478f87de0fc4776452180e6095c12f82610b4a17a41d7920f084210ac30980491ad61484146921b139e243a290c31d065a1e3c4e78521201212dc5c989d88a43401c8048b9318ba3f642908adb159a186444640a182de02825ced4192ce1243e4879008889b1eec226862d0795276662a8a85150e156453c40e9a436576407443a588b20e924e5c9d908ae272a5c9c9db1fb12a5e5c98a9717392e864b689bd06ce279a5c0d1991e3e0f848e3491b8a1620aa46bc91b11ad2bd68db91bd091246b2574c4eb0b152b8e072845095af3dcc82e9489214d102601480e508112b5632682c515792b1e81e81871e89243e643890e957b522c1074abbab1e41da536c74f261906a60d48de894d314fc58b4a5d99362992526c3d31d8515ee2bd896e8407080c293c52707ca0f9c79648239046069251ecfe920160fb47464a0381e24faa4f2c1c30ab9277e6c094a893b7061c79b478582521e142c349d7914e19f249dcfd905823ed2492cc5f14c9243e4878a6891af275c4f2850513bd2326009821a915b07bc29293dc90c70b5425548238262045c0d147df96662a14544932912491f5e2c388fc8dfb02d406380288da701048f287bf022e0d3235ec35714ed1aae5cd8bf106ba2ad2074c44d089603a4b94426784ce4b9c3308cca8d4f342c385467d8392070c0ce4671847a04c43de81190635198e501838d0cc60fa41fa8ef68cc70e348b983eb1e350d26184830b069207340ea457b95d22af46f18ad68a4f3c0c1f9918c89f72aec5d144e1a27e3bcc772449f910e2c0a222c46308c2261a21ecb332e1d0f3e374867c87472a2c9854237942e28442808a1281cb039446b4203a38e45dc1f68f1e8163321ca97827a81071c942e2407380e6001412b825f04c202c42d186ab0d4a1ab41e784fb0c02020c1be828106624a1c5708c6b0fde1f1c560843d187e0f7c753962b14060e8c2228d0f0fd210cc606852f030251ec3b792171afe2e148b483f51de9020e130807301620f3c27d86010d5a168c12b96951406020c3f792a304060be411b826681071ab41ef83c10d56001416b82e30cf623fcbb188bf010632ecbba8517037e0d3424f408389c2280cb4a8083149a0e8a041c6db0106147c53687de810713040d2808289c3198427086da89f71a94355880b29a631621e7c61301621a0435686ab00e600141e08beb07bd09061df869c8193186c30c8af4816301cc064824101620f3c293828d072a4a1cac383a2879f0a1c19943c180e204341f583e919cd06a673a82cd2c1105ee3448e051a26138c5c040bf990e0b34b1040b184820324058807304ae097c13085270d5e05ec27d837d07260f042678e532c56565468780bf03521094995851700fa19c419a82110f4e20949508b850af506a6aca837d1bae0f2c83e8011003a208c82a81a916090f0627d828707260df406482410a4e05ec35784b7016201cc12b825f04c217a4b8783c1079e1a9c3318c9927ee3e1c63046a79ca633a481782cd0582430c296c3e521b50f3eb8784b700fa14bca7d8ce925fe4f542308c86878314cc1e795ad0cc609ec674417b8482) (ReplayFast.packedGroup 6 0x1e4426c4807a5f61ebc3ba87a7242e00cc2e6808708024cd405784d32a212006a3580050bfa391c81f86628f873484acb86628a5b169caa84133a1b6434409983d9218d04ce2968133218514b629690d08267434486d83f308d23b22084c109026519d630580728cb303f467545e7ae0625143d48569298515062a0836906ce2c0a2a0ca7306ca29e220dd475066e1f0c3f5837086d7159c08380db06d643d488f83e522150dae20d856701b6179c879858f17820dac08386dd030215047a78263210e514c33a8d9e8a83159c20d85e701b63d3c879858f0dba19643d588670a8217d233ac02d1d99196606d82532b7a40d22f3c56701b6106c87990dd06d6339408380cd1b9215045d88c1b06ae19d460045418c7643aa20dc41b0a82031c060856701b6475c9c896fa8a83106c06680c10ace041c9848dc92b5a442220dc567020e21745f38bc10dba060420d8f53006a24948808d9f2112560cb8281a52232150440388010eee219c05685f50ace119488445419b7a245c243911328c61b34639441b8ace041c42e8bc106d6036c20d826328a63ab436e81810a8217dc43583ed0eea2f1c75845418b9e0fb4758441b8ace1b740c0841b124a0f947a8441b97ce2f042b3810701b62fbcac185e7013e5c1488e81a5087619642a0841a97df0f9487e465988d619645f7946928c12fbeb19946321fd2f9e06d85672476041c5f393a918792f9e9848529187a1a545a44bc1820e2e9e39194dc924b021ca1b93a5272522be11e92d08acf159c1b58ce50ed1159e1b58107000a1d2c34b86b30cfe19e42b386cf0d961bec3e58925045622bc11e952f25124de40638dc0924b1a5c5f791ed1b5922be61c8dc91249159e3a586970d6619e433f810724c6310c1c0800526121cec44c8c7f148232746d2436b820e3a82157c00511a64f22083c1070c12036c0398613000a4c24ae8807b04c207ac01289c3055e47a471f8566855f041cae8861300f600944e18257275a0a0c12f82612e86182406d807319ca17fc30785e9000a4c24457803b2a6201e45e0805500b20abc499896509a23482157c2af1e9a0daa083c609020e036c0398ce501ff17fc30780050e9651bc37c80ff0519041e0f580c1174e44740834ba78c12036c039890d800a1c0a457c60901b601cc00287031871159e38188ae81b7341406d85670b4e378a33ac2552759159e06d856719e631e22b3d52501b71c3cbe78567076615d402492c91bde098cb598dc30cea073c0e991f1281a046406d8de68ceb1c3c2b38049033219d41be89432f5e04c233ad6b30e1e5f3c9648def04c6560c3dd8dc30ace0ecc2bb8049032a066433a890d27a2041a486c0051aa20a344a181d52812092c09887bd170519d60cc84fd26120c7405d8107138a5cf22b3c70f2f9e4b246f782632b061c8cb5993090cfa19d42b3857b0f76370c64389c5017632ba2b3d6b30e4637bcbe792c904c619d433e870f2b064c243dd8dc30ace27145d38caf01760bc233ac75103da0a0404d819c8acf5acc6f7867d0e1e5f3c96482632b061eec6f2925f0cea24342b346758e9619d4574c0150761159ebe792c915d21b749e8856695d32f9c574859b2389159e8c78f890ace3a326f7d7cf26d5159e017923d0f5a21bcb8585668b6f16dc1c84d058c264d0a52ac25514a91c8e3918d049bcf09cc6f34ded9aa2305a6f3d1f1159e0a326f2c1cb27c92a961298aa49bc7033406388089bbb40048f887ba9b9300146e196b30c42188c00c4dc38e9a191a6e0c1a504c608f4128471180de25ea30fcc4f0e21050e30f81429b6b39543834da593a234ea6d0c033295a56f26cfd47b274a209a094c12900990d261a48fc09b3700f49c84d99834e50f49fe44d982ce13626c7c28b00f51d063a093aa913b21440db931082af04f419081568887035444e84430ef13636bcd82349b070a1cb9f4d69966a28241928b0497d7173c12343d187a221f45f543d187a243ba6aec00511fd355e9478f2e9a3f0a1c05d4bed864a1bb23eccb77165e2a143ec9340957b167c55e46c78516115461283231c360a2c22a83230d8e2fb2689c6951c61343e1918325171529967069702890743b4878911109064452492cadf051916e64928a64823f047c2dc4d0b8a3650ca671cce31b2d33ee254814e99e714a40d2469d89421a72674c05925a533665a0953516e90dae145836a999f07ac0d181270252036a62bcc571d8a43341f690be99933f6c79d9018998f1d2cb598eab1cb532be0f58de6995b16940394ca98b76499a651cca307e637ba651d1a107b63cb22b3d1c707c246620a7c061029d11fe2b785670bed0f3623f83cc994316d41134b99975e2ecc9898b989937503467d40db81b6161a240c481091e46d264cc59b26625c0a645c74f0e112f0e45f83ca897f2e6c5e18bbf097e365241bc0050b5a37ca088d0cb220e0aec088437586ea1d1c41b48198d521a8c62c8819101618b437c8c72901f0bd458a47038e0a1c0a0e6c6cf1cb5026e04d81cd0bca203a644c3c7078a0044bca4c8590b6041a520ca41247d018e10280630051176600285d898c70cd46a44c5f800a1f2ca32496592ca12d262ece9b05820b347644c5798ae3b1c1f28ec098af0fcc1f390c0989f4cf413f89dd2d1d2f9e574906d0b2e41ba574c5950b22163c8384653a15e)) (q (ReplayFast.packedGroup 6 0x367c6738cbf19e231d42da85cf249632d41e08ccd0c92192ca348cda9b3f00d41bf837d07da36747348dd10dce367c0c08b329d37399474cc3ed19d93a1e373902a9d030df405d482783b24904adb9473178e209c288873f1ada509ca214de586fa3794ba64e7b8df61c044e04e1b8b46391c41d8c729c1f1284a684d5b85ce31b60b78e1697d71d4c9a24a3d831a3c82507c39b29d921ae1458a1485bf128416f47738b32237a2c8c4df20010b86b598dc285bf52c40118d5a811b0cdc0468bea833b07b40ce42d383be078c4b54201866202ea0c6c25f066202ec196820105c20b7c28482d305723efc7f090251d2e19342c8886b141e09741298f3f1f5600b419b92c90ee60634810841f2005283e2d985b51ff647cc7ce486b85be080419880bb1fe6156c74b47738dd2061caa3877306e1156e1f3900c887f28f4b758a3d07e6283a100c43f05c20b7c284820105a60ae412986e70ab617d4434886f10d6386c7d4486b90d221bc3738e6d1c363ef22adc55b1cda3ef431d8fb48ab73e9c31d8fa8887f0b8416f850904021b9c2cb82b90ada17dc434886f0aca0b8416f850905a6193421f952d1f5d10fe2b682e105be14242cb82010dce0b4c12e864d1e6217dc43588050c963edc324843f0ce612447dd8fb91c1e156c250801d1f625584636443f84ba0b8416f850904021b9c2cb82d32a5a10fc2b6864d0bee3cc47d98faf10d6021c68a80350eea02ac22c8fb498db0f54740443f85be0b84284820105a60ae421f8e7b1f6510fe21f82df05c2142410086e70b2e0ae46369436887f0b7c170850904021b9c12e952d0b2e3cd47f38fe91a2a488c21f886b1fca1dd4a5083bd1d0d39ee73682531f4939b637385970b9e209c432839b904a1f441cd4c01866e237a1cdc64d0dc10806736803d05be0b8428482d31f5a193410085971fbe52f47ea839b0b663f6431d8c0104a63e82736c2df1cda54b47e94e6d85be3a141f38fd89c9b2754ab04e439bde3e22719c0c9261538c630d826e9c430fccb6f4df5865a36b26abc58b0f9631643864809a7662024009801529ed20a62cd94591051000e001923c8a0f2f7491482b2803f006c00f41918b36064226cc50709b1187e075861e99af07ccab6454d8a16153207cc05b01f1159e18e8566995b0ea46ab417582ea4d221ddc1dd077530ae3028cac9807065c1e88cd685370e0414d47df89fa1f7a353c0051805082e1c0820a862f57b418b4671800a1a9a00bc0170ce1128e251909081630ae40584921800a2482604c37f1be91d363a68c2a803f007c6044ad58b3e2b5270dc5910cdd0d2e260834a9c2b0724ab54e0d8b4656124b7c523279d04ae095896e8ef7147c3bd4e058a465e0a2a6c1e3098e1532651c049240125460eb81d903b625425c0cca317011c4e3898e0520923a8a702d24920a137ee6fd90fb07b63b6a6fdc3d907e63b3a446c88d22710f3625083cc9bf32bac5398a0116222c3c30d81d7261515062a08b4316260d8c5444ba5974a3f32640cd6920e65cfa319c5d70c651a16640868505162dd2640c28b08c2557263bcc77190611846404df7a90e01ca6f9c4fd086e140a507ce9507ca3a1a371ca0f141a284450b89e90dc6281a6f7c02f1d1937b6198828c9b6736cc316844b077e1eec0e19775127d36ce8038db31d220fcc80d4a2b9456417c2c99046945716542d091728f3b28ac3ce4db38c5a062403d4d5189a65f2a284d00f2c4236cc74c803f204e354403c4191810e5c0c0c885cd1b42142464c4db3a90a409a6a8c0591ffa0f648074c8b9e8217e2523c625148d313e1df920a95c74cf44ee9793189d28861f68f1486270524189488b83361c3a383d3a92e0a20e223ac72b0e6231ca1e8cae300e2222c1e8847503361c1a23ac37d0706222c1468d5107a21cbc1308c8b04aa2b8c0388729038a0df402080c502025a842ae8a2108ea13b2510c07106fe0df451083e72e9a33126a8c3d1111635440cd872907060df413094e1228d3546571807111160f44383c72f06fe1ca41be8d5102020304130870716663c02571c88b07060df41468a57818a4daa445c72904c2476a241ce690dce39921e8c3d11712087439c81d30e520df452a82610c8d0f461e895bb0e6a36cc1bf837d01820314599810125f23d221e8c0c100f9068ea6f8e6482df01ec08083d123da549401d81eb02de01e4a9892b3087601646a48313050e5cfcb1a416f8b460f448f6803b2a6207ac9598d490626068c0e5807900b24474a928005050e120c9e9816f0cf61da2241c3d123da00eca9881eb2566352418981a302e6072cae89525126a5cfc0b743d1aa4a00149448181007606540cc8d8f1bda03bcba180792ba2222c02c80091be248cc0d6416fa3da4474002803b07a24c240f793df28764dc42ae894303aa4f6c392816f10162b8c49a43d1a3da37bc8f6928900765d0c03c807b00b2295c0b994630262120c15c83d09bdf00ec9ed974300f201eca0284d10262295c25a867b2c81379e39f874706d9372616c95229b8300d49f14ceb89fa34f45b845af82e216bc1a64c7f84aa0d4a621cae125dd197e76f82c51d790d2632f834898372e5c9564c018b9e49349204bef8066520cb814be79f1a32f25e0c973161e2c44a058aea96030014340874b16023a8242ec6cb273d1e4609f81d70a0e) (q (ReplayFast.packedGroup 6 0x1f566fd901288ef11dc66592d3040614841f983ed180e297a368c97908b22cda302c00903264a140cb853e894f0b743df4445a5720024b368ac487fb002465e8250871b4994356870e862f077c9ba422f888a26142328b7483932abc96e412795b6401a05fc5c1045d019600486090c0a182c00282610c86191412f88091b1e049c0d2867d017e44cc45081c900ca151466e845124b222fa032c67d27920ebc0f7804d0216324c2df806483930024002825f024e190c32280bf22662284130867d101218243058bff0b82114464981ef0a8902fe13081271b1e202412f86450c860a1430285fd0c160a24ba795d9075e00240d284fd0cfa4f240028411063a0ccc859834903de0e34331970f1ca61ab405f917a824f00246c788090c860a1413082570c0a17f4305800505120ecc0e488a910820c5c66e84512bb21044093833323d608f400b89c30e2a0054a7d93ff23da42ca093c0090516181430583b31b1e0a140e486430512202418b84512bb2104409382e3065a129c67d858727be1f5218bc009076615149ef81ef2eea065440741c98c0a182c1d98d8f1012097c321828504c2095c30485fd038644740e48545062e0024304860b0a5618142fe80051152129c42084d1252e1b441df83fc8393181430583b31b1e097c32282610c120a240e48c2f2e1d072600481c3244207241d980050252049c072880f94d25652404c7f7051601ec12f828504c2095c305818110120ae4b158e532c3e02145d04809851601ec331970f1ca65654aec84110d5a2c141668202862f00240ca86450c860014a9b8ac10a5626b4454812905c6210420884e5062e348a3fbc6050c160eba3ead73f12f62cd45048dab169915162a291e88fa751ac039473983ae566a39ac59511ed1cbe00481ed018e1fda394ca25063e28d2384cd0f135d15c600a82a926f113b60048fea894f18144f043d1888e10d21e6c4910a110856160821485df0bbc0c682ea8717063498d438387c236421c0ca431fbe0e0c7428fd908d20e021c1c3f31fb10e061ec8fd486ff3f641f28fde86fb0b1c15d8f7e83fb0e142a041cb94660d9c4f641c58b4e483ca858436834711642328c6e83430954827410d83da0cca004c7290e7200240d0810d28d64eeca6b410d8012043439a8729271106860e281cb03fa06840fe810d07020df41bf9495034616e434087691a510dfe6a181fd821a0024a92949483471ca4253410d801228f40d1810d00125494a288cb48347043400481a32a4a1f4a0d1c0092a4a3512086c10d06fa068c05d8cf0834739a41f98e3c821b202438487d5021a3a04673802f03fa39940d182110e1200241d887ab10ce1ebc3ba80090bee1b9472e842d083e345c71a94a11c4507f60048257290e07f46ce93eb1a2d07f600494871a2e03c471a410d86fa02ec40487d5021a07f46598cb500120e2c66082c519aa0dfca948cec86ff00cc1bf83830bd218ec3278b951b0233420fec10d10121c243ea802f07e607f41628d37071636a20fecb890b6a48f43d387ad0f5221bc3b085c70c6a07f4004926d1a6e38a427688c083fb00245c481fd073e192cb8587a50bd654a471c41d3aa4e15dca34410d8faa074c08683f507de33520e9c00907a24eec6a183d1196a0f34004948707a20fcc1f081d31a950f3600484230761074e1e88b890b6a074c6998b8903fa15c471441d38e5e072c00493bb09f21ce40e9920f1c021eec2b98577079920267408cb91ae20fcc6b147d5801200fc0248d45196a1f4e1f98d368e1316546bc44ed870637b2241c9512d8e30fa1e0c41f1011024e1ae89aa80e3168401a82110f5e201448b87ab10ce1dd43d3882527d6209c5e340098012024c71a800907da01c2049c3e700e10026038800919ce0f9466a400980e2024c12b80091d0236f41f28db680130f0418e809300e20dfc39c8729038a0e0439a80090146120ca4a947f0cb61a048f78c9309da0dfc1be8b3289070f0418e9495063a0e041be87691ab6120a004c31d001252521e0c25f0127024c1e08ce700e20f9c71a43c181260f040388b89043a0dfc1c1837d0e12002405182631b021f4c2088e990faa0a346a480ef07da32e46628cd1184219aa3e9c7d307811f561f68cb48fa701c435683e902191c26a748709031a517a384c2530e120fb4661470987da120e65f8cc509063302049c3c100e2024c94494e92abe1c22241c33709051c266a282531a4a1c241f28dc68e13349c19b8d2909072e241bf8381101d024e03884ed00e20f046f8800907060dfc05182631b02024c21a8de48127024c6668e64812713b41be80bb06fe35245c48c210906024ca6f8d711c4636f499a8da105ea1b740c0836129d5120e01d8d551b4e19ac6d080ef03024b0a049c09307ca358a049c3e51c3219ac6d080ef03024b12004c00907a2024a1e0c07117120f0444487090fa6024c01b84828e131ca4397870906fe09741298d0319fe346c68e948119f9120e1e88d031a2e33fc68d8d1d04c60b342da864d04760e74a6d43c180e20dfc1c183c11b02094c3ea8e9b00e2367c2418f49059a39a41f68cf0890701c467a87ab1e92219c2418e2307da3342241d43709060fb463a4d9f9ae20fb465c4cdb9b420604b974ccd87ca38e21e0c3c10fab3a04a4a43c180e21f54394872f0e120e645c481fd1d36) (ReplayFast.packedGroup 6 0x498cbc480db0d0219fc12e8b8d019a095406b80c101da1ab400293090df61f2c014810d0caa51fc329848d264a4b0433140298e5a095405a80c701820014140822d066600a4115929b0232396452a40eda61203b449f4295834a47b46a4831a821b1bec340810d051a035c0d29289047a2172086c6fb0d0207ac61c80c1115e4e82076c6ad0d4a1d2c93180050cf203b445196f72c1d03b635686790e96498c352960f0d0219fc0028293021a0ccc39d88390df60efc1e18287050222bc0768ac10e5e12c2149d60f029a4e5c914862b024a1cecac5831a804f009c36f4291804e4ec2135c02727d109a60138bde837b009c0de425b804e1d9a122c0270f3d087e01388608377228c52141b998164de20dad17b175e0f8c5d4415faa565e04907979d086d044e883911b0c76446206bc2611abd030e37c8c4081530d24214407580ea4b4a03bc3231bbd009e1b980270d6a0cf2013c027068254941b9407580aa014c601402780ea0a4417f8077004e02a4149972306e502a624580a8804f01dc03a82ff004e02a69dd8340804f01dc148802705fa165c03a82ff0a7202a4180803701860a4c1d587ff242e0fec14a8427043d030e01b846f10520b3412d40a980ea097417f40778522009c17e807505fe0cec03b80a9068232c442288031a560af2054c33b00ee009c17e829100ea0bfc02283b1084615e414a4077804e0bf414886e500ea0bfc244849305260d041b9825d060202a419f83f727a2030c0c98197111201da054d781005e108c14a85cd188901d6013829105fa01d419d86e501520d0416f8373022609a437280a90682091414980d703a609aa089c48f1962211c3d8840281af091414986e5036a0cf41f0833e80eb0a4401382fd048a0a4c1cc826901ae0c040af834106e6046c03a829529621284089826a80eb165c29e81b900e9057e1228293078206ec14a40d78522009c17e82450526165c29e825b0dce345414a87c501ae0b0c736825302bd0e661cc834107d20cf21ccc245052614f41e082950b9a0ffc90b88652526096a0ddc53d07fe20543d88777048a0a4c01992fb293e06ec1b94245848a0d041cc82950a260fac19d44038ebe096a1f5c41f10390e6612283410a7a0ffc408876508de06e416fd52d0601091601a8854843f137c62841bb8572060465141b987fe20543d885971cd506d608d85390a6e0fdc9ec8181057214543f192fa835f2e54962411387a60cf2054c5390a6e19cc249884280eb207c4069438804f097c13082ff04b60a443b782610f6a1a649a183010ebe1ebc40287a70b3e095c01383412872485c245815f04d20a4c20182950bb656d416f923504d60f5419f4027804e12441a040278ebe1ebc41982570a7614dc1a084cd0ebe1e9c410846f0f5a1f844378825059a00cc2cf8075035e06e40dd839907d6009ca3385650ada057c04292af02260d840a993af0151044e412803303f601d438e81b5035e06e40dd8085048a4abc1b0835b015203dc3be8779022649bc3ae826f043e0c9a34cc25704c20a449a182ff02be0c0412d833b068202142cf86988fc71ec442347b584ae0bfc0af830104b600cc3af87a70f5e485c3ba881f2a8e0a54212833a8edf097c13082910ede095c07782ff02be0c0412d80850b3e0b34054818706e6546419d476f86820cf41b986b587a609ac1f693db067d1a6624981871b810bd626787550d690af612e830085330bd415e82988bdb0bbc178832d0ced17ae037831726ce05521a1c61b01a617ac2f6853728161a6494a802d109649bc3f192991c621ed4a3d805128921dbc0458342828305043b44c738d2e2292637d77d24a53186aca8a8f174b545c1d84a8fab2a2074ba84a778e5a1c543dd48eb878e0f144508171253d18361af8b2c878f14fc1e344758c2629ba049c9630126264a20ec7fb2f1d06de0db8316825f381434093871c0a183400293090a46589c3a786792a4a55449078013002a544c6308c1529a22a3c23a88eb0bbe15740df81c3025e107445193d31386562c5cf8ba514e629dc53c83571f8523ae30988ea98c338143568a8e988b166c998821093cb4ea42e28c44939727949e941a38346272a306c60d0a46169c3874a3f96ca28fc59c4c59af162c1a004c0091c9931160048d569883002470d4677801219da23ac00908e9291e0048a46987f00248af4be780122f9a60dc00918351c1e0048706985f002465e4a69801229a232cc0090cb130860048cce982f00246634bc380122f0a1a4c0090691047e004811e980f00248ca481980122062602c00918892f8e00490689017002440540998012026255dc00915751e16004878482f700240bd47d780121f5a2c3c0090b0d128e00484a2978f002470346bb80121aea5cac009182d2e2600494e48bc700242f14adb8012524a2efc0090bbd2b1600494aa8dab002436a4ac180124b7a557c0091ca12aae0048e4894bf002480b4a4380123e5251ac0091ef928960048d2293c3002472549d58012390229fc0090a7d24060048900917f002445f49c3801231ca4d6c00918c126ae0048c5892a3002462049438012301248bc00917c50246004809091ef002456048a180122aaa444c00913a920e600488388f8f00243e348418012250a39dc0090e75075600481d4904f09ccb41480f84f25d5a404c3f52be1)))) (q (q (ReplayFast.packedGroup 6 0x35ecafe82e7244a2aaa0b7c0c31b1e514481f829b0b460014251860104be095c13095d100f65d0c454828705061cec633816f18da0b9c32d93c1056e226449a8c0d0a5d05bea2884b7086605bc03e4433ae865a743b49635195210cc27e8cd9067e3d341c084611861128e0618d8f1015030e30980c28537203c35488f70b46081435189ab0b16170c25187050d0e1ab402b8079002a538ca99955928a201ec1458283020a03f44848231053635cc4b784d08947015c03c801529c6203c102945100f640fc1458d2f050634c49a382310afa38346eb84330d5253d42518da509a1121e80f8ff1090e4052061c0050df2041c37f87050b46481435686790d46270c0618c0511325c5c37b930d00f51bde6dd83d3a2e246fc1e991928d3f285c4c48b5d06922db234dd67d2e921a7c34d86f68b6f1d2496c88570ff6151c2db4811942a01bc4c3480da6820d9c9df8220900b222403c480382e20a7c44247ff809230fa3f1ce1f2e791f2e63c92c92f021f2a3e7c5451a6256b2104c2090d611f2e2bd82f116090f6e1ed8ff68f6b06945ea479f8b3e166c8e4437f858e0dfa3bbc77f25291ca60ed81e512b91c264d787090e511dbe84c8d348ecf4cac03e476591ee1fba3aec7551cc50a8e15188b28e5f58b458e42df85be2c9a38ec24f069d1c6638c803700663d8a38cd031208d1c463aa8e4e8e0310cc49584348dbf00149e946bd9a621a1235ac5a70cb60a4a015ccad0d6a00aca9446b5a51e3e12313c6270c4618949b696848217004c00d823d02151a66b9486468b0b04942c246738d2e4a9cb3d465f8c4e1894b1846539e8e014c7a541b18a1e06c20bbc74302ee34f2319d5d92e961142315c10100f517ae03782368bcf3d5c81e913f2de6423a2edd13b227e0f7489745c98af60bc44e345c18b36179a201c685139d057e94380ba80a70e0470b803f0762033401f9529076254b4234807900360154029858700f650fc6d7817302be100c1314127824e3f22184c397038206fc2e48ce5050e00142e087510bd2097c30782570bfe0a0495a89cf14a2306c2ed86810611176e6fc8be31e99172600284b70c1e26c22e0c281040a1d4430785ff0b8208cc31987cb1ed517062de85c107ca11d4a6e43e58df20f922cbc1a525ae29ea2bcd2752912424a29ec13d0bd514ee6d687688a7301f41f1453787b25d9490483ef21e514565bd827117a506c60d8956e8a271dfcbd444e3859214221ecc4e31dae441488b851307b201e2289c4e31dae00fc91d43d980b20f6487c44f3912a4ada271c0672e75137e2b68bfa89ab17a46a3410f9bea052408784cd90b65b72258c65f1d39129e3888a08892301f41c0448f82320b54a09448d82022402242cda309e912062798f23019d11ee13d95570ed902a615c80a90af50f6e1f083db201511c6166850888df11bc40e9781075e15cc1d8801107961284802446f903a4f441d88011075e15cc1e584a12f0240541f98e8e88871d3c3828556884f12048d784852385100ea0a89de87ff3184aca8a8f07620ebc9d984e3002a15dcb1f43fb8e3249021fbc59b1b41087e3e7821e87c73f247e783f71d060f8c7e2846907b23f1a1fbc3f31f9d0fae3758c4487cb1bfc39d43e387ca3f3a1e1c2b915250e8625e83a087671f4c3e043aba3821b9c8e14399800a53740618722870f04fcb094373820e4ea21b5c6fb0e021cea1a4c13f03be01bc1a440c3915617ec301857f018651ba1a4c45908850d064548950867f2c0ca9a8b0e867b54ec6c4433b88f657f40d3430f950e29f44ac8a850617079c6c943098f920c1e3ab8c34860339ec57042ffa5f2012432d84a705ba14a42e442fd80a601543eb4003859a167c3258dcb09aa21ec44088210f62000c23842df940a0c8c58a42d780362df2153c2a705dd0aa648b82ee84131cac34a8bc280eb01d47304147a28240f47ab88072269048609288ce821b3c9c0868a7906ba2c9a086c3630d790136143814705160b5c33f807306660c24026810d002a048410d89d504c5043616b804d0cb619fc3528333060e1ab41878147051601cc3a580bb0412544c367873b0e1a22640869431018a2e72086c26304360044086404d85ae196c33f8333060e0a0c014807d0e96051c05d820904a62b6c12a858b009a0aa4a8986cf113e22fcb4542a980460aa4128414785ae1d2c356833306160b5c2d380bb0cb608249078c790022005409795130d9e1cec44c8a5f028e24fc78442bd938208d214ad1ff2f5100a608380288527001441d422d923a24b2076c265070e18aa014c0290d5a0daa014c029275a09543a592630052503409286810cf2141c9ce85290d9e001433f80ed23de48546c583b3209a00ec451810dad3e0f7a076c74b00524e7429481710cfe06741b580bb075e198a014c36b0d4a001433c867f0d021d2c01480ed0c560a0439d883906661bec115829481db00a434080ed251208f41318adb04a103b601480db01da1ab43a59263000a19e433f93090dba06040d28cf30df6290c451883b2e26043468f8cae821b27148dd8f71234624948b7402981da1ab4352874b24c6001433c867f0d024c2405180c1018e02d4066825d01ae00a414992ed066651fca318281264a12345e040298e96033406b80c101da1ab4002930900521c34521819b1146271480340298e96) (ReplayFast.packedGroup 6 0xe14435831d064a579c58886971a0e2de40a6850b16c905362a395df070a0f6496683252bce0d6c5888673166100965bc8a87004a2dc2071d7032aca4712068c6910ccd0276008801b0452229202bc6190e8a4fe201ec46508ae26cc4a98323134d008681f95948033565403d8009851603bc69095950202347c00c963501c605dc201803d086a10ec00480570cb20274103809f19161344689814d007600841d1811e8043565407781011a3e0064b1a80e302ee0a2c201803d086a10ec00480570cb2348404e951509a20534272851d0a3e08ec1fc84b71386185c13a8021281e4d3c209902b26325ddc3fc8a7126822bc204ec0ef2b2a040468f801902ee0a2c201800901a1015e273951501a10026aca810101c600f421d84350516347c00c817708064644b1a81051a4255640049561050e071c04e84f109ce015c6d695b313863a84acf8e87128d00f6aca8d1f2c6a07c40d69559007a31cc6c141adab2a04041458d1f003205dc201871901c62e340d69635067648f43d588670a6a567c38c81ad2322251c94986e709bd14d6aca8d1f2c6a00844a38c811ad231b4b9f84eb9ae6293a19dc2c7128d07c6ae8959482ef565468f8019051605dcb8b8755261a030cbb64177ab2a0404071843b0a4a347c00c90b7020a03f4077817701a200f461f976c82ef565468f96350032041414581772ab20a1c00481c71b5a55f20bbd5950202038c21d85171a42154c68f8019086a58d4ae880c302fa56cc14394b51386047e178876881c756540158d2081a306b45158eb727d63da200cd5952b625d0c69886290c5a203c08280fd2c6a019c6908287118a23fc9ec8d691a6218b431488c5003223fc14d9513181a1504392833b0ed207c4986969b2dc213f425b88c5003219a408f88ff0a760a6c3b481372a2607c460680d101c607845f68b0d02ee2c4a071c9e903b6038a068cb4301a229e2261c58305560942213c42708c61194535442792ae11844aa43a38eae5ef2093d34304c2109cbae8283050e10ac1d18535024d0e8e210969b04c2109cbae842b24ee5b7430986010b4a095c2f48283050e549c5c994f5096e0014145968909a225943308a8707462a2c55c96a72e71049e21592772d121084b4d85a50bd20a2ca938127172627ec4fc89f7098a0e8a213c5a5076a4d0c1438261084e5b7499d85a504ae0a0c30086130856108493b84c321a613642d2829f06a617643908c4289875a6c1458a2503e62b4c3638c2518ee0d9c2614427a676169412b8427097e184c215927709b32ccc77144bf85165304ba9971685632e0c158442786a613ac2ec43878232504a1b9c8a90d71050e4ac8a71150229d40a18a7c867f4d04a6c9338861b0a2c1438461150e21ac5a0830d16f20d9ca0b8b64861b2d04543861316ca577c9728d592e3e399c58842458ed64f84136413189b21c5c1c340d18a2e0a0c0628287167a281c59c8af102ce1b040eb837b0fce2cec17e84d9027e019c41f924501a20912071ca17142205dc50340b5805231ba048c373005255d203ad1bd20b60b3489d401780ea064c0cb848d002e54943314017832e010400b97af128603ec03a945502622f7412e8193091a555c05a8c33033624fc7f689c7067d005e03a80170ae6065c0c9848d2aa2198a00bc075000a065c020801711a65e9404887e90c0a515200bc0c1016a0a3412e8075002e05a40cb8193016a0104aab8c33000a066c18e830d01d6273c13d80e2861b07541868a5481c7038c453811b079e12fa00bc19700820b8c0148ae10d4a250c19980f9002d0f3e2138af4867f416c89d8f17236e46f457a91ad005e0f3a05ac041032e02d44a18131067e098479e40b580ea0b8c130946c80eb1abc0cd81970aba13442678075000a02d435680c104ba03349b5819b0326065c0208d130c0a14fc32f95ad08f611dc584465f808202d400280751a26181409886af11a609840cb819303aa0cfc32340758182033403a936b0942565215bc2b705dd18ae6c084388b8b47248d5906307ee3de224ecde92c120b1c24e441d8de210744484571858639b2297c12b173113b6002875304c235f2261cecb21ca0f8486f44a39baa01f21aac36906a90e1e25e83868693130c1a444758c1211d2227c4671a0110ce36b871c85af004416b43d3804615c219fc28b0cbd009e31c802685fb12f43c8429b863a2e7a106c74b1b6905be61095be80575d7481f802b1caa231403d82870516097cae8816f28ca0834178803b27b654cc6398d652b3e58d44a3940f2bce40ac22b86e907a50836ae8820d00ae4ada106ce5528ca18ac0d28541070105be81f802b1caa231403d82830c560a1c145825704be5744ad884b70bd213f438180c30af60bc45758b110c36015c1068769150605bc2a98d2f161e1af4981420d9caa0cfcb1a82f50eaa2f0a0b7c4b7150636b42a981c727920d4c62540578022016402b8c730ed258d2061c2fd256d00aea2885a3053640fc061816f2b6201ec315825f04ae0a2c141810518da1aa43518c15005615744d5880b084a149422794af09da1f1c2e296350c5601ec143828b01de232c15c83352d76579ca0781ad08ae083475b87a7291220949508f6c82df1c14536807a81871aa414d816f0e561cb400284a30cae22e42e293db04be030c81f807b020a03f432b84d10fde)) (q (ReplayFast.packedGroup 6 0x184c33a842f085616941c9840f06762a244ac873f0ff90e4e1c9820712fa2d6418480250e8a0c749d58a0a872719d421784210856486c30986010b4a0c241148025040e001418e828d034e0e542078ded213e4bfca928745172627a49d5895886e70e4c0fb434180b22f0a184c60b0c1230ac103822900ca14cc03d806504ae182c30483af2e1e0c1ca7d8503259d0c1e144974c845306d4103860b045d081e114828701760a2c039842b1bee4ceca1f86130842081c12b830706110ceea938b9286130a1c05d8a3d01de4cec2f3854116660ae41a68ad705aa276c3ef4307850e081c11480bb051601cc2158df7267650fc309842118560a1c05d933b0516549c18384f90e5a06241688380860f001499d828b004a0b4c7ee854105a22ccc5b4872685a71184bb342d1984a2b4c1b38c76840f081ca7a4229851629ba103c28b0fa506d6655810b85165302083c369070103fe1dd82d2816b001407f84e90c2617fc30781f528de306c40c83088163041c048c091261200a472d870f15a23954058831d09fa5cf2058c0b10052396c72a818d04ba01ec56892c90e1e02440c086dd0726042c38a84a71e3a39e477b89251e2102c601482070e46222c3a58d75016a024498480052aea537472d870f0d92134405881b51bda275c3c2824b04c506d60148ad10e1e13f4b5984b70ace1d2c6ba93090d7606d44828a09175e58e45c541b58ace4c2427e85290369081e0488029040e14a411497af190e2c12114c229063a00a45d342298122081c29484fd26125cf2103c0290e1d02d600280b500520b4432182e0816b019405a4091a61200a411480910a52081a048d309000a15143128307016a098430185fb012244744f0893d09a10c1e98485450c4a0014168cdc30c0617ec1a04229af9e56b2103c607016907c612489dc8377133c78b41b192fe01bc5064097812e027c22941a79dca44fc1fa8ee8831f08c402d863282ef57648f9933d17a248a20acc75706e505360a68a4d1d8d05361ea83ed218904fe2d482db2a1100965b28a15034e05545888025164604f4190935f16ea06ec0d38a1516ca0094591813d02aa2c44190935f16ea05645a0814d150e0cec0ac8b41034e28545b28025164604f40aa8b1106424d7c09f4159834e28545b28025164604f40aa8b1106424d7c5ba83850e86063c9cc8333150e12dca1d84fd02ed00960128b65142a069c0aa8b11040e08a45a0818f150e50743fa878b064a06c425b881102b1063e192866d283a1fd43ed82d10fe621fc3fc879b0e86144437a818f03e2241a0d8c1b10eaa28540d38155162208a45a0941d0fe621fc1038b650cda50ec6858cea845306c419787c8840f06c40d38155162206ee1b4835f150e2cc44568b4e8363069c5b28155162228545ba854d10ae1feca0e8b4103620da432a8a86836328540d3815516222d942a688570ff650745a086550921055650a8155036105de0d38a1516ca00944c381df10ea1fe4429854d16ea1fcc43f87f51062438c28d8b711a7a19a417a83a116d505565b281a703762dd40bb8155150e2854bd79417168106ee0bb8155150e069c01289870abe2d043a181bb16621b0c1038307063a1a5c114866908390cee2928b4e860f069c361855f16821d0c0128987142a077c43a87f310fe1bc4334832d0eb908a63aa86b2840f069c5b28505169e20bc5b841bb8abe05545438025040d05de0aa8a87034e00940bb8b4106b62cc40dd820790060a320ddca1503632d942648a15164605dc0d38b410e8600949da898682ef0554bd78a8682ab069c0128987142a077c5b2817706ce0d845a08b31029a0cac5ba95df1646153409e884f0f1620440aa4177834e2d942888a1503020ae4012898703be23ec1c088fd1b0a05dc0a68b752bbe153444d884f109a2cc43c587950442063c61381b102c605840538b7102aa12ac0348c0b2552230c024904307da40ea0bbca1516ca069c0128b4102ee2cc4406816716e2466c1464177834e28545b281771681069e0d38b4116f2081c54381bb16220d8c24841bb834e2d045bc8207150e28545b2802503762dd4aef92e30b6e2cc418e869b2bcd06ee5bc86811c0a2d3a0d3cb79034e081c543814d06621a041838ac2834f2de40dd81c1037e081c5438b65029a2dd428695df142a00944c38b1109220d7459886cf27724aec95a93d715f60dec06982291646069c09e83212c72102cad68bf916e108a6197904d04ae36b42de8bc483772de41038a8716ca05345ba850d2bbe1d4450a8025000a499418e861d065e2c442488b2306ba58e459889cf08ea1b3c0dd8ace840f2d3c10381ad8ea207b40d64207a612577c5ba856716ca00945a08cd91b2a13fc5a789cf26e62dc20f8c6bf128906b614093a2829b06046708b11029a2de41b48490829b589c5a74025804a0a1c5a0413f8f822dd2012cb65004a06b45ba4025870a21ac3a484c7004a0c7419295e71622053454392e325b22cc4427884b2c5a20c441a813f16d505364358025064a2c441c2814d2bce0c74263854703c2159c5bc961910ae1fec98e835b09a258b4598402583e2142c28684ff004907c6379886a827f21ac09f8749070a3564971813125ee2c445988b7111b2579a0d6cb6503e61d54435855d169e4cac9e28517150e2de45b88167101905de0b2880c829b) (q (ReplayFast.packedGroup 6 0x2248ba86e722ee0da47f482dd1609064604491750586411c031909704aa3d8cb8187a7242e1c642e68191010e0fdc2008c4524aa45c2103c063040e425a10fc2c3208e45cc6c78ef70c6a28ac03190972aca0f843d4915d0ec2353ca73907e840f099413882068113018c12b909680c7448c031917500ca43ac11d82c3208e0b1c002808922ee087c36e8abd15aa192c85f916d0032338c1a28d970b860a8a10fc06322ea087c1308f62843f0b0c823808922ee167c031917500ca43ac1638de1006602143af87a70f5e1eb43d488250eea21bc3f08761043e4abc95885690ada17442e991730cde171c39f82910c7e21c493780af1b0e0d9c3b582fb064d087e16190470066021404491770ebe1ebc3ba8335043e090cba380ae8487018c8ba82c3208e02248bb875f0f5a1f8443787af0eea1e9c41280850066167c03290eb058e02bcaa38d87030a0d841ac9171084a459c42480d30aca0c9c19484c90a79087e0319175066a0cdc85f821f0586411c04491770ebe1ebc3ba8033048609bc212824684df0194161826e84870cd4031917500ca1f2419b90bf043e0b0c823808922ee1d7c3d787750f4e485c0199167048609be5fe8cb70561090e04280a3015e528c0c084d30e01087e1619047011245dc3af87a90ec2167c31a91730032171c2da8bff20fd0226031917500ca43ac1619047058e45cc51589cd0f4e1ea4412876101123d8c10f92af0ad2090c31a85c68487018c8ba82c3208e02247b1821f0486019487582c722e627343d388250fca459c38c87af0eea168c48c8247aa8e45c2121c2c3208e019487582c722e627343d687eb0dba1c141b8818722e1087e19a83370a0242fa044c06304c245d2031c2c3208e173c20d8fe900c63bdc89184d50202022487582c722e627343d38825048e4a8400091671c120fac8b8408980c63bdc26a8fe9002e385a031d1230586411c20d802f0b360b8c87582110f4e209428185cf0486186c123808900fe003400387ad0fd61f443d98fe90a363d8c0208de1058e379c10f90bf02320a5c159856b044e41fc137806324de0e0c8ae42b38586411c017859b04221e9c3d9804103f61e948b98ca10b6641fc031915c852f046487582c3208e0b1c01782f323de45dc1cd86e7056619245fd421f858e091c044800b000e090c370829705320bdc328821f04dd0e6e87582c3208e0b1c017859b04221eb43f5886f22ee1b9c1b8818109f10b8e1619047005e3fa42e7859b224613c415c82d505c648f485f917707361e9a278cfe90a363d8c891801700820b0c823802f0836173c2cd852922ee45ccab287a7104a1ecc121826509e241fc6b782f323de42fc5c3920122d914a67f4851b1ec6448c00b80410586411c01785cf107a0b343d3839b0f7e42fa28dc2c3208e106ca3988250f4e55948b945038586292c82344f9a24601048bb82c3208e13e4b5091711b9645b220dc2c3208e140c8bb841b21d60b2c64b87ab10ce173c949912289f3066c020972e883713e420d8f632aaa3fa2281c4f9066a14066a48fe889f342fc19b912289ab0b0c26a44f1a2e657641f0915c88370b0c11d858885873fa49449177008e097c8ba8253212e173c891825d1ec613c4875818d021242fc874833528e62094432929282131b9c16183370c9a106ca798181021113c612f917522464a248bb86e72506094c84b85cf09e213e485f864d141d13e6944831d008e094c16c90e91caa50643df44f1859245dc9448fe889cf323c4bc4475942e0d945004463961228341928b3888a725cc0128b0f15d6238446e8776885f10bc54889ed06462a32217c42f13e60c7c4f7442f864a0c84551424b849634e220ec8a31071104e73f8e6f1d16193c74b440f8382073c0a28c8483b707940ed896c8817318c75e411b82362ee21eac55506e50d0e0b68b6307aa0cc44bf834302da28343ab80250826103c34a80ff126e034c23397a910a247f4205441392fe05b41a1802505022bdc53f80d306f6119c3a28a0d127e23cc4778b5f2f52489c0b2877f16590f560b68b63068629fc1a1807d12fe00941ea828115ee2d1c3098b0907020d7459688f311de2bbc27e877687ab0d0c03e8b67020e2c221a1c97f004a0f54bd7828115ee2c241a18b67035a2d1a1a1c8ef11e6186c3a28181168e1dec5b0850119ee1ddc306834287ab2d8c0b6c3d502d9102e0d880f682db338403e840b02da0e02207c28115ed102eb138b4687ab239c5a343cd83ce118c2a8889d17e10ece6df9394874b01941d0c18d04c50e560f184cb2dcd0e4e3c781a68613521c2d2946b081d0c1e54d8a9509fe2a62028d03d1dca41e489f802f00a21cd2114c3cd200d081e8b9907f2a723bda039cf891e6e402cb798fa680cb01940398229040e51ac3568cba840f0194114820707660e92032c28900c9099e9a1801880cb08a43ac80651002155a032c0650056182c114860904ae099c3fb970f060e53ec35686610a62288c16a8c8c84cf00ac12b86090c161ab49a1807d2e1e0c1c8278266845340fc114830914dd0cee4ac89850a1e2622114c3091bee0c243e9833b04520694a95867484530c2411482070cea12dc01285e90b4a1084a938b93061e2564542921b03ce1974538433b867608a433a842f085630a430985a5081e16e219dc5e9040e0c2411480250772) (ReplayFast.packedGroup 6 0xb34772406380c60ea40dc8f1d1cf20a0c99d8f1f035e3a9407792fb0cd6150c43e87af1e22021424584930eea3ae478a8f19015a360464587c50b22060495d9753246d06e60318e79035e3a9401b80ef00ca095c7698eb91dca1d8c68c406384c202f406081af1d4a3c7478f85a1006e3b9403182cd24861eb443789bf1e2a5a8474641af84ba06bc78f859d01de39e4129825f006a018c75c93a71e3906be9448e8c81c708440718e3a834f16642c991c483230a1c8b0418b922a11845f2418581765d4a0b4d2e70701057e3b487312cd216f414d414b882a105c2ba88c8828f40ac1ad82de82670ae476d8f2b1cfa3c4c0c6866b1d5104a610b8128825b1c942eb974b0b7a2352091c8a1078e048c3c1411b95d2111204fcae10d65009e03783cc803f5cbc03e400da27e1b9c8e3400b809e0124a9295272f0254a4a96858d0aea15dc23d8027001604b4216841f003e47247bb9061238a46a410780871b421e9c93a818106c220943d987d101de4a840d790ab1e3a003404f90cf095654fc0c8409f8092123c0b48386803f04b437390631ef246ac2e28033100e06041b08517258e46d45c396ed0265002e027802700ea5494024952d08f65e04a9385770b1a54a4005842d083e052c00f809f1e8a415c2e6808725262194434921710de100426992c72e16416204fc04f00ea5494024952d08f6002ca949781085a007c20f814b2a4e16340a3401faa4a0124a949781085a54b420f814b1eee41848e291a9010e49d407781af1e3a057c0e995f6801b4714006826504e254e4841400d9b0a0942005c0272a4a0124a96847b2f02549c2ba858d2a52046c21b818b003e47248e09061238a1d7c0c380330f4e1eb45d087eb000e002c006808506e242ac19a8d8109ba09c4841401faa5a012408d9525004e11eca93858d030a418c82e8ac7003e0cd41b887eb0fda21a444085f70ada19ba00fc0752a5a0014a92804908f6009ca94870f0236061482e8ac720c65e04a9384370aea098c04f8d8123e209c41418b6716262a242448dd5250a4164268807b003d0616a929781009254a4a9695270b1a062c21b85752e064cd401987a70f5a15bc2e787eb030a470c8e390ad030e2e841b8800700160cd426e8d8104e242120c5cf791e8a3ddc0a3cc970f56219c0a385f68237062c08d4191a58e46ca08dc0492a524704bc0952d242654948e4802708f6549c2c6820f0f5a21bc6e5811b2365062ebc0842300925494a96847b2a4e16340c590630846415c82e922310d221bc08d905909125c820c5cc970f56219c9e385f70b9a09548504027aa4a0124a96847b2f02549c2c6952900a63b948a1913f207a450410987ab10ce009c0c58f570846488c89a418ba282061699a81478ada2af2013d52d207a5494024847b00a63b9489f82130f56219c3d787750f4e485c01795292282450c6e297812a4e15dc2c686e5227a10b420f81471eae44d428b83f71ac2021cbe59247258e076444684d70c96062c1ce87930b62009a0b4cf772352336c830415f957a192c7b78abd006615b43258c452365052e8e48f79235631f48314075aa4a01d435b412d9c260eaa03ac0652a4a508472d815f147a04b40a5816900ea46f482d91b70dd22b5458982d5219105a6024920f0aee549449f86950d621d5c0b483cf11824b1c43184c518e105a6032831d16722d9c5b18e13110d052e0298392825b012490785770ae60ec451e9525085a04b402981a6825b0194a108e5b02d20014096851f207e4b1c0c287e9188e2f740a58408825b019470b812d2d422f740c2415f947a0194a928cbb05f2057c494875528425e0421688fd0412396c2ed8185830a24fc17c928709764f9a0c2c075237a3c5c82d91bb1ee200bc37384df193102be2c7906080c73c749558ee4809f02248ba82c322e6018c84b904704aa3d8cb8187a70f6602bc1328271040e41fc2da8225009e4adc7f440af9fd2018c84b9123011245d40c286e722ee1b7412a80af086a360419a843b09fa027c1618719043e28ac8238d4d22da2e1c85f834723de0b7457086970946006465489c3148648a41e290eb05ae06e491b82c7007655cc229418580c6425c12a8089015e10d46c08335030a091c0c08fe92a86018c84b8255011202bc21a8d8122ea0b0c8238f632e060cd40c280ef0f5a1fac891821f2ef20db20c2c08922ea0b0c8238063212e09547b18c990ada5c0c3d787750f4e1f44891917315ca24e40c08fe9030a42fc160829c830b0b0c823807d05720b7455e9176815f02248ba82c3208e018c84b82551ec65c0c3d588670f5e1dd43d388210f661c6489191730322459c800941b09a602bc5728939015606040c381850306090c003808122e23fa42fa8c990b22046431c86370ada172c8b6847309360de4650941f20fe3bdc1f0933d22b902be03190970322459c6c08335200202248ba82c3208e09547b197030f56219c89181fb015e17d423f8247030e2d44579816b0eee2d32123c0ef011245d4161904700c6425c12a8f632e061eb43f59123043e5de41b740af80c6425c0c89167283617e46c0808922ea0b0c82382551ec65c0c3d787750e32448c37386eb22ee45c41218a7b015e001c7f4808922ea0b0c8238063212e09547b197030f4e1ecc8b991ef03320bcc650907f0032111c6094243a246))))) (q (q (q (ReplayFast.packedGroup 6 0xe041128509037a204c02741bd84520a2c0cbc3a90379064e0cb8193091908a6109822926d6013a114c209040e18d4113c3a9044d06f601c81bc844f1e8c3d5886713fa58aa112c5f1059a52e2109c2550425087e0cf8f0884270824107c03b040e18d42e04209806a3e2400580351b1e0fb4752403584ba00d2103c18f040e002c8064207841202ac18e80bb0752081c6fe84108413063c104910a840f02eca71818f040e3c72104c3ed207e3c72103cbff2bed02ee05d83a91b1e10fa05dc3a91b1e0a1410380bb0752363c33186ad040502ee33483a9006a063c2d6919f2efa3cf43a993570d62188c3128293017619a40c7919f26ae0ea401040bb87923274008955701a102be2ca80ae806b00d4aa0828b03a500d601a828501763c84103c411034f576400c40bb806a063c66f4035851202ec0c78035238a28f402783ed1e3900d601d8a3d009e063c0d3818d0c6a081c1448253017658ac01a952107f5081e51e8289017610fa0fdc18f17d5076e0c7826283a7366c00c41bda722006201dc1bd03a601e401d8f3683a706e41d48059003106f60dc83a92c3d06e60058f368357145c21b418f831e182c133419f90123c141ee8f1a8323564c00583db1d19063e0c7802b17fe01943fb8410831f17f403280051c8d04fe01e811f0c2656b209dc3f31f21047e09793428223115c232897c807b160400285a500ca4d0ca96952b022200f44e786010b92196c45884ad1af636ca01ed46b0f8216949078015002254aca968111076a4d0c1848581000a0194300813b027e047c5e588ff197616143aa84b70aba070c2268c89007a18bc146403d8faa3c1c771803d121e30dc4d48389276a11645f4413faa5a54ac09d806505e104ee2d2952b2a5a0444a8485a5076a54aca96946b00ca15ec09f4139aa563414088c7f728d604eca43806502220bb408181a5031e271c09c418faeba521c0d2813b00ca04441768103027204fe3e09487034a16042f495f5243604fc4d0899312ba314c4c5872925ae186c710413f834a17a4232934317ae2e8c54e81db2afe1d0c1b392d7179e03c40d5413ba90e1604032811105da040c12b800702762eec90d81890bae0a1cbb7872d000e06941a792e702be194a09dd46b29e904e65c98a728223044403282e70c86191447b86090fdd047e2428cbb099e5342088c06505ce4d0c3098c690b4a1084a35811f000a2b8471786870cae521c0d2938100220ed40818257069e04444e387c1182a25841e58ee2822306945c98381153e2a5454c85050221047ea3594870b4a019412b83b526864cecb6e8a6105ce0d340328613000e0a1c97381410ca5040e032952b01c70e041be83e2815b0434028409b938e127c5874067a82a063a031c0230026092a007c1390276003a01bc165037900c62459004801b00fc402400780c6013c00383ed006e018c006905f1eea28ac0038031009e019c14196dd267603bc55892331aa64fac00c86630302469c8548d81227e0cd4805807d16d21a2ca3491b116e62e1c8f78c5680c70034003803701de018c04d946b0752002c82f8f7500ce390c07187af0eea35848d383c1083e20748d8409b80c6003401b800701de026c05695650f5e1dd4081842b083e3ddc70591a88207001c031809b07c251ac8cb846f07ea46ea056d46b20c1026e2c78063001a001c1d4800b006e03bc7c48f3707c2354c7fb8fff083e11bc1fa900680c7001c0338037050e0ea4031831d0016402c0cf828b29ea0fd45c9802514f21e845424063800e00dc03383a900160a1c0cf8b9320120f8ca7a9359160216e2006d52d000e00dc12f825301de013c0d38031009e019c1f6970f2c56587c8e29273274e0cdc36e800d027e315a02ac10313aa1ef45124037818a03041458a7b05060a1c1308af3004a2cd430d80372e9a0d9c1b18b511cce2c1201bc0c5018229ec0038067261e0fd4b878cd70321001e003804f14ae001c0058e8d000e013c01f9529000e002c8068037000e013caa080ef00c6107c02a8f7520be29948d34055800e013c0059541007e026c143903f2ab601e402a90368137001c027800b2a8200fc04d8287207e556c03c8f5100ab015429d938105e1026e003800b009e163c01b8063083e03bc6a98ffe80c7001c005804f2a823e24003800b201603bc79b8b9315c900de00393d1009d001e01b83a9207e56c4003809b00c602ac02c8079007602b45588229005616b4b6b81af023e3f220d7d4fd09a2101c388411f807634bc14395fd023d02b604d80ab00b201e401d8f8881570ea400c409b875201ca003c0370752001c039c3bd0031001e01b903f18da3e2408083a90e3228acba1828301de1e8c3d387af00121ecc3ba8d2f1e6e3e64039900b1aa602ac1f485b5200e3ffc0038c7b0d525d64113809b05e633ec32c4063806e40fc07e8101050e0a0c1d4800900b234bc03c803b01de0f8cb9f8d6900c62744afe8d730bce36042264063ae7e35a464084ea806f06bc752803700c6030406280ad1e3a29ec14382551dca3ae42e78b3506ce3112056c26100c706bc75285a101de39e4031825727d63ae2031c0631cf20a0cb6e81af1d4a16841d480ef1e3a5c1c75c970317de354c3d38007170a565433187b30fa2360469786ad1d1a0cd47578dad1da60a648f78ec480c706bc7528f1f00c6) (ReplayFast.packedGroup 6 0x4d3a081c4612e35038614380e0820330bc9c796a914690386252800d248a03740c283c905160094006818500ca001c356808126d23b8c22b8f0d17021b9c5ae407381e20194131831d00e6003414182872dba4cec003828b0ae615f407081f3030a0ff42528e1d14d238b41a882d5004a040431d8f0c8203003400380ef13b204ca070c101001a0a1cb6e933b02de001c14580252e6a0a2c0128065000e038449e893f2296136c082410181020a2c012806504c6003414182872dba4cec0b7800702060404085c01f0c760fcc77741038afa001c1288d85061a5c6c1c0410180ca001c14580050d5a0734168857301c222646bd845081e303c42be8573001a0a1cb6e933b02de0014080810314a2042c00697530516009400380fd0102439c9b4845714fa2d741b38b3682170a2c00680250ae615f400296dd14a20a1c99d816f000e03f48738ea1020b118498241038202098c078857d0ae6003414196dd2676001c14580ef1a5e16f408181f316b5040e1fe8ac9144904060808d2f024e0062080c0f10afa15cc0398287001a5b7499d816f000e0a2c0028a510102184c07e919d0856160439394f505a2194a07ec28b004a001c006845708c2503cba9921c81e301cc00280f111720202078c00d000a03c4087807305060a1cb6e933b02de098c07e81030b16179408041038d0601fa080c28b004a3a8400380050b164b2c39393d70bc22e0c59989c321ce129422d40fd97ee01e42c585dd2e7d03c6039800d05065b74003828b01de001469780f9046608d4922868b003603c4131827d16b503c6003828b117204b43e74081800e003425f407f985a0bc2039c57f001a01fc040933b16d215dc14396dd02de001c145867b05d2317c14794f5004a1184039407f8102003499d8b690aee160c2bf8283050e5b740b780ef05720014032826307fa360412881f310b210dc03f8f7b1be65d347ad90410a86454a040c57f001a0a0c2c1933b16d20204032826304a25b741fe81f31b0215dc0b780051ef619ec6c282ef2c962f32040c00d26762da42c182872dba05bc145808104c62434bb7843c81030034141933b16d2160cb6e816f04a2004c01196c30cb65cba03cc00d23ad00fe1a9834d05b63952019c009005f1a5c16b95ed001a34bc2078dac801b00bc68f800d006600243aa8d088067347c003802f118a1af41de930127b600cc01f846105e24dfa039c7d9167d00fe14580248067347c01786b7000e1a1400695b12e86347c017828b118a062435e93db036a00cc7e594c4801b347c017800708d2003446286bc801b4f44006841f020a3872006d3d1020a003468f8469024e00fc03c955b2a825d0cae89301020200bc0038e3f086e1a1429285171c2e05fc6ff831305d61da429c402f820203c4040802b00e6040cbac83bd28a210ec06197432ba2041407e8d1f0d461aa44e1836b0bbe23dc272817d0db6303491b84cf294a2b84397802e8207514400c40f1aba2041407e808128a2001c14581b52e2e1aa470e84cf14ee0d0400c4081800e020425286848103020425280878216001a040d5b105064c0407094511a3e0204150893d172e062420388ff0ed214da040d3011a3e02042528d1f010e24fc1ec4087a94a16fc68f8c3d28a2001c145802508c248749bf872f18e21a32040cb971a6101cea2884348067529c70784a10ae606ba017caaf05ce48944e182f080430fcc00fc01f00420e040298206803f0084039913f003e455c09f970e803f5c3c00f97990066410c2cd8eed00e6009400f91370066410c01782110f4e485c89f825508ae35fc849401f806617a400f4073831e455c7768033208601cc7ae82552126173c31a8d1080e700cc0c780a3003d00ce1c08081006501c60c7813e806700cc0e9802180e601c40108f5d290e00847ae91572086166c03880531dda00bc10887ab10ce01c4022936b27764e04211915122b2533c89b402180e2028c0398021003d02062d5952680e701c42d59527070101c6b87912b01de04047ae807104ae097c8499707208501c60808073003f007c1c04033a27e44ac1f38eec8043019402990431dda00b48729343084244dc89f808701e2095c84985790baa38dc1658103066a0e046a49158803f410c8ab859b1eba44fc00f9093140601c477680532255007e8ab8f5d227e410c104907b003e00cc89583e71dda008468f8ce880670c7489f97030f5e1dd42cd80331b9e014c77680f11ace493cb8e893902c602041f8839303ae1ab4247826b22b242e409e8be0841309c410480532bb23b8a00fd13f1eba410c8ab97030f5e1dd4104805300923bb46b381812a4a007a104d13f22560f9c77693db0031081e6748018837b1da49538a82832f063c5294193831e467a05dc18f1e5102be0c78f3c8083151401a40318062403a01cc033005a3a9201ac18f007202bc01a905f04c644fc05d82b9058e0b04884900b219a010400b87be817700e40578035031e471485485cf20be18d4a5d40af8072095405d800b201500e6104820f042608241038635007202bc7d38a4b1d1902be01c82130412081c31a8227001500e601c828b032e002a01cc039019a0a240c782130412081c31a8fa70702173c4fe94bb10da0ae43d885410f46477c0274039831e084c1048207006a02bc31a82290072389c0c98fa70b9e)) (q (ReplayFast.packedGroup 6 0x1c4e34233800a4842118c007213908a60029074844f001445c40cf800e033a112c0051151084e00288a284230014bb1420f800e52fa106c005113108260039622840f001c7224205800a1ef20fec007051907de00381f683e7001c4ab41eb800e26620e9c0071321074600389a2839b001c4c941af800e266a0d0c007133d067e003894e8317001c4c04189800e25c20c3c00712f50616003897282fb001c4ba4177800e25620b7c00712f1058e003897682ab00142c5414d800e256a09fc007131504ce003898c825b001c4be4127800e274a08fc00712a5047600389b28237001c4b34113800e25fa088c0071369043e00389e28217001c4de40fd800e265a07dc007134103e6003898481e3001c4a540ef800e253206fc0071329037600389548193001c4c440c5800e2692060c00712c502f6003896c8167001c4a44087800e257a040c00712d501e600389e680e7001c4c7405b800e26da02ac0071375013600389688067001c4e44021800e2672006c007130500264dc8007800e0034010807900420024003930903d600343aa87e71c3a4c84475802f87fe1a245474021800e0034043957300b500260398007800e00240da80c5005e00cc02682870012001c010808108c24d8a026c04d050e01540868490809b003499d802f00ca0132004c00d0166037cba9800926d217bc3a7828b017a11bc3f3811b151d02f600c800d0166491406e975300122c5c2f740b380124da49b581f301f6301c006843e80130a1c0f980091c39020614581fd09f500260108081001a0314ba9933b001207cc017800d147a00645348662801300242a04081805e0084559974d031a06840044021800e0034010801e80f3149493b404da57601340e64055805e00ce0328081074100be017803300aa54941f14055816600cc145802f00aa001c462807900e61c6c0c4841f0842083401282d3022501e602a805b8d0a001a017c033001a02cc06282832dba0a1c02a80fd1b5a00bc02d88c5205a4e02019c0b3018a0a1c03c803301f902ce143828b000e0154b808a090f9600cc0598323031502ce3e580788103094c0044073801a0304497405b8d7a001a02ac0552a5a015412e800d267607cc3f396dd1576006202ac07303e600343aa8e1d05060154922805b01f208e4004830080ab0a0c03987e7267a07cc70e8205018a02f405980551c2a0a2c0629717000d01ce07881f3000e0a2c14380ef1c3a0a0c03980c5017a0304059825504c203ecb8b8c0714ee02043b483e28103397cb9782e70a6219eca7d867680e71f9c1458025000e0034ba9808101924da4a668dd508ae2c6c59b8b5516ba29f40398b56820b27a44568bc881df1a5caf680ee81e303c41458025000e115c006975316a503c60628b4681df003418a831902920474266403786ee00da03dc753288d014e006807a803f014c74f971101de28f4790801f19be055200fc0531d3e3b9400f863b04be3bba077c05304be3a7a029c01f1dca014c12b8eef0c7609542e08e7280a75c3c759801f1dca014c777807101de521cb798e7280a7014ca92838080a7007c75985cf1dca18ec77894bb0572014c1628381070e3afa070d5252d29035e0c7977c8157063c1704077831e035c1704075829a430485e83e11d8101ae2188903087500f6004803d00f6063c146818f00ca1f2411795d900d64d0cac9804e80d7063c03287c9045e576430984e9025a070c228806a807b095c004828104ee09e401e807b00e900f613c827704ae0024bdf80770b4602ac01e83af003102ae004807a80ef019417892d500ca0bc4bdf818f007a5c5c055800a80eb505401e8065000a170c8f9872f054601d42d28a4f2e1d01d60c7948f01d100f603280050c22180401e84510b8647cc0bb95d5279900f6bdf8ee30c260ae40c780192b261c4c01e8581085606e4614818703a22e8201dd3e7147d00e6004806504ae03840c7802500720a343e4807512e2186c01d407580ca1f2403a8af91426034c0c7802500ca17a418b8781160221dc5bb873f289501d60c780250e8a079c03a861b004e27fa03ac18f004a17a4350930a80d7063c01280c900ca1f242f4803b00d62d645bb873f01e101ae0c780250bd2079c3508e328077063c01285e9130a1d1431f887710a615444a54039831e002412b80e1007600942f48265050227740288077007225e44be89850c3207a446d930b10f2061c25b8e03098a25643318075055e553201cc9dd04ca063c01d8065004a00e4580810502162cdc5ac8ed307ea156201cc03920be42a478d9081010a01ac2b0410b820a2cdc5ae836706b629f45958803281d04160c780250bd218640828b43167e1cfc0f3930b0ffa0ee40cf4105831e00942f4874701e31ff41dc819080ef099402889dd00ca03c403b8019182a2b8a03bc9dd031e009403283a9023e002ca3581a517262ccc53c8a7d17b21d1c06a89e900ee29d2078c0f1023e0c2462440f180ca00648eb89d1194903860c7802500ca08bc3e4828d13ba0442039c68f06e9002603980e11a5e0022070c0f1050601cc070832d29aa08c2070c07301e20a0c2b995a480e703c403980e0820709440118d85056d0386070828b004a0194003800d02160a2c012832d00ca0a1c00696dd267605bc003800502064f5c47f81cd004a53142308a130992) (q (ReplayFast.packedGroup 6 0x1242088c6790cfe0a4c01280ed15ee0834ab4821f0052044408d88cd11a22ad456681e504061d1c22f8257049e2b6212bc77f0a9d044610f86790cfe03b4149802515ee1a04106956900520d8c48f86ab1246044460f845f049e095c5b1424fa70e2d1a112ca830e763024127822484af1dfc471423789fa1c32113c6790cfe0a4c38f4091843e1a0401486cf01222a545c88b9b06b21242048c091043f0a24173409180521b3c340809104061242048c07d0121080e1ab8363154d07ae1ab836313e1073e0c7874c8357063c9344129831e06aa063c0c70251001633f8004839b0194ae741a3806a07f20c8c18f15b904d609a87b682b3063c3234141831e5f5209cc18f1bad04d61438078824f1be442e41238e960e3201ec03d2629034615f84b08007122400140c3a77614b43874099809e080c5b9848b144101e6187807900cd020e233829519f101e6029803984c2097c01c40678056030c01e80650132231409380eb192a04d402986010c22089435987570246020ca0a83091caa47dc2e182271c22034403382ab0e7a097c03c84b71e1e1b1411b82830bd6009c2908b62826b02640328e55018600f401586010c22089435987570246049ca0a85c3044e020c70880d100ce0aac12f8079096e01f4973857b1df5049e04c8065018600f43008611044a1acc3ab81588247063c09181fc8187030c0158123050e0562091c25713b9030e04184cf267a0a1c015818f282a07f204cc02b031e026431880c3050e07f2061c08300ca00ac04c8c6b0b465424318820d0e5a12dc0c785e904be095c09c92a303fa13a456f81bf0b72312c03e82fb0269026604186a90ec901e6038807900a6019456f807d087d01e603c818f045d01e6041807900e200640c78755099e09645708767294a10fa03cc09900f201c40c78065046a014c06191d70592149a04cc09904fa030e02980712e1d026604c807d00ca14e4271838080b711b402d4099831e026401585e90562030c0c2846517622f5c54e957f0a220d9c9be8bce8187009423281ea813307342328ba280f300ac041818f00ca37543aa84cf03de375c99088c50eba0264bc2402b8056063cb8b8403018601c404184cf09460c2c17681a30a1219b4091807908b2320a091c46508ae049a061c02b031e184cb8b402b84c2020c01580c304be048c03281410eda196c21f93430c261fba0a0c0c302822e4c0d28a72828351ac21f80c38282019409192150022073c0618190839f27441e4857f25d10506091838700ca48540098141007a24d46cc89d1003105060918387242a004c03e818f261207bc1829371126a2ff2091c25f039e1d54091855d03de01f403281c10f8205047e44089831e0222091c08328d6073c2aa830100ca0bd43aa821f0246362c58b8018824751ac0918a2903d62ed41a48bbe8247013c018812300310c060e78065182a0c04a35870506172b841e280188603073c04180650d521f042ae81c103de01f41f1814180ca0502143c0650f91087e0328f4c839f019412f8f4d0106063c25b85e9004a2c1c0c2830b161d05660c781fc81070c3402cc06500b2168c943803d0c02056202cc0830c26110c02c4083831e07f410f818f04ae019495381cf0106097c0298301069e3d345738392843f01945cb87550ec9073e03281cf14ce01620e7c08300ca48fc2d18601050e434c99e81c1039e063c032977500a62e5c2288403043d0c3e309803c8107020c187969d06190c3e00a952900a6198a041c08300ca299a041c083061b019435b4083807a063c032865b04ae4a9c5cb8a83157e089c11595fd01062b8c0fe422b845607f2180cbd308050bee01e84252bd509be2338d772f5100f60c7803d0113019405a403d84c2097c044826f007300f401c426f80560162044c18f04c24d0ca6080890f3a14cc3da84f3259d02260c794c100b2097c12b806504b21db456f852f28321c8461a405980ca1adc9a185a3031e01945cb826f291e18546eb826104b2022400c87c30cc61eec1c78059054619f2044c18f298202240328b9704de14cc3ce91b707d246fa033d1f300cd0be60af83e285ef270c179c0ed03f90abe15784b484d71884114420f8b7209ac498934e82d7116462641359fde3e3c1bf83e2812b4c2409a8e27041e1d3c04a816b24c249e45c4857d0d4619fc0028a1b07bd0bc671386ad0cc50b1eb8282c681231aac1c04007800e024201dc007007501c6003807085df001c213409b800e026a176c0072be90bae0038a3685d3001c2734005800a10720acc00502b10b9e003834281ff001c07f42e3800e0f52170c00706e50b7e003833a816b001c05a40b1800e02c20a1c00702850b7600390ba85b7001c34f42d7800e5f02169c0070901023e003808e85a3001437e42cb800e0c3a049c00701250b1e00289e4858b00144e541a3800e068a161c00708ed0ade00388268363001c0d842b3800e1b42158c00709050a8e0029284854300148594179800a05e214ec0071bd90a6e00287068533001c52a4297800a1c2a148c00715490a3600383ba8517001c22e4287800a220a141c00711ad09f60038dcc81cb00140724279800e51f2117c007045d09be0028bc684d7001c62a4267800e3292128c00718b5092e0038dd8848f001c6244243800e343211cc007094d082e002820a846b) (ReplayFast.packedGroup 6 0x10e00480430be619fc0258009008607ac01582270cf21a043a586ad099e0f8c02a81fd0ed227441054055809a1be43968055058a10ec218958b088e0a6202ac6cb0d9a1be4367872d1bba098c04a861f03f9012e11386790cfe0bdc025404d825e0eba025c043001217ca021c04b008601e4015822700a6002433f868100521d2c38686cf0d9a4a9c026826500aa1cccaa8806b05e1015620180ac809b089c0fe404b80521a04113804300f200ac02980090cfe1d2c38686cf0096562c20181fd021a0994028404b801201e43a5870d0d9a1b3c33f829b2e0a00a4340822700861ab40f5802b00a6024433c82c7045626b40718bbb09c230a4556850d060d010e03c80090cf219fc3a5821300861a8c4e180050d9e012c6bd82c7012e09c49c7404b8086084c4e182270cf219fc0fe80eb13ba562c36f404380f200243a5870d005619fc36780430096554409382650cfe554403c802b044e014c34080290e6608bc056404b80264e02021c6cd03d6089c004809100521d2c0fb81fd12160d2a015c67f0d02086c02180470096005433c867f0d020134351805507ca083401540558e96002433c80150096011c0218053012200a438686cd08fa121c02a859707da29ecace8fd280ab002402580430875013600480910d0200a43a580590e1a327c2608cc9087629ea010c681001219fc33c820d00565c12004c11b001219fc33c8111052603b407d81fc801302cc09081110012008433c867f052608340148ad301fe024407684fd0cd21b745428a7d004a2fd416580570e8a249441540218cf219fc0888293041a100c010835d0222080c00480b3005203fc09084fd00b60134004811102420084059820306ba016c33c867f05260834039808116420154ae080dd165d0206190873880e7034c1bd802901fe044430b87870f1a49bc8fe826d0ed603d411d821d0306037402a825b027a2f6a02dc02901fe19e433f80ed15f2024433c867f052603b410684fd0a96213c3c5815715da0154ae080dd037a2dfa02ac32f11ea36b2026c0d30a9621448fe8316801302cc01081210cf219fc088829301da083430b84fd01221a040148669009a00240608ad301020c94443400981fe0d8c02a810b184a024c099811d0e8a152cae280d9109e212c062881b105a205c1dc8497088211ac1fc8dd31a76016c004404d8cf219fc088820d025a02cc01480ff0042048434086790cfe044414980ed041a185c27e807302c60ddc1ae8ad3017a053404080df0a9603643a2833910ae206c913826907720134043832f05c901ce059802901fe048433c867f02220a4c076820d09fa01cc06e40df81fe2b4c0a683b3010101ce201823b01be043c1d9807281bf08ec06f93950311037e3e688530a9203e206ec6790d02072495a832f037e0e5a059c021024219e433f8111052603b4106861709fa024401486690dba03dc05980ef023e07cc1ae80d901be115406e828d0a961d14985884b105649bc40b93950ee6110207bc0df01ed03ee84687c881ef048433c867f02220a4c076820d0c2e13f4014845501ee27e44fd89eb13ea079c3a288f10ee2034c07d40f78042048433c867f02220a4c076820d06ba03dc52c88bb117a287451d851314b503de0ec802106ba024433c867f02220a4c106845502421a04014807d01da185c38284fd0cd21b7406a80fd143e29ac2a5884f10962144416926f102e47f424c9395088203dc3b9855a81fb19e433f811101da27fc27e86790cfe0444149820d08aa185c50980d503b203f2010c6790cfe044414980ed041a185c27e8681005200844f6819f1462286451381d901a6117c06f8a2f01fb1d14a8288f101f70f8440d40df8a462822010c0210d0200a4539402182421a0433c867f02220a4c076820d0c2e1cc427e80910cd2075c10880fb01fa04fc1bd80d9044a2eec0d0854b0e8a213c425881b106220b441a83b9092e11ac06f851d0042223c0988137096a06ba112c52301bd084610886810a462c12108c6790cfe044414980250d022c3c0dec745004d04860488681037a048410884c7161d08460de8681140104862918a09096e4a1c04884bd037a12dc28c852302221cc433c867f0d0200a45d5974d2c1e04841088507086506f60de82038cf219fc088829305e506f60488029037a2bfc5f941bd896e4a1c1ae8111096e2afc33c86810e62024449f84ef037a233c66992ba837b28142638b2e82231bec3408029148601f41f186fb148604443e4874b0e761a5449f81bd0a3a1a04014811100fa1d2c37d82890cfe1cec34989c3150619e411282bb0405089652187c9138609e480341bd8d0200a4088807d0e961bec52187c90e761a5434989c3150619e433f81bd057624fc101c2ad1f7106f6bc48681005201f4048822d161640442368b0c822319fc37d874b0d02089408886fb0e961cec34a89c3148602443408029152e080c55684b9037a0f62101c0290a465d320f5c681005201f2088c67f0df61d2c39d86951386290c54180910d0200a4088835706c608945548aa1063e0f6425e81ea82231bec3a5873b0d2a1a4c4e18a431506024433c867f0d0200a411282ad156e01f429c82bb085e3ee41ae84bd14710246048874b02221a0410f8a43150600a4531853882231a0433f8679041a00ac048874b046e044408dc6810052)))) (q (q (ReplayFast.packedGroup 6 0x199c0e084790a2e4e0a02ac75902b2188431181910d5a357432d828902be1f52019c053005e1d6402a8011006501560298663270236e2019c0d714be3c22017c023096e5f5c28b8053250e00d43ac83ef07e20f5c06b819102b23c2c45f88a1279609aa011ca0900aa008a015c8f700125eca011c023006629ec0f7805302821d640ac97752706188c26783c5005d008e1448239166a2824015831d0046035c0048059234a319202cd53509fa0162019c0350056016c1448b350ea6282418e80bb02ba2d1c42f816b0065016e0c0828909220024559402b806a008c01580e900b500ae029802a804701c4011405b968a11640c34023804217e401181da8083317400f402380820634011828500b61064009801b1b19016e2be8575124d008e1448041031a008c009841906661d4c36a85e32a0d008e020818d00b6052c51e85f90042559c10d85730aea15dc20c801b00460a24a7d81cf06660ad434b831b079208f49e492e71bd1016e1c585752ba21062020d2c900d21044313805b008101a60c795d100f501160ed802180a6008433180d7008a1d640a08069099e2282034c0210031011606b8035148e092a010c021019a4daa010c04500424dac0c980d700d602e4142806d0eb201cc00e82bd052e55540344073aca201a69b5842d00da4e0c0df8069051201ac0108077065a05a2036d36b01720a24035804501ae00d421680cf004228f403b806d003a01cc03f808105a65944196889718d210a41454081803a0b840bf853f065a4b9c52e913080ff01ac144825501ae00d403b834f053e1b4c13e838080e7039466e406d80da01c631280ae80db4dac03580450172008417082850326023c1198c3b015d01ae022825500420c7403b8289066602bc31182890c4208a425b8d5d01ae0a143a9926b017600d4107892919121a9c26c406981ae31fa010c021032e1d4c0fd80d709da095403484112bb249ac26882e529f62902034c4ed0ea6056446281fb0d6a169c6f1807d05120be2010c1970ea601a40229381004101a62678411267a006202dc75902b101663ce933f122501562648b4680a307f413880cd04c5000e8cd81fc80033b4c02d80691dbe016476680711dba014476885cd00aa3b6400f86eb1d3a0b3494983e30006531c4328ed50002485c4608d511265016e028805500b23b34038805b04ba10da034c3e300b23b34038805500a201a476e8edb0b1e3b4476c801f0dd609547588c010816237a034c43725f2165a028c01f00aa3b6402c8ecd00e23b741f1804900b6108c7388edb0b1e18ec6ed886510da20943d880511dbe12bc75e9475042a01a2028c0591d9a01c476e80551db218ec6ed886d0f621d7c74e8dc91d7a15c4028406980a23a7202dc0590f963b3202ac3e3003e0164766805b0b4e01241db8ed105fe3af476d94971ce201c476e80551d3a0b04327405b80b23b3402d842d0f95016e1f180591d9a012402d806905724854068406980b63a7473880591d9a01c476e864f1da2107c3e5405b803e016476680711dba015476d40598752475a02ad5412592107c7688d8910ca20941f18dc91d7a0234028c2531d6101361408757009a49940e081a71b59013663c8cb6809707c40fe404383e25d3400f403d899212ca015c7cb0821003e30d80d306f6079cb05826f0cba1dc4041884b10ae01a4036926f25321dac2e78085001e022c01488f8801f09a412d8d6f001e1ee2014c0d302ca05841224005800a1d2caee402183261aca004c005001200841cc80b51d41008603280051cb6508400280652d661c7c004800500ca1c3c014852309a21d2c0c68021106e02c41718e5b0d92399cb59820106620c7414e803d0482100c015403d8e6609dc0658c3f0bd900ae25b869d013237aa014c0b1000a019438780091cce5acc3a588c7031a080419683310e3e0a7428a97170052081c17582a880530994399974d00a100860048005004202c4a96807e8043002400280651cb61c3c73386c90d96036ca10818d00ca4eec171826323e21ffc2f64009800a022472d94210042014c004800501121c3c058874b005232dc60b802b075254b4061803d0786107c11a82d703723c7478888071d4900ae058807d00a610fa014c0210e9600140448e5b01621c3c72a82e3063a01f400484fd0d961b3cb5980292a5a030c04d826323e202a2014c053021a5c3a010c0050155002600280891cb6508400280890e1e148c26780050112396c31e8053001202c403e800504725c9c5a34009899e0014524804d025e16941d8846f103a2e9472d870f2d66004c38a918f0156112cb8b40058086002400286cd026900160218021001200149538134800b19e40259381002a11f433f95510012010c010957903d6014c3408029000a0b5c74992d7060d001602186a500121a04010805915de2afca3f957903d600ac113805b000a4c94627893e8097010c0048681004201645778abf28fe55e40f5802b044e19e433f804b0d4a0a6c02a9325127e583c1df805b880624ea02ac04300420024abc81eb00a61a0416b945b1d21012e0f580210012024495f97890695008602180090cf219fc35186ad00420f9456281230f92070c0258d7b0dbd012e01089c30d961ab402187c900121a8c1f28c0f044e014c33f80290806012c03595510389012e63c8911259d) (q (ReplayFast.packedGroup 6 0xa0a021c03b08de0ea4005807d0a4a008201dc07d00760154bc088c12826045c08a84f70a4a2e3a01dc053007600140d486ad093900ee029804704ba097c79082532512372473b8e751d6a01d46d881091bd1003e01288e9030e003c579402f87a259fa00bc4cf27b64cf43aa80190012005c0178059162e0f2c02185bb2a4a00ec00a8063054610f202cc8fd00c201740f787d71c39010e72a8bc2805f1d540048d8b0796286c04f4017802e4cf400c80430aaa00bc03e8d8b09464dc458b8b7b002900be017832d15c62f9c124827304ea210451a814f03aa161c6484043a7b64cf43aa8019001238740df81ef00fa23f416a802f162e0f2c5e18885253e55fc021401784aa005c571802f00f9010e11c804280a32f4c5ae404f88ce009c4439351063a118c72b835b2c5a2cb2026c4c916c500b60a2814905a24f22013cb35005a3754013402d82de0094232816f140e00b45938009168629e45998165167208843cb87990f1647f401fc1df036e00f2016c015233600b4013c027167d00b60168a79115a2cd2016c02502de119459e8b39140e00245a186c105d2014c26482fd03762cea013c16f004a1d140138a0680574cdc42687950a1e35b2014c171007e098a00dc8ad03de05c48cd8885280e200c1248125054a1cac396801b148a09fc02f91f32bd238ac16882af02720b64131401b81ce0b444eb4005800a006c00c8b0280372c140028dd5004a061400d802b18b1006e0148b05004a1d1c0c28005001255fc00d8a2913da072c516851102ce350200dc185004a006c3a3802b2f1e1fe43c08317036600a4539880d161100ae1c280090a8100a60048b12800b2c24014804d16060014016802500362c3c03c8009009e04fc0e8888726260d6c01581d2809f00b45758005161e009400d804d160607a4be488570ff638949a88029001201e4573802b863a5b5412487690e561c8439683d3013a0b44131802b1ca900a60148a72809b0a040168aea806303340f693dd1ad6208c0238049050218ac1314005809a2c3c27f850b005201e40188a9f153229ec366800480632c3c012807900122ecc0e88941019a00c41fc840500ae2ef2016c029161e00b427e84ff00a2013c09a86cd175a06b454c404f80a22c3c016850b00522ecc54f877b1281013658784c70a160024519402d830a009458782d711e100a60048b13009a2c3c2868025009e23c40ee801b2f92186c42888730c820fb401683f50ac6143447881dd2f9221448fe844f014e21cc3a2944b109649bc94c85cf010a07fc30d884f105a00a2027c02d161e14340ee802500365f24426879503a235b40e9402d830a0cd4587850d009a009430d81dd00365f24428887323fa212c937884f105a1d1494c844f11e2512c32081ff28e602142e7802d0b1e20941f688650bee131402780298a1a08fc24a839f0051013e0ee929312350136575800905022c0c58781dd004a006c28697c910ae1fec9a08b128063147c0b981a509ea230421c400180a6000200dc465030900663e487c106620194004804d0a4a01f40298019250e1ab41c08509003611c421f952d027639fa00dc05305ae3a5c74a86e70c76006a00cd287003201342928053066201f40b681f50eb61ab4267817b006201640274019809a1494029833100fa4a1c356801900b354b464382d71d19013611c8a09009a0c740c380251632077c09e846502a60a043c6866515e50136197804c80733414bae803900cd015629683a900aa002c284825d00b20ea402a800a80b301547c4805526d6108c21694870f3e403480486e51ffe17349118c4510da37bc3d8903f221a325a02ac05526d6108c02c802508ca115c0964059a436005202ad36b085a1f04010405184ca0052025c745275501160f083910fea1e2c0ad931e8023004402840038022000a01dc011009500d6008803a80670044177402580220092017c0110539008e008829080430044117401d8022531200dc01117ad005600881fc8027085c10c80bf02a900460388011049600d2008c7590176008c3ac8021031e004c008801b03260564310941127024d5c00a83310089005601080230026006c0c7875902b21884a08801d0066133c008920f0aee4ae400a812903264e049ab831d0c460644017803527861e2402288d500b20acc3718055163e4f9c376405980461d640ac86230c42011446a8191006600840c780130036504400e84cf0022483c2bb92b9002a04a40c9938126ae0c749e1802f006a1e240d880558566050c371885f05b5011601180330042063c009801b0eb205643109411003a133c008920f0aee4ae400a93812a5a035c45093c311fa014c01780350f1214240228055036219b416d40558042063c74a8e971d1239bc19e8e8a808b014c010818f05ae104a00ac02301ae1d6420f81ab2c2a4e0a009c0230eb20564310818f03221a640c980d700662c5c9e180192a5a004c9c0920f26ae15dc00a832d008a040c12681792852460200ac75900662c5c0c781910d32004c144819300324e049ab80532a5a0ccc3ac8023031e064434c819327861e240108ee304c64b9c44f86708027008c02980192a5a1d640ac81930066133c009801500920eb4149805526ae0a243ac8159052618840c8819301ae016415396930089016619980590986011202cc0230542) (ReplayFast.packedGroup 6 0x46265832b02fa04f410f822307c2010c9aa86690746062a007c0310002002406484cb03f20014195817d027a58bc10f400b863a0cc40fc8004800700040048031004a000c010800b019203e439f8551109e1e2cbd78655000a05f40ab821e801700c4029800b00de007a005c00100060024018802505025ebc56f865500660c74005804b16ed002e06980250c3600343bc926f04da08ec002835f0e822cbc5a681710b5e03340ce4003803200060188025004e07840018755001600040079323265600945a384650071003e013801306ca00140018001001600943a3800900621194037800f00224c7c9f680d3003600ca007c00f00a600c40138323063a004c1b280050002002458c8a4f0f965aac34580c70409004e004800f16a1004603784c90089003e0008dd5000500060058027001200c40128015001e15045998249002200045448b25205604f405280508003009c01881e1004a003c004854116660054124801106ce29d419196f10ff21e0400582dd08ca03cc00080a30749003e0058031004e07840129323001e119401c8a7e801f00c400480270006002c0078013004a0784991801508ca1fe43c087f50f16009c00b957f24360fe419f803f16c1005e3fc87810fea1e2c01f8034802700940f093230ff21e043fa878b08ca00fc5b3400f80122d44013803103c2003c53d802526461fe43cd8015002634fc6b68b4b23362ca2009c0091595003e013800f06ce29ea007c00916a1003623283168017000c0058dd5030d002e00a8031004e002406481770226203400b8165001a466c0b14003801200c4001800b16ee009c54293410ff21e6c1b3800f000a4dec1aa8b6f002601f40b440138fe249bc3fa87db01f2009401686d9051e0b3c3368b62801f002c5bb8027150a4d043f8926f0ff21e6c1b380f903c200940078b21027a004c01694fb182234fc5b7401396ee4d043fc80f9004a414c5978bb7006e08ec06980d500662f4c5ac400f80162ddc0138a8526821fc493780f9004a003c5978165101a2d8a007c02d0021002e01381e1004a003c1928323000a004c123800b24b64c8a009c02703c200943a384670b72153c9a8884b166649bc0168011164a4d7453a4011853e1a2c0e3834c801f009c0f080252de21fe44298049001703242a681128007003c03c8027001200c40128047000603e46188c71019a002c71287f50fe21f74937802d1a5a50641318175051e0a7c396821700462c8410e8302801705c49eb95c300f20c74008921c8007011c0048031004a002c49f84c716ce044c9f6804f00065da2005c0270062003c00981a3019a011c03c80091b2a0c74192800513ae007401481470d2e0274020802f04e234d40058dac808303340128263042e307405b80a1081a0fe402b88e516ba0104595401d8062009c19280050012090c40182668027011c0078079004e0024018802508ce007406482430a16131c1b281712a6a00149eb8b69063a099c008d6ab17b2004c00840478042009401380310e8e011c026825100de0112026c03109960132023c031008e0544029801e808f009c01281e126465ba407c803916c5003e0138009004a06d402a8005169a061c5a8804726ba5cfc53d800f149e387c989400f8062200c6538b49001d00b611d8249253200ca005c02d0622002c15140558062009c1928047836a00243f1400f836a2d34476800e8077034c14080328063016401280f100aa284c233803b116e22d40048a17006227a499b802b140a0a043bf803280630164004805500f25ebc14080331412011c0184059804e009407880551426119c03c88b7116a01640048a17179211d49ae89e914120334506850b110e1ddc18e803300530924014405980120154509802501e2119c01393130e6e285a02ac019004a002450b873f01e2009c0f28a0900aa5e3c6ea89e900b2284400b8a0c80b300940048a170e7e03c428b957f1846282a02ac0270012285c1b38104809316e494a4047800a285c01280f1142622dc45a84fd252a1ddc4268a0510fe1b0c1af86ef141900e63fc878100721fd2021c3f507da1262020c35b26a100ee0f381e301e100ce00a803300322be2019c01515ee27fc0c4803314e21434012874508ce079c2a7885123fa213c01cc78b007d00ce57b803315fa06b4579403393fe1534427878b13fe5ebc32a800502ae2bb2017c72504ea55c400a4017a6821fe43cd83670a2234fa005c0630029001e01d8017006601f401d84d10952161c250819b1b16002c9ed8005000e1ab4017803904960f24945827a807301e42238435036a02645a3402f80f200cc03e86af007613442548587033606540cc800b1b92485413181cd056e09cc0808449077e2482003c03300fa00ec26884a90b0e128403c80070336002c56f802f13a21dbc2238119086a3d7c295402f833601e400280391b9247bc974876d0afe00bc0da4039800a00e4223937704962b84858403980f210d464d81b50e1204ac870403380fa362c01d803309a2128403c800b000a0e9c5a380390d5a0b0a01cc079074e2d1c50481b515be224c1928b348067005c01d400b8076015423780392a4e15cc021800b00fa504c21b81ef26ee2102005c3a90016010c01d952d08de00e41c38049270201549ed8005049610dc202807d00665f3c0208cef00de))) (q (ReplayFast.packedGroup 2 0x7040698b2f0d160034590877d043e04f43c5803c801f00c4002806f0006014c004800ba5fe007a003c00500420004018803b183100160008757004200c4104800300a6002401280c901f205dc16f873f09961544015884f02c620c441682810066186c1ca800b001e00440028369020e08c400380e12a0d) (q (ReplayFast.packedGroup 1 0xc4002806f0006014c0008009004a1cfc003800d0662002a006c003004a1cfc0038a850062001403780010eae0824029800f0502007c932803306c2) (ReplayFast.packedGroup 0 0x20064004802500062ddc3a280068007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35495 : (runProg 6 (evenMask 217) (s35495,get4 s35495 0) p35495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h36 h38 h76 h84 h86 h88 h94 h104 h106 h116 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35495 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R (R Z7149 u10 10) u116 116),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5677 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2789 86),(R Z6574 u104 104),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3849,(R (R Z7380 u104 104) u116 116),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5067 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2137,Z5834,Z2137,Z2137⟩,⟨(R u124 Z3004 124),(R Z6735 u10 10),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u88 Z391 88),Z4378,(R Z7664 u116 116),(R u88 Z391 88)⟩,⟨Z1357,(R (R Z5223 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2351,Z6054,Z2351,Z2351⟩,⟨Z3215,Z6846,Z3215,Z3215⟩⟩,⟨⟨Z671,(R (R Z4778 u20 20) u84 84),Z7759,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5453,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6254,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z7041 u10 10),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3697,(R Z7168 u10 10),(R u65 Z27 65)⟩,⟨Z935,(R Z4967 u76 76),Z935,Z935⟩,⟨Z1956,Z5726,Z1956,Z1956⟩,⟨(R u127 Z2834 127),Z6611,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z244,(R (R Z3907 u20 20) u84 84),(R Z7461 u104 104),Z244⟩,⟨Z1264,Z5115,Z1264,Z1264⟩,⟨Z2217,Z5865,Z2217,Z2217⟩,⟨(R u127 Z3063 127),Z6754,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4526 u106 106),(R Z7688 u94 94),(R u65 Z449 65)⟩,⟨Z1397,(R (R Z5243 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2384,(R Z6103 u10 10),Z2384,Z2384⟩,⟨(R u127 Z3248 127),Z6870,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4823,(R Z7795 u116 116),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5538,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z6402,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R (R Z7071 u10 10) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R Z7244 u94 94),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R (R Z5003 u38 38) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2001,Z5751,Z2001,Z2001⟩,⟨(R Z2884 u24 24),Z6654,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4110 u76 76),(R Z7594 u116 116),(R u86 Z287 86)⟩,⟨Z1293,(R (R Z5158 u38 38) u106 106),Z1293,Z1293⟩,⟨Z2249,Z5978,Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z6808,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4694,(R (R Z7716 u94 94) u104 104),(R u15 Z524 15)⟩,⟨Z1470,(R (R Z5265 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6151 u10 10),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6900 u10 10),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4868 u38 38),(R Z7828 u104 104),(R u79 Z743 79)⟩,⟨Z1809,(R Z5567 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2635 113),(R Z6494 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,(R Z7106 u10 10),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7276 u104 104),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5041 u76 76) u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u36 Z2047 36),(R Z5810 u38 38),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2955 113),Z6698,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4199 u20 20) u84 84),(R (R Z7636 u94 94) u104 104),(R u79 Z335 79)⟩,⟨Z1329,Z5179,Z1329,Z1329⟩,⟨Z2327,Z6011,Z2327,Z2327⟩,⟨Z3186,(R Z6829 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z619 15),Z4756,(R Z7738 u116 116),(R u15 Z619 15)⟩,⟨Z1510,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6202,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,Z6992,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z764 15),Z4897,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1828 36),(R Z5601 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2739 113),(R Z6541 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3585,(R (R Z7126 u10 10) u94 94),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R (R Z7154 u10 10) u104 104),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1901,(R Z5692 u106 106),Z1901,Z1901⟩,⟨(R u86 Z2794 86),Z6582,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R Z7431 u116 116),(R u1 Z206 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5072 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2142,(R Z5842 u106 106),Z2142,Z2142⟩,⟨Z3018,(R Z6739 u10 10),Z3018,Z3018⟩⟩,⟨⟨Z406,Z4419,(R (R Z7670 u104 104) u116 116),Z406⟩,⟨Z1370,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1370,Z1370⟩,⟨Z2358,Z6067,Z2358,Z2358⟩,⟨(R Z3225 u94 94),Z6851,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4783 u20 20) u84 84),Z7765,(R Z692 u10 10)⟩,⟨Z1619,Z5510,Z1619,Z1619⟩,⟨(R u113 Z2538 113),Z6270,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3433,(R (R Z7046 u10 10) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,(R Z7177 u94 94),(R u65 Z34 65)⟩,⟨Z960,(R (R Z4972 u76 76) u106 106),Z960,Z960⟩,⟨Z1960,(R Z5732 u106 106),Z1960,Z1960⟩,⟨(R u127 Z2846 127),(R Z6630 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z3982 u20 20) u84 84),(R (R Z7471 u104 104) u116 116),(R Z268 u22 22)⟩,⟨Z1273,Z5132,Z1273,Z1273⟩,⟨Z2224,(R Z5883 u10 10),Z2224,Z2224⟩,⟨(R u124 Z3109 124),(R Z6761 u116 116),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z502,Z4542,(R Z7693 u94 94),Z502⟩,⟨(R (R Z1420 u20 20) u60 60),(R (R (R Z5249 u20 20) u38 38) u84 84),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2394,(R Z6122 u10 10),Z2394,Z2394⟩,⟨(R u127 Z3252 127),Z6880,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4835,(R Z7801 u104 104),(R u15 Z726 15)⟩,⟨Z1712,(R (R Z5552 u38 38) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2576 113),(R Z6422 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,(R (R Z7079 u10 10) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7252,(R u65 Z70 65)⟩,⟨(R u86 Z1051 86),(R Z5009 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,(R Z5792 u38 38),Z2022,Z2022⟩,⟨Z2912,(R Z6663 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z291,(R Z4154 u38 38),(R Z7613 u104 104),Z291⟩,⟨Z1301,(R Z5162 u38 38),Z1301,Z1301⟩,⟨(R u36 Z2257 36),Z5991,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3151 127),Z6817,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4733 u76 76),(R Z7723 u94 94),(R u79 Z555 79)⟩,⟨Z1492,(R (R (R Z5279 u20 20) u38 38) u84 84),Z1492,Z1492⟩,⟨Z2475,(R (R Z6160 u10 10) u116 116),Z2475,Z2475⟩,⟨(R u63 Z3274 63),Z6915,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4875 u38 38),(R Z7832 u104 104),(R u79 Z748 79)⟩,⟨(R Z1814 u100 100),Z5573,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,(R (R Z6507 u94 94) u104 104),Z2700,Z2700⟩,⟨Z3536,(R (R Z7111 u10 10) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3814,Z7286,Z146⟩,⟨Z1142,(R Z5050 u76 76),Z1142,Z1142⟩,⟨(R Z2054 u38 38),(R Z5817 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2965,(R Z6706 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4217 u20 20) u38 38) u84 84),Z7643,(R u79 Z344 79)⟩,⟨(R Z1336 u94 94),Z5191,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2331,(R Z6019 u116 116),Z2331,Z2331⟩,⟨Z3196,(R Z6834 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z630 15),Z4762,(R Z7745 u116 116),(R u15 Z630 15)⟩,⟨Z1519,(R (R Z5299 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u49 Z2514 49),Z6211,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z7002 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1832 36),Z5629,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2753,Z6547,Z2753,Z2753⟩,⟨Z3595,(R (R Z7130 u10 10) u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R Z7158 u10 10),(R u65 Z19 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z4932 u20 20) u76 76) u84 84),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1912,Z5706,Z1912,Z1912⟩,⟨(R u86 Z2798 86),(R Z6591 u116 116),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R Z7440 u94 94),(R u65 Z225 65)⟩,⟨Z1236,Z5104,Z1236,Z1236⟩,⟨Z2150,(R Z5847 u106 106),Z2150,Z2150⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6743 u10 10),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4494,Z7674,(R u1 Z426 1)⟩,⟨Z1381,(R (R Z5232 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2367,Z6079,Z2367,Z2367⟩,⟨(R Z3229 u94 94),(R Z6856 u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z697 u10 10),Z4814,(R Z7777 u104 104),(R Z697 u10 10)⟩,⟨(R Z1631 u24 24),(R Z5525 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),Z6290,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3439,(R (R Z7050 u10 10) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7222,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R Z4976 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1971 u104 104),(R Z5737 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6636 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4014 u38 38),(R Z7571 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1283,Z5137,Z1283,Z1283⟩,⟨Z2238,Z5951,Z2238,Z2238⟩,⟨(R u124 (R Z3118 u116 116) 124),Z6781,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4606 u38 38),(R Z7701 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨(R u124 Z1433 124),(R (R Z5255 u20 20) u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R Z2399 u106 106),(R Z6135 u10 10),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3257 127),(R Z6888 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4848,(R (R Z7820 u104 104) u116 116),(R u15 Z731 15)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5556 u38 38),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2596 49),(R Z6439 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z7098 u10 10),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R Z7258 u104 104),(R u1 Z91 1)⟩,⟨Z1075,(R (R Z5023 u38 38) u76 76),Z1075,Z1075⟩,⟨(R Z2028 u104 104),(R (R Z5797 u38 38) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2930 49),Z6675,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,(R Z4163 u106 106),(R Z7617 u104 104),Z300⟩,⟨(R Z1314 u10 10),Z5167,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5998,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3162 127),Z6821,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z585,(R Z4740 u76 76),(R (R Z7727 u94 94) u116 116),Z585⟩,⟨(R Z1496 u94 94),(R (R (R Z5284 u20 20) u38 38) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2479,Z6170,Z2479,Z2479⟩,⟨(R u127 Z3294 127),(R Z6975 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4880,Z7839,(R u79 Z752 79)⟩,⟨(R u36 Z1820 36),Z5580,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2713 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3553,(R Z7117 u10 10),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,Z7292,(R Z162 u20 20)⟩,⟨(R u88 Z1156 88),(R (R Z5058 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2108,Z5823,Z2108,Z2108⟩,⟨(R Z2988 u60 60),Z6719,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z366,(R (R (R Z4226 u20 20) u84 84) u106 106),Z7648,Z366⟩,⟨(R Z1340 u94 94),(R (R Z5211 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2341,Z6026,Z2341,Z2341⟩,⟨Z3200,(R Z6838 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4769 u20 20) u84 84),(R Z7750 u104 104),(R u79 Z647 79)⟩,⟨(R Z1525 u22 22),(R (R Z5304 u20 20) u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2524 49),(R Z6222 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R Z7017 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z792 79),(R Z4909 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1836 36),(R Z5656 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2775 u22 22),(R Z6558 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3614,(R (R Z7134 u10 10) u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,(R Z7163 u10 10),(R u65 Z23 65)⟩,⟨(R u86 Z908 86),(R Z4952 u76 76),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1920,(R Z5721 u38 38),Z1920,Z1920⟩,⟨(R u63 Z2814 63),(R Z6602 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R Z7450 u116 116),(R u65 Z233 65)⟩,⟨Z1257,Z5110,Z1257,Z1257⟩,⟨(R Z2162 u10 10),Z5854,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u127 Z3056 127),(R Z6747 u10 10),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4511,(R Z7682 u116 116),(R u65 Z440 65)⟩,⟨Z1392,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1392,Z1392⟩,⟨Z2377,(R Z6091 u116 116),Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R Z6865 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z710,(R Z4819 u106 106),(R Z7781 u104 104),Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5533 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6330,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3455,(R (R Z7061 u10 10) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,Z7234,(R u65 Z62 65)⟩,⟨Z969,(R Z4991 u76 76),Z969,Z969⟩,⟨Z1975,Z5744,Z1975,Z1975⟩,⟨Z2870,(R Z6646 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u86 Z283 86),(R Z4078 u76 76),(R (R Z7585 u94 94) u116 116),(R u86 Z283 86)⟩,⟨Z1288,Z5144,Z1288,Z1288⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z6786 u104 104),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4654 u106 106),(R (R Z7712 u94 94) u104 104),(R u15 Z513 15)⟩,⟨Z1455,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6143 u10 10) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z6895 u10 10),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4854,(R (R Z7824 u104 104) u116 116),(R u15 Z737 15)⟩,⟨Z1765,Z5562,Z1765,Z1765⟩,⟨(R u49 Z2610 49),Z6474,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7102 u10 10),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7272 u104 104),(R u65 Z118 65)⟩,⟨(R u86 Z1108 86),(R Z5032 u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u36 Z2037 36),(R Z5802 u38 38),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),Z6682,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4186,Z7629,(R u15 Z320 15)⟩,⟨Z1322,(R Z5174 u106 106),Z1322,Z1322⟩,⟨Z2318,(R Z6004 u104 104),Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z6825,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z589 u10 10),(R (R Z4751 u20 20) u84 84),(R (R Z7731 u94 94) u116 116),(R Z589 u10 10)⟩,⟨Z1503,(R (R Z5288 u20 20) u84 84),Z1503,Z1503⟩,⟨(R Z2502 u104 104),(R Z6190 u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3298 127),(R Z6986 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4886 u106 106),(R Z7850 u116 116),(R u15 Z760 15)⟩,⟨(R u36 Z1824 36),Z5587,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2731 113),Z6535,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3561,(R (R (R Z7121 u10 10) u94 94) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3832,(R (R Z7346 u94 94) u104 104),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1162 88),(R (R Z5062 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),Z5828,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z2992 124),(R Z6724 u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4242 u20 20) u84 84),Z7655,(R Z379 u24 24)⟩,⟨Z1349,(R (R Z5218 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2345,Z6034,Z2345,Z2345⟩,⟨Z3208,Z6842,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4773 u20 20) u84 84),Z7754,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5311 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6234,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,(R Z7021 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z811,(R Z4917 u76 76),Z811,Z811⟩,⟨Z1871,Z5662,Z1871,Z1871⟩,⟨(R (R Z2779 u22 22) u38 38),Z6563,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3618,(R (R Z7142 u10 10) u116 116),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R Z7150 u10 10),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z4924 u20 20) u76 76) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,(R Z5679 u38 38),Z1897,Z1897⟩,⟨Z2790,(R Z6575 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z199 1),Z3854,(R Z7381 u104 104),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5068 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2138,Z5836,Z2138,Z2138⟩,⟨(R u124 Z3006 124),(R Z6736 u10 10),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4386 u38 38),(R Z7667 u104 104),(R u88 Z393 88)⟩,⟨Z1362,(R (R Z5224 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2352,(R Z6058 u94 94),Z2352,Z2352⟩,⟨Z3217,Z6847,Z3217,Z3217⟩⟩,⟨⟨Z679,(R (R Z4779 u20 20) u84 84),(R Z7760 u116 116),Z679⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5455 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6258,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R (R Z7042 u10 10) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3701,(R Z7169 u10 10),(R u65 Z28 65)⟩,⟨Z936,(R Z4968 u76 76),Z936,Z936⟩,⟨Z1957,Z5727,Z1957,Z1957⟩,⟨(R u127 Z2837 127),(R Z6618 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z247,Z3931,(R Z7468 u104 104),Z247⟩,⟨Z1265,Z5116,Z1265,Z1265⟩,⟨Z2218,Z5867,Z2218,Z2218⟩,⟨(R u124 Z3100 124),Z6755,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4527 u106 106),(R (R Z7690 u94 94) u104 104),(R u65 Z450 65)⟩,⟨Z1400,(R (R Z5244 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2388,(R Z6106 u10 10),Z2388,Z2388⟩,⟨(R u127 Z3249 127),(R Z6871 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4825,(R Z7798 u104 104),(R Z721 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5539,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2572 113),Z6410,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R Z7072 u10 10),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R (R Z7245 u94 94) u116 116),(R u65 Z67 65)⟩,⟨(R Z1045 u22 22),(R Z5004 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2002,(R (R Z5789 u38 38) u106 106),Z2002,Z2002⟩,⟨(R u88 Z2889 88),Z6655,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z288,(R (R Z4122 u20 20) u84 84),Z7596,Z288⟩,⟨Z1295,(R Z5159 u38 38),Z1295,Z1295⟩,⟨(R u36 Z2251 36),Z5982,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3128 63),Z6809,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4696,(R (R Z7717 u94 94) u104 104),(R u15 Z531 15)⟩,⟨Z1471,(R (R Z5267 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6154 u10 10),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R Z6906 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4869 u38 38) u106 106),(R Z7829 u104 104),(R u79 Z744 79)⟩,⟨Z1811,(R Z5568 u106 106),Z1811,Z1811⟩,⟨(R u113 Z2636 113),(R Z6495 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3522,(R (R Z7107 u10 10) u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R Z7277 u104 104),(R u65 Z130 65)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5042 u76 76),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u36 Z2048 36),(R Z5811 u38 38),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2956 113),Z6699,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4202 u20 20) u84 84),(R Z7639 u94 94),(R u79 Z340 79)⟩,⟨Z1330,Z5183,Z1330,Z1330⟩,⟨Z2328,Z6012,Z2328,Z2328⟩,⟨Z3190,(R Z6830 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z620 15),Z4757,Z7739,(R u15 Z620 15)⟩,⟨Z1512,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1512,Z1512⟩,⟨(R u49 Z2510 49),(R Z6206 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R Z6994 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z765 15),Z4898,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1829 36),(R Z5621 u38 38),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2743 113),(R Z6542 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R (R Z7127 u10 10) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R (R (R Z7155 u10 10) u104 104) u116 116),(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z4929 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨Z1905,Z5701,Z1905,Z1905⟩,⟨(R u86 Z2795 86),Z6584,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3873,(R Z7434 u94 94),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5094,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2144,(R Z5843 u106 106),Z2144,Z2144⟩,⟨(R u63 Z3031 63),(R Z6740 u10 10),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4470,(R Z7671 u104 104),(R u1 Z420 1)⟩,⟨Z1371,(R (R Z5229 u20 20) u84 84),Z1371,Z1371⟩,⟨Z2360,Z6070,Z2360,Z2360⟩,⟨(R Z3226 u94 94),(R Z6853 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z694 u10 10),Z4799,(R Z7766 u116 116),(R Z694 u10 10)⟩,⟨(R Z1627 u24 24),(R Z5512 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),Z6278,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,(R Z7047 u10 10),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R Z7216 u94 94),Z35⟩,⟨Z961,(R Z4973 u76 76),Z961,Z961⟩,⟨Z1967,(R Z5733 u106 106),Z1967,Z1967⟩,⟨(R u127 Z2847 127),(R Z6631 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3994,(R Z7472 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1274,Z5133,Z1274,Z1274⟩,⟨Z2230,Z5915,Z2230,Z2230⟩,⟨(R u124 Z3110 124),Z6763,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4550,(R (R Z7694 u94 94) u116 116),(R Z506 u76 76)⟩,⟨Z1421,(R (R Z5250 u20 20) u84 84),Z1421,Z1421⟩,⟨(R Z2395 u106 106),(R (R Z6126 u10 10) u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3253 127),(R Z6881 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4838,(R Z7802 u104 104),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),(R Z5553 u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2577 113),(R Z6423 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3491,(R Z7080 u10 10),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7254 u116 116),(R u65 Z71 65)⟩,⟨(R u86 Z1052 86),(R Z5011 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2024 u104 104),(R Z5793 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2920 49),Z6667,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z292 86),Z4158,(R Z7614 u104 104),(R u86 Z292 86)⟩,⟨Z1303,(R Z5164 u38 38),Z1303,Z1303⟩,⟨(R u36 Z2260 36),Z5992,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3152 127),(R Z6818 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z7724 u94 94) u116 116),(R u79 Z556 79)⟩,⟨Z1493,(R (R (R Z5280 u20 20) u38 38) u84 84),Z1493,Z1493⟩,⟨Z2476,(R Z6162 u10 10),Z2476,Z2476⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6921 u94 94),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4876 u106 106),Z7833,(R u79 Z749 79)⟩,⟨(R Z1815 u100 100),Z5576,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2705 49),(R Z6511 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3540,(R Z7112 u10 10),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3816,Z7289,(R u36 Z148 36)⟩,⟨Z1145,(R Z5051 u76 76),Z1145,Z1145⟩,⟨Z2083,(R Z5818 u106 106),Z2083,Z2083⟩,⟨Z2982,(R Z6707 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4218 u20 20) u38 38) u84 84),(R Z7645 u104 104),(R u79 Z346 79)⟩,⟨(R Z1337 u94 94),(R (R Z5208 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2338,(R Z6020 u116 116),Z2338,Z2338⟩,⟨Z3197,(R Z6835 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),Z4764,Z7747,(R u15 Z634 15)⟩,⟨(R Z1521 u22 22),(R (R Z5300 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2515 49),Z6214,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,(R Z7006 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z786 79),(R Z4906 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1833 36),(R Z5634 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2755,Z6551,Z2755,Z2755⟩,⟨Z3602,(R Z7131 u10 10),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R Z7159 u10 10),(R u65 Z20 65)⟩,⟨(R Z888 u20 20),(R (R (R Z4933 u20 20) u76 76) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1913,(R Z5717 u38 38),Z1913,Z1913⟩,⟨(R u86 Z2799 86),(R Z6592 u116 116),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R (R Z7441 u94 94) u116 116),(R u65 Z226 65)⟩,⟨Z1247,(R Z5106 u38 38),Z1247,Z1247⟩,⟨Z2153,(R Z5849 u106 106),Z2153,Z2153⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6744 u10 10),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z429 u10 10),Z4498,(R Z7675 u116 116),(R Z429 u10 10)⟩,⟨Z1388,(R (R Z5234 u20 20) u84 84),Z1388,Z1388⟩,⟨(R Z2369 u38 38),Z6082,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3232 63),(R Z6860 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,Z4815,(R Z7778 u104 104),Z702⟩,⟨(R u88 Z1649 88),Z5526,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2544 49),Z6310,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z7052 u10 10),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3730,Z7223,(R u1 Z41 1)⟩,⟨(R Z965 u84 84),(R Z4978 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1972 u104 104),Z5738,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2855,(R Z6639 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u86 Z276 86),Z4034,(R (R Z7581 u94 94) u104 104),(R u86 Z276 86)⟩,⟨Z1285,(R Z5139 u38 38),Z1285,Z1285⟩,⟨Z2240,Z5954,Z2240,Z2240⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z6782 u94 94),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4610 u38 38),(R (R Z7702 u94 94) u116 116),(R Z510 u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5257 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2400 u106 106),(R Z6138 u10 10),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3258 127),(R Z6889 u10 10),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4851,(R Z7821 u104 104),(R u15 Z732 15)⟩,⟨(R Z1761 u100 100),(R Z5558 u38 38),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2597 49),Z6454,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z7099 u10 10),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,Z7260,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5025 u38 38) u76 76),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2029,(R (R Z5798 u38 38) u106 106),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6678 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4170,Z7622,(R u15 Z308 15)⟩,⟨Z1316,Z5168,Z1316,Z1316⟩,⟨Z2295,Z5999,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z6822 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z586 u10 10),(R Z4743 u76 76),(R Z7728 u94 94),(R Z586 u10 10)⟩,⟨(R Z1497 u94 94),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2492,Z6174,Z2492,Z2492⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6979 u116 116),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4882,(R Z7841 u116 116),(R u79 Z754 79)⟩,⟨(R u36 Z1821 36),Z5581,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2718 49),(R (R Z6523 u94 94) u116 116),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3557,(R (R Z7118 u10 10) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3829,(R Z7321 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z5059 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2109,Z5824,Z2109,Z2109⟩,⟨(R Z2989 u60 60),(R Z6720 u94 94),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4227 u20 20) u84 84) u106 106),(R Z7649 u116 116),(R Z376 u24 24)⟩,⟨Z1341,(R (R (R Z5213 u20 20) u38 38) u84 84),Z1341,Z1341⟩,⟨Z2342,Z6027,Z2342,Z2342⟩,⟨Z3201,Z6839,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4770 u20 20) u84 84),(R (R Z7751 u104 104) u116 116),(R u79 Z648 79)⟩,⟨Z1553,(R (R Z5306 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2525 113),(R Z6223 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3376,(R Z7018 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z793 79),(R Z4910 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1837 36),Z5657,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6559 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3615,(R Z7135 u10 10),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R (R Z7164 u10 10) u116 116),(R u65 Z24 65)⟩,⟨(R Z914 u84 84),(R Z4955 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1922,(R Z5722 u38 38),Z1922,Z1922⟩,⟨(R u63 Z2815 63),(R Z6603 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,Z7452,(R u65 Z237 65)⟩,⟨Z1259,Z5111,Z1259,Z1259⟩,⟨Z2189,Z5856,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6751,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4518 u38 38),Z7683,(R u65 Z441 65)⟩,⟨Z1393,(R (R Z5239 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2378,Z6094,Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R (R Z6866 u104 104) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,Z4820,(R Z7784 u116 116),Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5535 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z6331,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3456,(R Z7062 u10 10),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R Z7238 u94 94),(R u65 Z63 65)⟩,⟨Z1023,(R Z4994 u76 76),Z1023,Z1023⟩,⟨(R Z1976 u104 104),Z5746,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2871,(R Z6647 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z284,(R Z4089 u76 76),(R Z7586 u94 94),Z284⟩,⟨Z1289,Z5145,Z1289,Z1289⟩,⟨(R u36 Z2244 36),Z5963,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z6790 u116 116),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4658 u106 106),(R (R Z7713 u94 94) u104 104),(R u15 Z517 15)⟩,⟨Z1464,(R (R Z5262 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6146 u10 10),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R Z6896 u10 10),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4855,(R Z7825 u104 104),(R u15 Z739 15)⟩,⟨(R u36 Z1770 36),Z5563,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2632 113),Z6476,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7103 u10 10),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R Z7273 u104 104),(R u65 Z126 65)⟩,⟨(R u86 Z1112 86),(R Z5033 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2038,(R Z5803 u38 38),Z2038,Z2038⟩,⟨(R u113 Z2947 113),Z6686,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4194 u20 20) u84 84),(R Z7631 u116 116),(R u79 Z328 79)⟩,⟨Z1323,(R Z5175 u106 106),Z1323,Z1323⟩,⟨Z2319,Z6006,Z2319,Z2319⟩,⟨Z3175,(R Z6826 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z590,Z4753,Z7733,Z590⟩,⟨Z1504,(R (R Z5289 u20 20) u84 84),Z1504,Z1504⟩,⟨Z2503,(R Z6191 u94 94),Z2503,Z2503⟩,⟨(R u127 Z3300 127),(R Z6988 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4888 u106 106),(R Z7852 u116 116),(R u15 Z761 15)⟩,⟨(R u36 Z1825 36),Z5594,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2732 113),Z6536,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3566,(R (R Z7123 u10 10) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3842,(R (R Z7350 u94 94) u116 116),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1165 88),(R (R (R Z5064 u20 20) u38 38) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2133 u106 106),Z5829,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z2995 124),Z6726,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4243 u20 20) u84 84),(R Z7657 u116 116),(R u88 Z382 88)⟩,⟨Z1350,(R (R Z5219 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2347,Z6038,Z2347,Z2347⟩,⟨Z3209,Z6843,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4775 u20 20) u38 38) u84 84),Z7755,(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5422 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6242,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3393,(R Z7028 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),(R (R Z5673 u38 38) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2781,Z6566,Z2781,Z2781⟩,⟨Z3619,(R Z7143 u10 10),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R (R Z7152 u10 10) u104 104),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1899,Z5683,Z1899,Z1899⟩,⟨(R u86 Z2792 86),Z6578,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3861,(R Z7382 u104 104),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5069 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2139,(R Z5838 u106 106),Z2139,Z2139⟩,⟨Z3009,(R (R Z6737 u10 10) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u88 Z396 88),Z4406,(R Z7668 u104 104),(R u88 Z396 88)⟩,⟨Z1364,(R (R (R Z5226 u20 20) u38 38) u84 84),Z1364,Z1364⟩,⟨Z2354,Z6062,Z2354,Z2354⟩,⟨Z3220,(R Z6849 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z685,(R (R Z4780 u20 20) u84 84),Z7762,Z685⟩,⟨Z1606,Z5456,Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6262,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3405,(R Z7043 u10 10),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,(R (R Z7170 u10 10) u116 116),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R (R Z4970 u38 38) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1958,Z5728,Z1958,Z1958⟩,⟨(R u127 Z2840 127),(R Z6619 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z249,(R Z3939 u38 38),(R Z7469 u104 104),Z249⟩,⟨Z1267,Z5127,Z1267,Z1267⟩,⟨Z2219,Z5870,Z2219,Z2219⟩,⟨(R u124 Z3101 124),(R Z6757 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4534,(R Z7691 u94 94),(R u65 Z452 65)⟩,⟨Z1406,(R (R Z5246 u20 20) u84 84),Z1406,Z1406⟩,⟨Z2389,(R Z6110 u10 10),Z2389,Z2389⟩,⟨(R u127 Z3250 127),Z6873,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4827,(R Z7799 u104 104),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5541,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6411,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R Z7074 u10 10),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,Z7248,(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),(R Z5006 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2015,(R Z5790 u38 38),Z2015,Z2015⟩,⟨(R u88 Z2900 88),Z6658,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u86 Z289 86),Z4142,(R Z7602 u116 116),(R u86 Z289 86)⟩,⟨Z1297,(R Z5160 u38 38),Z1297,Z1297⟩,⟨(R u36 Z2253 36),(R Z5986 u94 94),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3137 63),(R Z6811 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4710,(R Z7719 u94 94),(R u79 Z550 79)⟩,⟨Z1490,(R (R (R Z5277 u20 20) u38 38) u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6158 u10 10) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6910 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4872 u38 38),(R (R Z7830 u104 104) u116 116),(R u79 Z745 79)⟩,⟨(R Z1812 u100 100),(R Z5571 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2645 u116 116),(R (R Z6505 u94 94) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3524,(R Z7108 u10 10),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3810,Z7282,Z139⟩,⟨Z1129,(R Z5046 u76 76),Z1129,Z1129⟩,⟨(R u36 Z2049 36),(R Z5813 u38 38),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2958 113),(R Z6702 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4206 u20 20) u84 84),(R (R Z7640 u94 94) u116 116),(R u79 Z341 79)⟩,⟨Z1334,Z5187,Z1334,Z1334⟩,⟨Z2329,Z6015,Z2329,Z2329⟩,⟨Z3194,(R (R Z6832 u94 94) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z4760,Z7740,(R u15 Z621 15)⟩,⟨Z1513,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1513,Z1513⟩,⟨(R u49 Z2511 49),(R Z6207 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,Z6996,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),Z4900,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1830 36),(R Z5622 u38 38),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2744 113),(R Z6543 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R Z7128 u10 10),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R (R Z7156 u10 10) u104 104),(R u1 Z14 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1906,Z5702,Z1906,Z1906⟩,⟨Z2796,Z6587,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R Z7436 u94 94),(R u1 Z213 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5102,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2147,(R Z5844 u106 106),Z2147,Z2147⟩,⟨(R u63 Z3036 63),(R (R Z6741 u10 10) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4478 u38 38),(R Z7672 u104 104),(R u1 Z423 1)⟩,⟨Z1375,(R (R Z5230 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2361,(R Z6075 u104 104),Z2361,Z2361⟩,⟨(R Z3227 u94 94),Z6854,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,Z4802,(R Z7767 u116 116),Z695⟩,⟨Z1629,Z5520,Z1629,Z1629⟩,⟨Z2541,(R Z6282 u116 116),Z2541,Z2541⟩,⟨Z3436,(R Z7048 u10 10),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,Z7217,(R u1 Z36 1)⟩,⟨Z962,(R Z4974 u76 76),Z962,Z962⟩,⟨Z1968,(R Z5734 u106 106),Z1968,Z1968⟩,⟨(R u127 Z2849 127),(R Z6634 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4002,(R Z7473 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1280,Z5134,Z1280,Z1280⟩,⟨Z2236,Z5935,Z2236,Z2236⟩,⟨(R u124 Z3113 124),(R Z6768 u94 94),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4594 u38 38) u106 106),(R Z7696 u94 94),(R (R Z507 u76 76) u106 106)⟩,⟨(R u124 Z1424 124),(R (R (R Z5251 u20 20) u84 84) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2396 u106 106),(R Z6130 u10 10),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3254 127),(R Z6882 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4844,(R Z7818 u104 104),(R u15 Z728 15)⟩,⟨Z1757,(R Z5554 u38 38),Z1757,Z1757⟩,⟨(R Z2593 u116 116),Z6430,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3493,(R (R Z7096 u10 10) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3759,Z7255,Z87⟩,⟨(R u86 Z1057 86),(R (R Z5021 u38 38) u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2025 u104 104),(R Z5795 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2921 49),Z6670,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4161 u106 106),(R (R Z7615 u104 104) u116 116),(R u86 Z293 86)⟩,⟨Z1306,(R Z5165 u106 106),Z1306,Z1306⟩,⟨(R Z2265 u60 60),Z5994,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u127 Z3153 127),Z6819,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4736 u76 76),(R Z7725 u94 94),(R u79 Z557 79)⟩,⟨(R Z1494 u94 94),(R (R (R Z5281 u20 20) u38 38) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2477,(R Z6166 u10 10),Z2477,Z2477⟩,⟨(R u127 Z3292 127),(R Z6960 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4877,Z7836,(R u79 Z750 79)⟩,⟨Z1817,Z5577,Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6514 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R Z7114 u10 10),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z152,Z3817,(R Z7290 u116 116),Z152⟩,⟨(R Z1153 u24 24),(R Z5053 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,(R Z5819 u106 106),Z2084,Z2084⟩,⟨Z2984,Z6711,Z2984,Z2984⟩⟩,⟨⟨Z349,(R (R (R Z4219 u20 20) u38 38) u84 84),Z7646,Z349⟩,⟨Z1338,(R (R Z5209 u20 20) u84 84),Z1338,Z1338⟩,⟨Z2339,Z6022,Z2339,Z2339⟩,⟨Z3198,(R (R Z6836 u94 94) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z645 79),Z4765,(R Z7748 u104 104),(R u79 Z645 79)⟩,⟨(R Z1522 u22 22),(R (R Z5302 u20 20) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2518 49),Z6215,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3352,(R Z7009 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z787 79),(R Z4907 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1834 36),Z5647,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2764,Z6552,Z2764,Z2764⟩,⟨Z3604,(R Z7132 u10 10),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R (R Z7160 u10 10) u116 116),(R u65 Z21 65)⟩,⟨(R Z889 u22 22),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1918,(R (R Z5718 u38 38) u106 106),Z1918,Z1918⟩,⟨Z2800,Z6595,Z2800,Z2800⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7444,(R u65 Z227 65)⟩,⟨Z1248,(R Z5108 u106 106),Z1248,Z1248⟩,⟨(R Z2158 u10 10),(R Z5851 u106 106),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6745 u10 10) u116 116),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4502,Z7678,(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5235 u20 20) u84 84),Z1389,Z1389⟩,⟨(R Z2372 u38 38),Z6086,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3235 63),(R Z6863 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,(R Z4817 u38 38),(R (R Z7779 u104 104) u116 116),Z704⟩,⟨(R u88 Z1650 88),Z5528,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2545 49),Z6311,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R (R Z7057 u10 10) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z7228,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R (R Z4982 u38 38) u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1973 u104 104),Z5739,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2859,(R (R Z6642 u104 104) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4053 u20 20) u76 76) u84 84),(R Z7583 u94 94),(R u86 Z281 86)⟩,⟨Z1286,(R Z5141 u106 106),Z1286,Z1286⟩,⟨Z2241,(R Z5958 u10 10),Z2241,Z2241⟩,⟨(R u124 Z3120 124),Z6783,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4626,(R (R Z7705 u94 94) u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1447,(R (R (R Z5259 u20 20) u38 38) u84 84),Z1447,Z1447⟩,⟨Z2401,(R Z6139 u10 10),Z2401,Z2401⟩,⟨(R u127 Z3259 127),(R Z6891 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4852 u106 106),(R Z7822 u104 104),(R u15 Z734 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5559 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2598 49),Z6455,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,(R (R Z7100 u10 10) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7262 u116 116),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5028 u38 38) u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u36 Z2035 36),(R (R Z5799 u38 38) u106 106),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2940 113),(R Z6679 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4174,Z7623,(R u15 Z309 15)⟩,⟨Z1317,Z5169,Z1317,Z1317⟩,⟨Z2300,(R Z6002 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3164 127),Z6823,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z587 u10 10),(R Z4747 u76 76),(R Z7729 u94 94),(R Z587 u10 10)⟩,⟨Z1499,(R (R Z5286 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2493,Z6182,Z2493,Z2493⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6982 u94 94),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4884 u106 106),Z7844,(R u79 Z757 79)⟩,⟨(R u36 Z1822 36),Z5583,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2719 49),(R Z6531 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,(R (R Z7119 u10 10) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3830,(R Z7343 u94 94),(R (R Z189 u76 76) u100 100)⟩,⟨(R u88 Z1159 88),(R (R Z5060 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2121,Z5825,Z2121,Z2121⟩,⟨Z2990,Z6721,Z2990,Z2990⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4234 u20 20) u84 84),Z7650,(R Z377 u24 24)⟩,⟨Z1343,(R (R Z5214 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2343,(R Z6030 u10 10),Z2343,Z2343⟩,⟨Z3202,Z6840,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4771 u20 20) u84 84),(R Z7752 u104 104),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5307 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6226,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R (R Z7019 u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z794 79),(R Z4913 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1838 36),Z5659,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6560 u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3616,(R Z7136 u10 10),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R Z7166 u10 10),(R u65 Z25 65)⟩,⟨Z917,(R Z4958 u76 76),Z917,Z917⟩,⟨Z1923,(R Z5724 u38 38),Z1923,Z1923⟩,⟨(R u63 Z2824 63),Z6607,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R Z7454 u104 104),(R u65 Z238 65)⟩,⟨Z1260,Z5112,Z1260,Z1260⟩,⟨Z2212,Z5859,Z2212,Z2212⟩,⟨(R u127 Z3061 127),Z6752,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4522,Z7684,(R u65 Z446 65)⟩,⟨Z1394,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1394,Z1394⟩,⟨Z2382,Z6098,Z2382,Z2382⟩,⟨(R u63 Z3244 63),(R Z6867 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4821,(R Z7788 u116 116),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6338 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7066 u10 10),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,(R (R Z7241 u94 94) u104 104),(R u65 Z64 65)⟩,⟨Z1037,(R Z4998 u76 76),Z1037,Z1037⟩,⟨Z1977,Z5747,Z1977,Z1977⟩,⟨(R Z2881 u24 24),(R Z6650 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4091 u76 76),Z7588,(R u86 Z285 86)⟩,⟨Z1290,Z5147,Z1290,Z1290⟩,⟨Z2246,Z5966,Z2246,Z2246⟩,⟨Z3124,Z6806,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z518 15),(R Z4660 u106 106),(R (R Z7714 u94 94) u104 104),(R u15 Z518 15)⟩,⟨Z1465,(R (R Z5263 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6147 u10 10),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R Z6898 u10 10) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),Z4856,(R Z7826 u104 104),(R u15 Z741 15)⟩,⟨Z1791,Z5565,Z1791,Z1791⟩,⟨(R u113 Z2633 113),(R Z6482 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,(R (R Z7104 u10 10) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z7274 u104 104),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R (R Z5037 u76 76) u106 106),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2039,(R Z5806 u38 38),Z2039,Z2039⟩,⟨(R u113 Z2952 113),(R Z6690 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4197 u20 20) u84 84),(R Z7633 u94 94),(R u79 Z331 79)⟩,⟨Z1324,(R Z5177 u106 106),Z1324,Z1324⟩,⟨Z2321,Z6007,Z2321,Z2321⟩,⟨Z3177,Z6827,Z3177,Z3177⟩⟩,⟨⟨(R Z591 u10 10),Z4754,(R Z7734 u104 104),(R Z591 u10 10)⟩,⟨Z1506,(R (R Z5291 u20 20) u84 84),Z1506,Z1506⟩,⟨(R Z2504 u104 104),Z6194,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3317,(R (R Z6989 u94 94) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z762 15),Z4889,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1826 36),Z5597,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2733 113),Z6538,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,(R (R Z7124 u10 10) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3845,(R Z7351 u94 94),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1168,(R (R Z5065 u20 20) u84 84),Z1168,Z1168⟩,⟨(R Z2134 u106 106),Z5831,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2998,(R Z6728 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4250 u20 20) u84 84),(R Z7660 u104 104),(R u88 Z385 88)⟩,⟨Z1355,(R (R Z5221 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2348,Z6042,Z2348,Z2348⟩,⟨Z3211,Z6844,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4776 u20 20) u84 84),(R Z7756 u116 116),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5430,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6246,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3394,(R Z7034 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5674 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2783 86),Z6567,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3620,(R Z7144 u10 10),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R (R Z7153 u10 10) u104 104),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1900,(R Z5689 u106 106),Z1900,Z1900⟩,⟨Z2793,Z6579,Z2793,Z2793⟩⟩,⟨⟨(R u1 Z201 1),Z3866,Z7424,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5070 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2141,(R Z5839 u106 106),Z2141,Z2141⟩,⟨(R Z3016 u106 106),(R Z6738 u10 10),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z401 u104 104),Z4410,(R Z7669 u104 104),(R Z401 u104 104)⟩,⟨Z1369,(R (R Z5227 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2355,Z6063,Z2355,Z2355⟩,⟨Z3224,Z6850,Z3224,Z3224⟩⟩,⟨⟨Z691,(R (R Z4781 u20 20) u84 84),(R Z7763 u116 116),Z691⟩,⟨Z1618,Z5509,Z1618,Z1618⟩,⟨(R u113 Z2537 113),(R Z6266 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3432,(R Z7044 u10 10),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3704,(R (R Z7171 u10 10) u116 116),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z4971 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1959,Z5729,Z1959,Z1959⟩,⟨(R u127 Z2841 127),Z6627,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z258,Z3978,(R Z7470 u104 104),Z258⟩,⟨Z1268,(R Z5131 u106 106),Z1268,Z1268⟩,⟨Z2223,Z5875,Z2223,Z2223⟩,⟨(R u124 Z3107 124),Z6759,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z491,Z4538,(R Z7692 u94 94),Z491⟩,⟨(R (R Z1416 u20 20) u60 60),(R (R Z5247 u20 20) u84 84),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨Z2390,(R Z6118 u10 10),Z2390,Z2390⟩,⟨(R u127 Z3251 127),(R Z6875 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4830,(R (R Z7800 u104 104) u116 116),(R Z723 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5551 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6418,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R (R Z7075 u10 10) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3749,(R Z7250 u104 104),(R u65 Z69 65)⟩,⟨(R Z1048 u22 22),(R Z5008 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2016,(R Z5791 u38 38),Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u116 116),Z6659,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u86 Z290 86),Z4146,Z7604,(R u86 Z290 86)⟩,⟨Z1299,(R Z5161 u38 38),Z1299,Z1299⟩,⟨Z2255,Z5990,Z2255,Z2255⟩,⟨(R u63 Z3140 63),(R Z6815 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4718,(R (R Z7720 u94 94) u116 116),(R u79 Z551 79)⟩,⟨Z1491,(R (R (R (R Z5278 u20 20) u38 38) u84 84) u106 106),Z1491,Z1491⟩,⟨Z2454,(R (R Z6159 u10 10) u116 116),Z2454,Z2454⟩,⟨(R u63 Z3273 63),(R Z6914 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4873 u38 38),(R (R Z7831 u104 104) u116 116),(R u79 Z747 79)⟩,⟨(R Z1813 u100 100),Z5572,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2669 u20 20) u60 60),(R (R Z6506 u94 94) u104 104),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3525,(R Z7109 u10 10),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z7283,Z141⟩,⟨Z1141,(R Z5047 u76 76),Z1141,Z1141⟩,⟨Z2050,(R Z5815 u38 38),Z2050,Z2050⟩,⟨Z2961,(R Z6703 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4210 u20 20) u84 84),(R Z7641 u94 94),(R u79 Z343 79)⟩,⟨(R Z1335 u94 94),Z5189,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2330,(R Z6018 u116 116),Z2330,Z2330⟩,⟨Z3195,(R Z6833 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z622 15),(R Z4761 u106 106),(R Z7741 u104 104),(R u15 Z622 15)⟩,⟨Z1516,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2512 49),Z6210,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3325,(R Z6998 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),Z4902,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1831 36),Z5628,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2745 113),Z6546,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,(R Z7129 u10 10),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R (R Z7157 u10 10) u104 104),(R u1 Z18 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1911,Z5704,Z1911,Z1911⟩,⟨(R u86 Z2797 86),(R Z6590 u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R (R Z7437 u94 94) u104 104),(R u65 Z221 65)⟩,⟨Z1235,Z5103,Z1235,Z1235⟩,⟨Z2148,(R Z5846 u106 106),Z2148,Z2148⟩,⟨(R u63 Z3037 63),(R Z6742 u10 10),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4482,Z7673,(R u1 Z424 1)⟩,⟨Z1376,(R (R Z5231 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2364,Z6078,Z2364,Z2364⟩,⟨(R Z3228 u94 94),Z6855,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z696 u10 10),Z4810,(R Z7776 u104 104),(R Z696 u10 10)⟩,⟨(R Z1630 u24 24),(R Z5523 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2542 49),Z6286,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3437,(R Z7049 u10 10),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7220 u104 104),(R u1 Z38 1)⟩,⟨Z963,(R Z4975 u76 76),Z963,Z963⟩,⟨Z1969,(R Z5735 u106 106),Z1969,Z1969⟩,⟨(R u127 Z2850 127),(R Z6635 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4006,Z7479,(R (R Z272 u22 22) u38 38)⟩,⟨Z1282,Z5135,Z1282,Z1282⟩,⟨Z2237,(R Z5943 u116 116),Z2237,Z2237⟩,⟨(R u124 Z3116 124),(R Z6772 u104 104),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4598 u38 38),(R (R Z7698 u94 94) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u124 Z1427 124),(R (R Z5254 u20 20) u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2397 u106 106),(R Z6131 u10 10),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3256 127),(R Z6884 u10 10),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4845,(R Z7819 u104 104),(R u15 Z730 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5555 u38 38),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2594,Z6431,Z2594,Z2594⟩,⟨Z3495,(R Z7097 u10 10),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z7256,Z88⟩,⟨(R u86 Z1058 86),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2027 u104 104),(R (R Z5796 u38 38) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2927 49),Z6674,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z295,(R Z4162 u106 106),(R Z7616 u104 104),Z295⟩,⟨(R Z1311 u10 10),Z5166,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u124 Z2274 124),Z5995,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3154 127),Z6820,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4737 u76 76),(R Z7726 u94 94),(R Z562 u76 76)⟩,⟨(R Z1495 u94 94),(R (R (R Z5282 u20 20) u38 38) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2478,(R Z6167 u10 10),Z2478,Z2478⟩,⟨(R u127 Z3293 127),Z6972,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4879,(R Z7837 u116 116),(R u79 Z751 79)⟩,⟨(R u36 Z1819 36),Z5578,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2707 49),(R (R Z6521 u94 94) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,(R (R Z7115 u10 10) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3823,(R Z7291 u116 116),(R u36 Z159 36)⟩,⟨(R Z1154 u24 24),(R Z5055 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2104,(R Z5820 u106 106),Z2104,Z2104⟩,⟨(R Z2987 u60 60),(R Z6713 u10 10),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z353,(R (R (R Z4225 u20 20) u84 84) u106 106),Z7647,Z353⟩,⟨(R Z1339 u94 94),(R (R Z5210 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2340,Z6023,Z2340,Z2340⟩,⟨Z3199,(R Z6837 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),Z4767,(R Z7749 u104 104),(R u79 Z646 79)⟩,⟨(R Z1524 u22 22),(R (R Z5303 u20 20) u84 84),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2519 49),Z6218,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3372,(R Z7016 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),(R Z4908 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1835 36),(R Z5654 u38 38),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2774 u38 38),Z6554,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3613,(R Z7133 u10 10),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7162 u10 10),(R u65 Z22 65)⟩,⟨(R u86 Z907 86),(R (R (R Z4936 u20 20) u76 76) u84 84),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1919,(R Z5719 u38 38),Z1919,Z1919⟩,⟨Z2806,Z6599,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3882,(R Z7446 u104 104),(R u65 Z232 65)⟩,⟨Z1256,Z5109,Z1256,Z1256⟩,⟨(R Z2159 u10 10),Z5853,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6746 u10 10),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4510,(R Z7679 u116 116),(R u65 Z437 65)⟩,⟨Z1390,(R (R Z5236 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2376,(R Z6090 u116 116),Z2376,Z2376⟩,⟨(R u63 Z3237 63),(R Z6864 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,Z4818,(R Z7780 u104 104),Z708⟩,⟨(R Z1655 u94 94),Z5531,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6323 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,(R Z7058 u10 10),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R Z7231 u104 104),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R Z4990 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1974 u104 104),Z5740,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2860,(R (R Z6643 u104 104) u116 116),Z2860,Z2860⟩⟩,⟨⟨Z282,(R (R (R Z4055 u20 20) u76 76) u84 84),(R Z7584 u94 94),Z282⟩,⟨Z1287,Z5142,Z1287,Z1287⟩,⟨Z2242,(R Z5959 u10 10),Z2242,Z2242⟩,⟨(R u124 (R Z3121 u116 116) 124),Z6784,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨Z512,Z4628,(R (R Z7709 u94 94) u116 116),Z512⟩,⟨Z1452,(R (R Z5260 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6142 u10 10) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z6894 u10 10) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4853,(R Z7823 u104 104),(R u15 Z735 15)⟩,⟨(R Z1763 u106 106),Z5560,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2609 49),(R Z6466 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3501,(R Z7101 u10 10),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7265 u104 104),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5030 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u36 Z2036 36),(R (R Z5801 u38 38) u106 106),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2943 113),(R Z6680 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4178,Z7626,(R u15 Z317 15)⟩,⟨Z1318,Z5171,Z1318,Z1318⟩,⟨Z2313,(R Z6003 u104 104),Z2313,Z2313⟩,⟨(R u127 Z3165 127),Z6824,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u10 10),(R Z4748 u76 76),(R (R Z7730 u94 94) u116 116),(R Z588 u10 10)⟩,⟨Z1501,(R (R Z5287 u20 20) u84 84),Z1501,Z1501⟩,⟨(R Z2501 u104 104),Z6186,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z6985 u94 94) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4885 u106 106),Z7845,(R u15 Z759 15)⟩,⟨(R u36 Z1823 36),Z5585,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2727 113),Z6534,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3560,(R (R Z7120 u10 10) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3831,(R Z7345 u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1161 88),(R (R Z5061 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),Z5827,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2991 u60 60),Z6722,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4238 u20 20) u84 84),(R Z7653 u104 104),(R Z378 u24 24)⟩,⟨Z1345,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1345,Z1345⟩,⟨Z2344,(R Z6031 u10 10),Z2344,Z2344⟩,⟨Z3203,(R Z6841 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4772 u20 20) u84 84),(R Z7753 u104 104),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5309 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6230,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z7020 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4914 u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u36 Z1842 36),Z5660,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6562,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3617,(R (R Z7138 u10 10) u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,(R (R Z7167 u10 10) u116 116),(R u65 Z26 65)⟩,⟨Z934,(R Z4963 u76 76),Z934,Z934⟩,⟨Z1955,(R Z5725 u106 106),Z1955,Z1955⟩,⟨(R u63 Z2826 63),Z6610,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3903,(R Z7458 u116 116),(R u65 Z239 65)⟩,⟨Z1262,Z5114,Z1262,Z1262⟩,⟨Z2214,Z5863,Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R Z6753 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4525 u106 106),(R Z7685 u116 116),(R u65 Z447 65)⟩,⟨Z1395,(R (R Z5241 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2383,(R Z6102 u10 10),Z2383,Z2383⟩,⟨(R u63 Z3247 63),(R Z6868 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z719,Z4822,(R Z7794 u116 116),Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6339 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,(R Z7067 u10 10),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R Z7243 u94 94),(R u65 Z65 65)⟩,⟨Z1038,(R Z5001 u76 76),Z1038,Z1038⟩,⟨Z1978,Z5749,Z1978,Z1978⟩,⟨(R Z2883 u24 24),(R Z6651 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z286,(R Z4106 u76 76),(R Z7590 u104 104),Z286⟩,⟨Z1292,(R Z5157 u38 38),Z1292,Z1292⟩,⟨(R u36 Z2247 36),Z5970,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3126 63),(R Z6807 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4678,(R (R (R Z7715 u94 94) u104 104) u116 116),(R u15 Z519 15)⟩,⟨Z1467,(R (R Z5264 u20 20) u84 84),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6150 u10 10),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6899 u10 10),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4858,(R (R Z7827 u104 104) u116 116),(R u79 Z742 79)⟩,⟨Z1808,(R Z5566 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6483 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,(R Z7105 u10 10),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R (R Z7275 u104 104) u116 116),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R (R Z5038 u76 76) u106 106),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2040,(R Z5807 u38 38),Z2040,Z2040⟩,⟨(R u113 Z2953 113),(R Z6691 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4198 u20 20) u84 84),(R Z7634 u94 94),(R u79 Z334 79)⟩,⟨Z1328,Z5178,Z1328,Z1328⟩,⟨Z2326,Z6010,Z2326,Z2326⟩,⟨Z3182,Z6828,Z3182,Z3182⟩⟩,⟨⟨Z618,Z4755,Z7736,Z618⟩,⟨Z1507,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1507,Z1507⟩,⟨(R Z2505 u104 104),Z6199,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3318,(R Z6991 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z763 15),Z4894,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1827 36),(R Z5599 u38 38),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2738 113),Z6539,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3582,(R (R (R Z7125 u10 10) u94 94) u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z194,Z3847,(R Z7355 u104 104),Z194⟩,⟨Z1181,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1181,Z1181⟩,⟨Z2135,Z5832,Z2135,Z2135⟩,⟨(R u124 Z3002 124),(R Z6731 u10 10),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z390,Z4374,Z7661,Z390⟩,⟨Z1356,(R (R Z5222 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2349,Z6050,Z2349,Z2349⟩,⟨Z3214,(R Z6845 u116 116),Z3214,Z3214⟩⟩,⟨⟨Z669,(R (R (R Z4777 u20 20) u84 84) u106 106),Z7758,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5451,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6250 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z7040 u10 10),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5676 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2788 86),Z6571,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3632,(R (R Z7145 u10 10) u104 104),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35495 ok35495)
