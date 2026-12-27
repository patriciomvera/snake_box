import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s21110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981897979403911246) (lf 57349) (lf 57349)) (node (lf 101166412513444) (lf 123156980269102) (lf 101166412513444) (lf 101166412513444)) (node (lf 132506252353737) (lf 127558314950744) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389615675) (lf 1098981670956761148) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887797112474035109892) (lf 963875879145439248) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538661834773) (lf 102262903504954) (lf 33538661834773) (lf 33538661834773)) (node (lf 8191345281055680184474) (lf 990895278289027080) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408145)) (node (node (lf 10738647188) (lf 1008906382558543900) (lf 10738647188) (lf 10738647188)) (node (lf 102816351084699) (lf 1117012562677792858) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 9002776801278559600660) (lf 16040911015) (lf 16040911015)) (lf 3457359)) (node (node (lf 1581217) (lf 927833887450169384) (lf 1581217) (lf 1581217)) (node (lf 1035945575462789254) (lf 1098983323445657636) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7852679219) (lf 8560226089090658467876) (lf 7852679219) (lf 7852679219)) (lf 131948911812624))) (node (node (node (lf 1335443) (lf 783718697226534928) (lf 1335443) (lf 1335443)) (node (lf 15772115115) (lf 1080969471201902644) (lf 15772115115) (lf 15772115115)) (node (lf 133604958691475) (lf 1098955282677071880) (lf 133604958691475) (lf 133604958691475)) (node (lf 115457138689183988937637950) (lf 8560280156475442823248) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140957193) (lf 117653516156944) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593222676) (lf 1116998268757835840) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733455517) (lf 134148203937800) (lf 121510733455517) (lf 121510733455517)) (lf 3260709)) (node (node (lf 14698111115) (lf 981870486714155036) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 122608834625544) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835915977) (lf 9002857866071852417044) (lf 136904835915977) (lf 136904835915977)) (lf 3473755)) (node (node (lf 10773348927598900822020) (lf 1117015864165466152) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127557309112518) (lf 990896932522786854) (lf 127557309112518) (lf 127557309112518)) (node (lf 66528306044981) (lf 7674737338654227218470) (lf 66528306044981) (lf 66528306044981)) (lf 92369915904040))) (node (node (node (lf 4764803079) (lf 95662612267024) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260774) (lf 123159530078260) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916693) (lf 801730896981164040) (lf 14295916693) (lf 14295916693)) (lf 9445859000902036996286)) (node (node (lf 14161191059) (lf 1080983764853276688) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1008919579651063880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1013431976714698912) (lf 9002812825677532119052) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3391797)) (node (node (lf 121508719763613) (lf 8855220874082240544808) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581121) (lf 1004417075508805644) (lf 1581121) (lf 1581121)) (node (lf 1925291) (lf 747687704002871332) (lf 1925291) (lf 1925291)) (lf 3252619)) (node (node (lf 100617059360903) (lf 1008906383766503470) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140365) (lf 1004411581171810364) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712130803) (lf 7453376416366379712562) (lf 16712130803) (lf 16712130803)) (lf 123156980588590))) (node (node (node (lf 5033271307) (lf 131948911951888) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 1008916279908171830) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1044926379994693640) (lf 66526426882121) (lf 66526426882121)) (lf 3285391)) (node (node (lf 10537312389) (lf 7084333436405832597532) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 15033401420) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 1044912086343942156) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 1269911) (lf 1008906383363850280) (lf 1269911) (lf 1269911)) (node (lf 1736836) (lf 1099000914557960212) (lf 1736836) (lf 1736836)) (node (lf 16175194287) (lf 7674674287159932289060) (lf 16175194287) (lf 16175194287)) (lf 3408255)) (node (node (lf 31338833174537) (lf 1008916279371300910) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297806) (lf 1004418179181199434) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113643749955258445950812216) (lf 9002947957855609290808) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1080966176089964602)))) (node (node (node (node (lf 155659) (lf 113260637421646) (lf 155659) (lf 155659)) (node (lf 127555698237606) (lf 100060658843700) (lf 127555698237606) (lf 127555698237606)) (node (lf 131956429430990) (lf 1099005865245966440) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846250203) (lf 936857580050448454) (lf 16846250203) (lf 16846250203))) (node (node (lf 1171471) (lf 105561438289936) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 7822320312737077985344) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810525) (lf 108857557303304) (lf 1810525) (lf 1810525)) (lf 3293461)) (node (node (lf 12349341844) (lf 1008908581581832220) (lf 12349341844) (lf 12349341844)) (node (lf 9224227824150620029098) (lf 105013292728328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076870068535266164902) (lf 801722103438393364) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162451)) (node (node (lf 319523) (lf 123156577222696) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 860285396503117862) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443662547) (lf 1098968476817227812) (lf 16443662547) (lf 16443662547)) (lf 10939760656))) (node (node (node (lf 1409359877) (lf 900812289282998288) (lf 1409359877) (lf 1409359877)) (node (lf 1548459) (lf 123158724673588) (lf 1548459) (lf 1548459)) (node (lf 1089990970954113170) (lf 801722100888010760) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2105567) (lf 1044956066809086040) (lf 2105567) (lf 2105567))) (node (node (lf 5435957257) (lf 136347495530512) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407855638) (lf 954868682440998976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510666338460) (lf 6051198665889813790732) (lf 121510666338460) (lf 121510666338460)) (lf 3211559)) (node (node (lf 33537050976269) (lf 954848891231698972) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 14965997576) (lf 106115557187741) (lf 106115557187741)) (node (lf 132506789159081) (lf 936830092259754004) (lf 132506789159081) (lf 132506789159081)) (lf 3162467)) (node (node (lf 30239724216359) (lf 819750793317351470) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291179273090748661770) (lf 1099000915765919782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 112434676543674628493180980) (lf 6936777505910978658346) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 927833893154439208))) (node (node (node (lf 11208417415) (lf 1080959575597105168) (lf 11208417415) (lf 11208417415)) (node (lf 4362461225) (lf 123159932780596) (lf 4362461225) (lf 4362461225)) (node (lf 16443416725) (lf 909817289648668680) (lf 16443416725) (lf 16443416725)) (lf 17249018097)) (node (node (lf 14161240211) (lf 1117024657037197328) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 1117015866312949832) (lf 66524279136309) (lf 66524279136309)) (node (lf 843877) (lf 846753701665669132) (lf 843877) (lf 843877)) (lf 3506487)) (node (node (lf 8117288054694580748428) (lf 864783491727261736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 1044957718492545036) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1974507) (lf 6567806592340562624548) (lf 1974507) (lf 1974507)) (lf 3506553)) (node (node (lf 8486322024707362447522) (lf 7379562416274619760686) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523139655) (lf 990896933999181884) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880279) (lf 8117504239017405317170) (lf 16577880279) (lf 16577880279)) (lf 102265520603188))) (node (node (node (lf 11476770955) (lf 100060658843664) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 100063880249398) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 97862440861704) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 954848892909928580) (lf 837755296490618908) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622825) (lf 1008923978100293710) (lf 16711622825) (lf 16711622825)) (node (lf 7852597349) (lf 6125057704176870785044) (lf 7852597349) (lf 7852597349)) (lf 3342663)) (node (node (lf 1237135) (lf 1008908582387138600) (lf 1237135) (lf 1237135)) (node (lf 56630687883271) (lf 860285396368900132) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911023) (lf 7674692301558441803812) (lf 16040911023) (lf 16040911023)) (lf 89620666875920)) (node (node (lf 2751766537) (lf 954858784151928878) (lf 2751766537) (lf 2751766537)) (node (lf 44535523156041) (lf 1099000918181838922) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303956283577) (lf 8560181066288524214332) (lf 141303956283577) (lf 141303956283577)) (lf 123158188548160)))) (node (node (node (node (lf 1138821) (lf 131952335093872) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 864793387331960884) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102157552558725185994768402) (lf 801717702841434120) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329235005) (lf 1044943972181147718) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222795) (lf 963880277192015888) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 8855337980866691924032) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398229021) (lf 114355115524104) (lf 51133398229021) (lf 51133398229021)) (lf 3473693)) (node (node (lf 6107389979) (lf 7822284264148849655836) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 122606552645640) (lf 1548349) (lf 1548349)) (node (lf 108807751488355205487820840) (lf 6936804515414115024916) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293523)) (node (node (lf 1368227) (lf 1008919577503580200) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 860290894061338662) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846315731) (lf 6936777503711955402790) (lf 16846315731) (lf 16846315731)) (lf 837759151358033948))) (node (node (node (lf 2483200005) (lf 123156576927760) (lf 2483200005) (lf 2483200005)) (node (lf 1548429) (lf 116553870311476) (lf 1548429) (lf 1548429)) (node (lf 64327135158293) (lf 909808493555515400) (lf 64327135158293) (lf 64327135158293)) (lf 2056415)) (node (node (lf 3422724115) (lf 113258019799056) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669491) (lf 1080987068757049408) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 6567779557548658819084) (lf 778327) (lf 778327)) (lf 3195179)) (node (node (lf 85837127663781805736280084) (lf 1117015863360159772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 134155384815624) (lf 532543) (lf 532543)) (node (lf 1080992019110232232) (lf 1098959680724205588) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3178857)) (node (node (lf 88859811084653856798556166) (lf 95662612316206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128657491869899) (lf 1004423674591936554) (lf 128657491869899) (lf 128657491869899)) (node (lf 136355885498580) (lf 8117414162626811232298) (lf 136355885498580) (lf 136355885498580)) (lf 92369916493864))) (node (node (node (lf 40134926016521) (lf 102258474123280) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583834159) (lf 1117024657037197364) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215052822) (lf 990882084149297160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17248952513)) (node (node (lf 46732801187861) (lf 7084306414808068325404) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953542185) (lf 981901273039798348) (lf 35737953542185) (lf 35737953542185)) (node (lf 942183) (lf 891789697939456012) (lf 942183) (lf 942183)) (lf 3440955)) (node (node (lf 270363) (lf 981877083783725096) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 1004396185324437524) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960527) (lf 6936777502612443775012) (lf 7449960527) (lf 7449960527)) (lf 3391869)) (node (node (lf 1384489) (lf 1008911881324724270) (lf 1384489) (lf 1384489)) (node (lf 131405666967755) (lf 108864469663814) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577650871) (lf 9003001997752602951730) (lf 16577650871) (lf 16577650871)) (lf 119857706909748))) (node (node (node (lf 11476885643) (lf 900822184887795728) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620322978) (lf 1008911882130030650) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961242) (lf 846777889042399240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293449)) (node (node (lf 1499287) (lf 927827290380206108) (lf 1499287) (lf 1499287)) (node (lf 33539064487963) (lf 123159127752782) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047274567) (lf 6936714443421567451156) (lf 7047274567) (lf 7047274567)) (lf 3293515)) (node (node (lf 8191210140627507527822) (lf 1008911880922071080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486189767) (lf 1004413778584485924) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194345) (lf 9002857874867945439268) (lf 16175194345) (lf 16175194345)) (lf 100066497314832)) (node (node (lf 57727112224777) (lf 1116988373153185838) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434513) (lf 1044957723055947856) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445854497302812360888) (lf 936852082492309564) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 109962102145096)))) (node (node (node (node (lf 1204359) (lf 900805692213133328) (lf 1204359) (lf 1204359)) (node (lf 12550791339) (lf 900825483422728244) (lf 12550791339) (lf 12550791339)) (node (lf 120410953392339) (lf 936825693675814920) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020088513050675216444) (lf 8117513262709334491216) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 13892968591) (lf 1117002666804314128) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299813) (lf 963875879145537600) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725718556701) (lf 1044950569250865160) (lf 68725718556701) (lf 68725718556701)) (lf 3440927)) (node (node (lf 14698127515) (lf 864776898684125212) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 105015306240008) (lf 33539064504349) (lf 33539064504349)) (node (lf 108807751488355205353373736) (lf 7674692292762348781588) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490135)) (node (node (lf 10773132748219717271556) (lf 1008923975550156840) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027399367) (lf 945860936248999974) (lf 14027399367) (lf 14027399367)) (node (lf 2007157) (lf 7674692302657953431590) (lf 2007157) (lf 2007157)) (lf 981874339434151964))) (node (node (node (lf 1220741) (lf 95661001654288) (lf 1220741) (lf 1220741)) (node (lf 91277957943849737030778894) (lf 136347495530548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14832804051) (lf 1044916484389896200) (lf 14832804051) (lf 14832804051)) (lf 2023615)) (node (node (lf 5570453523) (lf 1080981565829988368) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 1080969472007602240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 9002749775282748817420) (lf 1827031) (lf 1827031)) (lf 3359023)) (node (node (lf 86322065875085) (lf 7084333443002902364200) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 846753702135431180) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 6789149506826970382372) (lf 7181262891) (lf 7181262891)) (lf 3285391)) (node (node (lf 127005338443943) (lf 1116988373152989230) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173398212746) (lf 105015306551346) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121147495) (lf 9002839868166017318962) (lf 8121147495) (lf 8121147495)) (lf 864786796906020910))) (node (node (node (lf 9740205152083120300038) (lf 113254932578320) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7583637521) (lf 1008911881861595190) (lf 7583637521) (lf 7583637521)) (node (lf 1108007568553853078) (lf 846767993437601800) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3187075)) (node (node (lf 10182981059645553156100) (lf 1008898685977034780) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 106115288719529) (lf 1117010363385823308) (lf 106115288719529) (lf 106115288719529)) (node (lf 106994141370981130044981282) (lf 8117504218126684389388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193)) (node (node (lf 1319063) (lf 92367298658344) (lf 1319063) (lf 1319063)) (node (lf 14295834757) (lf 122605479329812) (lf 14295834757) (lf 14295834757)) (node (lf 7449731119) (lf 8117369123332002562084) (lf 7449731119) (lf 7449731119)) (lf 3506557)) (node (node (lf 57727112241189) (lf 900815588086579246) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813078204559) (lf 1044957722384859206) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306077753) (lf 8560136028093227171896) (lf 66528306077753) (lf 66528306077753)) (lf 864791194952532022))) (node (node (node (lf 1155085) (lf 1116994970222805008) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 1008916280176607290) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733373595) (lf 1098979471933243400) (lf 121510733373595) (lf 121510733373595)) (lf 3244301)) (node (node (lf 14429905047) (lf 123155771719708) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550600218) (lf 9150566962934502342742) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 8560027921910960783380) (lf 16577798375) (lf 16577798375)) (lf 3490125)) (node (node (lf 4362346513) (lf 900812289551695912) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 122606553071652) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248952529) (lf 9002902910864219226148) (lf 17248952529) (lf 17248952529)) (lf 10939367440)) (node (node (lf 57728185999369) (lf 1008923975952810030) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843385361) (lf 1098993770618060882) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153058410180968632) (lf 945859281747066940) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 117658683621452))))) (node (node (node (node (node (lf 90117) (lf 123159128072270) (lf 90117) (lf 90117)) (node (lf 1044936279962468516) (lf 9150666020136072118318) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1080987069898670280) (lf 134153237332056) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 8255135803) (lf 8560280145480326545468) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537246859) (lf 123158187737104) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299827) (lf 9150548933142830039098) (lf 64325524299827) (lf 64325524299827)) (node (lf 9224371956933029675162) (lf 1044938474622779400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457297)) (node (node (lf 101165808402580) (lf 7084387479601361141788) (lf 101165808402580) (lf 101165808402580)) (node (lf 138001260109995) (lf 136354475245688) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781959) (lf 6936777493816350752788) (lf 16577781959) (lf 16577781959)) (lf 3490127)) (node (node (lf 1843361) (lf 954855485617045544) (lf 1843361) (lf 1843361)) (node (lf 1035945575865442438) (lf 1099000915631702052) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7718199347) (lf 9002947946860493013028) (lf 7718199347) (lf 7718199347)) (lf 131952334995472))) (node (node (node (lf 729663413244969092) (lf 92362466721808) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 102816082649227) (lf 1116998268757737524) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089990970954121427) (lf 738671705165299720) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 2105595) (lf 9003002014245277368400) (lf 2105595) (lf 2105595))) (node (node (lf 44531361882121) (lf 119852807847952) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 105561438388288) (lf 1499191) (lf 1499191)) (node (lf 123709890928797) (lf 1044956066809085960) (lf 123709890928797) (lf 123709890928797)) (lf 3309861)) (node (node (lf 14698373275) (lf 123155771916316) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 122609103093768) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108608430249) (lf 8560181044298291658772) (lf 128108608430249) (lf 128108608430249)) (lf 3490139)) (node (node (lf 11342749829) (lf 123156577615912) (lf 11342749829) (lf 11342749829)) (node (lf 1663051) (lf 1004423674323501094) (lf 1663051) (lf 1663051)) (node (lf 66528305913909) (lf 936839987864404006) (lf 66528305913909) (lf 66528305913909)) (lf 819747502097350696))) (node (node (node (lf 4765048839) (lf 954858784151683088) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 1080980466318344244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482325) (lf 828752495148040200) (lf 16443482325) (lf 16443482325)) (lf 8658067577)) (node (node (lf 12013723795) (lf 131956428636176) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1008922878185996360) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 6936804511016068513804) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359031)) (node (node (lf 121506572181645) (lf 9150368779262130241576) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 1004418175020449804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 8117315080136474017828) (lf 16040943819) (lf 16040943819)) (lf 3375481)) (node (node (lf 127005875364007) (lf 8855256906177794457646) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495245659191222346) (lf 1004413780195098684) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16712130791) (lf 891810588660383794) (lf 16712130791) (lf 16712130791)) (lf 1080959579020197934))) (node (node (node (lf 5033517067) (lf 136347495333904) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 123157516746806) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426865737) (lf 1098969576328445960) (lf 66526426865737) (lf 66526426865737)) (lf 3293443)) (node (node (lf 14295474325) (lf 7379481341585722294300) (lf 14295474325) (lf 14295474325)) (node (lf 12953526441) (lf 1117024657037197388) (lf 12953526441) (lf 12953526441)) (node (lf 1925283) (lf 1098955282677694476) (lf 1925283) (lf 1925283)) (lf 3162439)) (node (node (lf 1269903) (lf 9150404808059149271080) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 860278799299035172) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 828752497295687716) (lf 16040943823) (lf 16040943823)) (lf 3473791)) (node (node (lf 57728185999399) (lf 8855337970971087274030) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125265038) (lf 122609103208522) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 113643749955258445145505848) (lf 9003056044246666379320) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 105564055633984)))) (node (node (node (node (lf 286739) (lf 981902377450422358) (lf 286739) (lf 286739)) (node (lf 127555698237604) (lf 963870381587218484) (lf 127555698237604) (lf 127555698237604)) (node (lf 131956429430984) (lf 1099005867393450088) (lf 131956429430984) (lf 131956429430984)) (node (lf 16846250171) (lf 8117504250012521594950) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154255887) (lf 109956263641104) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 7896107289032050409536) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398294605) (lf 990900775847247880) (lf 51133398294605) (lf 51133398294605)) (lf 3326229)) (node (node (lf 1269787) (lf 837755300919853084) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 81370235961352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908841) (lf 8117369114535909539860) (lf 1908841) (lf 1908841)) (lf 3195219)) (node (node (lf 352291) (lf 1080956277062467624) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 1004400584578973734) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443662515) (lf 8560280132286187012132) (lf 16443662515) (lf 16443662515)) (lf 756694358065217564))) (node (node (node (lf 2483101701) (lf 92364077334544) (lf 2483101701) (lf 2483101701)) (node (lf 1400973) (lf 1117002666804314164) (lf 1400973) (lf 1400973)) (node (lf 1744981) (lf 828743699054886920) (lf 1744981) (lf 1744981)) (node (lf 2105535) (lf 1098999263142838360) (lf 2105535) (lf 2105535))) (node (node (lf 5436088337) (lf 8322121744) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407757334) (lf 1008923977160769600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123160135106716) (lf 6936642381429482881036) (lf 123160135106716) (lf 123160135106716)) (lf 3227943)) (node (node (lf 51129237020685) (lf 1008923974744850460) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 122610311200776) (lf 12685107357) (lf 12685107357)) (node (lf 136904835670185) (lf 9002947938064399990804) (lf 136904835670185) (lf 136904835670185)) (lf 3260771)) (node (node (lf 56627600613383) (lf 837765192095268910) (lf 56627600613383) (lf 56627600613383)) (node (lf 99740291233316286277107722) (lf 1004406082405629994) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905641320661) (lf 9002812842170206535722) (lf 136905641320661) (lf 136905641320661)) (lf 981877088682983464))) (node (node (node (lf 13355901063) (lf 1116988373152940048) (lf 13355901063) (lf 13355901063)) (node (lf 3154452497) (lf 1117012562409111604) (lf 3154452497) (lf 3154452497)) (node (lf 1098999269653364884) (lf 936838887815544840) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249018081)) (node (node (lf 14161436819) (lf 131949717749776) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 123158725099592) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 8117414146134136815628) (lf 876645) (lf 876645)) (lf 3522871)) (node (node (lf 8117414157133615939732) (lf 900812289283096616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151800) (lf 1099000914021089292) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1966314) (lf 6936741473815424745508) (lf 1966314) (lf 1966314)) (lf 3187075)) (node (node (lf 8486285992611741450374) (lf 864786791067549742) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 1044957721713770556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 9002947954557074407474) (lf 16577880247) (lf 16577880247)) (lf 105564055535668))) (node (node (node (lf 13624254603) (lf 123157516566544) (lf 13624254603) (lf 13624254603)) (node (lf 133602945163411) (lf 9150548930943806783542) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278219) (lf 990889780730806280) (lf 51133398278219) (lf 51133398278219)) (lf 3178761)) (node (node (lf 5838921751) (lf 864776894657495068) (lf 5838921751) (lf 5838921751)) (node (lf 1116998273120780456) (lf 9150548944137946316878) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047258149) (lf 6272631656766815633428) (lf 7047258149) (lf 7047258149)) (lf 3162443)) (node (node (lf 1564823) (lf 7379562412976084877352) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768226848834) (lf 860288694903832612) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040714415) (lf 846766895805202468) (lf 16040714415) (lf 16040714415)) (lf 92369915805712)) (node (node (lf 7046766629) (lf 981880382318805038) (lf 7046766629) (lf 7046766629)) (node (lf 62127843434573) (lf 1004418179583852624) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905641238713) (lf 7674755365147364638780) (lf 136905641238713) (lf 136905641238713)) (lf 1080969474624847936)))) (node (node (node (node (lf 1204357) (lf 756690501989793808) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 102259682132020) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438002440724053245970) (lf 828739301008310280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 14020102025499227619388) (lf 1098987168514900038) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13892706443) (lf 981894675969933328) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864357) (lf 9150485886046581620800) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605853) (lf 990906273405468680) (lf 68725718605853) (lf 68725718605853)) (lf 3490077)) (node (node (lf 10537361555) (lf 8043645193033766928412) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 105014500835336) (lf 35738222026805) (lf 35738222026805)) (node (lf 108807456308923179341512744) (lf 9002839851673342902292) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342675)) (node (node (lf 1400995) (lf 1008922876038512680) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 1004406082137194534) (lf 48933703852041) (lf 48933703852041)) (node (lf 16846315699) (lf 6936804525309719674918) (lf 16846315699) (lf 16846315699)) (lf 864780749122306076))) (node (node (node (lf 10000375941) (lf 1080956277062172688) (lf 10000375941) (lf 10000375941)) (node (lf 103365502861452) (lf 117653516156980) (lf 103365502861452) (lf 103365502861452)) (node (lf 64327672078421) (lf 936830091722391560) (lf 64327672078421) (lf 64327672078421)) (lf 2056383)) (node (node (lf 5570207763) (lf 123159530078224) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 1117015865776078912) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 7305649320498383061004) (lf 778319) (lf 778319)) (lf 3244331)) (node (node (lf 85837127663781805736280076) (lf 123155772309532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 1004384090159480844) (lf 516155) (lf 516155)) (node (lf 1117020816129196200) (lf 9003001981259928535060) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211625)) (node (node (lf 88859811120682653817520134) (lf 954858784151732270) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119860593516682) (lf 1099000916034355242) (lf 119860593516682) (lf 119860593516682)) (node (lf 16443654356) (lf 9002857878166480322602) (lf 16443654356) (lf 16443654356)) (lf 95668450787374))) (node (node (node (lf 9740061023700435124228) (lf 105557411659792) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583686673) (lf 136347764326452) (lf 7583686673) (lf 7583686673)) (node (lf 1108007568553951430) (lf 1044925280483049480) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17248821441)) (node (node (lf 10182981046450943836164) (lf 756690504405811228) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 123159530078284) (lf 66524816023605) (lf 66524816023605)) (node (lf 843843) (lf 8560181039900245147660) (lf 843843) (lf 843843)) (lf 3522875)) (node (node (lf 221207) (lf 123156577026088) (lf 221207) (lf 221207)) (node (lf 581699) (lf 1004406080929234964) (lf 581699) (lf 581699)) (node (lf 7449960495) (lf 7305712384087305895972) (lf 7449960495) (lf 7449960495)) (lf 3416479)) (node (node (lf 2751782949) (lf 8855301942174068244526) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 122608834773062) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150697582724241866934) (lf 9003056040948131495986) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 131952334995508))) (node (node (node (lf 13624369291) (lf 102259682131984) (lf 13624369291) (lf 13624369291)) (node (lf 1089971177395601554) (lf 864793391358541882) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 104576584825608357357895706) (lf 936849882931986440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326217)) (node (node (lf 1761431) (lf 954848888547082268) (lf 1761431) (lf 1761431)) (node (lf 94902964506261946789871642) (lf 1008923978502946900) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047274535) (lf 7305649324896429572116) (lf 7047274535) (lf 7047274535)) (lf 3342667)) (node (node (lf 1318945) (lf 8855301938875533361192) (lf 1318945) (lf 1318945)) (node (lf 113812943986823) (lf 945860936114782244) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194321) (lf 7674737337554715590692) (lf 16175194321) (lf 16175194321)) (lf 102265520603152)) (node (node (lf 3825541129) (lf 95665833738286) (lf 3825541129) (lf 3825541129)) (node (lf 62127843418185) (lf 122609640079442) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153058410315284664) (lf 8117504244514963456060) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 927851485340483656)))) (node (node (node (node (lf 1335431) (lf 85767007469584) (lf 1335431) (lf 1335431)) (node (lf 11745452171) (lf 105558217064500) (lf 11745452171) (lf 11745452171)) (node (lf 133605092925651) (lf 76971719622664) (lf 133605092925651) (lf 133605092925651)) (node (lf 14020102025498824769596) (lf 990906273405534288) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 927837190347636870) (lf 109959484866576) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325524299797) (lf 981890277923455040) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718491165) (lf 1098993765584617480) (lf 68725718491165) (lf 68725718491165)) (lf 3178789)) (node (node (lf 12550627475) (lf 1008916278163341340) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 122607492284424) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803303) (lf 846758099712180244) (lf 136905372803303) (lf 136905372803303)) (lf 3539287)) (node (node (lf 10773348927599102173218) (lf 1008926174573445160) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15638012103) (lf 1004418176765280294) (lf 15638012103) (lf 15638012103)) (node (lf 68727597867109) (lf 8117414160427787976742) (lf 68727597867109) (lf 68727597867109)) (lf 1116982328255512604))) (node (node (node (lf 1351813) (lf 819750793317302288) (lf 1351813) (lf 1351813)) (node (lf 96218744414351) (lf 8322121780) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206611) (lf 1098959680723648520) (lf 134705007206611) (lf 134705007206611)) (lf 1958111)) (node (node (lf 10134659219) (lf 1117010363385823248) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 123158724706376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 7674593209172499939340) (lf 1827023) (lf 1827023)) (lf 3244337)) (node (node (lf 121506572230797) (lf 7379481348182792060968) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 1004406080392364044) (lf 1564859) (lf 1564859)) (node (lf 1958123) (lf 6936723459416915230756) (lf 1958123) (lf 1958123)) (lf 3482023)) (node (node (lf 100616656707719) (lf 95665833541678) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140427) (lf 1004423675128807474) (lf 51132727140427) (lf 51132727140427)) (node (lf 8121147479) (lf 7674692309255023198258) (lf 8121147479) (lf 8121147479)) (lf 95668450983982))) (node (node (node (lf 9740205152083120300036) (lf 117653515960336) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7583834129) (lf 8855301946572114755638) (lf 7583834129) (lf 7583834129)) (node (lf 9076798001593970114710) (lf 936839987327189000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 10537312403) (lf 8855193845887406506012) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 123159932780620) (lf 12953526455) (lf 12953526455)) (node (lf 1925351) (lf 9002947933666353479692) (lf 1925351) (lf 1925351)) (lf 3440961)) (node (node (lf 1319055) (lf 7084369471799921393704) (lf 1319055) (lf 1319055)) (node (lf 1736904) (lf 1004423673115541524) (lf 1736904) (lf 1736904)) (node (lf 16175194347) (lf 8560090981101837107236) (lf 16175194347) (lf 16175194347)) (lf 3539325)) (node (node (lf 3825541159) (lf 7822320302841473335342) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717199) (lf 1098987173548294214) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305946681) (lf 9002857885863061717048) (lf 66528305946681) (lf 66528305946681)) (lf 1080963977066709046))) (node (node (node (lf 42333143965709) (lf 900825483422728208) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 954865381221695546) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139035) (lf 891816085010481160) (lf 138003542139035) (lf 138003542139035)) (lf 3260685)) (node (node (lf 12416376981) (lf 1116978477548339228) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648939) (lf 1080987070233444438) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257863) (lf 9002749779680795328532) (lf 15638257863) (lf 15638257863)) (lf 3359055)) (node (node (lf 1319069) (lf 1008916278968647720) (lf 1319069) (lf 1319069)) (node (lf 1035945575865450695) (lf 1004423674189283364) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1153054011731804368) (lf 8560199067492894195748) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 113260637044752)) (node (node (lf 101716168335525) (lf 8855401021365870575662) (lf 101716168335525) (lf 101716168335525)) (node (lf 12396716465226540187664) (lf 1099000918718709842) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056315) (lf 8117513251714218213436) (lf 2056315) (lf 2056315)) (lf 119857706909772))))) (node (node (node (node (node (lf 155653) (lf 1080977171206242382) (lf 155653) (lf 155653)) (node (lf 127554691580068) (lf 1080959576402952238) (lf 127554691580068) (lf 127554691580068)) (node (lf 123159329751240) (lf 1044957723861254236) (lf 123159329751240) (lf 123159329751240)) (node (lf 16846315739) (lf 9003002003250161090620) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537246853) (lf 1080969471201902608) (lf 10537246853) (lf 10537246853)) (node (lf 29140480991253) (lf 900825483691229248) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029609626) (lf 1098981670956531720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178773)) (node (node (lf 12349259924) (lf 7379535384781250838556) (lf 12349259924) (lf 12349259924)) (node (lf 138001260109979) (lf 122604941836296) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577781927) (lf 7305712375291212873748) (lf 16577781927) (lf 16577781927)) (lf 3211601)) (node (node (lf 15101075617) (lf 963862685006004264) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 860280998456541222) (lf 1646665) (lf 1646665)) (node (lf 16577896691) (lf 990882084149723172) (lf 16577896691) (lf 16577896691)) (lf 131948912074768))) (node (node (node (lf 1089541) (lf 837761893560287248) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 105561438289972) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380739747986) (lf 747678904554258440) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2105591) (lf 9003056057440805912656) (lf 2105591) (lf 2105591))) (node (node (lf 5435957261) (lf 15033008144) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796951) (lf 1008919579114192960) (lf 31339772796951) (lf 31339772796951)) (node (lf 123160135155924) (lf 1098999263142838280) (lf 123160135155924) (lf 123160135155924)) (lf 3326245)) (node (node (lf 8043618171440365453450) (lf 85770229088284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 122609505796104) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803273) (lf 9002902902068126203924) (lf 136905372803273) (lf 136905372803273)) (lf 3318163)) (node (node (lf 92370051022980) (lf 9150666016837537234984) (lf 92370051022980) (lf 92370051022980)) (node (lf 50033081294923) (lf 1044940128051331110) (lf 50033081294923) (lf 50033081294923)) (node (lf 112434676557187077582389300) (lf 8117504232420335550502) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 864783498371137576))) (node (node (node (lf 11208351879) (lf 963865983540641808) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 116556554731572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832803989) (lf 846766893925957640) (lf 14832803989) (lf 14832803989)) (lf 8658067521)) (node (node (lf 14161207443) (lf 136354475212816) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 1008923977697640520) (lf 35737953558581) (lf 35737953558581)) (node (lf 9445746397716005126304) (lf 7674674273965792755724) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408183)) (node (node (lf 121508719730837) (lf 819747494782468136) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557171361) (lf 122604942458892) (lf 106115557171361) (lf 106115557171361)) (node (lf 16846250187) (lf 8560036937906308562980) (lf 16846250187) (lf 16846250187)) (lf 3424633)) (node (node (lf 127005875298439) (lf 837765193303277614) (lf 127005875298439) (lf 127005875298439)) (node (lf 1495245659191222284) (lf 1004418178241675324) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16712130775) (lf 8560181060790966075442) (lf 16712130775) (lf 16712130775)) (lf 1116988376039227438))) (node (node (node (lf 9597722763) (lf 8321925136) (lf 9597722763) (lf 9597722763)) (node (lf 30240126951443) (lf 1080963973643862070) (lf 30240126951443) (lf 30240126951443)) (node (lf 12691900403601495457864) (lf 1098971775351734280) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3318163)) (node (node (lf 14295408773) (lf 783712102170083356) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184553) (lf 131949717749836) (lf 136902151184553) (lf 136902151184553)) (node (lf 1990819) (lf 8560280119092047478796) (lf 1990819) (lf 1990819)) (lf 3260743)) (node (node (lf 1564827) (lf 7379535391378320605224) (lf 1564827) (lf 1564827)) (node (lf 47834058006599) (lf 1004393987374891044) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943791) (lf 8560118002699601379364) (lf 16040943791) (lf 16040943791)) (lf 3506559)) (node (node (lf 57727112241161) (lf 9150485876150976970798) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 1004423676739420234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905775554745) (lf 891816086218522684) (lf 136905775554745) (lf 136905775554745)) (lf 927847087293972544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131956429054064) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 123157516566580) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 666609712007053320) (lf 1728595) (lf 1728595)) (node (lf 16846119099) (lf 8560235114981610897478) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301739535) (lf 927851479636181008) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 8043681241621995257920) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605909) (lf 1098987168514752520) (lf 68725718605909) (lf 68725718605909)) (lf 3375389)) (node (node (lf 3959660571) (lf 7379562406379015110684) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 122605478772744) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66527500738633) (lf 8560090972305744085012) (lf 66527500738633) (lf 66527500738633)) (lf 3227987)) (node (node (lf 417827) (lf 1116985074618302504) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 860288695038050342) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577880275) (lf 9003001990056021557284) (lf 16577880275) (lf 16577880275)) (lf 783715955829489692))) (node (node (node (lf 1409392645) (lf 954855485616750608) (lf 1409392645) (lf 1409392645)) (node (lf 1548453) (lf 109959484866612) (lf 1548453) (lf 1548453)) (node (lf 64327403610195) (lf 846758097832804360) (lf 64327403610195) (lf 64327403610195)) (node (lf 2056439) (lf 1099005860212703320) (lf 2056439) (lf 2056439))) (node (node (lf 82209907356971112272592904) (lf 123159127375888) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 101717107957927) (lf 8855401031261475225664) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 666609716570521612) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 51131384569877) (lf 1008926173768138780) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559197) (lf 127556167467016) (lf 12953559197) (lf 12953559197)) (node (lf 1117024664621465800) (lf 9002956945263654748180) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309923)) (node (node (lf 56628003266567) (lf 864786790262145070) (lf 56628003266567) (lf 56628003266567)) (node (lf 99740291233317385788735498) (lf 1004411579963850794) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355885498580) (lf 8560118005998136262698) (lf 136355885498580) (lf 136355885498580)) (lf 123156577935400))) (node (node (node (lf 13356032135) (lf 95665833492496) (lf 13356032135) (lf 13356032135)) (node (lf 7583686697) (lf 136354475212852) (lf 7583686697) (lf 7583686697)) (node (lf 1761367) (lf 945846087204503560) (lf 1761367) (lf 1761367)) (lf 17249018049)) (node (node (lf 7748434236364146507923) (lf 136347764326416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 123159127375948) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 9002857861673805905932) (lf 942181) (lf 942181)) (lf 3359035)) (node (node (lf 8117414155484147122316) (lf 92364077432872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 1004392886789505044) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 9002776810074652622884) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 8486322021408760414342) (lf 7822284274044454305838) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 1004413780866187334) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781975) (lf 1044932977064869938) (lf 16577781975) (lf 16577781975)) (lf 10939367476))) (node (node (node (lf 11476787339) (lf 1080963973643681808) (lf 11476787339) (lf 11476787339)) (node (lf 133603213598867) (lf 1117015865104990262) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072694859) (lf 1044932977064558600) (lf 67626072694859) (lf 67626072694859)) (lf 3211529)) (node (node (lf 1237139) (lf 900805692213329948) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 1080987069696573518) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 6567779561946705330196) (lf 7852564517) (lf 7852564517)) (lf 3244363)) (node (node (lf 1826967) (lf 864783492532666408) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 891817740586237988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974385) (lf 8117414159328276348964) (lf 1974385) (lf 1974385)) (lf 95668450738192)) (node (node (lf 31338833158153) (lf 123156979875886) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523155985) (lf 122609505861712) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303956185273) (lf 909830484728037436) (lf 141303956185273) (lf 141303956185273)) (lf 1116998271643877440)))) (node (node (node (node (lf 1335429) (lf 85765396856848) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 1116994970222805044) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020455122562727954) (lf 846753699786227720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 114852675792889672658288700) (lf 9003056051943247773766) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11745222791) (lf 123158724673552) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 900825486912454720) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718556749) (lf 1098992666072973320) (lf 68725718556749) (lf 68725718556749)) (lf 3522845)) (node (node (lf 10537361547) (lf 1008911880116764700) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 122606686879752) (lf 35738222026781) (lf 35738222026781)) (node (lf 108807751456828358694338600) (lf 7305757411287486660628) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359063)) (node (node (lf 1466531) (lf 8855392010868080934952) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 1004411579695415334) (lf 57729796874249) (lf 57729796874249)) (node (lf 16309182643) (lf 8560118003799113007142) (lf 16309182643) (lf 16309182643)) (lf 89620667269148))) (node (node (node (lf 1155205) (lf 1116985074618007568) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 15033008180) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 81369766199304) (lf 64327403610133) (lf 64327403610133)) (lf 2023663)) (node (node (lf 5570224147) (lf 1080980466318344208) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 123158188228672) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 8117306059743079727116) (lf 1843423) (lf 1843423)) (lf 3309867)) (node (node (lf 85837127663780156267462668) (lf 783718697629237288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 1004392886252634124) (lf 516151) (lf 516151)) (node (lf 1117024664621220008) (lf 9003056024455457079316) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309929)) (node (node (lf 100617059377319) (lf 123156979679278) (lf 100617059377319) (lf 100617059377319)) (node (lf 128656686538890) (lf 891817741525762098) (lf 128656686538890) (lf 128656686538890)) (node (lf 16645005524) (lf 8117477213021594533930) (lf 16645005524) (lf 16645005524)) (lf 819750800632234030))) (node (node (node (lf 79791760605864921497911300) (lf 109955995041808) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4362412049) (lf 7379562420672666271798) (lf 4362412049) (lf 4362412049)) (node (lf 999917328870719638) (lf 1098968476816801800) (lf 999917328870719638) (lf 999917328870719638)) (lf 1157561459784024256)) (node (node (lf 10182981059645083369476) (lf 7822176177757792567324) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279119913) (lf 981902372551442508) (lf 66524279119913) (lf 66524279119913)) (node (lf 843811) (lf 9002902897670079692812) (lf 843811) (lf 843811)) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 1080956277062271016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1004413777510744084) (lf 614467) (lf 614467)) (node (lf 7449927759) (lf 7674647265562168016932) (lf 7449927759) (lf 7449927759)) (lf 3441021)) (node (node (lf 31338833174565) (lf 9150449847353957941294) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858267791) (lf 1004423676470984774) (lf 114912858267791) (lf 114912858267791)) (node (lf 2039929) (lf 7674692312553558081592) (lf 2039929) (lf 2039929)) (lf 136350381572148))) (node (node (node (lf 13624500363) (lf 954865381221548048) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376418857106) (lf 900822185156345914) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139091) (lf 101160975794184) (lf 138003542139091) (lf 138003542139091)) (lf 3178765)) (node (node (lf 12282159251) (lf 963856087936040988) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 1117015867118256212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6912794663) (lf 7674584206371291693076) (lf 6912794663) (lf 6912794663)) (lf 3375437)) (node (node (lf 2214830097) (lf 9150449844055423057960) (lf 2214830097) (lf 2214830097)) (node (lf 127008023060679) (lf 1004418176631062564) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248952553) (lf 891802892078989348) (lf 17248952553) (lf 17248952553)) (lf 105564055535632)) (node (node (lf 7046897705) (lf 1008919577906233390) (lf 7046897705) (lf 7046897705)) (node (lf 44535388905489) (lf 1004423677276291154) (lf 44535388905489) (lf 44535388905489)) (node (lf 1121531563521933496) (lf 8560226102284798001212) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 981894680869027912)))) (node (node (node (node (lf 1204363) (lf 123155771523088) (lf 1204363) (lf 1204363)) (node (lf 15772016811) (lf 954868679756480564) (lf 15772016811) (lf 15772016811)) (node (lf 133605361361107) (lf 990868890009567240) (lf 133605361361107) (lf 133605361361107)) (node (lf 1056891) (lf 1044949469739286608) (lf 1056891) (lf 1056891))) (node (node (lf 1140973577) (lf 113254932774928) (lf 1140973577) (lf 1140973577)) (node (lf 64324987297813) (lf 123158187835456) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709890978005) (lf 120952453791752) (lf 123709890978005) (lf 123709890978005)) (lf 3195173)) (node (node (lf 14698111123) (lf 9150485866255372320796) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 105015708942344) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789404873) (lf 8117414150532183326740) (lf 132506789404873) (lf 132506789404873)) (lf 3211609)) (node (node (lf 10773348921001831055364) (lf 981877086065737768) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035271) (lf 105014501244966) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727597867093) (lf 8560136018197622521894) (lf 68727597867093) (lf 68727597867093)) (lf 89620667662364))) (node (node (node (lf 1105927) (lf 864786790262095888) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 1117005965339246644) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 747687700647411720) (lf 121510330785941) (lf 121510330785941)) (lf 1958079)) (node (node (lf 10403094675) (lf 117656066375696) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1117002666804346952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345474257) (lf 7305712370893166362636) (lf 141302345474257) (lf 141302345474257)) (lf 3227955)) (node (node (lf 88521223348365) (lf 783718699239850024) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 1004411577950584844) (lf 1564855) (lf 1564855)) (node (lf 2056427) (lf 7674593222366639472676) (lf 2056427) (lf 2056427)) (lf 3277173)) (node (node (lf 127005875314855) (lf 7084369475098456277038) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921869) (lf 1044940128856637490) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 8117414167024857743410) (lf 8121147447) (lf 8121147447)) (lf 963865988708352046))) (node (node (node (lf 1138699) (lf 119852807651344) (lf 1138699) (lf 1138699)) (node (lf 1369155862459121680) (lf 9150449851752004452406) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 48934106603593) (lf 91265370996744) (lf 48934106603593) (lf 48934106603593)) (lf 3219847)) (node (node (lf 14295408787) (lf 756690507627036700) (lf 14295408787) (lf 14295408787)) (node (lf 12416639145) (lf 131956428636236) (lf 12416639145) (lf 12416639145)) (node (lf 1990887) (lf 945832893468000268) (lf 1990887) (lf 1990887)) (lf 3506497)) (node (node (lf 1564833) (lf 7379517376979811090472) (lf 1564833) (lf 1564833)) (node (lf 14228717700) (lf 1044957719029415956) (lf 14228717700) (lf 14228717700)) (node (lf 16175194343) (lf 9002812838871671652388) (lf 16175194343) (lf 16175194343)) (lf 3359103)) (node (node (lf 2751782921) (lf 7896107279136445759534) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092566125297862) (lf 1099000917913403462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500640313) (lf 7674737348549831868472) (lf 66527500640313) (lf 66527500640313)) (lf 864793393975787578))) (node (node (node (lf 9887580933094851559428) (lf 105558217064464) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 123157785182266) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407790235) (lf 936852081955274760) (lf 138003407790235) (lf 138003407790235)) (lf 3293453)) (node (node (lf 12416458901) (lf 85770228891676) (lf 12416458901) (lf 12416458901)) (node (lf 138001394393267) (lf 1117015867252473942) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638257831) (lf 9002758786880050085908) (lf 15638257831) (lf 15638257831)) (lf 3408207)) (node (node (lf 12953329821) (lf 9150485872852442087464) (lf 12953329821) (lf 12953329821)) (node (lf 963883583378350214) (lf 1044940127917113380) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1990771) (lf 936838888352776228) (lf 1990771) (lf 1990771)) (lf 119857706909712)) (node (node (lf 128105521160359) (lf 1080987067549089838) (lf 128105521160359) (lf 128105521160359)) (node (lf 132505178595529) (lf 122610311200856) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389615723) (lf 990895278289256508) (lf 8389615723) (lf 8389615723)) (lf 15033720908))))) (node (node (node (node (node (lf 155655) (lf 1117005968225271886) (lf 155655) (lf 155655)) (node (lf 1044936279962468516) (lf 864791188308672564) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 131955422773448) (lf 1099000919389798492) (lf 131955422773448) (lf 131955422773448)) (node (lf 16846315707) (lf 9003056046445689634876) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771370446980) (lf 1116998268757737488) (lf 85771370446980) (lf 85771370446980)) (node (lf 64324987412517) (lf 7600959383852160712768) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956382669815962) (lf 945864778902454280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277077)) (node (node (lf 12349341846) (lf 8043618171436002656284) (lf 12349341846) (lf 12349341846)) (node (lf 7010609527555859234970) (lf 81368088477704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15503777959) (lf 7674647256766074994708) (lf 15503777959) (lf 15503777959)) (lf 3293521)) (node (node (lf 303139) (lf 981877083783921704) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 1004396186532397094) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846332147) (lf 1044925280483475492) (lf 16846332147) (lf 16846332147)) (lf 136350381572112))) (node (node (node (lf 872488965) (lf 864783491727163408) (lf 872488965) (lf 872488965)) (node (lf 1400997) (lf 109956263641140) (lf 1400997) (lf 1400997)) (node (lf 1089988771796639890) (lf 765693303332175880) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2105583) (lf 990907372917162066) (lf 2105583) (lf 2105583))) (node (node (lf 2214731785) (lf 131948912148496) (lf 2214731785) (lf 2214731785)) (node (lf 93696104730989123407855654) (lf 8855392024062220468288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123160135155868) (lf 1099005860212703240) (lf 123160135155868) (lf 123160135155868)) (lf 3162407)) (node (node (lf 1286173) (lf 7896161312436369653788) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 12818513928) (lf 12953559227) (lf 12953559227)) (node (lf 136905372803241) (lf 9002920916466635718676) (lf 136905372803241) (lf 136905372803241)) (lf 3514795)) (node (node (lf 1368103) (lf 1080956277868068904) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 1098983323579875366) (lf 50033081278475) (lf 50033081278475)) (node (lf 112434528969722038816768052) (lf 8560226090190170095654) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 92364077555752))) (node (node (node (lf 13355835527) (lf 123156979630096) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 123159664312372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206549) (lf 891802890870751240) (lf 134705007206549) (lf 134705007206549)) (lf 8658034753)) (node (node (lf 12013756563) (lf 15033401360) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 1080987069293920328) (lf 31339772813353) (lf 31339772813353)) (node (lf 1153045214564843680) (lf 7674692288364302270476) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424567)) (node (node (lf 6936696433977169445004) (lf 837761893560385576) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197728441) (lf 1004423672578670604) (lf 141300197728441) (lf 141300197728441)) (node (lf 15772246187) (lf 9002758795676143108132) (lf 15772246187) (lf 15772246187)) (lf 3449251)) (node (node (lf 6715398561535624495238) (lf 1008908582789791790) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1695823) (lf 122608163684412) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 9002902918560800620594) (lf 16712130743) (lf 16712130743)) (lf 95668451377198))) (node (node (node (lf 10403029131) (lf 864791188308672528) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 1116992771199696950) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248486510676) (lf 891810587452260360) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3326211)) (node (node (lf 117108525670533) (lf 1008901984511967260) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 136347764326476) (lf 16711688377) (lf 16711688377)) (node (lf 133056612319394) (lf 9003001976861882023948) (lf 133056612319394) (lf 133056612319394)) (lf 3293511)) (node (node (lf 1826971) (lf 837761894768394280) (lf 1826971) (lf 1826971)) (node (lf 56630687948871) (lf 1004396186398179364) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911055) (lf 9002839860469435924516) (lf 16040911055) (lf 16040911055)) (lf 3539327)) (node (node (lf 3825541157) (lf 900815591307804718) (lf 3825541157) (lf 3825541157)) (node (lf 1712209) (lf 1044957722653294666) (lf 1712209) (lf 1712209)) (node (lf 136905775456441) (lf 8117459208518689669180) (lf 136905775456441) (lf 136905775456441)) (lf 981890282822516800)))) (node (node (node (node (lf 1106053) (lf 1117024659922944112) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 1116992771199516724) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 738667307118723080) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1130536563082215610) (lf 990900775847395398) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 5301985295) (lf 954873077803057168) (lf 5301985295) (lf 5301985295)) (node (lf 64325524332597) (lf 1008916280579260480) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718605901) (lf 1098989367538040840) (lf 68725718605901) (lf 68725718605901)) (lf 3391773)) (node (node (lf 6107144219) (lf 864776895462899740) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 105014366601224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66527500509225) (lf 9002812830075578630164) (lf 66527500509225) (lf 66527500509225)) (lf 3277139)) (node (node (lf 1351843) (lf 92367298854952) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 1004403883113906214) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577880243) (lf 9003056033251550101540) (lf 16577880243) (lf 16577880243)) (lf 89620667072540))) (node (node (node (lf 2483134469) (lf 963862685005709328) (lf 2483134469) (lf 2483134469)) (node (lf 1351821) (lf 113254932774964) (lf 1351821) (lf 1351821)) (node (lf 48933972369429) (lf 891794094777597960) (lf 48933972369429) (lf 48933972369429)) (lf 2056431)) (node (node (lf 1204243) (lf 1080977167783411728) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1008926176184057920) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 9002677717688710758412) (lf 778331) (lf 778331)) (lf 3162411)) (node (node (lf 51131384569869) (lf 981870488995971100) (lf 51131384569869) (lf 51131384569869)) (node (lf 105565801365660) (lf 134153237331976) (lf 105565801365660) (lf 105565801365660)) (node (lf 1117024664621465768) (lf 990873288056700948) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342691)) (node (node (lf 88859811120685952419553314) (lf 900815587817979950) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120410416439435) (lf 1004417077522071594) (lf 120410416439435) (lf 120410416439435)) (node (lf 16645005554) (lf 7674692304856976687146) (lf 16645005554) (lf 16645005554)) (lf 1080956280485314600))) (node (node (node (lf 891803995751956615) (lf 100059182432272) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 4362461201) (lf 15033401396) (lf 4362461201) (lf 4362461201)) (node (lf 48934106587207) (lf 90165859352584) (lf 48934106587207) (lf 48934106587207)) (lf 17248952545)) (node (node (lf 1220629) (lf 756690502795198492) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 963886874261880908) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 7674737324360576057356) (lf 876647) (lf 876647)) (lf 3391803)) (node (node (lf 8117414157133615890572) (lf 927833887449972776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 860278798225293332) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7584211023) (lf 6789203550022498926628) (lf 7584211023) (lf 7584211023)) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 7896071250339426730030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300615) (lf 1004417079401119814) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577781943) (lf 1098976173398622258) (lf 16577781943) (lf 16577781943)) (lf 5100822580))) (node (node (node (lf 13624270987) (lf 1116992771199516688) (lf 13624270987) (lf 13624270987)) (node (lf 837769598262853778) (lf 864793388137316410) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961290) (lf 1098976173398310920) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227913)) (node (node (lf 1237127) (lf 85767007666204) (lf 1237127) (lf 1237127)) (node (lf 33539064487979) (lf 1117015866715603022) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 6789140490831622602772) (lf 1892455) (lf 1892455)) (lf 3260747)) (node (node (lf 1826959) (lf 7822284270745919422504) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 1004411579561197604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161873) (lf 8560136017098110894116) (lf 7584161873) (lf 7584161873)) (lf 10939170832)) (node (node (lf 57728185999397) (lf 1080959575597350958) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523123217) (lf 1004423677142073424) (lf 44535523123217) (lf 44535523123217)) (node (lf 1153058410315284712) (lf 9002920938456868274236) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 105564056027200)))) (node (node (node (node (lf 1138823) (lf 864776894657298448) (lf 1138823) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 102262903357492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102158438020456222074355730) (lf 891789696731021320) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 14020102025499227422780) (lf 936859779073704010) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13892706439) (lf 1080973869248479248) (lf 13892706439) (lf 13892706439)) (node (lf 33538661720085) (lf 927847081589702720) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995575837) (lf 115454627168264) (lf 51132995575837) (lf 51132995575837)) (lf 3359007)) (node (node (lf 12550643867) (lf 8855301932278463594524) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 122606955347976) (lf 68723839311931) (lf 68723839311931)) (node (lf 108807751488355205487591464) (lf 7453331363877431509012) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424599)) (node (node (lf 1351717) (lf 954855488301465640) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 1004413778718703654) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224480056519836713138) (lf 7453331373773036159014) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 927831143905607708))) (node (node (node (lf 11074183301) (lf 92367298560016) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 131948912148532) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045589) (lf 990873288056143880) (lf 64327672045589) (lf 64327672045589)) (lf 2023647)) (node (node (lf 3422773267) (lf 123159664312336) (lf 3422773267) (lf 3422773267)) (node (lf 135801968418983) (lf 9150666030031676768320) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 8560027917512914272268) (lf 1827035) (lf 1827035)) (lf 3326251)) (node (node (lf 85837127663781805736230924) (lf 6715398561528040243240) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 1004393985764278284) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 6567788577942053109796) (lf 1925227) (lf 1925227)) (lf 3342697)) (node (node (lf 96218610196615) (lf 1080959575597154350) (lf 96218610196615) (lf 96218610196615)) (node (lf 128657491845258) (lf 1004411580500721714) (lf 128657491845258) (lf 128657491845258)) (node (lf 2023543) (lf 6936804531906789441586) (lf 2023543) (lf 2023543)) (lf 837765199141748782))) (node (node (node (lf 9740205152082650513412) (lf 5100699664) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583834153) (lf 864791189114060854) (lf 7583834153) (lf 7583834153)) (node (lf 1108007568553951382) (lf 828753594659684360) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162371)) (node (node (lf 83418980840616371454885892) (lf 8043537106642709839900) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023593) (lf 123159664312396) (lf 66524816023593) (lf 66524816023593)) (node (lf 942187) (lf 936825694213242892) (lf 942187) (lf 942187)) (lf 3375425)) (node (node (lf 1319067) (lf 1116985074618105896) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 1004418175557320724) (lf 680003) (lf 680003)) (node (lf 7449927727) (lf 801730899531415588) (lf 7449927727) (lf 7449927727)) (lf 3473789)) (node (node (lf 22542605918217) (lf 864786794288775214) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532717255) (lf 1044943978019749958) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306077785) (lf 846777890921480248) (lf 66528306077785) (lf 66528306077785)) (lf 10939760692))) (node (node (node (lf 7453250302387237781643) (lf 123157785034768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 8043681238323460374586) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 1044936275599491080) (lf 138003542139083) (lf 138003542139083)) (lf 3195149)) (node (node (lf 12282159239) (lf 981870486713958428) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1008926177660452950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 738671708655091732) (lf 16040927463) (lf 16040927463)) (lf 3457357)) (node (node (lf 4362346525) (lf 864783495753891880) (lf 4362346525) (lf 4362346525)) (node (lf 127007083520135) (lf 105014367027236) (lf 127007083520135) (lf 127007083520135)) (node (lf 16175145169) (lf 8560181053094384680996) (lf 16175145169) (lf 16175145169)) (lf 109962102112272)) (node (node (lf 7046766601) (lf 8855392014166615818286) (lf 7046766601) (lf 7046766601)) (node (lf 62127843418129) (lf 1044957723190165586) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153058410315186360) (lf 9002947960054632546364) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 113260637044812)))) (node (node (node (node (lf 1335435) (lf 85770228695056) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 123158187737140) (lf 12550758539) (lf 12550758539)) (node (lf 120410819158163) (lf 1044912086343319560) (lf 120410819158163) (lf 120410819158163)) (node (lf 1007735) (lf 1098992666073038928) (lf 1007735) (lf 1007735))) (node (node (lf 5435957263) (lf 116553870311440) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 1080969471202000960) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709890977949) (lf 127550328864776) (lf 123709890977949) (lf 123709890977949)) (lf 3227941)) (node (node (lf 12550627467) (lf 900805695703154716) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 122608163454984) (lf 35738221977629) (lf 35738221977629)) (node (lf 132506789404841) (lf 8560136008302017871892) (lf 132506789404841) (lf 132506789404841)) (lf 3391835)) (node (node (lf 88255274414891845003001860) (lf 1080987067146436648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638077641) (lf 122606687289382) (lf 15638077641) (lf 15638077641)) (node (lf 68727597867061) (lf 9002857875967457067046) (lf 68727597867061) (lf 68727597867061)) (lf 783718705078321192))) (node (node (node (lf 2617319431) (lf 900815587817930768) (lf 2617319431) (lf 2617319431)) (node (lf 855780147877691534) (lf 981901273039798324) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416787) (lf 765702099425329160) (lf 16443416787) (lf 16443416787)) (lf 1827007)) (node (node (lf 12013707411) (lf 123159932780560) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 109959484899400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564942032) (lf 8117369110137863028748) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326259)) (node (node (lf 103914654638229) (lf 1008901985317273640) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 1004413776973873164) (lf 1564847) (lf 1564847)) (node (lf 1925323) (lf 7748380198661611896868) (lf 1925323) (lf 1925323)) (lf 3309941)) (node (node (lf 127004935774343) (lf 819750794793762862) (lf 127004935774343) (lf 127004935774343)) (node (lf 51132458688525) (lf 1004411580903374904) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986667575) (lf 9002857882564526833714) (lf 7986667575) (lf 7986667575)) (lf 981880387217866798))) (node (node (node (lf 2885787659) (lf 15032811536) (lf 2885787659) (lf 2885787659)) (node (lf 1369155863667081232) (lf 900819986133090358) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 66526426882133) (lf 990883183660941320) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 117108525670547) (lf 783712100559470620) (lf 117108525670547) (lf 117108525670547)) (node (lf 136901614297257) (lf 136354475212876) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 990868890010189836) (lf 1892515) (lf 1892515)) (lf 3522881)) (node (node (lf 1826977) (lf 819747496258879528) (lf 1826977) (lf 1826977)) (node (lf 1638532) (lf 1098983322371915796) (lf 1638532) (lf 1638532)) (node (lf 16175194319) (lf 6936804524210208047140) (lf 16175194319) (lf 16175194319)) (lf 3383707)) (node (node (lf 7046766631) (lf 8043681231726390607918) (lf 7046766631) (lf 7046766631)) (node (lf 8191291231262545068174) (lf 1004417079669555274) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955258445950943288) (lf 8560199078488010473528) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 102265520750650))) (node (node (node (lf 9887797105876965343236) (lf 954868679756480528) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661834789) (lf 1080966172667117626) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956933029675210) (lf 103359999082504) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326221)) (node (node (lf 101165808402580) (lf 7379517370382741323804) (lf 101165808402580) (lf 101165808402580)) (node (lf 138001394393243) (lf 123159933059162) (lf 138001394393243) (lf 138001394393243)) (node (lf 16040911047) (lf 6567806583544469602324) (lf 16040911047) (lf 16040911047)) (lf 3440975)) (node (node (lf 15100813469) (lf 900812292772921384) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177416278150) (lf 1044957720103157796) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7852679251) (lf 8117504231320823922724) (lf 7852679251) (lf 7852679251)) (lf 15033720848)) (node (node (lf 128105521160357) (lf 1117015864568119342) (lf 128105521160357) (lf 128105521160357)) (node (lf 132506252353743) (lf 127556167467096) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389615707) (lf 1044938474623008828) (lf 8389615707) (lf 8389615707)) (lf 131952334995532))))))
set_option maxRecDepth 524288 in
private def p21110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d0435d46798e8219e238ec74d0e391c163a687048e531d2c39446578e96195a384c74b0e1118863b186208ebb1d9c310472f8ec21882396c7650c411cae3ae862089b31cac26c47298e52136234cc72f09b11a5e39684d882ab1a640aa46678d2e0552006c6670019198e331800c8cbf197c006465b8cb6003232bc65700193bde01c844506c10bce19982f285ef0ccc17b42f986660be2238c4af08e111462588450879b12cc1e643ab86aa0eaa20ac3570829131e25a84c686a306141a84ebf896a3afa753c4b91d4d38fe2838e3e9d4314e475040cb8b2a032a73ac17f1ce939460ca8e509cf30ccc73c4e6986a639a2723c33f1c8d02f619d80bc84830cfc1204247867e091a1f2c4bb07c911fe25b847e92c706544b143df89760f7a1eec4bb07b90f8e25d83e285770cf415d42bf867a0afa160c33d05810c3e19d830e86130cec184430786760c1a0e6c191039907260c881c8839f06440e7426f832a09ba139c19504e5071e0c881c688b712e422d44598972116222bc4b908ad0af619e82bc85ab024416a4277832a09da138c19504e109d60ca8274844b064c11244538972114a22ac4b908a90d2e19c834a869b0ce41a6434986720d22261c4b50985121e25b8486890712dc2414481896e1202242c4b70909130625a84c0897f12d425f44c5896a1312765c2e11d9539be0c78e6e9c9b12e472645b1832a16c272ac33d1ca93bd601a86f08d7b00e435e4eef896a3bbc4314ef38ac215ea778c04503953bbe263825914a13bb62978eeb89ba16ba774c0f302011c6639387188d8f1d1c3634ee79db2288a772c04502e13b8e10c83069dbf3b7c5114ee181e20bac0824edf9db2255a76ec17b02013b6e08b8146834b071c00781a49db309544314ed783020d3a76ac14702321292769c0451d9a072a768c183020d08f6320823d02e13b3e026850707053b3604a809100453b2e19e85c701e20af2760c0f31d811a5637086949d93117c4cc4ec589fa14ca606c55d0ab6139a15cc33d01e20ae23a2c7470e8904b67628ec9025a04bc6064ec9986e04a460e4ec789fa14ba762cc2d182a04ac6404ec3822a020c0a34ec1897217341ba845886170cec18540ff82c203fa75fc18309851ade36a86b69d7b00ec1b04423896e12e42114ebb8a0a14043204eb984320c224eac25313a93ade27880410e6b145402b87350ce31c943384eb581e20afa759c19109fa0722186c33b06193ac6321859f0c29091619f82449d5f0ce40be83489d5b0904755c5690aca139a754c18b00be0852263c4010c9e131a1a8c65306a12a4e4f28a93049e2262609c0a50152304a753c0f308ad3a9619d85870b160c3a751c15702c20402750c18b00c6085274fc15702c2041a74ec0b300620a7421886611c9d1a2639286888d171b543454e9b89b613743074a5d8a0e297274cc6330c5e18b40e182c102d2091a74bc3390ca606141a64e958ca606141a74e938c8a0d0a748c083027201140114e8f8d5e1a6a2f6c4bb09720e0a084c6530211179e2f385ed0c813a3603182129d17063c01b81a4907b093412b883c821312d40c284c6820b04140ac81088197032c21442a9866a0aa2744c04701320e0a71fc2ad14b909ae0118e3f04d60af2743c06b07651ae63af86b88d1f1d4c3474e8581e6041a0e5c19103953a0e03583b494bb064452e4e8186720d4273fc10f08e50f8625d809907c139f603583b69cf703c40c082db020d39e6301811105ed39de19d860b0ab6190273ac4b50946130a739c4b7067618343204e7180720d7a737c03b034939b60c283508b6316540658272829f161427385c30b6105360a68157029d39ae275819e9cd313d4021836e9ccf075c0ce8e6580aa398e34e866d8e9a19b2730c033010d17e600b80868beb17e431285f49cbf07c40ce4e5d8856035272dc1870532068272cc17b0205395e0f5819c9cab174407c82bc9ca715d42b886409ca3164c306827481af10c405980d69c9f13b414e81a09c9b174407c84569c97035c35086878e721a1a330c6a10cc21a1c06a4e49806a0d7a723c5610489391625a84c69c8703f471dc0fb02e138d62a38075076902f63058308817702f405d817087c315ac1f04243867e090a09ec4bb0ad60f9209cc139027a020c0b880bb0322021c0118139027a38d2375c1951c751ab625d83e08cd319a435646e78e4a1b9a371c74b0dd5196632c86e29c83063c0d246f78e761bda357c74b0d5d1cce07981708e1f1984387465d8cba1cca332c6650d691aa63a686a88de30e7c1af46bd88920d8211fc33f047d199633286f08d631aa43a686b08d4f1d2c35346b38d7a1d0435946838e761a0a71fc0f701ea008a71ec0ef01da008a1a7c339069d297602681cc92c702fc13942d58c56189c10d824285a30b5416982c505a2258a16ac2d514ba0b1c4ba42d585920b544ad4e3b817e162c1394db982f636de07881069a9f045408c83b6833b061c0ce427d8322137413481ce84f309e46db827d1ae209ec6df42799a9e0a3c13c828b1ab909f613e82931aa136de6db8d4f9b720a0c14c8d4e9b73359c13f8db89b6f357c6db82871bb538e61fa83e9115938de0228e35809205c2425c25104b6212a719c2dd01e20412718c03506c138be7178e31004e00ac6544e319c5e308c0178c0c9c5f00a40168031181d) (q (ReplayFast.packedGroup 6 0x3cfe08b830c9e7b181c30584e69e6b15ac04c83e29e1b0e6c10248fb81d623ea785c39b04153b7e51582789db31b3c36c4ead858a21ba0e0c09503820912733c0dd01ca008a59cc41908ad294e1188ef892af15ac4ab4a5182d20b02526c653098528f62ff8616926324c424d8ade9473098c73c4a2b817e09ba511c0f908b1285615486cb0eb926e6766824492af026412248fb8b7e0aa237fc107020a039471e445188a21bfa431c69502651a3608686011dbe04ca152c21b048509b61938f3481570264756409f90c602ac47d809f0d1a288c1918a5281573c2c528823d07ce09b47928a231db2093c4ab89b9149a1584327857b0a5228e41fa8a2a813f294c7858a51013e02ac11e83e71e19027e47d809f0157060c526409f89123c2c528823d013e0294055826d1cce28f42af8f23144609541278957137202641218f03142a0a941158b389ccf08f41f68a3882ff05fc7334f2986763ca2785cf0b04793cde224835c941f38f4083437386e60f8a3eac2db1d2d1cce09984c58d261b7211ec68d1446218c11e8f371db2096c127895714a226e42b087d5010a29340bf864f098a15ec29487328fab08f412789b914a609b43ea8a0f142a0c5c63eccc7014231f279dc64f1c893ce60bd81469e6f1a345118863047a23ec12d824f14a226e42b08f37149a193c115824302b6391279bc23d14a609b41918a3900f6331a346c26d0d193cd678e8219069e055c0ad8f189e2f18bc7814115821a3c5a089c113022a008a798c0f308b13c5e18e8f1694971c7c37e472182f6038c7518146847b08f4431826d149a05fc74a8a2304b6093c528864f08020ffc51e84c3147226e4136817f0faa122424f84a314961c8450a8f31010a0d72390c3a50e41283e507815b1e613cce30083170c2d3cc608b875f0432283c0a380bf046600dc7664f2f8b921902796c3a51e5715641e54f298c0e0c2c793c58f0c813c960be8f238ca20d3a790c5151e3f197434e4f1b9a9e0f92507c1171e351a3674a8a4c8ccf182c186423d947223ec529849b10c623ec51c8a4d1e3e29441368e9514460ffc51e824f1372158412a8957011a12cc32784b500f605d43ea82a5047a2852152c323066204343008f210d1a1a3c36686670db20bdc17c874d054a083450781b504813c86086831502653c7e1368e951e3d3b5e3288ed69e3f096c5114f1d8432188c313830d02c63c0a78dc2191e333c0c317830c9e2f180417c4f0d949a399e32784c48e67128c1ae468189721cca136cf0d0d02218c13683e7149a193c7334f118ca215ea136cf0d04da2934327817f1e22391278ac6171e271cf436c4f1184da3c340bf864f09863c341ff8a3d147209b4244849f14960e941958a150e43044478487210dee0f0a787c0e101b6008a786cf0d10c51cb6381872c88a31c5c2284f0d94a209b412d832d1445399e7338a389e170fdc51c4f098c060e942394f07811e0f32782c6511dcd3c0630684869dcf06047734eff86ca16fc075845084db09b4526473b81e20af2136ceff0c9e12d434087d50e76288c1978863049e26e42b0823d9e06056c2b08f0302d2058c10c8241037215242738607047a163c187411b8c0e046c136830e8e771a0419c82e30e753bfe5288eff0ca63c02781c21904853bfe5288eff1e03288c12d88629dff1a040c28ee785c63a0276fc6170d2b1a543ad4e6787ea0fb45158a3d0a52399a73fc15b02d20402340ca4d0d023b7a736c4fd03951a06529810912ae3b9c4ab8e7f1cda28e4431840114560ffc51e808d0d020cb447d468180a20c4424d817500f602b4340868f0266043450a83271dcd39fe51c8e7f14560fd44314efd8a0e0e0277dc6d50eb13be60bd80e302913bbe091860d090939b65288e6d12ad3b8e06781009da703c4175410381e2040a75cc17f09853ade10c8eb58ac2090a756c56b04853a7630086168d071a0c3484e938bfe11c2748c0e302013a3639e86169cff39fc4ab435186720d4273fc1831ddd39b612c88629cd71adc34c47418bfe1d02733c55f0af5396e2b082409caf1cf430d4e4f80663a4211ec33f047909ae19e826a907b0cf475a4767867e3ab23b2c3911d6d1d8e0158e668ec30644769475f86763b8a3a9c33f1d711d4612c883c8e9b0cc4749474b830e3a723a3c5391d191d062578e7e8e77193c73647278062393a392c4ed1cb51c8e0c38e6a8dc313ac72b4199830e066210ac18b0429085e0c582168427062c10943ad86aa0eb21b5c35306d50dbe1a9836e85570cd415541b3831206ca0d7c189035d06c60c481b087530d541d442a7866a0a9a17ac33305e908e619b8238833f061c0cf419b830e066a108c18b042106860c381a084cf0634133434386620d0a209c35708250db61a9836c881f0d5c207441786ae105a208c357082111ce2578472879712cc1e5446f895e11ba36fc6e10dbd1b4e37086d28d971b8436546938e4e1a4a37cc7270df11c0e39387028dab1c9c391400d8daa0032352c6d50d4919fe36a867e8ce71b5433946bf8daa1afa331c7250cc51c1e39287068cfb1c9433e47118e4a1c42380c73b0e011c5e3a387168e7b1d4c3a8471f8ea61c7a367c7530d9d1b063a986c08e571d7c39546678ebe199a38ac75f0e291bee3af86fa8d9b1d7c36646c38ebe1b0a39cc7390e791bb63a086ec8d77) (ReplayFast.packedGroup 6 0x1a6c357836b0e523aa4567858305da3d0c13b8c6e9ed7323427884eb03d63dac6508c8d089e1034384836b08262b3c2be845318071734273441189d606840ce8285052207440ec8c6f18f2318c1568f6709ba07321b5c6590e120dac20883c7074a39f46474b8589d632547be8b85191a07ac3708f1f18053df664a853f191e0ef47be4b85992a02cc7be83bd191e0ed41db837108d2139c2be8415170a1b82725c2970252392c0d04f7d992a029444f4e7d8a7e0ed25bec03b18aa02cc1ad8385004a0044007840d073e0e6c6508c95191a10bc2278f7d077a323c29f83b5076e0f1c79a84691cfa104427784c909ea1c4c63186a516fa072a7bec417159d3dee01d8399188e113c6274f798a8e0eda7bbcf1f033910b62168c349eeb129408c84aa9edf12942558119090d3dae34d819c96e707c42bf80b916e61c8a354c2ad0399196e354865a9ed30e046464f67852209cc1568c789cfb0dac37284108dcf39f4389441781e611521b6c7110dce0f1c1f2836d06d60edc00384d108d2105a7a1c5d11e853c8610f811f060d1aae0d8825d0d761aaa35fc0b90b061052133c2670d7e1a6273ec68b01a939ae35381b09c83074c0ce4c09802600740434c0389e20e245ffc56f0a252fe6278851297b70cec19f8bd7846615041124bd18aee14b25dec5391cd63a825dcc6c702a92ed626d854a974f13842a549cd84b6094c4e64ba589c216ba5d0c33d06722e725ccc04100ad2e0602f807e96fb07440ce4b778a8e01d41124b73970a104a391c02b050e1c8a5b6cf1f0a2529ae5c8819c8ecb1104080423d80561d92018ca6b047a00c2535c03102d6057419e833f14d63aca5b4c00f06bd2d8e12d825313952cb60fd8e8a964f21f44208251114d2c6626d83b4950711ac4904a6b83fa041a11ecb6302d6057408080391ce20d841d083e704791b9638786e486df13ac7908722847b18e45b1816b08b20cec315815d067a0ce408381010d7a11042f78a2b05d607440fd8b6d047a2cb458c8b26847b18ac31c85ef070a010411e8bff18062ee45bb828700562e6211ec33b067a0dbc0158b7d17022dcc5b485d7089e08f4541826314d50dbe02080570cda1a741b78c0916fa2ef42768287033d0dbe02080570cd619642788b8906de113c5fc4b6d8c5618e42f78b6d17a12c665978b1917422c3a5b6cbd716da2ed45ed8ba18bae0a1c11e4b998e462e467318056971b398c0ce4b8989d2175c3b24b858e221a8a560ce3915820fb444a4b63867a0cfc5a7c507009a073a589c5250bdd290e29f8e7c942f1a8c33e80809367018c29c83aa935719840d044358bae10d42d346b3888638c2002c53f0a95000e0018005042a1acc133403180623dc24d4ca21049e26da18ac315142d00c635e8ba7067a0cec5158b8900622d8c19f833913522e141168b9105060bbc50889ab049e21424d4c031044e2d8a49bc05f010123f6035808684f719e434f403180622e2413d8285169e0a1c35e8ba684f723f413d893700622e240b5833b02ba0ce4080803913521a8439c89b3089211140718ba7174213b42c085a90c220cbc5c849b3867e0ce450e89b306ba09442948a42935309ec589802b03a2066247ec42b02d605741b08039020123ae2c485b291d323ac474831711f9256e2eb809e926f09ec0cb82048b4b0e44278804106dd10ce27d8380815f160c05c8412806309ec0e8833b067a09c413785b11456162c0578b99169e2e9c218829d006213b4330819e84f70cec19e8f6b16c609ec5c482710b6228ac2c58b99169e1d2c5d3427b9ed62d8c2d28433067a0cfc19c89a904f639045c682eb162600ac7b4895b126e3dd40ce49a9867a10cc19c8a07128a0cfc4d44b9d9eda0baa2d2cb9d174e13b42d24b9d973a1af45a749a9849226a25cec0cf1ee116967378b6288673dac5b18b1303d20cf419d815d06723dcc0b5810114562e247b78b131eee2e942f58ba70b023dac5b184ed00562e742ea8f67128e25240cf86a10e72169c2d28433062e2e845c88145065d3dde7b58b6300562e7419c8f67067e0e5c0f88723129224d47bac6a30ce2093c02d4f7382d605740834f7182d605740804f6f9ece0cf419c809f05d62e3416682cf12913db631586390bdd3d9e7b38f6c9c8339045c4833d067209ec1438b8d174e0bac2f58b9d16260e5c5d24f6d9c822e2419e83391ed62d8c13d828504fe2e345a78b9105d62c4c7b4833b0c560ce419781451d7225a27b5c16b02ba3a2c0804e4186760cf47204f6983e20a1c5d285eb174d3d9e19d833d04c62e24720c27104de28ac2c58013169e39045d3829d16c53cee1ff8f3a9ecb0c843a64f63866618043954f61862e03ac2df8263058a0aa43a686c30dad3d7e0c9819104813c9e2c98f269ebb16f413182c9054d3d6e169859f1bc10a960118ecd054904ce03d817502653d661218245043a06e42734f578d0a03527aac5410a953cae0478f2a89b31c3c26c4a73864a29ca1a4c18106913d4e091860d09053d46251864b1d713d3e32584071c893d36196834e855716fc07582aa9e8f0b947a346d18d8e1b427a5c49b0d193d2635286989e8f1934740468d863a1a327a2cf4503ee07a46b24f4598ee07ac6214f4381f2116a064c5bb0bc1031606480c502e12bbe46283ed15dd3d0619d811702e10dce04b855f06e5))) (q (ReplayFast.packedGroup 6 0x4c0078357189231042a08061187e0db4389870b0e221a2c35b800d0e3a313c0a083d10d2e06b4621829501a906b6270853704ea09cc17682ad042e06b461e43d1989e10ac06a85a108cd0db61ac842b0076003c2098141189d0dae0c3818b0a8230fa0a0c44d089e05021b3c367050e0a24611436798520a7462041418702311a021c141191e00ec62a8039187602cc094842b004a004c008853f076e11a402186af0e12105435f84d7099a15f46378e4b190a08a46328ea905da09d2021c12900220504647853f076e11a401d8c55030e00e461d80b3165e2cc41ac842b004a0054009800f06ae1a6c1b68285052e0a446378c8518f23944114841106d6319465384cb099a017c20a87130d6e0034754804305da139c137858f1ca60d9c16f852c86db1a1472e4141807230ec059803b18aa04a41ac842b004a004c007814106da32846538f5700c2061c05983570e12195c02183d1099a0f4a1e8c0b313550db6059866108210506030803b18aa061c01c8c3b01662cbc598812906b20094009800f06ae0a1414b829118de321463c836d077a32541148c650a720eac65384eb08221a6c3578ea905da09d4137857d055a050463143ab8aee152c26d853d0a76179c5e8436d802200ec62a803918760a146378297190a0a4463c8061030e02cc094835908560094009800f06da10441b58ca7099613341e88675075632821e8c00f002600940948359007230ec01d8c5500220a146378297190a061c1488c7906da0dac26684cb0822329c03080b308560d5c03f8ca107a21bcc377800d0e1e010c1e9c413089a113c7b443d180c20ea41e383d1014a32521e8c577080d0eae1ab86e30e12195c1d4841300860f1c227837f19190db60308b2f16621a6c35186af0dc619f404081270452319429c8ea90e8e0ea41d582ed046a0f1c234826f065e049404d82af068a05c21b5c29118f20a5c642828518de2cbc5988411033a329c0e883670ae215d47938f6703a6318a021c4fd09f6318c0218c8c86cf14c429a84dd09ee09d417e85e6841f13ec1bf41418a721abc32b8729035a1d1a096c381185d04a601c8129187600e4216857f007600e461184ed06b6009400a80130022003c206812d184e017c0a0836706d611a41fd83b506da02ac20789e9085e083c7a98a7a86db004401c8c2707f60ed41ad836b08d2017c01d8c23070a009400a800f081e10bc61b83c118660e641cf83d307a230bc61c8c350dc2113c1b686a2885f02ac6138b0d161211dc23c854b07fa30cc0528843041e08dc43a8c25061e09f419584e70956193c75d440f8072309c01d8c23004a003c055840f0d36067437081d103a630e47368c24881f00e401d8c23030e003c1ab86af0e121ca410986bf081e13bc11b8c29184a072c0e782ad1e1630bc2278c3487f7004401c835b06d611a401d8c23030e00941ab8c310a720eb41de8c3307320e7c6178c3909e23d2437043ad8a72017c1d586f30d6e19fc352821300fe092c0ce436b876e30c4217854b094a100461980a5077a227a1b3c05f0a6e136c270853d0a7e30c41b58c3706ce13642328a4486cf30c42bf84ed030e1034234848702460d9c34d83fb03410d9e1ab86e30e121ca41d6840f078e0d9c2268383185d119661b83110afe13b40c38b0716160d5c254846508da13640d0869b0d421abc39487390426169c2ab86430b723a3439744d989520a1c614832b04e911961958a3f07f709d41438c2886d710342448582828300ec01a8232825b00ec01c8c2306b600940088541025a30c41da836b078e150427683850532068435187070a9615b41fe83fb186504b62a0857f007600e461184ed06b600d40128141024e08a4616812d0532068435087390b520c8c2a584ab08023a5461980a510fd10be2178c3682830d6c01c814106d708a4616414180c200ec01c8c2309da009414c814103420ef43508c330e720e7c2d38c3904ef175c61a414189da0a6450b81a082530d6c01d8025002202cc13b857f08621d2c3828c490252311414d8acf0d0a1c242098f7b18960ef45184129825200ec3a58011004a0d6c1b5870518920184218857f0166003c1148c3f031614e423284a9094a050426c8c4b077a1bb437987130752104c1e383c9089a311c1c184c717691bb633f893689b315fc01d835707320e7c7bd8c4718a6104c27484f109b1119601d8c4900c210c42bf80b3004a004c2068469082a1c4c386868b0dda035c1d58289077a31046258e5107323dec24381610232249a094c03b0e9600441ad836b0e0a312403084310afe02cc1c281270252311411484a9187e11a429c84150e161c3438e86ed07560ef4625839f1ef6314c62785d708c91c16218857f01660e1429f83b5076e0f1c23484150e161c142a5856d07fa312c1fdc0a507f52b3e14d812901ad0dae01d874b086202cc1ad8035007200940088c5102560daa493c455124d160e23f842f88d60efc568436b98a215fc206836b045230fc21785830a7a14fc624847f08d62b422c1c9370cea1c2420a846908d60edc624442f87820efc6258c490a7e0ed41fe854a86d73144622814d0c2224a213bc277085e328213bcb7d194e00ec62a80b306b60e140128015002600440078b8507323234650844f1ed6323427884eb030e02cc1ab840d0a6e13842a08c650822) (q (ReplayFast.packedGroup 6 0xea41df86290c6e17bc25a8ade87530eb40978425077e06ac00583a90bae0f1c5f943a9896a12dc1d48bfa884b002c5f4842d084a175c5f1442d8c5218dc2f7442580162f8c0d58be1084a10b42178397164510be25a8ac8885b12d425c8399179a113c57e4425896a2f7c1e08ade87f712e425d84f309e22e5c7678bcc87a30d541fd80b907a1108e01f8734882b12e425d8b9f1d9e2f4a208c4b909762ea47678bdc840712e425b8202875b04bc5f284110016301c27486290c6e06ac5fa85ef17fa175c1d6839716550eb61d684b9097610542278bd51d9e2e8c595803f03ca1cd220ac4b9096e12ec57c8aeb074a2b62208c0271655103e01c8360875b12e425d84f309e206b65d18ecf17a904be09786bd03590ea62358ada835b2d545ad81ad16ae11ac1df83a8825f002c2248b55087e2d6c03c815f02ce05241df84b716ae11ac2078b4d09d60eb45a9812f12410eb60178229075a2d42207c6310c52057c0b384b7045a089c5a9830d069e04bc4838913062623da1fdc46b0d7d0f6e05f827487a712dc25d8e8687a31c3c32f40a38146227213bc71702a903660b6815f03560402069c43f035902060b6815f0d7a0402005c08102da057c080800b16923924600814117ce09dc0d58bf708d6113c1d48bd907760e645f8400b801605b40af80d308920402069c0d302822f9c60283bf00f212e40af8167096e0d8435e801316ba0524212812b15062fda069c27d096a12dc22384a48017002c040cc05005b3bdc13e400b981605045f38061077e00b41e88b5d025610dc040867b0cfa1a1c35180d300160362016c02d16ba0f460a08be7077e06ac5fb83c788d60ea625a84b715b50366016812b086e0364393829b16fe08b45e541ab888206aa1b6c4b7097601d42a383b886d7033c13e43699e26184a065c4b9096e032a13bc4b5097212dc25d8ae915ee09dc56b427d82da057c0804277874a05045f34217804e02845c6805a84232da41be4203818210a20d9c58b0b5d06ae25c84b7035506b62c484228357030421241a1967a3b3c59b4141896e12ec096c53f076104a630681230619049e0c082e71d01035e0c8818f040503560268efc816b0ff41f140438c9217da012c2dd057d002601d8009189e002401d80391846010c09480d5004a0a54621829b188a0d9c0598b0f162215fc21580130022003c206844b016a31241da83b708d211e42508477082a1c4c35b80d705da0bec61f805f042202ac11b8c3d055a09f413940d784de0cbc15882af068a0d1c0b883db0c8102d601d80391846009414a8c43053631141b38013016a1c4c35b8229187e062c750874705da08dc13782ad187902d601d80391846009414d8c4506ce02cc2bf842b00260d5c20980d706da113c61e84dd09de311c0c4827509f60bb417d8c53187e13a45de4025807600e461180b30afe10ac0128011016a31241db84690dce105205ac0b50e7e00ec01c8c23016615fc2158025189e049c6228acf0d0a1c24209836d089e311c27d8c5309d210d2093c03b189e1ad401c8c23016615fc2158025045230fc0c58747046e30f437380d7807600e461180b30856104c1b6844f0a0e311a05ac03b0072308c059857f06b210ac012800f0d121c4406b84150826049c0958469089a3144627854b094e0db4227864f0aba311c1be84fb07fe15ea004c0430e96002402184ed0afe04a41ac842b007600e4012800f016a0d9c0d0869b0d421c2439c84130b4e113461a844f0bae30bc2198c38816b010c276857f025210ac01c8025016a30ac14981a10d421ce40d585a6816b00e406a8009008613b42bf812906b210ac0128013001e02d40ce869b0d3a1c2432e8413089a30d42278c2f070213bc27d8c390bae14442b6854a816b074409686a9016904b626e8273055a02d60e98c248013010c01c8025001e02e40598c2900121a6c27681a1052630ac0ce81d10dc2074c61c8c2509fa1aa2004c0b30072010c09480d5016a0a4c14c8c2d0172002401c8c2b0d5e2c345848c2909da0094009800f0a9608a40a0856d184e13742c785931ca630e437081eb0d3a197409682770a2104b626784f30426309411a82ad039d02d601c80b3017230a45868b09016a001c27681870afe10ac012801506ae068435087390b4e152c61a85d7187215c42ba8f2709ce13bc39484ed08561a8439c85a90b4e04b40d5c5db186904b632185fd09de1a9c5838b0b186a175c61c84fd184a074c0964141845209d41398c2705da0ab41088237184904b60d881b30aa616f450a40d5808615fc0948359085600ec01c80250026003c1ab853709b6138429f80d50016002405c80b31852308c5848b0d186213b4096869b0d421abc37187290e7230d40a085a70baa175c2ed8c39185614cc0fe8c2509ea30bc1bf83c707520ef41d58c3282830a6413a8c2d05da0bec7548c26825b13b427081a1052609cc61582ad1c82309206ac129008614fc27085370afe0d64215803b00720094009800f06ae03546118c31030e13b4030812d0d3606841b38299052609d41398c2d18560bb417d82ad184e3094754819d177a1ad40d58662825b136c29b83570e121ca432b8413089a0da409640d58252010c26d857f0856009406a828902821b9c1b641418e96010a06ac74b00760dac29f84db0a6e15fc1ac842b004a) (ReplayFast.packedGroup 6 0x72a20dc41b08ad249e0c88195057513de27b852e924313dc29649138056399421243a98ace0ea22f0c6430b3a1782483c1851e8d23de20e8536913f3b3c1d0489d81f20b047268595832a1654273467f8cfe04da43ac29b1b111d8e1448d568e93106c75344d589ce106c72641f589aa07d2263c183098d1d1e16e81ce8e7f0ba402147398ae63912381c7550eb21d1438185e10bbe0e3478347358b4e1cbe52585a88e4f023c228c0eb08a1187e39e86fc8b7f1d1439e859f0c3d11461b285bf08a11c960f581d318c11c8e62881eb19451c7638e8d8103a6369a38ec1eb03be34f238bc1f703ba07a46a246ed8c861674376471193da0fb44fa470f803a006404d470d828a1342385c185098d1c1e07c82c08d33108c2328391026d19fe0fb81e90cfd108e211867f8d321c1c6c744d189a2360c67a82891aa9135e02085a509ae015209bc1370cfd187e309861f0bc11c1e144829d1ab51c16629828718d91bce0ab848288a311441e646ef82c20b0234cc42319f1119623286988ddb125430d46e99cae1b62358c6b10afd1b9e01584250722010473246e39cd61a6a370c17706461d321b3c71f0db109ee0178b8104f606720a8c10f10c628f209bc19706ce30ec1428c6e826b04d40a881368d7f1d3c30946b79d9e3a2411f46b590ce0b2442946a7809207320edc1f303b630f2350c28919d51a666bc8cf30512354a34bc49d05f51a2e091830e8d1301340e54687987a077c62942b380920aca342cc4f03ba350233fc36718a919ee6a38ce9051234da334c2ab01d62ee2331c7030e91198635881b085670acc0e6442983063912062c0c50851197e31386350bdd18462de85e28bfb06447274415805610521e8c18d07a117b61aa8bbc854b3d7c15245b99d563d6210bc1e9042d144627b851087f7031c1fd45a9811e3cb22d3c1111e1106960c781a4887710ec47545a18ca23a0226cc0f709b110960158424804b03c401240b58abe02d22c1c1831d0915fe0c5874686e70ff41b941f59e8a079c0fa8c528ac71744511455782fa3d322a9c5bd0551151e10c812880d301a403282428a6f0464241453582f63a4228ac6350c5e165c60645118a76139a285c4ff06fd13c6023817087f338e445283ef15990fce1fc88c307e622921fcc3f907ea2b7226cc1bb057d13560f98f4489a7134c05480a51835134e64880a119ad13462688285053a372a268cd2b050e341a232c465050e0a1469244659a0a0a746e344238846374c14e8d0c88470a1c1428d34882b075c5c6805288233aec71b81cc87f7059c0b283ad9e4e09d21d4c56309cd0bee0c28a4c824f1934093424788d60efc49041af9dc604ba0d5c1870e4e3a3c3a341a187d626420cfc19f0342142c17d41a1897212ec1d4419f835e067c1cb8414833f020420881af005613ac28583ad033e068414e8293048e066c0d543ad810210440d781f109d6000c34e865d0a2a175c20a400389e613c400181ae85f705b40af82ef9dc6119a001c16d02be041c0b6815f1dc611941cb850b0005091e25c84bb048d0a8e0fd8e6e833f07c40cf4247976e3b3c5c541af897212ec5908ecf162906ae25c84bb177e3b3c5c741a183e21c8a001c19b010209f4233812f001612dc27784d509a613cc27882a30822068452183fb00062e545c585ed007a07ac58a802b0e461a6c1158b8700c6195c05c81ab1735000e00584b909763b3c11584f1176e0a1c25b8a4307f613442678bad00c608c45e082ef042a000c357869b0e49068625c84bb0341066e097800b097212ec12384f309e20684005824709e60204278841109de06bc13e822b046213ac3188167061a28ac1568b95172617b414c803d03d62c540cd802b1721091e00581af04fa0204097824716960bec5d481d909d62cc4015803f14d50bee25b8a4317d2032c5fd8357001613ac0c381a7055a08ac2088963176615f429c8729166219ac0f8802b1731091e0d780810c5218dc12385ef04fa0ab451584bb09723b3c318816705f60c34118812f00162c142118b3c85f709f41568a2b097612e4767812f00160bec1158b3d075a108e0f8802b17122d12123c1af0102119c097800b0c5218dc2f7824708450eb659483ad163d091e1158246884713ac59b8b45160a07642eb8422848f05bc31d8247001612dc521823103d6081426c85350532144229acbab178e08dc2eb89428a2312dc25d894d013e25444a785d7074a2f8a26ccb93173e0eb614c895a835f09f4065808108ce04bc0058b3517062dd4274857f035d0a8e25c84bb075906be25b8a4316e2032c5ba83570c62059c118822b061a2d9c515818b0a720a8c1568b6509e6077c11b86990cd206ba211c02b0845135e33986e8899b145439b86a5033512a60f5800a88f313ac0f58bfe88cf08bc233812f1dee2cca236c273061d119e0978467045e2cca233c467045e2d1a233c6bd08ce08b400586290c6e12dc1178b3b169606ac3088b43168a17bc23585d71601119e0a0822f167d04be0a0812e88cb13cc2788414886f08dc3554435807e1d8a219c02f0dc104be016812e885f13cc01f81e5036110b625a84bb081110962758e5e878f13ac0ce43ad89e613c41d4cb651d9e2dba108c4b909760842097c12f07522d6c5aa83bf16c2002c31484b50c6e2d642f785d715bd0ea609783ad084a)))) (q (q (ReplayFast.packedGroup 6 0x20d412d89a4804b16dc012475d89ba285a023c381008e1ab23a4c03906b91ce6311862d0bdd1c9607882c08e2f060c3258e448e07149c0ccc6490af5014e050819900a5179e26d853d0bce14ba374ce2d0722384a20dc5c908351b4e2ac8f068d13181447b463d8b921d22133c5070d1106360c68266859718f456441ef83de0b2c3698aa085970b2c16b8a668da70b3c52b45a78b4e25ea35ac219024918f631e8ac28a87150c1d8468782c2120a0d0c99f03422622280c501039107e621c8ebc83df26344b682cd12bd07b638b87250d0d0666731819883c71d2c64c41d983da07646298c3d03c6310a0ecc1d903de075463041d983b231da0f6c6b503f207840f68d448d6b1ad469c81e51ac91ad60f881d71b2907660ec8c568cc7198c6418c4503b23162331c6631ade079469d466383ae07c46ce463d88be2b1220ac03f0829169e4d0846113311656020803f1b411536087810d14ed107e2de82a6883b086408b832b06190f2e24785a6818303042cb426b9672129a134c11d083d04e650c824f135d03e607c81830c4e1ce44de40f98a76189c77381390c6a2bb42ae855f0ae215cc07c841d05ba1cec49382610b2a1d742a68ab1109e2ab4606858b04d209ac55c859f079602940548c208797167c7ad8aa514e2180418d83cb0d7d15360d1820a883b03e457686271dce04e43ae841d15720b2452d441d8abe189c773854d159e2ac44278ab914b630342cf85bd083a2a94259863d0da629c231ec55f0c4e3b9c5528a9d07da15cc31e891502ea292c192807b1386054466d8229155e048c752441d8c4e3b9c55c884f0abe153412781791eca27d44f686d70966142c7b188e70c7a271a17bc41d095503e657685730ae2157c2ae853b0c6a03e417b82dd004a1cec2ca8e4d113d0bde3ae8aed0abe189c773854d0d6a217c55888c7115a220c452886b0b3e0c84259850b103a18f417b88768a170c84374894281f32bb42b9855f0aba14ec3138ee70c6a21b43ae866305ba009439d80f90a1606cc441885f05a63d6c6ee889b117a0d9445846638eba2bb42af886d0c4e3b9c2a686b51562231c4568883108e217c44a88a510d6167c19085bd0cc61c0c376894e8c7b05ec2b8862f0656045c79f82270c7a082a3aec6271dce280a341c68311510f2e317854d0d9a1bec73c83cb155e0e8c09084868da70c6c17bc60105ed154e0b0816900ee38f2199c18305ba36da17bc3330b7a0b24131875d0d961b4c0a9c55302a60bda433ca0504b6219a576c6271dce27f224fc49f1d71169e32283170b4e3bec74e4aeb863629ba374c49b0dd1198e1b284610cc6032256ccc13198a028463949c380f60fb466349218326063c119488991120c9442946638cc63c1a427cab5049e280241dc921107504e656c89c302f604e44278573045e05fc105813b0c792b664e18083010a189c7738acf15a338f429a8e3092330c6418d8918959f1dfc3f4824f0f812ae650f824f13692ac63238ace955b023404589f494b7296412789c085770c9415d4a4b953a28c624d8ab48d1b190c346414387da2bb209cc84f0c4e3b9c4fe89c30106021431381430272063c71e41438306050c75f49f7852e34aa4e6c9cd154e093c4fb49d789362292421c87f116a0944421463d85ba15744eb8204827305ec042863d0c7628c410280ef008a04e40804a0590ce093c502484d909a22224e1c84f045e17e451849219242096c4e149d78c7a18ec5258ee5039d1a0e550824f13e102b634180ac909f213c29489bd8a76152a490c9bd14b5213e2b889208d6b213c35a8886909f275c16982cd109d275e756809e90db2b041fc888a90cf2ae412989d69077219c41d886c937b094c4de481f903e0c841918814903f207c18f886493f71e0c12887749387093c4e1483b84a220ea4eac9d5107126a64d4825b04a626b24eac86104a2214a465c9ef049e2a7a426c84d04a2232a0a1c143020106ae11b81aa84732b4411c49cf90f6275444b48b9939e22e442249cf939e094c1278aac939f273c12d89fa9173220412888b8929f22cc4a788b6940723144ff824f156527f65018ad91562093c4fe4ad984b62be2501caeb11852756128883e90972b644258ab7049e280a425c84b13a92b6656c88c895f3094c4e84aeb908e09444414ad99096221a1c5cc4f071635d2568c25b04a62722548c015003e021a4f1ccd1072233824f0c9e1049e22522fcc00f0bf108e64f1824f1521023e0478238959f190c55a4a83843e01da53dc647068524c64988b0294d7372c13f8d82949b35a46dd82871bed13fe27f8382883f121c242841f0955292e02489e88713292c526839507123222526cc9f07163842525cc911c120e4470e4a4389fe0dea285c04d0a1513667078e2907223272135c4d904d5242e189831f0642242a51fc49b09262b6a505c5bb14151a463808690946318f4317863b0c4e28c24f4c63d0c5e18ec31389e8947b150c1da4a318416081416e89e89447019c0328170942f011c1bf4a1584c623ea4f4cebb039d26ae2af8404857717fc249810f057523de25088f681f318d426c8e5501f2142c2ca845a92b7189c31a8b1292a3316c0f48d3c929f15742af86350e9203cc22c8c0d00360dfa4a1c177063e0d0a49bc191031e080234ac1e918b90aee09886951d6103de15e82bb01ee) (q (ReplayFast.packedGroup 6 0xa0c676496b85020a6c6ae426b84d612aa442c8851396092c43e493b92d6093c49d49d393a620aa541c64f1d7128f649f824f12e128e61958eda94430b6c15c497f823e2a0a4b2c96502a625fa503c53b0a7a19024e9c96d049e24f2464c7a50ed6093c3cf489d9292208c12789348ba315b4457825b10550dd61ba85d11139095e12b8a21119221824cacd3119ee0a1c684425784ae214c12c894884af095c12d882290ff095c43f49919d56139c2a0824284230f84108490392ae28f4481496f84ae095445348af90fa22bc4b649039c6a0902464c25512a916de2db88c904b2095c44348c99192095455b48b5916a265412a8aa691d3096412d896e91970cfc048807302e1212646588a684d309a4253483d80c201fa3b2c4e10ec913561ba84d48ea31d44424883c91830dd455748af84b22a7a442c25504922102424c24b0492221241ec84904aa274a417c3ed13211e162b080f88f03189431a857a89ff157c27f42cf859e281a383c5d10e0d040e0c081028c17182c1874765843a1d9a368c31b04c628e436888fa80af00fc02b421184223b3a393c2dd169d015e0f080568a8b151423b83b68e2726a405583b28dcf0734759804504851b8e2eb823c879f0f3c1af800f00222c641bf46b3846e06b2006c3570082113c0068713082519d61438299053a340a335c66b050a0a5c6df466b9a4209fc68746618b8e20f21a4c2e30691196e192859f0c35054624981508caf193456145bf83e21b9a2c5c14b0d66051a297c8e912162464481452d8aee152a254c08111ed116e25c8f2e87f705f456743d389ba16ca0a9c31b02a50f26316845a874f152c26d852e86db137c297435389c6152a177c4db0a5908467268a5c83630cfc32785610c81044e0898146835b196c0d8412f89e6144a069c0f1067a1904160830507f502c62ac872681472cac0698b7b0146119c01481ad0162002c177812f07ce18ec31484b7097615ec2b781f7015222bc3c0878500aa23043358657074e0842051c14117ca034c5bd822f06ba2f5409783c909762d1c1de80a316550bbe0698b7b070a09ee01d835e825f2fbc0698b7b007605b40af835f073e0bba069c27b001613ac254812f070a0d4c069856f17dd034e069842c825f3924097435d897212ec1cd837a84f704bc77a8bef07a62f940b6815f1c9238c41cd8bd517fa0f2413d844f0eca2fd213dc4b5097212ec57440d3825e12e413d84ed09d6301c0058e490aee034c1cd852916562fbc5fa8bfd17aa07a4054844f105d09ee2b6812f0b7e09ec1a9800b1dea2fbc595802b035a06743518671015201521a9c0030a261cdc3528425165509ee09783851c91084e5b68424825f2cac097821182822f92097c12f180e13b45a381e900c20d540d6802f030e067434d86a30cae19c40588b5b014201541c28e70825f2d1c0178187096a12ec0f480a1025e2f541a986e7001605045f28061042201fc1de8bef073e1012108c1ad0cea19dc32b866d016201545ad838500723cda097c1e9035a00bc25c84bb1d9e2e8c0978be506da2ec411b8212825f01841aa84bb09723b3c5d180a103d206b4017818701a62fd4108807f0cea19dc35786570cda09ec05880b900aa2ec45ad812f17760e142a0844909f6162c1ae4211877a08441cc8bee835b12e425d803f008206b22d2c44f0b4916fe0f48b2a816302cc0588bbb01962fd2267c64505a61d3436d85bf0db1132e2028411080d084e02f84cf099613243308212899f067435f869b099e1abc109423d89d607c411e46bf8dc606720a9c2c904c61804321859f02a61afa584c32d02952c1e0c1810082a71b0c3668152960716ac2734b01867e15a43204af9982230841438c0e95db30342bd437b89f60dea090c483023b048408e4acf865a3c8a563c4e10b6522560798edc90c704640bd81488eab218c30a43f387e622523a2c6151e2629ea2f0c7550e8a1782562c1230c1a0c2a561c2e70695225655d889507ee2b1a560c83107ee267a1aec35d002a139a55cc1831e75047608e8022955f18f42734aad88b2139a552c01506bd29de78a834280b7016c2734a718a7e0eda533c1231e011826302860909cd296e2af86ac949701cc1db45c989f2172427348fd806a23f2521c0970045285e29e853f08fd281632784be8b8b1714753427b80be09ec11b84cb042527d63258ebe93ab2e9c2d749cf95822aea4e6c54909cd270e2b08702935301d47bc4999809a26624d2c183098122f628d84e68d2f38dc0e744118ca23b9c2084247996a0a1c65f412b8256091a208c5610ca222f42bd83511d2a10040c284b5067209b411482410486058c04a82db0822073474d869706b51a3624d81750d192666283837e88b3173422c497b9e4e09c24bac095039904ce08781328b1b16442c6864092e71724320859108b5253e73e8e3512830244121493988720d6a493c4fd039923de2c385850c8122f62bb8108916307f476240e781be039c766489f8b861704273486d94fe0964439483d85c220f2427c3ff0abe193c2bd43af875e0f92419cca9051232c2350c6a11a91016e00f83b680b3171422c400180b6000402c425184a22504419824f12e5210e4e68842906b3a8c0a442398472273a410c9a913a9094641a825b04a2208241ac93904a6209a2b5c0d5048a15ac52145b792ea) (ReplayFast.packedGroup 6 0xd4c0458417003e1fe43fb87950fe21fec1b28559021e05d41e686910261007e0ab808b0036137c1bf80cf003e08d404d805b0622063c0c8813310121e5c3f9880108e205d405682bb00a2201c59987a88267016c18881570e1a16a439a86fd0d1e1c7c39e819302661e720c9c3a500b60c440ca81930bfe0d042398eb10f22042c3cd833b061e38ec33a470d832a063c3fa8799101601ec1b28cbd19660a1c66a435382ae1de43b4877b0f121df4397834082ff00541a9878f0e1a1dbc0bf879388020d7a386c05b06a60cb40c784e3032205443e5879302fe14b4102417f80b606540c7870d02fd1e4e0ab824b0f491e3e02d832d06111e3671e810089e3012c278478b81023aea3b6c2b50ba51c4e6b882891aa108ee187817104763bc21b3c10f1d260d9c37046738a7e13ec1cd835f001e00441c083b70b92182472980048a67137c29942ff85fe0cba047c559011d146624e84c302b22ce228bc56f0152000433987370993146426485168a8738d4389854312811d064198cb88e7f18bc2bd46ef82ca2c8230dc3230c350d062478740862b0d0418a46dd862225aa35bc03109510fe61fc89ce82070b6c08141b1896a06c21e7c399079d198e11a81571d99142e322850a8c3307c448944d78722135a2f6c18b0bd9184e1898918869b149c39f432981561ada184c1570652093c184432993f6055a184c2530fd50546127815681af193c214405b81ae016c0c78191040205440ab824f0f11054636e8151069a0c241908328861305440ab86630612184c131824f05ba1dc2309c34d02ae093c3b9430982ae093c3b741518c8a0b0c49080790eda1bbc0bb815106121f4430c87c91e961f32184c663031e064c0ab819106120a1c6a582371a750c2637086d90e7a191428583090c251bbe3b682e90f1e055c2728191032616bc377879a8edb0c84191878e8637193c73a4309832a064c2fd860106121f7a06bc05b0636035c174876c81af035c3b6c6dd0f961fbc0ab84e50322064c3f685af0ddf167c6cf82371b65198e0ab81950322064c6d482371b21035e27180d70a4e152a18dc6dd0fde198c18d87dc8cc724841a68a9080b71b7402d86630fde1f74377831b86361f2a377c6dd0f4a063c0c886ef1a7607a462c46ef82ae063c0c9823703a6352a331c15704921b740ab8235119106a608c84a11df1016e02d87b102ae1b7412487ee80b706540c98307022e1b7402d81a90f260c843c741a98dba06540c98307022e016c0d4832302ae092c3ba41a98f4a0c8c3c5405b8dba055c331805b03521db2331c6ef02ae1f6412487a280b706440c78d3b032a364437786dd0eda016c16382871b26367c17585eb0cc51db60ca8193060e045c30c87a50f561e2c322817702a1016e0ca8193060e045c3c7819103260654183811702c60c2431786190dba055c27284e309be1db46cd82490fce1f8c2a584a700b6365c1d287e507fe1ab23b6c6190936124c3fd46ef832a06440c98309060e18b437746dd86921db436e818f0322195c1b681ec8edb1b740ab876b04a61eba3a8c1950322288236ec6510aae1d4236ac7ad02ae092c3bf405981e60162326c18f032207b2238c77b00f61e5a1a9c4e50c990ca63e587d7062e1f2215cc3eb07ee1dea0abc1570322064c72d835282af055c3dc818f03260ae43c6817706521f1c32283230466054403c87bf0f7618647a587b682a3063c0c9823300f20542194c2b90f8e1e340ab87b3065e11c430c87be85730ca43e082b909122a0a15cc34d0f6e1f1c3d9876d02ae1ee4322817905721b6439e8f328cc338146b682871b7911c60ab87b902ee0ae436c873d0dba1b5434986db0d8e1e7c1918191021e124c2ff861b1d6204c423887c50512103433085c50f6a23ec3de479f82ae1ee40c882d3058a1f1433087b48c37124c30a42b982ae1ee4190819503221d3416182c505721ed21a6c19503260cac58f43298f86055c3dc825b0ed9055e0ca819102ae28843da4157824e055a0ecc36d03b1055e3e281570f6e1ecc0a987c682af06540c98329064e0c1c18481570c460d343e3861b0f1a1ecc19284e5031e064432b82e30b5e1e7c6cf8d7103ae321230dc7b30b3e0b9c3e24619824622d227ac61b0c3a186221bc04109ea077421b48f78ae615e447b496f9d92264a494c5c30a1102e61908924801b02e400648f391e60e3c1c98e0a91e7324c1c38c8a863b0c7451248e982ee05d444148b5832a064c306830e8ea32a4449042518ea20942457c4ab090121fe43f8321063e24a243fca45064623ca416c8b511d221fc41645d1915e25bc2e8420785ca081a3afcf0302c61d7a376c649162517862f086ec966b33ac67f82871a010ca61948b1e96670ba4103c527040d2cbe0bd80ff028d2cae1b286d29653299c2534741874a1d0230ac5ff0c8a1852590c1670c812c7e08b8306815b04d40ba80ac92170a6414b8d30862b242c18a464d8b5e3d442d9434b8c9a0d2a34ac2dd04e51a1634281d30d2919d631686230be519ae33a866a96330ad40e64b159b1a0a146e84247848e339a586cce701423292585c55f07b904f604c813c959f05ec7a0490b864614ba18ac52f12160c52561c1810ca20b6c7404ab7914a095454e4aa79bc2360c1458df6953f3b6437045d18ba2262a4b5c96b053219aa4b5c96b19f6))) (q (ReplayFast.packedGroup 6 0xa7468c42a9853a380213bc18704e506365148461148d03d64ca829d050a373a064c0f5019902de2dd864708a209dc77f82cd01d615542a8871b0e2a1b2c36f8743055229ec06485e30b0202dc178850d03190d4e19e80f102210d06335871319e1088e111811f1e3109de259833508c203ac13b8efe80930124022811084770b444a2809f059a2522001c003047503a600180e88663000c2784309800619ca17cc00311ed0ae6001897a84fb000c46542158006281a109c003159d081e0018b0081a7000c0694203800625ca0ecc003075906be0018a228343000c2c6419f80061a5a0cdc0030bcd064e00183aa830f000c793418580063ca20bfc0031d7505c600185fc82df000c729416d800639da0b3c0031c85057e0018e3a8177000c05d414180061902088c00302e10366124824b11010316001858d0189032e44f85f2815f2bbc56f40a38d3a19745fc406388be291a016c3550312018c3594003800600b40514081871a113c04086e5015d02062278e688017118457940038006002c040848902ce294a001c4b50006036454e8a35022229f418980cb096e2b6c25d8bc508d604b45e14111896a000c08889ed01b22a7412788a4822318c420e800a819712d400180cb153a036631485570015032e25a80030196057c53e8a3509722b5c1988141062605b456f85bb0c8e044436b80d90685044625a84b715b6044430184bb159a05bc25686cd0e560be42a78559041a2b7475a89ec82db032c0a08003096a057c53e8a3515c212d425b8adb09722b5c3688ecb14c5057e318816706160cac0054141800605b425a863705860af453182c5146903660bc88a48103000c25a84b715b62b842468ad28017000c25a84b715c22b6c2498922800702040058141000612d425c84bb06ba2f3406c839f17be2f8c1b58b5500422f842278ae907d62bea06cc0810282000c25a84bb02fd02061dd83bf01b2002c1cf8081000618ec0b7824307760efc5a08629096a057c118834f13f902061df83bb00160e7c1158b408017050404083bf0776002c0018185033e10b45a0800b164a08ac5d782370d6210ba0c2c363000612d425d827d1ce210241d04081800612d425d808102ff100c5ef8e4907822cfa040c08100062c8c5ef800b096a12e425d83a106c63b3c0cf81e503420dac2338204810310b4001c17f0c7618a42bd817f010212ec25b8193076215b40b684b502be10145918385000606bc59f4003801607dc00184bb096e0ec41178b7109d6084a0bfc081097612dc0c983b102fe12d45918e491dea14a45ef822f01522dc40f4883082ff2cfc2bb83c117bd020604083bf0776036625a84bb1c9210145a04081877e15b40c285770102002c06c822f02fe07ac0fb8b1082ff002c1c2863b0c6e05fc0cf81a7073214220bfc4dd0016000c1aa863f0c7618c4314863706c614243c5817f0a261cc4357819b16222cc40c3822b162e14e40318729042a1604176827d07b62c6a0cdc00b000605fc28987370d4a1cc432c800b033610945bc419b8016169413e820317f61b8c5ba40d98016000c1c2863f0c7618c43148637160a0e640fb8b450a122cf43c58b4b09d2144c39886590b4a03645a14081830a15dc00a819301020e140b6815f0202041c067819b0c6218dc010859709cd006e00d8a4e830b0efc1dd863b02da18a40af8b410af638c41ae8bcf17da0404220818517d5064e26d84e109c627320c7c9a30b3e26820c2c4b5097212dc235844f15ed05fe27484eb170505462e185c1139904ce576851f139903fe2cf850a81d30ce4328858c815b093c12a893e812f099c2b1408b8126025c73340218882103a00dc8f90926292200ac01b02ae0054125876e8037006c0ab8021049e094c00a87d31e0a1f2a010c0150edd006e3d08015802a063c0c8808b0abe0084056801b01d214cc2bd81ed07fe1eb2074c08b0042131c36a401b8042022c328801a815b0084093801b82ae08d400d402180421dfc00a8ab9011500860458f05002a2ae40108156811703a405680ff01161daa07fc0ff01d202b43c3805b06120b643b883270f12054c3b940ff81d202b449b818f032207643b540e981d2055c18482530ea21f6a074c0ad00b6055c1848253101e0c9c40881530fc102b6093830880a305ec77c80e301fd007e2498366802b014400f8015015a014400a80e900a2005409987f707ea131c3f9413387da0fbc26387f081d31ff41f68802815b20141f687fe80a31dec00f8783002a1de41f4877f098e1dda00fc01505721de41f887f6802b00542b6801f00a21dfc3b987890612055c0c2876f0ea21dc40a987871e8e09343b5408b86da1932028c15704a6005200fc0150ada016c1938308802b007c00a815700a2092c12787ad1e0a1fa2028c0150efd008612787e8803f203400ac157002a1e0c408830904960d4400f87af05ca0b643f0880f0fb6054c3e9401f864e016a00dc01b119209243ba401582fe005200dc157046a092c464401582ae063c0c880150ede007c00d820704961e8200dc01b02ad007e3b7801f02ae006c78287a10a66193200fc1510e161f2a00dc24f0f95005632784e5002a16cc5528401088612fa00ac195031e005400d879309a1006e32784b500b60c440ab80210036137c00a80cf01d2060c2638a9106fe130c244849d087a) (q (ReplayFast.packedGroup 6 0x1a9a3d4c1e7189d14c627d853088cf119c6af47a5818609d23d1c2770b6202fc22547a187520f72168ced505a11e7e5758aa286270c4c1908a808eab21fc3aa8a1c8f3b1e7454a832512190eb659a83ad050a0a746d544b98bd212a425c45379ea614da3cec321063e247a36ec29913ed0bc61788d6887ef16741b4414387ee050a1d9c11d076502e605c8a1b11de0c8c51d44b98c1e12e200fc8f91492287c00f8a4e86831b741a040b981722a8c192890e81730c7c05c46a18a96195410a415982c20562236c11d090d084610882668187030c236467b92ba25944be45c78b8e17ba0efc42303d6077c33d43ad8d423532180cbd7060208ca168c32d0299031e06380c305a209c21a2c339068a0c9c1d645378a6e0cba3cdc283053235523ccc4eb1eed1e5e563854a8f271e4c3cac9551046094c49a47938f26092c12c89b68f27218412688388f230cf42e382148efb17a43be478f99ae385c1df8e1a8f171e2c2a54789842a152a299c33d0a6517b64818788843b08742f6478b89b614c21f8c8a5159a0fc456e478993522b145bb43d180be0f423c3cf5504651e0e125825913dd1dfe0e082a48bdb070c27345818b0217b23bcc2670a0e0ca21b7c1eb06dd199615681870ef115fe2bf866513651df62f28215160505660ac81468a2f07dc28b4113802a264202dc05b0225014e0f480528ab715742ad47679ebe26e22dcc0150b71088e00a8766835b0244111417f834e05fa0c4c1890359014e015805286eb0dd42b1465b8c86196a3bdc17b1069066e29d819a8ef300544e68c0d0a111c4612587108eef22144e94297852e0a64689435586aa092c12a89c88eeb09545424569931a15a44c747698c1205ba3b1c7630ed20c8419188f88ee70a641418d588ee3016c7878f38890b121c24284390955193632481950ae219323b7c5710aea13f407b476b8386391a3b4ca1f064a24523b1c933156a0c7c527475595520c9448847518bfe1c523a6c5f30e291d1632187448e7f068422b446d818e0442005c00b15e9047e00e811f08d91cee32485f0840703cc798863904051cde5138abd14ea2afc0a98a5e8dff1bfc476473192c2268c4a989a102a625a237fc6ff12391cbe172832e8e5705dc38a4729862e1c5238dc9331202054c48447158c8a29da08acacb12362a3c54f811486d319141b4874c822b246c08a8a788e2728044e089ff136a054c4e345df8c86167c2ef44e389c62b2a386c6090b2d0c7618e8a10811f237c04788f08c27184c53946e58dca3202385c1a107751c1e7148d851c1e16fc64e46ff920a247c0a988fe844b01c411244379bce32046cd84371b610c0e18182328ddb0ce417540b194ae272c54c8a8501622a5a372ce031ada08f46f346e383d2362a22dc45b0281133e19084ce8dab1adc62181dd1a711b2e2b085008d6f074c0f481e718ad0ece03983b28d6732740f48d848bfb17f462f81d318a106ae6d78deb1b3235a46fb81ab1a311ac617e81d88bb304642ec46af98ea07a46b140d386a612fc06945d982ca1bbc08b85d883c3320c1c68c7a83ab00c435781e103aa2c3a357c031163a075c5b546a5834e07240bfc03102fd1a5e581835a812f025c383404b8742012c080469181c6103a347c11d09010dae0b2836a8d1735b464081f11c0519d60798e71020119ce4cd849111b119ae24d88d88407080c55643838b9a1422168c33b022108ee168823a8097012c0798382877301cc08e83b887170e2c6b98d7d071e312a1c5c38b07260e1c62340f7867a139c25f818701ed0b5e00b81c6859f2da40e3423b8476027c16b82ce89f313e42e9465995e23cac500464d830e22f22d0c1810b41190625f873a8c7f05a475a463b94a2391a31bc0910dfd18c673881048c5313a410045fd83d207746a142f785ee129a2f9c9690c02268a2f3cf3d061d01ae03583e489d313f40cf445989f611620b6c33b028205b427445e38c0e0c3a2eec89f0bdd176e306868a8bb3085430745cf913e1bb22e0c2f90b65169625485ae8ab7156c581895a8b1b3ba42e944278342109a271ca7914c2138c51445698b3e25322b2c6230e7d155e47389ed093628022aac96f1341154602481c6858318b417e82c08a9f05fc0cf4539912a174a299c4bf0281143619f82410486011428641cd808a0732289c0951cce04020abc561046a055c19f8649113e0502286c17f039913c61e5889289d3181c273445b88b6300a164c2c9156503d64ca80f50ec63622272c9e31835138e0a98ac889bf02845c4874119820a1465744c982d2056c08344bf8b9e172c27344bb846a055c2b485651606197a25cc5e50bd2050225bc397071a305a25ac0a501522be2259c6b70b5d12b60a0830f030e174a246c48d095a381c2ed8dfe895b17642ee8e00891b376c6ec85d71bad11ce2828b1888e3069c0188187056e0854273414b82c6056c0a5446b81561022233cddb053a3442228cf1f09910bc61788df6887b0f94204442f81523052216c2ad169d0a5614a8d70883b05fc0e74043913e010a201c0bf00450fb608785ff0ea90fa621f88ea819b05a406643cd9c7a3962164c2c914b10eee304847e875b049408843ab849609544d6436d908e0924441436b8c6612121b3c891049e2a2a1aec02f107906360c6809e81972c0c0654355907e21ec124882885e3) (ReplayFast.packedGroup 6 0x13ac10b42a1805a03c45838ebd055a095c33f8341045211ac35b84d0853f09f4175405398b634f465d859500a5047e245811e84fb0d840078ebd005a081416e89bd0a962ed42a081cf042339fc12141c5868220820d7c3990ac5047e6978e2b0862389a016c40f01c600b2045c01507320fac204402d811600b43f9408b881e00b45d0844108ae037407d80fd1d1600e477b8015035e022c1708739000a152c5da8ba708fe150413984bb04660724197860b023e058c7338211009d022e01c840f005a0374175808b055a0712108c01504a20fc410d86b5059107164de876704a105563e88408811700e41af80fb081e03f4220802d002a022c08e875d0eca094208ec3a1009a0844133827d1ccd022e01c835f081e00b477b801507320474231875d0c4a18d429f8ebf0812022c1f2411d807200b420780dd137a152c5da85410ec2184a075c3bb0902071408e40a789a620c2016c02d03fa00e43788ef7134a029a05ec08b07c5029e00a87ec813b1ba465040918432024201ec99907c21f1a017c399087900b601c836108560d7c1c28021019e0054161802d062208b4118822901fa037417482dd040a069c0188005176a2e9c4de809104e602f441087fb0e4e067c42582ff107600f420b810b066a16f445c84b101d60aac36286c30d8e1b0439e8743053e0a8427a85df013a2be46478c9b18ca00bc1e8409d8c3202740538154817b0a940e7402d80720d840e88015000a152c5d3854101ba0ba416e80e304e602f418a80330eca081441082ff107608bc6428db31c0e33346cf8dbf005a37ba019c0fd002a07ec01982328f4300545d380050f42050a0efc0f503be169a2e5c2eb0b5e172c231475d8eba0baa405c33d173920265d38272900f0ac417e8140900b0cec1374803823a0b3211fc21b047d0446197833b022120061a386548f830c7c3e047ff85d209420e5c5bd1415012602481ca85ff212c410859f0ff5044608882ff02811ff6177854a81a7034c17547fb90ce21322b5c56b012a02641be411b8446046c11f433f867e09423fcc15d098517262e48f308fef2b842488afe8feb1a1441841d383ba074c62544f9974e13e43c447f384a20cfc0cd47ef8c160cba3f6c54b0eca27f23e4c2290f91117e22f80f48fd700fc029428983da0ab433f423f8cc608fa140c2811a3237dc1448dba804706dc01147e990ae28dc12989b08fc738d411942838fc62c3468e82831a151f9e46287e5918e21ac0a988768fc72c3414d82891b791f8653e815315c11f7e66c80a119250996042878c805b099401f802709e600b222fc84b1172117c4214033834e00c407d80330f9606ba1bdcbb506f51f7632585dc897b12f43c447db815626a409e47d9840a0b7c5a7452f8a5e0baa3ebcf750ee212aa3e9c2f104ad1f464ab82508f9b020c042817b1e1e1e323e5c1a700620214041817b0f1a036c0b84453974e2ed422987968e8f1de41948746835b06b473047c988d609423e3c0d51c9a2d3a3e2c2ad06811c9e39382048f87081416e841c8ebb12fc23143f18ef21f0a060c0ab1332088c3ae823e806f00dc59680c085030a04683829b1b950a0614082831a55050e0a183f08f87088c26e83288edb06d4102414782c6056c0a34639840a0b7c0cf461384860942060c241044608fc31a862f0cc602fc060452f86ea155225dc4bb0773198c121409181ba039407180fd067e02ac048866303f606dc121815f0466399c29d83b912fe0cba289cea70c7203ca037c06f1cf9024611f815b02d20244289430591ea01ec42d42af855e0ac418286ef0221114e3be85ae863b114c3b64315863a14bc18a86128a03099c0e38501008a0f9218ec315063a14ba3e0c32512ed135652e84d51d9d0fae3d283e48287050c45683eb11851e960498a428ee70bc41ed87728e4b154c08044638e4a0baa22ec46308ba2bf21c1c37907051dce3b98a4c8d7f37fc6b58c7f047a3792330c4f30d7d126651589630b263cfa182c111060a1e9224bc6610932125c4c7466191ba125446945c593ea0e9a245c495092e122c49744578b8a393417540f381e6115c312862d0c6a116a076c96304e603b4080400b80160b2a13fc27f0cc1066e0cd854a8f3716c41a047738f3629aa13fc7731b1a09fc6e846dd8a7e292a063c0c704e50bc636e82f08dcf197c13b83408dbb1b746c1829b19e90f361e68b2e859b182424342c5858a027c50f82cd1419088663880a1198506160c282210dcd0b26198811100da008a162c2c9058a0b4c536442f98fa029421743cd810a020c1e646e7830a1b9a3dfc88b150a093c4ec45ed92e20c844d1406b80ca01aa03ac0750bd91ef640f8889102d0fd61fa88308f7701bc08847b98c5a14223d8c7b113111cfe0b1804e86f717e40e541af835e021a1aac35506f5116622c84e70b921cfa3dbc8b3116e117c46247b58ac21dfa110c22109cd0dee49d8828808f011c1bd47b3934225c4169895280c7027c0318a408f6320bc41847af8d7a0412024c01900911ea601c85528dab15dc06b46b7958226221cec39d08791abe623844f189907ce35787a903e61aba0edc6d50d6e076a3d6c4bf02d91eae62783911ae91b9e33384e6824b13f43734049802e0494024421184220e8214cc2991ba91a9e25485b288ab110c1ad44539c9a297422984550a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x6f4148408b8176022a12bc0a1199502ee00a83bd079a1c5c1e5852b0176095c1a5802d02090d2e2958e8a81770f2c2958257079a0e6c3d080ba84af0ce40cd834a817714ac01680bb04ad0f361cf83ca851f2e9c00284c9051d0f2e2fa865700590ef62a485ce875316444e6439d9482293c24a8a3487071524292889f0e750dee41c885d10a21cd442c42a1854228d21bac40f02090dae44f85f70a42032a199c763091904ae0a68dfd199237e46f6812b1a350a1668e8d6d050a36f218ec4430b590bbe27584cc85a3017c0308db4847b382c6498d7f047a3882152cedf043502a631180a885370e5428b42998ace0e0a14bc0150ec906560ca8402816f118405b4295867612b2001c33b00050a4e24983ec8523065423840a98c5e1ac2052c0a9014a3072147c0150a220e720d6c6dd0f7629c20a1c3410d2a086a045c08b176a2e9c0a1802d04220ce42a582db035a194c29c8214835b05f47618015035a0214568428d9c7a14d20d6c17d02b214d41684143811600540a1822f044e00140bd83cd063a3a2a0a1cba7011600540a18e97035a0a341e641ad9d2e05ec13c821b07b602fc4b180e1022e0ccc1a9866304a1050e0458ba7028606b4757828d84ae036c100878702e3069c0188170828705ec00a827904360f6c05f896301c2045c1a987a50812050c05d42759476286c18b8a12843709d410d828d052a33c2146c28f051a33ea13ac467052e359c14d8cee835b00541e640bb84ea2a9c14782931ad1022e0d68e6f035a0e9c5d380bb000a152c4de853d0a8208cc60485f9006a021c152808b00ce01941bd86ad061a050c3b9871d0f2906b61a481ac85170bbc49841ad805a0a2c1ba802d035a0412140c1f51d8e076a13acaa7053235820d6c28b04a20a2c016825704f202fc5d38281035a09d2145c0bb005a13244fe8ba70b71086e148828b05263482011c21b00450d3e03d88e081772e9c5da818301760ce474b810905f61f541088ee90ba612f205dc34f074e2e9c00a802d06d618ac0c181050992041c05d80f101de103c7338e6f04e60ea21b5c02d06d63afa1d4c2791e420c54246809e869f060c1d48653069d0ea61998183174e0054016810509923dcc0838e9f017609cc1d4862306160c541de822f044e068c0028552877b13247b9810501762e9c1398e9f04f2027c24685b90c510ea65d38333176a160c2e98f730f110dd6745810486d73bdc082431d8346154c08342ff9a4e0ef465742f1818609ba04bc3750ac610b404b402f805e242c43a8cf685530e7c102429f995a338c2188cdc8423103c071840f085600b477b82fb004200e419c82a9045a0d1c1938005137a152c5da8ba70422285c10a82e301ba0b6c1d3831d0116174c0f6844d0d6e2624339829e85df1c6c155ca3f0fed0aa6016803906720aa4043806700ca059a154c02d05c60a0674587868297214c0a5885684e3325c0048c1a823f1d5408f80b884d31fe410a422389ba0dac385421184e20cf41588214805f346c1548d6a805b05543ff802f045200b44de82108297217442883cb10b1051e4558aa304b62b9209dc52b0fb1033658a8d3280d32ca4197402f8a9615044de802f02aa00b40668e31045e00d4225806902aa00b4111882105be1e6a034c0690486052c04340cd84660ba4737402f805e055438b854b0a8214f45d38bb5137a00140178155005a051c718822f006a10e41348f3f0276088c72482f10199088e2a58541174e00b400a825104ae0bbc3e28222819b0b7c1388341104216e406684ba84d300542fc8803094d051e00a8233007639bc15182df0eca208413481471e7e1ab41388143050109a613482ab04e60a02178c39b0a5639bc12882571e6a050c178402f82aa00b417f8e31045e08ac01a8ef50cbe3db4002854b176a00bc32584a30f22302437384bb104100be204802f0156058c0ad863904a10bfe17f827b0f0d0bfe0aa802d073e197c00283a88557005413482ab02850bbe2a58bb5174e1d944ba8112833f37c46fa85d71bed05560cf82eb01e20cf40aa8229005a3a8c080817b0306152c19786a10562182a017c02f081505560cf8e6f05de067c016815509ee39fc122825082ab067c17580f102aa0bbc01681ed160e1adc3e9415585de067c0168e7f1d460bac1a9818302a90bbe0cf802d05d60ab4737834104ad071652e813d0a01067e00282ff033e08b42a581c505de08120e2c2ff033e08a401689bd04822e9c2a58231045a0b7400a8f0d040a3dc40e284f90caa060c39280ed06b2117c41041c59d46225420b832f0b62182a0cfc54b0a82067c13d8e490465067e17f80150a961d942a08ba705ba00b40cf822f1d46199c13881c4833f152c2a0823303fe067a1d4c54b0a820ea21e8c22f1dea08121d4c015046600ec13d855307322c1c73f843c85ff0bfc1af800f05ba00b45da8ba7039e39fc2dc427d83f607f416e83e10e4e09f217fc1fd033d0aae3d283a90d5909f61ee83df008a27a20cfc02d04fa3dc47518e7f06b2005400289bd0a962ed45d385410226067c1178553160e27f20cfc2dd040a1c9c0cf83a107ca060c20442a1999237b41df8dfc853f388c70c8dc91c42324c5b98d7e84fb09f4128802d06b60a7c0788b0704fa0e147188ebd054207b44ab86b70812095c2db882d0b46389464a8cdb1b06) (q (ReplayFast.packedGroup 6 0x1b424d88e0805f00cc045801b0bf208ac11784c70046152405d80151cc2019c0328eb5005e14742ba85711cda061401b80fd01a500de07b81db054a254a017c02f1016059a017c4c7006d006e04584c70066008c01785490176005400d81051ee20bac25f80490a3a15d42b889cd030e06840d7844a8093008c73780230176006c08282eb1d46022c2638033005e152400a823300920e841ac807103da236441889530f8210ba038c4d504ce38fc2af8070809308cc01180bb003604141758ea3002a022c2a484bf1ee2131c01785790ae60d641cc86650eba01c41a0804880e31dfc064821c8093217c4a9824b1369006e0198023005e022c2a480bb002a039474580dd0466020417580fd01f60cf425f87b500e2006c28e85750ae205bc4e6816d0c12061c024875c8037006c1d0407185d60cf411982c904ce01c4180875c8037022c2a4802301760bac01780e501ba1ed400a84bf067a3a2c26380330af215cc1fe8e35088211141cc86650eba03ac00d827f0aae0aac46c824b1039006e00d889d0ec61a2a040c0231d16022c2638033017600547b980370a3a15dc2ba8571139a095c0c3827910bd00de0fa803711b226843e0848c806f027c467894912b20c8c24640338066020c042802f002a0a32019c721005d008e017808b017600540118033045e08ac01b8359098e14a410281a70062082c04380651d6a019c60485f900f238cc39381cf13d20e8426e850507ce15e4139814302820c1c04f885f0bf60c545588a350522013c036c3c50c2e1bdc3ab40378a520f2a019c023011614a405d8033098e38cc75180370aca01b42d8830b062a10bc3f3885e80db022c29480370742008c08284c7006600bc22584a700da151c09482270e4d01b60178023011600542a48529006e0e844608e7f1ee238cc263803301760c54217885f010201b413780c302e61f9443788bb110e23347b0887880db022c29485650f0202ec00a8597139a0dc43f280ae806f008c0828e7f1ee23a8c719808b098e00cc017856d01760e142bc8573073200dc21c85b1034216e4047806d044e0a8c183831501be0a2c08f843681bf006c08f814a811f022c0118e7f0af23dc42b98037034216e471985b1005e10e4263803301762b1404787e7050604b41ce87130e36093c518404f893623e201bc08b002a15cc2bc839907fa0f9c01181051ee23a8c71984c7006614a401780bb089612242538037044e0a8c72d8129062a013c31684850746023c3f3839d01be04b60b88a9c81bf0f0c37a86f70df61d5c32c859f09e9023e50f8713049e217a027c1410a12182201bc0330116131c01780230896129c24483fd0ae615e41f38f711d4638cc05d8015055208cc0d3820d1c6a299c24382cd062a0ae42fd81b90682027c42f8a3515620a4430b87590e9e1be435c83c500f6023a019c023005e056429a4023805e0d640458529004600cc117822b01be021c03283a1079a082a019c02f088a022c0118a050a52110406783590176005401980dd0742095c3de804f0696089c1518037025a3d4c0a5881d117e231c46288e90575052e3de801b107236c411b8d9a825b02ec0458529005e110422280230aca2814019835904ae1ef4027801501ba0e841a582a3044e0b743c081d10ada28ac2cb89cd09de0ddc1b88121025a0a2c6d88d9b190208dc01f86aa825b052c4324081833e2312027c333126237cc640829b1c0500ce071802e8047022c2948023045e08ac1e880330415008e045802f0a5210041fe839901c615cc2bc844508820e1400a802306763d4c096804f05ba03ec04887a31e42399c036822705461cfc183406d80da09fc1558557103a093c48a406d80361d8c6b68ccb190238142768216809f3a7c2648209030a25fc0df8e66804700bc06e80bb011614a41ac840107fa0e6407185730af21114220842b0a92005418a802300da0b7407e82a31456013c037808105160eec3dc847e810302046fe406f876a005c037404f81f603f418a842b002a027c027801700de0a84040868f003502066de8dfb1bce380c0408d9a80df0ecc03783b102be18cc241404f802a399c1da804f0542058c240801b10be2c342eb8e0280db0c5400a8209091a06f446282c50441008e15482330416069c011803117ae08940368166873b2acc0b8c24f0e25037e10280df02e10bde1d5889c8493208c4298249107104ae0958a1a84af1d8c21741af894e0bdc38640c988420322052c0a50fbd04ae12789b0823f095c640402f8116152405d8015098e047c76b8e31081e3af41b08375001e00441758bdb0fae39fc25f80f10ef606bc017851d0aea15c422c816f139a04ac2c98340805f0bac1d0802f073a254c095868b012e3adc18a402f868200bc71f81ed0a5d06be00a808b0a92047c76b80bb06ea0bac25f84c706c2003c71880110fae3af45ed840f0af215cc2bb8399035e19941a0812b873a254c03186b2823f022c26385291e0a047c1d08e31081e3af41b083751d4638cc73f872700263ce42b08f03062a09bc217834110bd047e0458f05098e152405d80150af215cc1fe837505ba38c42078ebd06c20e647518f710466003c008801304063ce471a87d704ee109c1a088af00c6047c09543cd9d6a1c9a1e5c22f0f9608121a5c2050466008c39342919376093c51241bd8c82) (ReplayFast.packedGroup 6 0xde56c8813106e2094415882702ee126c300805e80430084006869102090086006801b045a07d401b8565098e08c40828e9f1dee0084241806f811e02ca01bc01b001a1684197833b0a92005401b85730af217041b585a4806f003400d822d03ea168419784c7046208a400a8383020a132477b80211d6a3d4c047889d1062063c586400d803600dc006832d0fe6006c006832d006e149417580f100a71a4476e400d806e0034025c0df01b1003601b80150a9202bc00a80370a3a27342b885750a4a15dc2638549003608c4114822d001a012c19382db01d2049472d8053081e039407e801b002a14744e685710aea14942bb84c70a9208c41cd8ef7017a01bc111808f014a1f9a029c9530202217a006c5250a3a131c00a800d00960b6c092807080970cbc3d682ea801b10ac2be851d098e00547178f711d4639fc0c381a10bce3ad41cd8359065e02d416d8181024a1e34025805d00a613441d6813708ca1ec40c581dd03d234fc0068d3680a7254c42f871100a501c625580151ee23a8c02581a101e615542fe808f0c0a120a029c1d300a5012e26987f4806f006c1188015006e0cb4025802d0d7a05ec3cb80658886114c0b28148809701c435e80710a92006c01b817b04520054041806507a616d4324804b0af5019603286490b562bb2041c0710a92006c01b832b046200542bc85730176022c2f285ab0bb23be42508f71097101c601b8691002a006c01b832d077a0bac0788edc806f00dc038801513aa114c173833e80e300dc024c01b005a0d1c0c082db05ce0ce42a58ba7176a08442c68214806f006c11480150a9200dc02486bd00ca19241738aed1d463a9419740658b6a3bac0d983a111821de42e581811e22012e2af804a8093006c01b8549046208a411680150af215cc05d82e70bca0cbc739816d1d82131c03280490d7a019e73f8eb480cb0e644944049811e129c133802307d201940334037802a0ef402482eb01e2006c1168231006e1594263808300e203f4010840f0a6e047404781ed016702944184071802a0ef402482eb00360cbc1168229006e15942638ea31cfe0c3c75a82ad00e1020e00a83bd006e006c11682290742012417580f10f02131c13583f10ef201c60f68066809300541de803700360c9c16d8f11009228ac0108514809300541de80371e2215742af8181009500de2b98579098e152400d8231045208b400a8071065e0bac07884bf0a6605b473982c105fa13bc7608e99094e023c3bc803700460084024824700ca20c446c807b13110196032808301661b8c651404990be019444e4037811e129c1c28e2f004600dc33f8137048e0284418403790be227412a8777049600dc1a7804880e315cc263801b046208a4116832705b603ac20780391dee03741dc873100e21f9c080c24b0e2501c642f8065049601c2075c01b0af215cc19c832705b60ae40c084c7046208a411683991c5e39fc0808eb501de071c0f68953084603d409b846509be20c206fc5eb1dd903660168339033502ce0f581f70d5d01c651a88df093626ea02fc8270e2a20da026c4b509a100a60bf81ce8037006c01487ae80670e7c10540298052006c00a879707d200142218449176a152c4ea8453077617942f4833902ca057419d82690b1600ca014c01b0f5e006c35e802880670c540478bc8805301c417480290b6a006a014c071002a0364014855b0e0500a6038852901b21e0400d85af0b123a9c00a854900e214a406c8565003616bc76b84430b120d640198a05009a00a404783cb029900a600d84430b5e16240d981d11d4608141858227045e1c8418a8dfb1b3634747018c811b62332c1ab80b309e600fc014805f046e0622026ceeb074201347678747135209f206cc071003615e42b982e91ee21692061c24f13d501c600d86bd00e102ee05d85ae80e3152400d8015015e01c406185b507a61924045857b0abe05ec02540c3802a006c2a480af00e23c9406185e50c9216ac2ad85d902f63ce4761826481a717b44a940c9943e095442f40c39dd606cc3ae82b30a6902be2f585af0aea15c42c380af0b4901c6038801b0b6a19242a48015029e23ac045857b07420d840078ea709fd022e7b885c080e3131c73785490036005403886490b56156c57683fd01160b9c1708ea31cfe030c0f6824500cd030e2ea8a5d087e110c240808f0ec61b92038c549003600542d78eeb036616242c280bb07420d6476b8ea31d4e1d74175804d00e21d1a05dc5870af215cc17c80af8a661bb204bc66b1345019e51e88308047008c033408f8556248c499848f1259022e74187e28107036442240819946314465285d705dd019e017870680cb00dc3914049983e308460785d706dd00de0f481f7014232da019c483024211fc0398373076900be45f88a5091e231a00dc08b1dae006a011cc9d0142337a00dc0330046022c2a480bb002a006c11585f9181200bc0828ea31ee239fc75a80370a3a15d42b88e6d030a07643ae40378116152400d822b005e39fc75a8023020a02ec17580971d4608bc2638033006e15941d0830d0ef223f418a81ed14b61ec40d540378116152400d822b005e39fc75a8023020a02ec1758015097e3dc4751822f00f2131c01983e70af215cc0a085fb073219941a08307013e217c18a8a351562254c14882550496))) (q (ReplayFast.packedGroup 6 0x84c33180e3065602f418586070b661ce205ec2e105ce0ba40bd80ed0dd6163c2f7864904a101d603682e70bd600bc016406d80ea36e4195806c80eb05ec070821f002a283a036c11709320c1a031c187017d0136411807b07f6233a023c62d0c4a05fc03640379e2e1d4a017c57701ae15c42ba80f10aee00bc00a81330952061c2a48063009a07fc2938529006e3924738835f01d2003c00883b507c602f407a84d310bd00de017804d03fa01d472d85710aea03c42bb80150266068403181ff0a3e149c29480471616032c0758609059a3dbc0b0803701ca3a8a075c48907f212a40c384a71c9239c411984d1065628d40c684d306f5032e2b8857501e215dc0178015026612a40d08529019501d62b8857501e215dc0178015026612a40c381a10a9201340fe851f0a5208a411580750daa03cc07580cb81960d6a079c2cd02c60914533822481d7129439084a6819739c422540638a9215c42ba80f10aee00bc00a8133034203ca026c02f0a5218c2017c0010aee09ec06b85771c92013426980eb1ce20d7c1ad800f005e11540318685105220ac1c583f51a52324466b8da31c3e0a743f540638a9215d400a84fd1d8a249c17080ca805f03c400a88310d0a07cc35984fd08e61da4017404d81d600542a485c90a920d7c007827b01d639c472480f10aee15c400a8e7f020a0f8c1fc80f7048a018c2d388310a361a5c32682e7009a00ca07bc4fd0d52249c76588b081e300047388f7081d713ec2bb8571002a2734074c4fb06be0d6c007820f0702106c0b4816b06121ab206fc79908f103760008e48814713ac0f884250722028a06cc00104f5033e1cf827a819b0334192832312910336467832111a102ce73880b2818f12c42578ad4817f0abc06340bd8016399c73f40bb81f6056205ac4c10986193c20340b39c921dea057c00101a9029624e84190a32130c31686f2813b0f741f181690359002e005845d0595026e321864715450246472881b049e243a045c4a11d35020e1b389dc810304f41f2816302b605a41e4854e80fb1f6c16b83b680ef0a6430440719d46060c198807080e70de4557407187fe060c774837c80df2234438887b113613c4445406d856a0722033c141056a1072032cf0f1cfd018e0e9895080bf0f9403986ef08fa0eda027c04f149d0176532815314fd0146028805f00ca0e3c0314051813a014402e8d8680a301441438c690722370a032c705194d018e6bb8e15050e371202fc38d072e01446338287191901761438dcc80a31eac1cb838d188d00260048051071e329c61c81e318a500261c68397190e002460b40519c2a3834691874b1aed01264c68461130900e60f08397071e37a201bc4870e7e11b2019c2f7049100c6189879e8037201413b400d9d6a07341204001803608b40068031000214ac1054031801a00041728015003608b40198037005a08c43cb80310d7a057419d80650e5d00de29589c302760e82019c001003608b400682e9006500c600a84530059008e54e88a5049e27b200fc12b10ad000600d822d001a007c0008005046208a400a81051d3e13240118201041600e403b8523141e04fc01c832f0bce02fc0ca81bb1011008e10081a700623a7c2648ee7030239ec1058627048613a200fc0010a962e940244001801a006c116852904160034294801b045208b4000801f07421c9c2078066803f0034294801b045a08140d380310a9200542bc8573003e3b0407983a908b5007e2b9857907fa0034294801b045a08140d38031098e0b7400085b503a208c41c28ecf081e0d840098277084e007c71780630f6e108c23281371732028433687410d3a0f1a00fc0f51482217c14f80a10012325a000c00d0a52152400d8229045a0054102800107421c9c28388c10651000600a801b045a00342a483590a5208140d38031098e0b7417182c30ada07441188229070a0f9c1fe85790ae6169401b832b0732080c02884a7011e0ec401187a30aa6007c06780fd012208140d380310b4a0744188805d061e042c0008b0d00e2027c14885d70b36362c67282171945000642f824700de0b44013800100be19bc30e86790d7601f412f88e9026213144a1405d834e00c42d281d10622005431685fb1e7a044427781bf0136017402f806d00e3091c050806e80db027c0408a3505222ac4050806c80bf217c123805f00df3144652828718d5017e01380010cde19e435d807d04be1cac463401f811e129c717844b081a007c09b842308ca2e2406640518c1a048c0bf8294806f14a410281a700620b74171832f01c614d43bd8e7f01de128475a87c300433a6c0e7400d804200dc2908525001a2e9c09384c90226094201bc00d1ee6132474f810500be008400d8231045208b41888015074e152428e85750ae2168475a84e701ee061c03783751dee08ec2f18051006d01be2b8857503aa076c0c381250ede12fc31f82bc80bf0084006801b045215dc02f806f06a2192c5d3854b0f22041474f85c5028a258c3f7406f804215dc006828e80bf00842bb83a68043017c006801b045a07d4010823104520054038810500723bdc0028553134a041c09f832f1dde01ba038c00d003600841188229002a041404180711da1020e010801b00be1f22038c0050f51017e00d800d045a07d400d800d06a20c9c0938e7b0e61) (q (ReplayFast.packedGroup 6 0xb64454815310d1008e1a888a4803f094c126882b0692006606d80df003e034401280e10b3e0064169864701a2250c36c873d0c36030c01180418c9e0132012c0910636008a00cc9cb066e03440708777008203e400080b106c600bc011864f009a213c0238a9b01be2a5c4cc83e7095e190c2ff85590da61c0400c8621004a295a058c0d1002a031c0588a990c7a17344e640b1800200ec43e80e1002a1134230802f0a9212fc058884f0045031e01780f101c21ddc02080f901be190c000803b13960cdc06880230c9e0134798884f008e05040638a99152e0f9c2fd85bb0ab21cb459540c38186228a070c0410d05034601184c706b5010606d801500821dda067c5490c9200bc00a85dc819b377c0f38d7a815303c40c8853301520502019c033002e1e4a015c02b01971dd4445405b82f6016a054c89f0147005c175406183da07447374007800e347c00080a2800f001c68c85771eaa033c77a8232800f0f9c00380011c9210bc03040a3985a028c1cb8d1a814739246558c2d0142001c4454061985a01844454007985a0004724827b19e238bc0f482331eaa15b40518d1d08aa001c68d802f09da347c0ce83970bae1142051c0011c9209ec1198f550ada15046788cab07820efc68c8d170a5a0f3c68f80a31a29029e10c811a81270b0c38a403784320c1c0b1803681072754016407f9356102a03cc227040901c612a887280c30e4c68d4043805e010a02fc093075d015e31980a880ab0ac4332404583a20a02018c03104e900ee022803b00aa093c4f34055913600ee01d8044808f00bc2bd4045951e2a541aa8239002a010401d8a930c8608e43df805f151a123c2ff84af0c9e272419b842915720f9c54385590b520e9437e87010e3e0064310846f14aa16ec2068e4d010500ee01d83550472005419089e10c9e1efc0238061008a093c0bc805513b6277c24a86150eb61b7c0208f6505a62a4a022c03b04722784327804700c21efc190883f111e12540228a9305a610a455c83e7111a015c0bb8819093e224c30a861f0b51015e54987bf111e12543a280570bfe224a023c23913c21efc327803b0642191473a8061008e093c0bc805511c6277c03d829280c30d5411c80150b32167c54981510a4e17ba023c23906aa005402380411131017e1aa8239002a010411c864f093e2a4c11c887b00761efc327879d121a126c03d804d1512034409a86930eb2196a02ac24f135e093c11c8355002a015402089e480ab093c4f38239049e1efc327859f093e015447140578472193c24f87bf0ada2a4c02b824f0196276c4f3859d00aa26ba02bca930472193c24f87bf111e206444d859d10aa0156169850a808f08e44f0864f008e224c026c49d1d7d011e01d859f06420b4c11c89e10f7e193c2ff848f0e8a05dc73a8818808b0d5411c8015008305441a6403b8272215200cc3350c8616f43104017805e005c78281271dae2b0c00c8001064e011200cc03b0082194400c8ac306723b5c19382b90aee01341c281270b4a3c1411681810cea39c4167805100e2077a020c1271e0a3b5c04f832707f6010201dc03b00333b5c7828127030215c42b98019000208c433a81090b4e029a022c67b129500665618f050d9615cc76b822d0e3a035c2af800107f1005e76b822d0ca22b0c78281ed0d9615ec76b8a5d0b42060419c8055038e07242a880470d4a005c00c804501de136c26e85d9068a000423d805f05f6101202ac65115863c140f686cb0af63b5c026c001045202ac2654041929a208c4ac8947119e0134346403f819a25dc4ac831f11b900ee0178f10805700ac76b8e4904f61e1c015c22d064e00ac01d8351157500ee16c82e50e6d00ae51383390fe225e4015878b15760d4422981271ce20a2439b402b824e2b0c39b402792ae141c79a40078002001c01f80271a560fcc38b87fc804f015c003cc3b01c234d40fb80270142001c0758d2700c201fc33b867d0cda1a8c2128cfb007603a41af8385073201540208d24800f34d4050807901d6349c17f83bf1a5634cc698839701da34941cc827b06b624e467d842b1a5a10cc30c802b0d36001c283899901aa1f1c38483d5089a044c2be841281db028401381f70b7e135c67d844f03f234b2075cd35014203a41e78d250b7e036467d40e9807e34ac1ca856f0002225a01fc03f01c30374657403f987602842b6802f1a6a036467d80a3084a13ac69286a30cfa085c1ca8d2b079e00fc1ae8d2681bf0384455403f9a6a07ac2b680a3084a00ac692869f0d760e641e78e491a4e32bc1df80a11a66097449c82350f8d00ae67e802b09d600fc698402b805634ac1ca8cfd03ca13cc06f405781d6041201fc02b03ae067434e865d0d4619c401f81a7032e03a402b84351a2603ac69a812f04a61982075cb5f073e064a074cb5f070a0e5c1c78d351a4a15dc298819304010396565849b123501de03b845a807b0a444324009805e392413d8939088a11541af8013007a00241c440e38cbe066201ec02f040a1e042b280150a0e00f43e38999139a0f5c1ec876d0b2e3c0c13740b1952e0fbc05840cb8196093c47140e193e6093c55140db964e2d8c42440cb922e2454263890c817f193c77940bd802a1f3203ac9a3091e2622036c06d1dba03bc0bd80150f9a28e2036c07500da03ec07080db022e) (ReplayFast.packedGroup 6 0x2e601d80b908c2280a05ccaab116e093c4fc408d8036023401b40b7903a275c46340b1805e038a040c063068101de000840a80cb019403b84770c1211d42838080815b02b44b8824b13a102067a1808080470e041ec8022813b000404e40a79da62c1a04ec09d016502967708edc813b128c1ad409b808e0df204ac0690bb901de0788076812703c404e406381e2018a040c0f10101019e0788066812303c4178408d81e2201a044c0f1097101e6078878880ab03c402a407181e21df2034c0f10b810196078845a80bb03c42d2405981e20312023c0f10661011607882b8806f03c40ec403181e20682015c0f10951008e0788680803f03c40a0401d96721064343401981ce3b72001c01f003200c40118003002a0074723809500c9000e00c80230ac200c40018015037205ec01580470002273433a835b0ad60c6c34487db080900ae00c80150062000c0db82d51e1e008c76e80bd1cfe02ec1148eb4803b004400e4023803e008c01540318046009400f802b80060ba40414025808a15e40158003003e016400c8219008a188c2b08f0302c60c3c2d880ab1e3a00c401b802f0046193c0d98001129e03041fc8a6700d2023c51a8e23047a167c0124059808a193c015803715be298c3f08a34808b00bc07880030032158400f802b006e008c00085a5008a012439b832f0572016406082271ce20d0202cc05900f2396a02cc1fb00a101262a48561002a08647818e5b02c606e4273816d0b1e179a022c0190ac200dc0008023008e0f9c015809f14361f3c42b8a0911de289c0bb8a3507fe060c517808d016e19d451940378006006417480f1002a054429386490ac217c425489cd03720822012c025124900c60fd81a3014d00960118031006e009405c8aa315022b9c0bb8a7b0db61b1c0a380190432000c00a8e5b1d6a069c0da81b902c629a420f82610bcd00de161801e8063007c1748002804b008c001802515ce0ba400f4025954605dc18c810d0c8e0b4c1a186db0dae1b1c366802514d200ae00182dd003d009600c82631eba0bcc0d3820d1cb6051a011c00305c6007a00ec01d047d007e08280030032005400f8001004609ec1004023836e399c3a4401f800200441af4003806e262401180030ba20064136801f0baa21b4018802b02a600940818e8b008900de011800306a21742011c0030ba2008c001801f00320b6c1368025005600c40a9886c806322ac12c8ae4805728dc12c8856804b299412c88688047000c00f80190ba20b6c136898f12be259c0a9894c8007005c0018989156e000e000801f0baa0064001884f1d8a255a001c00300460064208801f0baa09ec01782eb03e9000e0788019002a158420885490c9e12fc01180cb00060bb400f85d504f639c41af80130b4a076431d89991d8a1a6442b82551435000e01180190822193c2b08015006e08647818241004a058c0ad81690a86000c00c8561082200dc10c8241034e193c00f85d503de00c40068261024a13bc3af84b3045a00ac175850f1bc603346b28dad09da160201bc07114dd00c600c8411003e17540f7856104320904060800d034e1414015809b0a1e00dc12a8a57083e1b0c798874300622a6201bc50f10d2107c3618f310e862284018c4610c21008e00c84110c9e158400f85d5105625b44bc898102f2008c4b38219131e090406081a7004a261c2ff805903de257c00685bd0a0a00c401b8261054e1b24798871900923bfc4c24031931e0c44018405980321584781816902b6058c10c8241002a000e0e180030c0e2732001c1c303620adc0014025848218342ed8e73056e1432011c98112f2008c4c3802510560064208896d02f2193c2b0801f0baa00542a4898f097e14cc30083170c121dac0e18169057e0b0c018c56906d1009641583ef011a0064208896d02f21e9c327801f0baa07bc4af898f0c02054c18b83f7016e260c052898480470064208896d003e1754301802303de060c05a8489105605e4394898e804711a4176882b003210444b6817912f2193c2b0801f0baa00540e08549131e14cc3078e9b0b220dfc7a18049099e253200fc01f004600bc2e84023824e2634454825904aa2b8c00b8aa0803f006400f898d1152096412a8ae31542104456f401f804626240788025003e00642b086491ea21a9c06740258046263c00f8019004a25b441581790a92055c2fd80150c92234c1918989113e1f742fb859905860da2012c01908222622011c01f004603c445580190a92055c2fd8015113e1584324812710fa009440d806d156e127c2fb84b9019d0096093817706462adc4fa85f70912024a011c0190a92055c2fd80010056005444f86490ac201840d38255024e009448781751436008c10c8f0302da39cc060808903862a6c02c8a57095e043c54c8335058e19a2012c019000200ac09382550a92055c2fd8015113e018403680239546192400c8561006217dc0788a1b14de006411a82c305c2295c15c8a5d04c6016454c8a150da21b1436782f5041a15fc055894f152e0d946e0401f824e174200cc019002e006400f88a70f06262c57287e915ba241c1a88e9515c60b64193805c803f007c4f9801f1082096449e80190fd2008c4e283270691008e4f6890706a227c416c8153137d007e00c8253049a20ac00f832710e61fa4455802305ca)))) (q (q (ReplayFast.packedGroup 5 0x140c00fc55f1cde005c2bc8033003e010401b804d08aa0d02037c0150002152400b80630032213c1ad80ad1e6a01cc2b540598622016418a4063800218c202cc2191e3a02ac202857a80af00ac16189a312e220c4056817901323c0c3a640418032157c01780030056213c03a801712a639bc724835f002600dc02680410509013611480ab015901060a6803e806f188c02b8303006d0066017801901ae0fe41af80111cfa01041ad8e4900ea3a8c73f85650006005c026817b01660d4c22a800901620baa026c485094e023c026878e80830d6c72480751cfe005c161803b0ac2090c106822904321c8408a4019800601d400b82c30af215cc202809d030639fc7518ebf1dd2018c1a9809b09120d6c02080590032392413d835f08aa025434c8305019e027c230827101421ef440a885d10ca214c0bb87508033000c161803b001a391c1218f030452029c02e81fb00de1bfc00c807b02ea153451680c71431011e2af8549002a0b8406e889f001a099c0d2807d00be39cc5eb402382f60f8429f8d4f008e008a036c1631e350116022826f01120242015c48900da0bec04b806d091200ac08c817d0d222c22036c09701aa03342f9806d0d220292066c0d501a2034c4a980cd12e220c40bc80db031e1ecc1b440db801a02b2066c0cd12e1035604e809681a3025c04e89a2812f036c04b848901a2237424780d511ad034606d849b092203444ce40db892e235424d899681a3025c24480d101ab0bec40988d10082096c46d40d1812e122424d883705f625dc020825b134d0336418825b133d032e348877a818f126c37083230e6502f614481f4812b02f4272408d80e60352021c5491e221e1417280428117023426840898ac2157c38740819ad638043a58df880eb0004738404d99260e5c710402b80ea266a00cc0810435003601786490ac2003400c8561002a192402685f50056044c0ad8636809b00642b08649002a01c42e382e90195006602686491d7e005c00c856103321754000840512ae026405585071e0608a411383150dca031c0728aba809b192400a84db00860ba400b85dd0b86081c2b081990876111c00084570ad601340448e7f1e0501360268477027a101200cc64901ba158400a8095003217740ab889f00562c0c2ec806d01163be200cc095002a136c270811302d2006204ac6490ac2003604a84db0a821e4400682e90ac2025456385f4812b00540cc86490129032e324800d0a822c0c2ee40c7807209ec35f407d80fa0712056c0ad06da20c2062cba70639030e0508414818300bc10240bd896e334c1c78c1e817702ec60c8387182d02ee1c9838f199d) (q (ReplayFast.packedGroup 4 0x24e473f80c1001e00444278513015e0f942a28067009201641978007010200e4271401f80020d6a006c00505d2020c1718005803e0014006818300022ed44de8e7106be19d473f800f07020f942038f4f016a04240628154803f00bc006884f002f000400c400d8002005c0068e6f1c9200541ad835f001e11cc00f802d0f0e0d1c03c401f976a3d5403c8071100208ca00bc00d00ee005c01a8e6f006e1c7400180011c9200ac22a8d7f1c42369466c8c9309d6030a00bc00d006a39bc000854b1c920d7c738802d0a761504009829704660d1c0458792801b00dc020800d00c200042bc840500fe007c2a480a90c5a01d400b80dd05c229740e2807d008e017c2a288631ce60cba00fc0370082000400b8075001a036403f857900ba028c05e80c8801b01d400b800d00060104000807f080a015c052803e801b010401b8001080a003400f404180de00de017804a806b00041f9802f07e60f9c0374033800600ec05c8051009e136200fc0150abe00dc00f806b006a38f40298086803f00dc2af8e6f002e01bc00f82cf05c20ab42bc805d00760144019401f909e01bc00a806100821524738835f113e004c00f4041806e157c00b806f002a15242bc80a300aa1d7201bc54904ce0184427806f002a3924738835b06be01cc00780130702) (ReplayFast.packedGroup 3 0x1c006817b0abe024c0d4835a8027009c0118f348013001c0778052800f01d400f800d0002001401780070aca392406c800306be030400780091386192416f802880130014006802f00020b0c0098009140a1e042b28019071223cc05d808f016e24c400e807b08c224aa00cc00d000a03042a48001002a02344cc4013802a00bc0128043005e00ec4e180bf123628a45478acb01fe2b22003c00705d20012003c01f000e00342bc800505ba15cc000835f0026006c13d80c11d7e0b8c02e8549002a00bc2258e7f006227342dc8507040600ca003c00505ba0b8c00685790ae601742a48001002a00bc13d835f0032))) (q (ReplayFast.packedGroup 2 0x1a400285790a9208a4116869101560cac18883fb005e213c2af80150586033c16e817b019601142528065001603d404f8a410006072c2f0803c803708a40558007065608b400680130af2157c00480050182019c16e81a90041004e00282dd001a001400480070d22004c00d8b4f018208b40d1805a8037) (q (ReplayFast.packedGroup 1 0x68c000801906b50026001800900b6001a001c0010462000a005c00b001a1524003855f00da003c00880850ee1002e000835e8007004c003800d0036) (ReplayFast.packedGroup 0 0x18c000801700190006003869101ba000c00580050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21110 : (runProg 6 (evenMask 217) (s21110,get4 s21110 0) p21110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h72 h76 h86 h88 h90 h98 h102 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s21110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4630,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5505 u48 48) u126 126),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2073,(R Z6680 u108 108),Z2073,Z2073⟩,⟨(R u63 Z3128 63),(R Z7726 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4853 u72 72),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1294,(R (R Z5679 u102 102) u126 126),Z1294,Z1294⟩,⟨Z2343,(R Z6835 u68 68),Z2343,Z2343⟩,Z3393⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z5123 u48 48),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1490,(R Z5868 u126 126),Z1490,Z1490⟩,⟨(R u113 Z2633 113),Z7081,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3684⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5277 u102 102),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1815 u97 97),Z6230,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2921 49),Z7275,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4037 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4769 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1058 86),(R Z5539 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2119,(R Z6730 u68 68),Z2119,Z2119⟩,⟨(R u63 Z3247 63),Z7827,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4870 u72 72) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1314,(R Z5723 u102 102),Z1314,Z1314⟩,⟨Z2381,(R (R Z6877 u68 68) u108 108),Z2381,Z2381⟩,Z3493⟩,⟨⟨(R u79 Z659 79),(R Z5160 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,(R Z5996 u68 68),Z1513,Z1513⟩,⟨Z2681,Z7127,Z2681,Z2681⟩,Z3738⟩,⟨⟨(R Z889 u22 22),(R Z5308 u48 48),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6278,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2980,Z7363,Z2980,Z2980⟩,(R Z4198 u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4804 u72 72) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1177 u88 88),(R (R Z5568 u48 48) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u98 Z2171 98),(R Z6751 u68 68),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z441 65),(R Z4895 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z5764 u48 48),Z1393,Z1393⟩,⟨(R Z2502 u108 108),Z6970,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3564⟩,⟨⟨Z713,Z5219,Z713,Z713⟩,⟨Z1606,Z6076,Z1606,Z1606⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7183 u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3854⟩,⟨⟨Z960,(R Z5439 u48 48),Z960,Z960⟩,⟨Z1939,Z6500,Z1939,Z1939⟩,⟨(R u127 Z3045 127),Z7597,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4354 u48 48)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4823 u72 72) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R Z5613 u48 48),Z1235,Z1235⟩,⟨Z2250,(R Z6776 u68 68),Z2250,Z2250⟩,Z3324⟩,⟨⟨(R u76 Z496 76),Z5091,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5813 u48 48) u102 102) u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2534 113),(R Z7028 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3620⟩,⟨⟨(R u79 Z747 79),(R Z5243 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),Z6168,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114)⟩,⟨(R u127 Z2841 127),Z7231,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3882⟩,⟨⟨Z978,(R Z5469 u48 48),Z978,Z978⟩,⟨Z2027,Z6608,Z2027,Z2027⟩,⟨Z3094,Z7672,Z3094,Z3094⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4646 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5512 u90 90) u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6706,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3164 127),(R Z7777 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z300,(R (R Z4858 u72 72) u126 126),Z300,Z300⟩,⟨Z1298,Z5710,Z1298,Z1298⟩,⟨Z2348,(R (R Z6851 u68 68) u108 108),Z2348,Z2348⟩,Z3418⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z5134 u48 48),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1495,(R Z5958 u68 68),Z1495,Z1495⟩,⟨Z2645,(R Z7102 u108 108),Z2645,Z2645⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5281 u48 48) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1824,Z6242,Z1824,Z1824⟩,⟨(R u113 Z2946 113),(R Z7286 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4046 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4774 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R (R Z5547 u48 48) u90 90),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R Z2135 u97 97),(R Z6735 u68 68),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3251 127),(R Z7843 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4874 u72 72) u102 102),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1364,(R Z5737 u126 126),Z1364,Z1364⟩,⟨(R (R Z2399 u102 102) u126 126),Z6884,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,Z3500⟩,⟨⟨Z688,(R Z5177 u126 126),Z688,Z688⟩,⟨Z1529,(R (R Z6012 u68 68) u108 108),Z1529,Z1529⟩,⟨Z2692,(R Z7153 u108 108),Z2692,Z2692⟩,Z3765⟩,⟨⟨Z922,(R Z5418 u90 90),Z922,Z922⟩,⟨Z1894,Z6292,Z1894,Z1894⟩,⟨Z2990,Z7412,Z2990,Z2990⟩,Z4222⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4810 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1187 24),(R (R Z5577 u48 48) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u98 Z2182 98),(R Z6756 u68 68),(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z450 65),(R Z4901 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R Z5784 u48 48),Z1398,Z1398⟩,⟨(R u49 Z2509 49),(R Z6987 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3578⟩,⟨⟨Z719,(R Z5224 u90 90),Z719,Z719⟩,⟨(R Z1653 u88 88),Z6092,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z7189,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3863⟩,⟨⟨Z965,Z5454,Z965,Z965⟩,⟨Z1978,Z6518,Z1978,Z1978⟩,⟨(R u127 Z3056 127),Z7614,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4829 u72 72) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1274,(R (R Z5624 u102 102) u126 126),Z1274,Z1274⟩,⟨Z2295,(R (R Z6813 u68 68) u108 108),Z2295,Z2295⟩,Z3328⟩,⟨⟨(R Z510 u90 90),(R Z5103 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u76 Z1440 76),(R Z5824 u48 48),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2543 49),Z7037,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3651⟩,⟨⟨(R u79 Z751 79),(R Z5254 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1785,Z6182,Z1785,Z1785⟩,⟨(R u127 Z2850 127),Z7241,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u24 Z982 24),(R Z5474 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2031,Z6628,Z2031,Z2031⟩,⟨Z3110,Z7702,Z3110,Z3110⟩,(R Z4538 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4726 u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),(R Z5521 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2105,(R Z6718 u68 68),Z2105,Z2105⟩,⟨Z3196,(R Z7788 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z340 79),(R Z4862 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1302,Z5714,Z1302,Z1302⟩,⟨Z2357,(R (R Z6864 u68 68) u108 108),Z2357,Z2357⟩,Z3455⟩,⟨⟨(R u15 Z634 15),Z5141,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,(R Z5964 u68 68),Z1500,Z1500⟩,⟨Z2669,Z7107,Z2669,Z2669⟩,Z3704⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5288 u48 48),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,Z6250,Z1828,Z1828⟩,⟨(R u113 Z2955 113),Z7321,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4780 u48 48) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u118 (R u86 Z1122 86) 118),(R (R Z5552 u90 90) u102 102),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2146,(R Z6740 u68 68),Z2146,Z2146⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4882 u72 72) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,(R Z5747 u48 48),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6904,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3519⟩,⟨⟨Z694,(R Z5188 u48 48),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2696 u114 114),(R Z7166 u108 108),(R Z2696 u114 114),(R Z2696 u114 114)⟩,Z3793⟩,⟨⟨Z940,(R (R Z5422 u90 90) u102 102),Z940,Z940⟩,⟨(R (R Z1918 u97 97) u102 102),Z6336,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z3015 u90 90) u114 114),Z7440,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩,(R Z4250 u126 126)⟩⟩,⟨⟨⟨Z160,(R (R Z4814 u72 72) u90 90),Z160,Z160⟩,⟨(R u24 Z1191 24),(R Z5584 u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2214,(R Z6760 u68 68),Z2214,Z2214⟩,(R u127 Z3299 127)⟩,⟨⟨Z478,Z5062,Z478,Z478⟩,⟨Z1405,(R Z5797 u102 102),Z1405,Z1405⟩,⟨(R u49 Z2515 49),(R Z7004 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3593⟩,⟨⟨(R u15 Z726 15),(R Z5230 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),Z6112,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2820 63),Z7216,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3874⟩,⟨⟨Z970,(R Z5460 u48 48),Z970,Z970⟩,⟨Z2006,(R Z6582 u108 108),Z2006,Z2006⟩,⟨(R u127 Z3063 127),Z7629,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4402 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4839 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1283 u90 90),(R Z5659 u48 48),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2318,(R Z6818 u68 68),Z2318,Z2318⟩,Z3357⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5107 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1453,(R (R Z5834 u48 48) u126 126),Z1453,Z1453⟩,⟨(R u49 Z2597 49),Z7042,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3668⟩,⟨⟨(R u79 Z757 79),(R Z5264 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1797,Z6204,Z1797,Z1797⟩,⟨(R u118 Z2886 118),Z7247,(R u118 Z2886 118),(R u118 Z2886 118)⟩,(R Z3998 u72 72)⟩,⟨⟨Z986,(R Z5479 u102 102),Z986,Z986⟩,⟨Z2040,Z6644,Z2040,Z2040⟩,⟨Z3119,(R Z7713 u108 108),Z3119,Z3119⟩,(R Z4554 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4758 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1051 86),(R Z5532 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2110,(R Z6724 u68 68),Z2110,Z2110⟩,⟨(R Z3202 u54 54),Z7819,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4866 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1306,(R Z5719 u102 102),Z1306,Z1306⟩,⟨Z2367,(R Z6871 u68 68),Z2367,Z2367⟩,Z3463⟩,⟨⟨(R u79 Z648 79),(R Z5147 u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,(R Z5978 u68 68),Z1506,Z1506⟩,⟨Z2673,Z7121,Z2673,Z2673⟩,Z3722⟩,⟨⟨(R Z885 u22 22),(R Z5299 u48 48),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u98 Z1845 98),Z6270,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2965,Z7346,Z2965,Z2965⟩,Z4170⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4799 u72 72) u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1155,(R (R Z5557 u90 90) u102 102),Z1155,Z1155⟩,⟨(R u98 Z2167 98),(R Z6745 u68 68),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z426 1),(R Z4891 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,(R Z5751 u126 126),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6916,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3536⟩,⟨⟨Z702,Z5211,Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6059,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),Z7176,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3823⟩,⟨⟨Z950,(R Z5429 u90 90),Z950,Z950⟩,⟨(R Z1923 u97 97),(R Z6430 u108 108),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z3023 63),Z7577,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4326⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4818 u72 72) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1201 24),(R Z5604 u48 48),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2240 u108 108),(R Z6768 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3318⟩,⟨⟨(R Z485 u12 12),(R Z5069 u48 48),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1425,(R Z5805 u102 102),Z1425,Z1425⟩,⟨(R u49 Z2524 49),Z7018,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨(R u79 Z743 79),(R (R Z5234 u90 90) u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u98 Z1753 98),(R Z6152 u108 108),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u63 Z2826 63),Z7223,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3878⟩,⟨⟨Z974,(R Z5464 u102 102),Z974,Z974⟩,⟨Z2016,Z6592,Z2016,Z2016⟩,⟨Z3086,Z7640,Z3086,Z3086⟩,Z4426⟩⟩,⟨⟨⟨Z247,(R Z4847 u72 72),Z247,Z247⟩,⟨Z1289,(R Z5668 u48 48),Z1289,Z1289⟩,⟨Z2330,(R Z6828 u68 68),Z2330,Z2330⟩,Z3375⟩,⟨⟨(R u79 Z557 79),(R (R Z5111 u48 48) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1471,Z5855,Z1471,Z1471⟩,⟨(R u113 Z2622 113),Z7050,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3677⟩,⟨⟨(R u15 Z766 15),(R Z5268 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,(R Z6216 u108 108),Z1808,Z1808⟩,⟨(R u118 Z2899 118),Z7264,(R u118 Z2899 118),(R u118 Z2899 118)⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z990,(R Z5495 u48 48),Z990,Z990⟩,⟨Z2049,Z6670,Z2049,Z2049⟩,⟨(R Z3123 u108 108),(R Z7718 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4598 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4634 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1018 u88 88),Z5506,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z2077 u102 102),(R Z6686 u108 108),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u63 Z3140 63),Z7727,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4855 u48 48) u72 72),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1295,Z5696,Z1295,Z1295⟩,⟨Z2344,(R Z6836 u68 68),Z2344,Z2344⟩,Z3395⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z5127,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1491,(R (R Z5871 u48 48) u126 126),Z1491,Z1491⟩,⟨(R u113 Z2634 113),Z7096,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3686⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5278 u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1817 u97 97),Z6232,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2932 49),Z7277,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4770 u72 72) u90 90),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1063,(R Z5540 u90 90),Z1063,Z1063⟩,⟨(R Z2130 u97 97),(R Z6731 u68 68),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z3248 127),Z7829,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z366,(R (R Z4871 u72 72) u102 102),Z366,Z366⟩,⟨Z1341,(R (R Z5724 u102 102) u126 126),Z1341,Z1341⟩,⟨Z2387,(R Z6878 u68 68),Z2387,Z2387⟩,Z3495⟩,⟨⟨(R u79 Z660 79),(R (R Z5161 u48 48) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R Z6000 u68 68),Z1516,Z1516⟩,⟨Z2683,Z7142,Z2683,Z2683⟩,Z3739⟩,⟨⟨(R u86 Z902 86),(R (R Z5309 u48 48) u126 126),(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1871,Z6280,Z1871,Z1871⟩,⟨Z2981,(R Z7378 u108 108),Z2981,Z2981⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4806 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),(R Z5569 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u98 Z2179 98),(R Z6752 u68 68),(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z4898 u48 48) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5770 u48 48),Z1394,Z1394⟩,⟨(R Z2503 u108 108),Z6971,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3572⟩,⟨⟨Z715,Z5220,Z715,Z715⟩,⟨Z1629,Z6080,Z1629,Z1629⟩,⟨(R u113 Z2738 113),Z7184,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3858⟩,⟨⟨Z961,Z5440,Z961,Z961⟩,⟨(R (R Z1945 u34 34) u54 54),Z6504,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u127 Z3049 127),(R Z7600 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4358⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4824 u72 72) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R (R Z5621 u48 48) u102 102),Z1236,Z1236⟩,⟨Z2256,(R Z6778 u68 68),Z2256,Z2256⟩,Z3325⟩,⟨⟨(R u76 Z498 76),Z5092,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1437 76),(R Z5814 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2536 113),(R Z7030 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3642⟩,⟨⟨(R u79 Z748 79),Z5245,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z6170,Z1765,Z1765⟩,⟨(R u127 Z2846 127),(R Z7233 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3884⟩,⟨⟨Z979,Z5470,Z979,Z979⟩,⟨Z2028,(R Z6612 u108 108),Z2028,Z2028⟩,⟨Z3096,Z7686,Z3096,Z3096⟩,(R Z4518 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4674,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5515 u90 90),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6708,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z3165 127),Z7778,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4859 u72 72) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1299,Z5711,Z1299,Z1299⟩,⟨Z2353,(R Z6852 u68 68),Z2353,Z2353⟩,Z3420⟩,⟨⟨Z618,(R Z5137 u126 126),Z618,Z618⟩,⟨Z1496,(R Z5959 u68 68),Z1496,Z1496⟩,⟨Z2647,Z7103,Z2647,Z2647⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5282 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1825,Z6244,Z1825,Z1825⟩,⟨(R u113 Z2947 113),Z7287,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4122⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4775 u72 72) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5549 u90 90),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2136,(R Z6736 u68 68),Z2136,Z2136⟩,⟨(R u127 Z3252 127),(R Z7845 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u24 Z373 24),(R (R (R Z4875 u72 72) u102 102) u126 126),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1366,(R Z5739 u48 48),Z1366,Z1366⟩,⟨(R (R Z2400 u102 102) u126 126),Z6890,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,Z3501⟩,⟨⟨Z689,(R Z5179 u48 48),Z689,Z689⟩,⟨(R u86 Z1534 86),(R Z6016 u68 68),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2693,Z7157,Z2693,Z2693⟩,Z3771⟩,⟨⟨Z927,(R Z5419 u90 90),Z927,Z927⟩,⟨Z1896,Z6308,Z1896,Z1896⟩,⟨Z2994,Z7422,Z2994,Z2994⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4811 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1188 24),(R Z5579 u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2185 u108 108),(R Z6757 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z4902 u72 72) u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R (R Z5785 u48 48) u126 126),Z1399,Z1399⟩,⟨(R u49 Z2510 49),Z6988,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3579⟩,⟨⟨Z720,(R Z5225 u90 90),Z720,Z720⟩,⟨(R Z1654 u88 88),Z6100,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),Z7191,(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126),(R (R u118 (R (R Z2800 u102 102) u114 114) 118) u126 126)⟩,Z3866⟩,⟨⟨Z966,(R Z5455 u102 102),Z966,Z966⟩,⟨Z2001,Z6524,Z2001,Z2001⟩,⟨(R u127 Z3057 127),Z7617,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4378 u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4834 u48 48) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1277,Z5641,Z1277,Z1277⟩,⟨Z2300,(R Z6814 u68 68),Z2300,Z2300⟩,Z3351⟩,⟨⟨(R u15 Z531 15),(R Z5104 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1442 u90 90),Z5826,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2545 49),Z7038,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3661⟩,⟨⟨(R u79 Z752 79),Z5258,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1786,Z6186,Z1786,Z1786⟩,⟨(R u127 Z2852 127),(R Z7243 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z3982 u72 72)⟩,⟨⟨(R u24 Z983 24),(R Z5476 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2033,Z6632,Z2033,Z2033⟩,⟨Z3112,Z7705,Z3112,Z3112⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4751 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),(R (R Z5523 u90 90) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2107,(R Z6719 u68 68),Z2107,Z2107⟩,⟨(R Z3199 u54 54),(R Z7790 u108 108),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4863 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1303,Z5715,Z1303,Z1303⟩,⟨Z2358,(R Z6865 u68 68),Z2358,Z2358⟩,Z3456⟩,⟨⟨(R u79 Z645 79),Z5143,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R Z5966 u68 68),Z1501,Z1501⟩,⟨Z2670,Z7117,Z2670,Z2670⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5294 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1836,Z6252,Z1836,Z1836⟩,⟨(R u113 Z2956 113),Z7332,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4781 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R Z5553 u90 90) u102 102),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2148,(R Z6741 u68 68),Z2148,Z2148⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z4885 u48 48) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1375,(R Z5748 u48 48),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6908,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3521⟩,⟨⟨Z695,(R (R Z5189 u48 48) u126 126),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6032,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2697 u114 114),Z7169,(R Z2697 u114 114),(R Z2697 u114 114)⟩,Z3794⟩,⟨⟨Z941,(R Z5424 u90 90),Z941,Z941⟩,⟨(R (R Z1919 u97 97) u102 102),Z6348,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R (R (R Z3016 u90 90) u114 114) u126 126),Z7443,(R (R (R Z3016 u90 90) u114 114) u126 126),(R (R (R Z3016 u90 90) u114 114) u126 126)⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4815 u72 72) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1192 24),(R (R Z5586 u90 90) u126 126),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2236 u108 108),(R Z6761 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z481 u12 12),(R Z5064 u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1407,(R (R Z5798 u48 48) u102 102),Z1407,Z1407⟩,⟨(R u49 Z2516 49),Z7006,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3596⟩,⟨⟨(R u15 Z731 15),(R (R Z5231 u48 48) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6128,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2821 63),Z7218,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3875⟩,⟨⟨(R u24 Z971 24),Z5461,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2007,(R Z6584 u108 108),Z2007,Z2007⟩,⟨Z3068,Z7631,Z3068,Z3068⟩,(R Z4410 u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4840 u72 72) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1285 u90 90),(R Z5662 u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2319,(R Z6822 u68 68),Z2319,Z2319⟩,Z3359⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5108 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1468,(R Z5839 u48 48),Z1468,Z1468⟩,⟨(R u49 Z2598 49),Z7044,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3670⟩,⟨⟨Z758,Z5265,Z758,Z758⟩,⟨Z1798,Z6210,Z1798,Z1798⟩,⟨(R u118 Z2888 118),Z7258,(R u118 Z2888 118),(R u118 Z2888 118)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u24 Z987 24),(R (R Z5480 u102 102) u126 126),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2042,(R Z6656 u108 108),Z2042,Z2042⟩,⟨(R Z3120 u108 108),Z7714,(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4759 u72 72) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1052 86),(R (R Z5533 u90 90) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2112,(R (R Z6726 u68 68) u108 108),Z2112,Z2112⟩,⟨(R Z3203 u54 54),(R Z7823 u108 108),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4867 u72 72) u126 126),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1307,(R Z5720 u102 102),Z1307,Z1307⟩,⟨Z2368,(R Z6873 u68 68),Z2368,Z2368⟩,Z3488⟩,⟨⟨(R u79 Z656 79),(R Z5153 u48 48),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,(R Z5980 u68 68),Z1507,Z1507⟩,⟨Z2678,(R Z7123 u108 108),Z2678,Z2678⟩,Z3724⟩,⟨⟨(R Z886 u22 22),(R Z5303 u48 48),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u98 Z1847 98),Z6272,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2976,Z7349,Z2976,Z2976⟩,Z4182⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4800 u72 72),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1167,(R (R (R Z5558 u90 90) u102 102) u126 126),Z1167,Z1167⟩,⟨Z2168,(R Z6747 u68 68),Z2168,Z2168⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z434 65),(R Z4892 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R (R Z5757 u48 48) u102 102),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6925,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3547⟩,⟨⟨Z706,Z5212,Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6060,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7177,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3830⟩,⟨⟨Z951,(R (R Z5430 u90 90) u126 126),Z951,Z951⟩,⟨Z1926,Z6436,Z1926,Z1926⟩,⟨(R u63 Z3024 63),Z7581,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4820 u72 72) u90 90),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u24 Z1202 24),Z5605,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2241,(R Z6772 u68 68),Z2241,Z2241⟩,Z3319⟩,⟨⟨(R u76 Z486 76),Z5070,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1426 76),(R (R Z5807 u48 48) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2530 113),Z7021,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3616⟩,⟨⟨(R u79 Z744 79),Z5236,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),Z6156,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114)⟩,⟨(R u127 Z2834 127),Z7224,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3879⟩,⟨⟨(R u24 Z975 24),Z5466,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2019,Z6598,Z2019,Z2019⟩,⟨Z3087,Z7642,Z3087,Z3087⟩,Z4458⟩⟩,⟨⟨⟨Z262,(R Z4849 u72 72),Z262,Z262⟩,⟨Z1290,(R Z5673 u102 102),Z1290,Z1290⟩,⟨Z2331,(R Z6830 u68 68),Z2331,Z2331⟩,Z3376⟩,⟨⟨(R u76 Z594 76),(R Z5113 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1478,(R Z5857 u48 48),Z1478,Z1478⟩,⟨(R u113 Z2623 113),Z7052,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3680⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5273 u48 48),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1812 u97 97),Z6220,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2910 u88 88),Z7269,(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4018 u72 72)⟩,⟨⟨Z998,Z5496,Z998,Z998⟩,⟨(R Z2055 u48 48),Z6672,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3124,Z7719,Z3124,Z3124⟩,(R Z4602 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4638,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5507 u126 126),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6692,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3162 127),Z7729,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4856 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1296,(R Z5708 u102 102),Z1296,Z1296⟩,⟨Z2345,(R Z6838 u68 68),Z2345,Z2345⟩,Z3412⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z5128,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1492,(R Z5956 u68 68),Z1492,Z1492⟩,⟨(R u113 Z2635 113),Z7098,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3690⟩,⟨⟨(R u79 Z794 79),(R Z5279 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1818,Z6234,Z1818,Z1818⟩,⟨(R u113 Z2940 113),(R Z7283 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4039 u72 72)⟩⟩,⟨⟨⟨Z35,(R Z4772 u72 72),Z35,Z35⟩,⟨Z1075,(R (R Z5541 u90 90) u126 126),Z1075,Z1075⟩,⟨(R Z2131 u97 97),(R Z6732 u68 68),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3249 127),Z7831,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4872 u48 48) u72 72) u102 102),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1344,(R Z5728 u48 48),Z1344,Z1344⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6880 u68 68),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,Z3496⟩,⟨⟨Z669,(R (R Z5164 u102 102) u126 126),Z669,Z669⟩,⟨Z1519,(R Z6004 u68 68),Z1519,Z1519⟩,⟨Z2690,Z7144,Z2690,Z2690⟩,Z3756⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z5310,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1873,Z6282,Z1873,Z1873⟩,⟨Z2987,Z7379,Z2987,Z2987⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4807 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R (R Z5571 u90 90) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u98 Z2180 98),(R Z6753 u68 68),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4899 u48 48) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R Z5775 u48 48),Z1395,Z1395⟩,⟨Z2504,Z6975,Z2504,Z2504⟩,Z3574⟩,⟨⟨Z716,(R Z5222 u90 90),Z716,Z716⟩,⟨Z1644,(R Z6084 u108 108),Z1644,Z1644⟩,⟨(R u113 Z2743 113),Z7185,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3860⟩,⟨⟨Z963,(R Z5445 u102 102),Z963,Z963⟩,⟨(R (R Z1950 u34 34) u54 54),Z6512,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u127 Z3050 127),Z7602,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4825 u72 72) u90 90) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,(R Z5622 u102 102),Z1238,Z1238⟩,⟨(R Z2263 u48 48),(R Z6792 u68 68),(R Z2263 u48 48),(R Z2263 u48 48)⟩,Z3326⟩,⟨⟨(R u76 Z500 76),(R Z5093 u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1438,(R (R Z5815 u102 102) u126 126),Z1438,Z1438⟩,⟨(R u113 Z2538 113),Z7031,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3647⟩,⟨⟨(R u79 Z749 79),Z5248,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1770,Z6172,Z1770,Z1770⟩,⟨(R u127 Z2847 127),Z7235,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3885⟩,⟨⟨Z980,Z5471,Z980,Z980⟩,⟨Z2029,Z6616,Z2029,Z2029⟩,⟨Z3101,(R Z7700 u108 108),Z3101,Z3101⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4710 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5517 u48 48) u90 90),Z1023,Z1023⟩,⟨Z2083,(R Z6713 u68 68),Z2083,Z2083⟩,⟨(R u127 Z3166 127),Z7784,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4860 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1300,Z5712,Z1300,Z1300⟩,⟨Z2354,(R Z6855 u68 68),Z2354,Z2354⟩,Z3451⟩,⟨⟨(R u15 Z621 15),Z5138,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,(R Z5960 u68 68),Z1497,Z1497⟩,⟨Z2661,Z7104,Z2661,Z2661⟩,Z3701⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5283 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1826,Z6246,Z1826,Z1826⟩,⟨(R u113 Z2952 113),Z7289,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4777 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u118 (R u86 Z1120 86) 118),(R (R Z5550 u90 90) u126 126),(R u118 (R u86 Z1120 86) 118),(R u118 (R u86 Z1120 86) 118)⟩,⟨Z2139,(R Z6737 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3253 127),(R Z7847 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z375,(R (R Z4879 u48 48) u72 72),Z375,Z375⟩,⟨Z1369,Z5740,Z1369,Z1369⟩,⟨Z2401,(R Z6896 u108 108),Z2401,Z2401⟩,Z3506⟩,⟨⟨Z690,(R Z5183 u48 48),Z690,Z690⟩,⟨(R u86 Z1540 86),(R Z6018 u68 68),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2694 u114 114),Z7162,(R Z2694 u114 114),(R Z2694 u114 114)⟩,Z3773⟩,⟨⟨Z936,(R Z5420 u90 90),Z936,Z936⟩,⟨Z1897,Z6316,Z1897,Z1897⟩,⟨(R (R Z3012 u114 114) u126 126),Z7431,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩,(R Z4238 u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4812 u72 72) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1189 24),(R (R Z5582 u48 48) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2189,(R Z6758 u68 68),Z2189,Z2189⟩,(R u127 Z3297 127)⟩,⟨⟨Z455,(R (R Z4903 u72 72) u126 126),Z455,Z455⟩,⟨Z1401,(R (R Z5792 u48 48) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z6991,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3589⟩,⟨⟨Z722,(R (R Z5226 u90 90) u102 102),Z722,Z722⟩,⟨Z1655,Z6104,Z1655,Z1655⟩,⟨Z2806,Z7201,Z2806,Z2806⟩,Z3868⟩,⟨⟨Z967,Z5457,Z967,Z967⟩,⟨Z2002,Z6572,Z2002,Z2002⟩,⟨(R u127 Z3061 127),(R Z7624 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4386 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4835 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1280,(R Z5648 u48 48),Z1280,Z1280⟩,⟨Z2312,(R Z6815 u68 68),Z2312,Z2312⟩,Z3352⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5105 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1447,(R Z5832 u48 48),Z1447,Z1447⟩,⟨(R u49 Z2550 49),Z7040,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3665⟩,⟨⟨(R u79 Z753 79),(R Z5259 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1787,Z6198,Z1787,Z1787⟩,⟨Z2859,Z7244,Z2859,Z2859⟩,(R Z3990 u72 72)⟩,⟨⟨Z984,(R (R Z5477 u48 48) u102 102),Z984,Z984⟩,⟨Z2034,(R Z6636 u108 108),Z2034,Z2034⟩,⟨Z3115,(R Z7707 u108 108),Z3115,Z3115⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4754 u72 72) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),(R Z5530 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2108,(R Z6720 u68 68),Z2108,Z2108⟩,⟨Z3200,Z7795,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4864 u48 48) u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1304,(R Z5716 u126 126),Z1304,Z1304⟩,⟨Z2365,(R Z6868 u68 68),Z2365,Z2365⟩,Z3458⟩,⟨⟨(R u79 Z646 79),(R Z5144 u48 48),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,(R Z5968 u68 68),Z1503,Z1503⟩,⟨Z2671,Z7119,Z2671,Z2671⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5295,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1837,Z6260,Z1837,Z1837⟩,⟨(R u113 Z2958 113),Z7340,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4782 u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1129,(R (R (R Z5555 u48 48) u90 90) u102 102),Z1129,Z1129⟩,⟨Z2152,(R (R Z6743 u68 68) u108 108),Z2152,Z2152⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z421 1),(R Z4886 u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1376,(R (R Z5749 u48 48) u126 126),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6913,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3524⟩,⟨⟨Z696,(R Z5208 u90 90),Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6036,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2699 u114 114),Z7171,(R Z2699 u114 114),(R Z2699 u114 114)⟩,Z3799⟩,⟨⟨Z948,(R (R Z5427 u48 48) u90 90),Z948,Z948⟩,⟨(R (R Z1920 u97 97) u102 102),Z6414,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R (R (R Z3017 u90 90) u114 114) u126 126),Z7464,(R (R (R Z3017 u90 90) u114 114) u126 126),(R (R (R Z3017 u90 90) u114 114) u126 126)⟩,Z4318⟩⟩,⟨⟨⟨Z164,(R (R Z4816 u72 72) u90 90),Z164,Z164⟩,⟨(R u24 Z1199 24),Z5598,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2237 u108 108),(R Z6763 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3316 u126 126)⟩,⟨⟨(R Z483 u12 12),Z5066,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1409,(R Z5802 u102 102),Z1409,Z1409⟩,⟨(R u49 Z2517 49),Z7008,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3613⟩,⟨⟨(R u15 Z741 15),(R Z5232 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2823 63),Z7220,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3876⟩,⟨⟨Z972,Z5462,Z972,Z972⟩,⟨Z2010,Z6588,Z2010,Z2010⟩,⟨Z3071,Z7636,Z3071,Z3071⟩,(R Z4414 u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4842 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1286 u90 90),(R Z5663 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2327,(R (R Z6824 u68 68) u108 108),Z2327,Z2327⟩,Z3372⟩,⟨⟨(R u79 Z550 79),(R Z5109 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,(R Z5848 u48 48),Z1469,Z1469⟩,⟨(R u49 Z2610 49),Z7046,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3671⟩,⟨⟨(R u15 Z760 15),Z5266,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1799,Z6212,Z1799,Z1799⟩,⟨(R u118 Z2896 118),(R Z7260 u108 108),(R u118 Z2896 118),(R u118 Z2896 118)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u24 Z988 24),(R Z5484 u48 48),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2043,Z6660,Z2043,Z2043⟩,⟨(R Z3121 u108 108),Z7715,(R Z3121 u108 108),(R Z3121 u108 108)⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4764 u48 48) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1053 86),(R Z5535 u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2115,(R Z6727 u68 68),Z2115,Z2115⟩,⟨(R u63 Z3232 63),(R Z7824 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4868 u72 72) u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1308,(R (R Z5721 u48 48) u102 102),Z1308,Z1308⟩,⟨Z2375,(R (R Z6874 u68 68) u108 108),Z2375,Z2375⟩,Z3489⟩,⟨⟨(R u79 Z657 79),Z5155,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R Z5982 u68 68),Z1510,Z1510⟩,⟨Z2679,Z7124,Z2679,Z2679⟩,Z3726⟩,⟨⟨(R Z887 u22 22),(R Z5306 u126 126),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1850,(R Z6274 u108 108),Z1850,Z1850⟩,⟨Z2977,Z7350,Z2977,Z2977⟩,(R Z4186 u126 126)⟩⟩,⟨⟨⟨Z88,(R Z4802 u72 72),Z88,Z88⟩,⟨Z1174,(R Z5564 u90 90),Z1174,Z1174⟩,⟨Z2169,(R Z6748 u68 68),Z2169,Z2169⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4893 u72 72) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R Z5759 u102 102),Z1390,Z1390⟩,⟨Z2494,Z6962,Z2494,Z2494⟩,Z3557⟩,⟨⟨Z708,(R Z5213 u102 102),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6068,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7181,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3847⟩,⟨⟨Z952,Z5432,Z952,Z952⟩,⟨Z1928,Z6438,Z1928,Z1928⟩,⟨(R u63 Z3025 63),Z7584,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4346⟩⟩,⟨⟨⟨Z194,(R (R Z4821 u72 72) u90 90),Z194,Z194⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5606,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2244,(R (R Z6774 u68 68) u108 108),Z2244,Z2244⟩,Z3320⟩,⟨⟨(R u76 Z489 76),(R Z5072 u126 126),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u76 Z1428 76),(R (R Z5811 u48 48) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2531 113),(R Z7022 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3618⟩,⟨⟨(R u79 Z745 79),Z5237,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6160,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u127 Z2837 127),Z7226,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3880⟩,⟨⟨(R u24 Z976 24),Z5467,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2024,Z6600,Z2024,Z2024⟩,⟨Z3091,Z7653,Z3091,Z3091⟩,Z4470⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4850 u72 72) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1292,(R (R Z5676 u48 48) u102 102),Z1292,Z1292⟩,⟨Z2341,(R Z6832 u68 68),Z2341,Z2341⟩,Z3378⟩,⟨⟨(R u76 Z603 76),(R (R Z5114 u90 90) u126 126),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1480,(R Z5858 u48 48),Z1480,Z1480⟩,⟨(R u113 Z2624 113),Z7067,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3682⟩,⟨⟨(R u79 Z787 79),Z5275,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u97 97),Z6222,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2912,(R Z7273 u108 108),Z2912,Z2912⟩,(R Z4030 u72 72)⟩,⟨⟨Z1005,(R Z5503 u48 48),Z1005,Z1005⟩,⟨Z2062,(R Z6676 u108 108),Z2062,Z2062⟩,⟨(R u63 Z3126 63),(R Z7723 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4606 u48 48) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4642,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1020 u68 68),(R Z5510 u90 90),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6700,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3163 127),Z7731,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4857 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1297,Z5709,Z1297,Z1297⟩,⟨Z2347,(R Z6850 u68 68),Z2347,Z2347⟩,Z3417⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z5133,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1494,(R Z5957 u68 68),Z1494,Z1494⟩,⟨(R u113 Z2636 113),Z7100,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3694⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5280 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1823,Z6236,Z1823,Z1823⟩,⟨(R u113 Z2943 113),(R Z7284 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4773 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u118 (R u86 Z1109 86) 118),(R (R Z5542 u90 90) u102 102),(R u118 (R u86 Z1109 86) 118),(R u118 (R u86 Z1109 86) 118)⟩,⟨(R Z2133 u97 97),(R Z6733 u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u127 Z3250 127),(R Z7833 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4873 u72 72) u102 102),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1363,Z5735,Z1363,Z1363⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6882 u68 68),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,Z3498⟩,⟨⟨Z671,Z5172,Z671,Z671⟩,⟨(R u86 Z1528 86),(R (R Z6010 u68 68) u108 108),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2691,Z7151,Z2691,Z2691⟩,Z3763⟩,⟨⟨Z917,(R Z5311 u126 126),Z917,Z917⟩,⟨Z1886,Z6290,Z1886,Z1886⟩,⟨Z2989,Z7380,Z2989,Z2989⟩,(R Z4219 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4809 u48 48) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R (R Z5573 u48 48) u90 90),Z1181,Z1181⟩,⟨Z2181,(R Z6755 u68 68),Z2181,Z2181⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4900 u48 48) u72 72) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1396,(R Z5783 u48 48),Z1396,Z1396⟩,⟨(R Z2505 u108 108),Z6985,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3575⟩,⟨⟨Z718,(R Z5223 u90 90),Z718,Z718⟩,⟨Z1645,Z6088,Z1645,Z1645⟩,⟨(R u113 Z2745 113),Z7187,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3861⟩,⟨⟨Z964,(R Z5450 u48 48),Z964,Z964⟩,⟨Z1977,(R Z6516 u108 108),Z1977,Z1977⟩,⟨(R u127 Z3051 127),Z7604,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4366 u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4827 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,(R Z5623 u102 102),Z1260,Z1260⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z6809 u68 68),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,Z3327⟩,⟨⟨Z503,(R Z5098 u48 48),Z503,Z503⟩,⟨(R u76 Z1439 76),(R (R Z5816 u102 102) u126 126),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z7033,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3649⟩,⟨⟨(R u79 Z750 79),(R Z5249 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1782,Z6176,Z1782,Z1782⟩,⟨(R u127 Z2849 127),Z7237,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3886⟩,⟨⟨(R u24 Z981 24),(R Z5472 u126 126),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2030,Z6620,Z2030,Z2030⟩,⟨Z3106,Z7701,Z3106,Z3106⟩,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,(R Z5519 u90 90),Z1038,Z1038⟩,⟨Z2104,(R Z6714 u68 68),Z2104,Z2104⟩,⟨(R Z3175 u126 126),(R Z7787 u108 108),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4861 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1301,(R Z5713 u48 48),Z1301,Z1301⟩,⟨Z2356,(R Z6862 u68 68),Z2356,Z2356⟩,Z3452⟩,⟨⟨(R u15 Z622 15),(R Z5139 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R Z5962 u68 68),Z1499,Z1499⟩,⟨Z2667,Z7106,Z2667,Z2667⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5284 u102 102) u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1827,Z6248,Z1827,Z1827⟩,⟨(R u113 Z2953 113),Z7291,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4778 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u118 (R u86 Z1121 86) 118),(R (R Z5551 u90 90) u102 102),(R u118 (R u86 Z1121 86) 118),(R u118 (R u86 Z1121 86) 118)⟩,⟨Z2140,(R Z6739 u68 68),Z2140,Z2140⟩,(R u127 Z3254 127)⟩,⟨⟨Z406,(R Z4880 u72 72),Z406,Z406⟩,⟨Z1370,(R Z5743 u48 48),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6900,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3517⟩,⟨⟨Z691,(R Z5186 u126 126),Z691,Z691⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z6026 u68 68),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R Z2695 u114 114),(R Z7163 u108 108),(R Z2695 u114 114),(R Z2695 u114 114)⟩,Z3774⟩,⟨⟨Z939,(R Z5421 u90 90),Z939,Z939⟩,⟨Z1912,Z6324,Z1912,Z1912⟩,⟨(R (R (R Z3013 u90 90) u114 114) u126 126),Z7437,(R (R (R Z3013 u90 90) u114 114) u126 126),(R (R (R Z3013 u90 90) u114 114) u126 126)⟩,Z4242⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4813 u72 72) u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z1190 24),(R (R (R Z5583 u48 48) u90 90) u126 126),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2191,(R (R Z6759 u68 68) u108 108),Z2191,Z2191⟩,(R u127 Z3298 127)⟩,⟨⟨Z459,(R Z5059 u90 90),Z459,Z459⟩,⟨Z1403,(R Z5796 u102 102),Z1403,Z1403⟩,⟨(R u49 Z2514 49),Z7002,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3591⟩,⟨⟨Z723,(R Z5227 u90 90),Z723,Z723⟩,⟨(R Z1656 u88 88),Z6106,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2814 63),Z7215,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3873⟩,⟨⟨Z969,Z5458,Z969,Z969⟩,⟨Z2004,Z6576,Z2004,Z2004⟩,⟨(R u127 Z3062 127),(R Z7626 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4387 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4836 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1282 u90 90),(R Z5654 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2316,(R Z6817 u68 68),Z2316,Z2316⟩,Z3353⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5106 u90 90) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1452,(R Z5833 u48 48),Z1452,Z1452⟩,⟨Z2594,Z7041,Z2594,Z2594⟩,Z3666⟩,⟨⟨(R u79 Z755 79),Z5261,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,Z6200,Z1789,Z1789⟩,⟨(R u24 Z2878 24),Z7245,(R u24 Z2878 24),(R u24 Z2878 24)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨Z985,(R Z5478 u102 102),Z985,Z985⟩,⟨Z2037,Z6640,Z2037,Z2037⟩,⟨(R Z3118 u108 108),Z7711,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z4550 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4757 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1049,(R (R Z5531 u90 90) u126 126),Z1049,Z1049⟩,⟨Z2109,(R Z6722 u68 68),Z2109,Z2109⟩,⟨(R Z3201 u54 54),(R Z7798 u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4865 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1305,(R Z5717 u102 102),Z1305,Z1305⟩,⟨Z2366,(R (R Z6869 u68 68) u108 108),Z2366,Z2366⟩,Z3460⟩,⟨⟨(R u79 Z647 79),Z5145,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R Z5972 u68 68),Z1504,Z1504⟩,⟨Z2672,Z7120,Z2672,Z2672⟩,Z3719⟩,⟨⟨Z864,(R Z5297 u126 126),Z864,Z864⟩,⟨Z1838,Z6264,Z1838,Z1838⟩,⟨Z2961,Z7345,Z2961,Z2961⟩,Z4158⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4783 u72 72) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1130 24),(R (R Z5556 u90 90) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2155,(R Z6744 u68 68),Z2155,Z2155⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z4890 u48 48) u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1382,Z5750,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6914,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3525⟩,⟨⟨Z697,Z5209,Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6040,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,Z7175,Z2700,Z2700⟩,Z3800⟩,⟨⟨Z949,(R Z5428 u90 90),Z949,Z949⟩,⟨(R (R Z1922 u97 97) u102 102),Z6416,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z3018,Z7567,Z3018,Z3018⟩,Z4322⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1200 24),(R Z5599 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2238 u108 108),(R Z6767 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3317⟩,⟨⟨Z484,Z5068,Z484,Z484⟩,⟨Z1412,(R (R Z5803 u48 48) u102 102),Z1412,Z1412⟩,⟨(R u49 Z2518 49),(R Z7017 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3614⟩,⟨⟨(R u79 Z742 79),(R Z5233 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6148,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7222 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3877⟩,⟨⟨Z973,(R Z5463 u126 126),Z973,Z973⟩,⟨Z2015,Z6590,Z2015,Z2015⟩,⟨Z3085,(R Z7638 u108 108),Z3085,Z3085⟩,(R (R Z4418 u90 90) u126 126)⟩⟩,⟨⟨⟨Z244,(R (R Z4845 u48 48) u72 72),Z244,Z244⟩,⟨Z1287,Z5667,Z1287,Z1287⟩,⟨Z2329,(R Z6826 u68 68),Z2329,Z2329⟩,Z3373⟩,⟨⟨(R u79 Z555 79),(R Z5110 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R Z5853 u48 48),Z1470,Z1470⟩,⟨(R u113 Z2621 113),(R Z7048 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3675⟩,⟨⟨(R u15 Z761 15),(R Z5267 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1801,(R Z6214 u108 108),Z1801,Z1801⟩,⟨(R u118 Z2897 118),Z7262,(R u118 Z2897 118),(R u118 Z2897 118)⟩,(R Z4010 u72 72)⟩,⟨⟨(R u24 Z989 24),Z5491,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2046,Z6664,Z2046,Z2046⟩,⟨(R Z3122 u108 108),Z7717,(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4590 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4767 u72 72) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1057 86),(R (R Z5538 u48 48) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2116,(R Z6728 u68 68),Z2116,Z2116⟩,⟨(R u63 Z3237 63),(R Z7826 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4869 u72 72) u102 102),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1311,(R Z5722 u102 102),Z1311,Z1311⟩,⟨Z2378,(R (R Z6875 u68 68) u108 108),Z2378,Z2378⟩,Z3491⟩,⟨⟨(R u79 Z658 79),(R Z5156 u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,(R Z5988 u68 68),Z1512,Z1512⟩,⟨Z2680,Z7125,Z2680,Z2680⟩,Z3735⟩,⟨⟨Z888,(R Z5307 u48 48),Z888,Z888⟩,⟨(R u98 Z1856 98),(R Z6276 u108 108),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2978,Z7352,Z2978,Z2978⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4803 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),(R Z5567 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u98 Z2170 98),(R Z6749 u68 68),(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z4894 u48 48) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R (R Z5760 u102 102) u126 126),Z1392,Z1392⟩,⟨(R Z2501 u108 108),Z6967,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3561⟩,⟨⟨Z709,(R Z5218 u48 48),Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6072,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7182,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3848⟩,⟨⟨Z953,(R Z5434 u102 102),Z953,Z953⟩,⟨Z1933,Z6460,Z1933,Z1933⟩,⟨(R u63 Z3037 63),Z7587,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z4822 u48 48) u72 72) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5608 u102 102),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2245,(R Z6775 u68 68),Z2245,Z2245⟩,Z3323⟩,⟨⟨Z492,(R Z5088 u90 90),Z492,Z492⟩,⟨Z1429,(R (R Z5812 u48 48) u102 102),Z1429,Z1429⟩,⟨(R u113 Z2533 113),(R Z7027 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3619⟩,⟨⟨(R u79 Z746 79),(R Z5238 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),Z6166,(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114)⟩,⟨(R u127 Z2840 127),Z7227,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3881⟩,⟨⟨(R u24 Z977 24),Z5468,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2025,Z6604,Z2025,Z2025⟩,⟨Z3093,Z7664,Z3093,Z3093⟩,(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4852 u72 72),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1293,(R Z5677 u102 102),Z1293,Z1293⟩,⟨Z2342,(R (R Z6834 u68 68) u108 108),Z2342,Z2342⟩,Z3380⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z5117,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1483,(R (R Z5865 u48 48) u126 126),Z1483,Z1483⟩,⟨(R u113 Z2632 113),Z7069,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3683⟩,⟨⟨(R u79 Z788 79),(R Z5276 u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u97 97),Z6224,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2920 49),Z7274,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4034 u48 48) u72 72)⟩,⟨⟨Z1011,(R Z5504 u48 48),Z1011,Z1011⟩,⟨Z2064,(R Z6678 u108 108),Z2064,Z2064⟩,⟨(R u63 Z3127 63),(R Z7724 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4610 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21110 ok21110)
