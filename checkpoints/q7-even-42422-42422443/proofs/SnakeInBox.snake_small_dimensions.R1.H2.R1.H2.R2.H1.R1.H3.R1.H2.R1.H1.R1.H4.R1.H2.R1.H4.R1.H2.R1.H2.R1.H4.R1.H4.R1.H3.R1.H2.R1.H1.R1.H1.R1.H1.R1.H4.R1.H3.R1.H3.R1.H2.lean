import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s18487 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870486713892892) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 1062957271447494724) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510330785941) (lf 990902974870536240) (lf 121510330785941) (lf 121510330785941)) (lf 3195179)) (node (node (lf 900812294115631238) (lf 8265069178910537269288) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1466419) (lf 801715503818473480) (lf 1466419) (lf 1466419)) (lf 9298167940976811344028) (lf 3309929)) (node (node (lf 87970662154376) (lf 8265069182209072152622) (lf 87970662154376) (lf 87970662154376)) (node (lf 1515681) (lf 1044912086343876620) (lf 1515681) (lf 1515681)) (lf 13429788191944845393964) (lf 6420223621556246741008)) (node (node (lf 10478164982626875768844) (lf 738667311078342668) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 59928820162635) (lf 1044925280483409956) (lf 59928820162635) (lf 59928820162635)) (lf 14020102025499227553884) (lf 783718697226534936))) (node (node (node (lf 4630618117) (lf 1008892084881031196) (lf 4630618117) (lf 4630618117)) (node (lf 89464347826477860678582280) (lf 1062972121162809418) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1108007568553951382) (lf 1099005860212703280) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195205)) (node (node (lf 13624500363) (lf 1008901980485435436) (lf 13624500363) (lf 13624500363)) (node (lf 1387172460663029780) (lf 891787498379329544) (lf 1387172460663029780) (lf 1387172460663029780)) (lf 106390194929471084095471648) (lf 3391869)) (node (node (lf 1946329107) (lf 927851479636213832) (lf 1946329107) (lf 1946329107)) (node (lf 98531217821735768226848834) (lf 990873288056373268) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2007157) (lf 954842291477250064)) (node (node (lf 86441664369572614215221262) (lf 1004413777510744084) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551661581) (lf 8560118003799113007142) (lf 59928551661581) (lf 59928551661581)) (lf 1958111) (lf 113254932512792))) (node (node (node (lf 4765048839) (lf 963862685005742120) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 15839518828) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 108864805060676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490127)) (node (node (lf 85771370446980) (lf 1117002666804314156) (lf 85771370446980) (lf 85771370446980)) (node (lf 3825655833) (lf 7453223273088327909388) (lf 3825655833) (lf 3825655833)) (lf 1941701) (lf 85767007526940)) (node (node (lf 5838921751) (lf 1135020364117164108) (lf 5838921751) (lf 5838921751)) (node (lf 57729796874311) (lf 747687703466000420) (lf 57729796874311) (lf 57729796874311)) (lf 8121147479) (lf 7600878292670588829712)) (node (node (lf 2214797329) (lf 1062939679261450276) (lf 2214797329) (lf 2214797329)) (node (lf 44535388905489) (lf 882798990822244394) (lf 44535388905489) (lf 44535388905489)) (lf 3178765) (lf 102259682131992))) (node (node (node (lf 40134926016521) (lf 8264961092519480180776) (lf 40134926016521) (lf 40134926016521)) (node (lf 91277957943850287122169870) (lf 666607517010395144) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057693) (lf 1098999263142838352) (lf 68725987057693) (lf 68725987057693)) (lf 3277149)) (node (node (lf 1187857) (lf 6863008546213539004462) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957843482) (lf 882782497342357516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1621361843598065704) (lf 1008885487810838544)) (node (node (lf 3959660571) (lf 9298167932724164952142) (lf 3959660571) (lf 3959660571)) (node (lf 1663051) (lf 90165322580004) (lf 1663051) (lf 1663051)) (lf 136905708437736) (lf 7822347307946563190800)) (node (node (lf 1368103) (lf 129749620613168) (lf 1368103) (lf 1368103)) (node (lf 117661972979858) (lf 1044936275599491120) (lf 117661972979858) (lf 117661972979858)) (lf 3473693) (lf 1117015860944044056)))) (node (node (node (node (lf 1106053) (lf 6715398554930970476572) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 945864779774967878) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510330671253) (lf 655408) (lf 121510330671253) (lf 121510330671253)) (lf 3244337)) (node (node (lf 5033271307) (lf 8265105207707556298792) (lf 5033271307) (lf 5033271307)) (node (lf 102266796662930) (lf 74772159791112) (lf 102266796662930) (lf 102266796662930)) (lf 794719) (lf 3285391)) (node (node (lf 5570453523) (lf 9150593962542034059310) (lf 5570453523) (lf 5570453523)) (node (lf 614467) (lf 738671705970737172) (lf 614467) (lf 614467)) (lf 7449731119) (lf 756683907336044560)) (node (node (lf 121506840682645) (lf 1004413776973873164) (lf 121506840682645) (lf 121506840682645)) (node (lf 42336231399437) (lf 129753378816036) (lf 42336231399437) (lf 42336231399437)) (lf 16980549853) (lf 927833887449874456))) (node (node (node (lf 9463472261) (lf 9150539909450900865052) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160359) (lf 14093639762) (lf 128105521160359) (lf 128105521160359)) (node (lf 51133398278219) (lf 134152364916786) (lf 51133398278219) (lf 51133398278219)) (lf 3342661)) (node (node (lf 24740957921293) (lf 900819985864507436) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 1044909887320621064) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709958095008) (lf 3539325)) (node (node (lf 1946329093) (lf 1117002666804346952) (lf 1946329093) (lf 1946329093)) (node (lf 118211393167559) (lf 8560090972305744085012) (lf 118211393167559) (lf 118211393167559)) (lf 8389599349) (lf 1116971880478507024)) (node (node (lf 1826977) (lf 14966489108) (lf 1826977) (lf 1826977)) (node (lf 100949364644900102929465358) (lf 1098969576328790054) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8658034785) (lf 136347495268376))) (node (node (node (lf 13355786375) (lf 6862972514117985091624) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 1062970465587028060) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332555817037) (lf 1044942872669454404) (lf 53332555817037) (lf 53332555817037)) (lf 3293521)) (node (node (lf 5301739535) (lf 119852807847980) (lf 5301739535) (lf 5301739535)) (node (lf 3825541145) (lf 9002749775282748817420) (lf 3825541145) (lf 3825541145)) (lf 1613989) (lf 123151745310764)) (node (node (lf 14429642887) (lf 1135023662652096588) (lf 14429642887) (lf 14429642887)) (node (lf 44535120437257) (lf 765702099828031524) (lf 44535120437257) (lf 44535120437257)) (lf 16712130775) (lf 837748700628860944)) (node (node (lf 1319069) (lf 1099000915765919782) (lf 1319069) (lf 1319069)) (node (lf 101553310987325458780586000) (lf 11409162282) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3408145) (lf 1008916274136809496))) (node (node (node (lf 79791760605869319544422404) (lf 9150422822457658785832) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384971407) (lf 738665108900970504) (lf 131403384971407) (lf 131403384971407)) (lf 68725718491165) (lf 3440993)) (node (node (lf 44533509398541) (lf 9297978763947629002798) (lf 44533509398541) (lf 44533509398541)) (node (lf 16845856947) (lf 990868890009862156) (lf 16845856947) (lf 16845856947)) (lf 15638012073) (lf 702640709660016656)) (node (node (lf 10537361555) (lf 9298276022413756923988) (lf 10537361555) (lf 10537361555)) (node (lf 99740291233317385855918146) (lf 801730898994544676) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 136905574121656) (lf 8265096187314162008080)) (node (node (lf 56628540203047) (lf 14966734898) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995625029) (lf 107757508788272) (lf 51132995625029) (lf 51132995625029)) (lf 3440927) (lf 6715371533333206204444)))) (node (node (node (node (lf 1204359) (lf 9297942725255005323292) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 1044943972181205062) (lf 57727649128485) (lf 57727649128485)) (node (lf 1098995421161226388) (lf 134148203872304) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3359031)) (node (node (lf 9597722763) (lf 9298167911833444024360) (lf 9597722763) (lf 9597722763)) (node (lf 3422855189) (lf 1062924286098276360) (lf 3422855189) (lf 3422855189)) (lf 1843423) (lf 3375481)) (node (node (lf 14161191059) (lf 8265042165009354391606) (lf 14161191059) (lf 14161191059)) (node (lf 11953868503918762827842) (lf 747678905225494548) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 16040960233) (lf 9150341744470226436112)) (node (node (lf 14832345237) (lf 14966423564) (lf 14832345237) (lf 14832345237)) (node (lf 51132727140421) (lf 828753594659766310) (lf 51132727140421) (lf 51132727140421)) (lf 1056887) (lf 1008898681950502936))) (node (node (node (lf 10000375941) (lf 9150593952646429409308) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 1062964968028889170) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 104576584825607806998102042) (lf 111063023042616) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3457353)) (node (node (lf 81000834017446539126980612) (lf 1135007169977434156) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 6272559594774731063308) (lf 101717107859607) (lf 101717107859607)) (lf 942147) (lf 3539327)) (node (node (lf 116558702747794) (lf 9298086864632337252424) (lf 116558702747794) (lf 116558702747794)) (node (lf 963883583378350214) (lf 9932767252) (lf 963883583378350214) (lf 963883583378350214)) (lf 16980582645) (lf 7379481334988652527632)) (node (node (lf 1237135) (lf 891802892548751396) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 93463857463338) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3252619) (lf 900815587817930776))) (node (node (node (lf 13355901063) (lf 8043564134837543878696) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 5460866824533992112136) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133398294557) (lf 9003056050843736145988) (lf 51133398294557) (lf 51133398294557)) (lf 3342675)) (node (node (lf 11745239183) (lf 1008919572671741996) (lf 11745239183) (lf 11745239183)) (node (lf 12416639145) (lf 6567806579146423091212) (lf 12416639145) (lf 12416639145)) (lf 7986798663) (lf 79167790186512)) (node (node (lf 10330320810210796666888) (lf 1008926169741606988) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 110514274869385) (lf 765702101975515172) (lf 110514274869385) (lf 110514274869385)) (lf 70926621122665) (lf 7600959357463881646096)) (node (node (lf 1843361) (lf 1099000916034355242) (lf 1843361) (lf 1843361)) (node (lf 1728595) (lf 129753781469226) (lf 1728595) (lf 1728595)) (lf 3375385) (lf 116553870311448))) (node (node (node (lf 92918464454789) (lf 9150485872852442087464) (lf 92918464454789) (lf 92918464454789)) (node (lf 130853629116558) (lf 8560027915313891016712) (lf 130853629116558) (lf 130853629116558)) (lf 123709890977949) (lf 3539297)) (node (node (lf 82209907429036952849072140) (lf 7600959373956556062766) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1532061) (lf 8707664920497642422284) (lf 1532061) (lf 1532061)) (lf 7315742795) (lf 702640711807500304)) (node (node (lf 14698111115) (lf 909801897895477256) (lf 14698111115) (lf 14698111115)) (node (lf 120410416439435) (lf 8560118002699601379364) (lf 120410416439435) (lf 120410416439435)) (lf 8389615675) (lf 9298275985030361579536)) (node (node (lf 100067236446375) (lf 14966784056) (lf 100067236446375) (lf 100067236446375)) (node (lf 46734814781461) (lf 1062957271447273520) (lf 46734814781461) (lf 46734814781461)) (lf 3309861) (lf 783712100156801052)))) (node (node (node (node (lf 872488965) (lf 927827290380402716) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 14966931530) (lf 31339370061833) (lf 31339370061833)) (node (lf 12618104422856248672278) (lf 15570108464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359035)) (node (node (lf 11476787339) (lf 95662612267052) (lf 11476787339) (lf 11476787339)) (node (lf 7852204069) (lf 7305793433487435923464) (lf 7852204069) (lf 7852204069)) (lf 1843297) (lf 3506553)) (node (node (lf 14161240211) (lf 9150593966940080570422) (lf 14161240211) (lf 14161240211)) (node (lf 14295834821) (lf 891794094777827348) (lf 14295834821) (lf 14295834821)) (lf 1949928) (lf 837748699420786704)) (node (node (lf 270359) (lf 1099000914021089292) (lf 270359) (lf 270359)) (node (lf 51132727140365) (lf 11140464678) (lf 51132727140365) (lf 51132727140365)) (lf 2056431) (lf 100059182366744))) (node (node (node (lf 13221666949) (lf 900812289283031080) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962452104) (lf 14967079004) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 138003407855819) (lf 127555697705016) (lf 138003407855819) (lf 138003407855819)) (lf 3359055)) (node (node (lf 702640716170477700) (lf 109956263641132) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1107986675685179542) (lf 6272631652368769122316) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 2007273) (lf 4496654360)) (node (node (lf 1237015) (lf 954876376337989708) (lf 1237015) (lf 1237015)) (node (lf 1646665) (lf 134150351650836) (lf 1646665) (lf 1646665)) (lf 138555110105300) (lf 9150368766067990708240)) (node (node (lf 1318945) (lf 1004418176631062564) (lf 1318945) (lf 1318945)) (node (lf 53331750412361) (lf 1098971775351783466) (lf 53331750412361) (lf 53331750412361)) (lf 3449251) (lf 1116988373152940056))) (node (node (node (lf 40133315338247) (lf 7379517376979811090472) (lf 40133315338247) (lf 40133315338247)) (node (lf 59926672416781) (lf 76974940848136) (lf 59926672416781) (lf 59926672416781)) (node (lf 68725987057749) (lf 9003056051943247773766) (lf 68725987057749) (lf 68725987057749)) (lf 3424599)) (node (node (lf 11745222791) (lf 1135026961187029036) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 8707628891700623392780) (lf 1531963) (lf 1531963)) (lf 66527500754985) (lf 79169937670160)) (node (node (lf 10330428900450345582600) (lf 1135030259721961548) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1044945627757707400) (lf 828752495148138532) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13872528070710259417144) (lf 981863889644388368)) (node (node (lf 1351717) (lf 115455096930352) (lf 1351717) (lf 1351717)) (node (lf 120410953392339) (lf 1098976173398310960) (lf 120410953392339) (lf 120410953392339)) (lf 3490073) (lf 138546787221528))) (node (node (node (lf 756683911430455428) (lf 981877083783921704) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055115281) (lf 8560036922513145774088) (lf 26941055115281) (lf 26941055115281)) (lf 123709890928797) (lf 3342691)) (node (node (lf 720655664502898824) (lf 981880382318805038) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16912957596) (lf 107761535320076) (lf 16912957596) (lf 16912957596)) (lf 68726792233005) (lf 8264843985735028801552)) (node (node (lf 85837127537679366701088780) (lf 990866691188293640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14631395466) (lf 891802891542118436) (lf 14631395466) (lf 14631395466)) (lf 2072701) (lf 900805692213133336)) (node (node (lf 1384489) (lf 1004418178778546244) (lf 1384489) (lf 1384489)) (node (lf 64327672045589) (lf 1044943972181000240) (lf 64327672045589) (lf 64327672045589)) (lf 3309863) (lf 85767007600668))))) (node (node (node (node (node (lf 286725) (lf 1008892084880769052) (lf 286725) (lf 286725)) (node (lf 31339370061863) (lf 1062972120760156228) (lf 31339370061863) (lf 31339370061863)) (node (lf 117112149942421) (lf 1044946171204288560) (lf 117112149942421) (lf 117112149942421)) (lf 3326251)) (node (node (lf 900812294115631236) (lf 9150512894450206359592) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3959873587) (lf 828737101985349640) (lf 3959873587) (lf 3959873587)) (lf 1135030266232520860) (lf 3178861)) (node (node (lf 1204243) (lf 9150512897748741242926) (lf 1204243) (lf 1204243)) (node (lf 1507488) (lf 1098955282677628940) (lf 1507488) (lf 1507488)) (lf 2072813) (lf 6715371526736136437776)) (node (node (lf 10537361549) (lf 1004392886252634124) (lf 10537361549) (lf 10537361549)) (node (lf 44535388921869) (lf 1062939679261327396) (lf 44535388921869) (lf 44535388921869)) (lf 14020102025498824900700) (lf 819747494782369816))) (node (node (node (lf 2483200005) (lf 1116978477548535836) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 1099000918181838922) (lf 101716168335525) (lf 101716168335525)) (node (lf 1108007568553853078) (lf 101167015591986) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3227973)) (node (node (lf 1155085) (lf 1116988373152940076) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 108860778528776) (lf 1499191) (lf 1499191)) (lf 12987084341976450596896) (lf 3416479)) (node (node (lf 1946361877) (lf 954873077803089992) (lf 1946361877) (lf 1946361877)) (node (lf 98530627489893313900199942) (lf 1098959680723877908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 68727597867123) (lf 963849490866208784)) (node (node (lf 1319067) (lf 945837291984273428) (lf 1319067) (lf 1319067)) (node (lf 100344827939109294114897932) (lf 891803991053746214) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 137455464202462) (lf 116553870049304))) (node (node (node (lf 9597689991) (lf 1008898681950535720) (lf 9597689991) (lf 9597689991)) (node (lf 12483674283) (lf 16375513183) (lf 12483674283) (lf 12483674283)) (node (lf 9224371956382669815962) (lf 8560181070686570725444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178833)) (node (node (lf 85771571798148) (lf 1135017065582231596) (lf 85771571798148) (lf 85771571798148)) (node (lf 8120639543) (lf 738667310071709708) (lf 8120639543) (lf 8120639543)) (lf 1941669) (lf 85767007789084)) (node (node (lf 12282159251) (lf 981901273039798348) (lf 12282159251) (lf 12282159251)) (node (lf 44535120453641) (lf 91270471270436) (lf 44535120453641) (lf 44535120453641)) (lf 8121147447) (lf 8264961079325340647440)) (node (node (lf 6509830169) (lf 1062972118612672548) (lf 6509830169) (lf 6509830169)) (node (lf 53331750395921) (lf 9002893906963499352106) (lf 53331750395921) (lf 53331750395921)) (lf 3244301) (lf 1116994970222805016))) (node (node (node (lf 40134926082057) (lf 9297978760649094119464) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943850287122137102) (lf 81372987424776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 68725718556749) (lf 1099005860212703312) (lf 68725718556749) (lf 68725718556749)) (lf 3318163)) (node (node (lf 44531361898505) (lf 819750794793762862) (lf 44531361898505) (lf 44531361898505)) (node (lf 94905178124557991190806554) (lf 909804095509233676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2040041) (lf 1116971880478343184)) (node (node (lf 6107144219) (lf 8265123246295321624660) (lf 6107144219) (lf 6107144219)) (node (lf 50033081294923) (lf 11006246948) (lf 50033081294923) (lf 50033081294923)) (lf 1121531563521933496) (lf 8265069165716397735952)) (node (node (lf 30239724216359) (lf 134155384815664) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860996235410) (lf 1062950674377408560) (lf 119860996235410) (lf 119860996235410)) (lf 3490077) (lf 1135030259721961496)))) (node (node (node (node (lf 1138821) (lf 783712102170083356) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 13288333382) (lf 57727112241161) (lf 57727112241161)) (node (lf 134705007206549) (lf 120952453726256) (lf 134705007206549) (lf 134705007206549)) (lf 3326257)) (node (node (lf 2885902347) (lf 9298122875837170237480) (lf 2885902347) (lf 2885902347)) (node (lf 12483739827) (lf 945830694041813000) (lf 12483739827) (lf 12483739827)) (lf 778331) (lf 3482023)) (node (node (lf 10134659219) (lf 9298167915131978907694) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 738671708118220820) (lf 680003) (lf 680003)) (lf 1958095) (lf 7600815242275805528080)) (node (node (lf 10805813389) (lf 122604942393356) (lf 10805813389) (lf 10805813389)) (node (lf 59929625469003) (lf 134151425392676) (lf 59929625469003) (lf 59929625469003)) (lf 16980484317) (lf 954855485616750616))) (node (node (node (lf 10000343173) (lf 8043744272225569259548) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402121) (lf 14966997074) (lf 128104447402121) (lf 128104447402121)) (node (lf 51133398278171) (lf 9003056040948131495986) (lf 51133398278171) (lf 51133398278171)) (lf 3162439)) (node (node (lf 42333143965709) (lf 100060658843692) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957927) (lf 1062924286098538504) (lf 101717107957927) (lf 101717107957927)) (lf 15101313184) (lf 3359103)) (node (node (lf 5704491029) (lf 1135017065582264392) (lf 5704491029) (lf 5704491029)) (node (lf 113812943986823) (lf 101165002326036) (lf 113812943986823) (lf 113812943986823)) (lf 8121131093) (lf 1134986279256424464)) (node (node (lf 1269911) (lf 1062930883168428052) (lf 1269911) (lf 1269911)) (node (lf 100949364644900102929432590) (lf 127554489745446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3162371) (lf 138546786959384))) (node (node (node (lf 11208351879) (lf 7379481348182792060968) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 1099000919389798492) (lf 26941055131661) (lf 26941055131661)) (node (lf 68725987057755) (lf 1098986069003206724) (lf 68725987057755) (lf 68725987057755)) (lf 3162451)) (node (node (lf 5301985295) (lf 123151745384492) (lf 5301985295) (lf 5301985295)) (node (lf 8120639529) (lf 747674507178983436) (lf 8120639529) (lf 8120639529)) (lf 1099008067021340836) (lf 138546787221571)) (node (node (lf 14429905047) (lf 981902372551442508) (lf 14429905047) (lf 14429905047)) (node (lf 57729259970569) (lf 6789167521225479897124) (lf 57729259970569) (lf 57729259970569)) (lf 16712130743) (lf 8264979093723850162192)) (node (node (lf 15100813469) (lf 14966669354) (lf 15100813469) (lf 15100813469)) (node (lf 12396576851988690042896) (lf 1044928579018293290) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3440913) (lf 1117002666804314136))) (node (node (node (lf 92918464454791) (lf 900812289551695912) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218677297294) (lf 6789140484234552836104) (lf 96218677297294) (lf 96218677297294)) (lf 105181121531399715726983244) (lf 3473761)) (node (node (lf 44533509398537) (lf 8264979110216524578862) (lf 44533509398537) (lf 44533509398537)) (node (lf 12550758555) (lf 1044912086343614476) (lf 12550758555) (lf 12550758555)) (lf 16712016073) (lf 6420169578360718196752)) (node (node (lf 10537361547) (lf 666607518017028104) (lf 10537361547) (lf 10537361547)) (node (lf 99739700883462732043010058) (lf 97867541135396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8389615731) (lf 9298140877041540218896)) (node (node (lf 88859811084653856798556166) (lf 1062972119552196658) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045651) (lf 13153894448) (lf 64327672045651) (lf 64327672045651)) (lf 3178789) (lf 756690504405811228)))) (node (node (node (node (lf 1204363) (lf 819740899189112860) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 1062958370959122502) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098999269653250196) (lf 14093533232) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3424567)) (node (node (lf 10403029131) (lf 9298275998224501112872) (lf 10403029131) (lf 10403029131)) (node (lf 7852154917) (lf 1098953083654111240) (lf 7852154917) (lf 7852154917)) (lf 1827035) (lf 3408249)) (node (node (lf 12013723795) (lf 9150485880549023481910) (lf 12013723795) (lf 12013723795)) (node (lf 11953832472922519257092) (lf 765693303735009300) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15973843176) (lf 9297915697060171284496)) (node (node (lf 14832345229) (lf 1044912086343999500) (lf 14832345229) (lf 14832345229)) (node (lf 59928820162629) (lf 891803990382477350) (lf 59928820162629) (lf 59928820162629)) (lf 1007735) (lf 1116985074618007576))) (node (node (node (lf 11074117765) (lf 783718697226567720) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468516) (lf 1062972121699680338) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121510733439179) (lf 12348686392) (lf 121510733439179) (lf 121510733439179)) (lf 3162443)) (node (node (lf 81000834017453136196747268) (lf 102259682132012) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135802102669479) (lf 666609713886167052) (lf 135802102669479) (lf 135802102669479)) (lf 942115) (lf 79167790276624)) (node (node (lf 116558232961156) (lf 9150593976835685220424) (lf 116558232961156) (lf 116558232961156)) (node (lf 113263121064070) (lf 1098959680724140052) (lf 113263121064070) (lf 113263121064070)) (lf 139104933028053) (lf 783705505100316688)) (node (node (lf 1826967) (lf 909817291058266148) (lf 1826967) (lf 1826967)) (node (lf 44535523156041) (lf 11408900138) (lf 44535523156041) (lf 44535523156041)) (lf 3285391) (lf 95662612267032))) (node (node (node (lf 13356032135) (lf 8264925063722461151272) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 6051162634893771505672) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398229021) (lf 13288210502) (lf 51133398229021) (lf 51133398229021)) (lf 3391829)) (node (node (lf 13892722831) (lf 1117005965339246636) (lf 13892722831) (lf 13892722831)) (node (lf 16711622839) (lf 6789167508031340363788) (lf 16711622839) (lf 16711622839)) (lf 6912794663) (lf 783705503086870544)) (node (node (lf 10330428900450345598996) (lf 1117012562409111628) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 128106595147913) (lf 93469494558756) (lf 128106595147913) (lf 128106595147913)) (lf 66528306077753) (lf 8265042144118633463824)) (node (node (lf 303139) (lf 111057050353712) (lf 303139) (lf 303139)) (node (lf 102158438020456222141603906) (lf 134151828045866) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3408153) (lf 119852807847960))) (node (node (node (lf 110510650499205) (lf 9298059825442386935848) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189365801) (lf 8707601867903835865096) (lf 26941189365801) (lf 26941189365801)) (lf 139103053766869) (lf 3162467)) (node (node (lf 82209907429036952849072136) (lf 8265042160611307880494) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2072763) (lf 101164465455116) (lf 2072763) (lf 2072763)) (lf 7315742763) (lf 7600761199080276983824)) (node (node (lf 14698373275) (lf 945830694914506760) (lf 14698373275) (lf 14698373275)) (node (lf 14631420107) (lf 7453367401470543560740) (lf 14631420107) (lf 14631420107)) (lf 16980599003) (lf 756690501989793816)) (node (node (lf 95668787273862) (lf 891820484734795844) (lf 95668787273862) (lf 95668787273862)) (node (lf 64327135158293) (lf 1098986069003108400) (lf 64327135158293) (lf 64327135158293)) (lf 3326245) (lf 819740897712635932)))) (node (node (node (node (lf 2483101701) (lf 954848888547278876) (lf 2483101701) (lf 2483101701)) (node (lf 57728186064937) (lf 1004423676739420234) (lf 57728186064937) (lf 57728186064937)) (node (lf 12618104422856248573974) (lf 15838576688) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3350935)) (node (node (lf 13624270987) (lf 927837185984806956) (lf 13624270987) (lf 13624270987)) (node (lf 7852204053) (lf 882780299124572168) (lf 7852204053) (lf 7852204053)) (lf 12987084341976450695248) (lf 3187075)) (node (node (lf 14161436819) (lf 900822185156345914) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 909808493555744788) (lf 1630279) (lf 1630279)) (lf 1933544) (lf 900799095143497744)) (node (node (lf 221207) (lf 738671709124853780) (lf 221207) (lf 221207)) (node (lf 59928820162573) (lf 1044926379994775590) (lf 59928820162573) (lf 59928820162573)) (lf 2056415) (lf 102258474057752))) (node (node (node (lf 1105927) (lf 92364077367336) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 15570108511) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410684874907) (lf 129754720993336) (lf 120410684874907) (lf 120410684874907)) (lf 3408207)) (node (node (lf 702640716170477700) (lf 927851479636181036) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1107986125593821334) (lf 738667307924226060) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1908933) (lf 95660598911000)) (node (node (lf 3691192343) (lf 981897974504865868) (lf 3691192343) (lf 3691192343)) (node (lf 44535120453701) (lf 9003056024455457079316) (lf 44535120453701) (lf 44535120453701)) (lf 2023543) (lf 9297942718657935556624)) (node (node (lf 2214830105) (lf 11006631972) (lf 2214830105) (lf 2214830105)) (node (lf 44535523123217) (lf 9002812842170206535722) (lf 44535523123217) (lf 44535523123217)) (lf 3383707) (lf 1135002771930857496))) (node (node (node (lf 13745036271621) (lf 819747496258879528) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403915789) (lf 8707493781512778776584) (lf 59926403915789) (lf 59926403915789)) (node (lf 53332555767837) (lf 15570108496) (lf 53332555767837) (lf 53332555767837)) (lf 3490135)) (node (node (lf 13892706439) (lf 1117015860944044076) (lf 13892706439) (lf 13892706439)) (node (lf 32439015923739) (lf 9002776796880513089548) (lf 32439015923739) (lf 32439015923739)) (lf 66527500509225) (lf 927820693310210064)) (node (node (lf 1269787) (lf 1135043453861691468) (lf 1269787) (lf 1269787)) (node (lf 1044945627757707400) (lf 882795691481890852) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 13872528070710125199416) (lf 1008885487811264528)) (node (node (lf 3020234789) (lf 122609640030256) (lf 3020234789) (lf 3020234789)) (node (lf 118211795902611) (lf 882806686598234160) (lf 118211795902611) (lf 118211795902611)) (lf 3326235) (lf 1008919572671741976))) (node (node (node (lf 900799099506311300) (lf 1008898681950797864) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1369121227842879528) (lf 765686706665242632) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 139103053717661) (lf 3178857)) (node (node (lf 720655664502898824) (lf 1008901980485681198) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516155) (lf 9002893890470824935436) (lf 516155) (lf 516155)) (lf 1639378441399517260) (lf 9150287701274697891856)) (node (node (lf 10478164982626875818004) (lf 1044909887320743944) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 119860593516682) (lf 8707755005684329529380) (lf 119860593516682) (lf 119860593516682)) (lf 68727329366109) (lf 85767007469592)) (node (node (lf 26940786663461) (lf 13154115652) (lf 26940786663461) (lf 26940786663461)) (node (lf 64327135043605) (lf 1098987168514752560) (lf 64327135043605) (lf 64327135043605)) (lf 3375401) (lf 927827290380140572))))) (node (node (node (node (node (lf 155655) (lf 1116978477548273692) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 1099000917779185732) (lf 26940786663433) (lf 26940786663433)) (node (lf 134704470319253) (lf 1062960569982206000) (lf 134704470319253) (lf 134704470319253)) (lf 3359023)) (node (node (lf 1138699) (lf 9298086847040151207976) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 882780298319101960) (lf 7717969971) (lf 7717969971)) (lf 1135030266232471708) (lf 3244397)) (node (node (lf 5570207763) (lf 9298086850338686091310) (lf 5570207763) (lf 5570207763)) (node (lf 565315) (lf 127552744914956) (lf 565315) (lf 565315)) (lf 1957999) (lf 6862945479326081286160)) (node (node (lf 14832345243) (lf 1004396184787566604) (lf 14832345243) (lf 14832345243)) (node (lf 51132458688581) (lf 1098968476817162276) (lf 51132458688581) (lf 51132458688581)) (lf 16980599021) (lf 900812289282998296))) (node (node (node (lf 4630683653) (lf 1134992876326453276) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 778320) (lf 92919941079177) (lf 92919941079177)) (node (lf 9076798001593970114710) (lf 11946033202) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260741)) (node (node (lf 24740152582155) (lf 1135002771930857516) (lf 24740152582155) (lf 24740152582155)) (node (lf 93694038668630720082395158) (lf 8560181037701221892104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101313244) (lf 3441021)) (node (node (lf 46731190542357) (lf 963880277192048712) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217785703672605851654) (lf 801722102901522452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8389566579) (lf 981863889644126224)) (node (node (lf 1319063) (lf 1004418175557320724) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 11140726822) (lf 1695823) (lf 1695823)) (lf 8658067577) (lf 119852807585816))) (node (node (node (lf 10134560903) (lf 1116985074618040360) (lf 10134560903) (lf 10134560903)) (node (lf 11678343306) (lf 16376389748) (lf 11678343306) (lf 11678343306)) (node (lf 1810525) (lf 9002902928456405270596) (lf 1810525) (lf 1810525)) (lf 3211601)) (node (node (lf 1171471) (lf 113254932774956) (lf 1171471) (lf 1171471)) (node (lf 31339772715033) (lf 90169349013516) (lf 31339772715033) (lf 31339772715033)) (lf 2007237) (lf 109955994976291)) (node (node (lf 14429642899) (lf 1008922871206674508) (lf 14429642899) (lf 14429642899)) (node (lf 57729259986953) (lf 8560036937906308562980) (lf 57729259986953) (lf 57729259986953)) (lf 7986896951) (lf 9150404794865009737744)) (node (node (lf 6509830161) (lf 1099000915631702052) (lf 6509830161) (lf 6509830161)) (node (lf 53331750363153) (lf 891806190077001770) (lf 53331750363153) (lf 53331750363153)) (lf 3326221) (lf 109956263641112))) (node (node (node (lf 79791760533807327459983364) (lf 837761894768394280) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 91277957943849737030778894) (lf 6125057697579801018376) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995575837) (lf 1099008059235991632) (lf 51132995575837) (lf 51132995575837)) (lf 3375457)) (node (node (lf 26939175837705) (lf 8264961095818015064110) (lf 26939175837705) (lf 26939175837705)) (node (lf 12550824107) (lf 76971183046668) (lf 12550824107) (lf 12550824107)) (lf 1908937) (lf 1134986279256260624)) (node (node (lf 3959644179) (lf 9150566961834990714964) (lf 3959644179) (lf 3959644179)) (node (lf 58829174317131) (lf 1044925280483147812) (lf 58829174317131) (lf 58829174317131)) (lf 136905708437688) (lf 9150512881256066826256)) (node (node (lf 25841275035655) (lf 1004413779524010034) (lf 25841275035655) (lf 25841275035655)) (node (lf 119861130453138) (lf 891820483057057840) (lf 119861130453138) (lf 119861130453138)) (lf 3522845) (lf 756690502258327580)))) (node (node (node (node (lf 1204357) (lf 8264925057125391384604) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 14966898758) (lf 31339370061861) (lf 31339370061861)) (node (lf 134704470204565) (lf 127550328799280) (lf 134704470204565) (lf 134704470204565)) (lf 3391797)) (node (node (lf 5033385995) (lf 9298140890235679752232) (lf 5033385995) (lf 5033385995)) (node (lf 12215279762) (lf 9127198728) (lf 12215279762) (lf 12215279762)) (lf 778327) (lf 3277173)) (node (node (lf 10403094675) (lf 9298276001523035996206) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 90169885884436) (lf 1613893) (lf 1613893)) (lf 1958063) (lf 8043537100045640073232)) (node (node (lf 10537312397) (lf 1004418175020449804) (lf 10537312397) (lf 10537312397)) (node (lf 51132458688525) (lf 9003056033251550101540) (lf 51132458688525) (lf 51132458688525)) (lf 1139548161054703836) (lf 963862685005709336))) (node (node (node (lf 11074084997) (lf 8265105201110486532124) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 1004423677276291154) (lf 101716168319113) (lf 101716168319113)) (node (lf 104576584825608357357961242) (lf 107764488110136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211591)) (node (node (lf 42334217707533) (lf 1008906378532012076) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 134149546344456) (lf 101717107957911) (lf 101717107957911)) (lf 942183) (lf 3383707)) (node (node (lf 85771907383428) (lf 8265069196502723313736) (lf 85771907383428) (lf 85771907383428)) (node (lf 118210990497927) (lf 107762072190996) (lf 118210990497927) (lf 118210990497927)) (lf 8389566549) (lf 6715398548333900709904)) (node (node (lf 1269903) (lf 1004396186398179364) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 828755793683021866) (lf 113813078204559) (lf 113813078204559)) (lf 3187075) (lf 819750793317302296))) (node (node (node (lf 13355835527) (lf 783718699239850024) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 1062977062656868447) (lf 59926672416811) (lf 59926672416811)) (node (lf 53332555816989) (lf 115461874925636) (lf 53332555816989) (lf 53332555816989)) (lf 3195219)) (node (node (lf 9731956875) (lf 136347495530540) (lf 9731956875) (lf 9731956875)) (node (lf 8120639513) (lf 9002758782482003574796) (lf 8120639513) (lf 8120639513)) (lf 7047274567) (lf 702640708586242064)) (node (node (lf 31337759285257) (lf 1008923970718318668) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874249) (lf 7231889378995314442276) (lf 57729796874249) (lf 57729796874249)) (lf 16577650871) (lf 9150422809263519252496)) (node (node (lf 1319057) (lf 1062942977796333610) (lf 1319057) (lf 1319057)) (node (lf 12396644407632502259728) (lf 1062942977796210730) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3457297) (lf 1135017065582231576))) (node (node (node (lf 110510650499207) (lf 7600959370658021179432) (lf 110510650499207) (lf 110510650499207)) (node (lf 130853629149350) (lf 738665111048454152) (lf 130853629149350) (lf 130853629149350)) (lf 123709890978005) (lf 3490145)) (node (node (lf 82208726765350394861289480) (lf 9150422825756193669166) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16845856939) (lf 1062926485121531916) (lf 16845856939) (lf 16845856939)) (lf 16712016041) (lf 6715317483540607893520)) (node (node (lf 14698127515) (lf 738665112055087112) (lf 14698127515) (lf 14698127515)) (node (lf 99740291179273090748661770) (lf 8560090981101837107236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8389615723) (lf 9150593946049359642640)) (node (node (lf 88859811120682653817520134) (lf 12348547128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995624981) (lf 990899676335603760) (lf 51132995624981) (lf 51132995624981)) (lf 3195173) (lf 8264898035527627112476)))) (node (node (node (node (lf 80273610948740) (lf 900805692481929244) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728185999397) (lf 1004418179181199434) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 1098993765584617520) (lf 1761367) (lf 1761367)) (lf 3506487)) (node (node (lf 11476770955) (lf 837765192095219756) (lf 11476770955) (lf 11476770955)) (node (lf 7852154901) (lf 101164197019656) (lf 7852154901) (lf 7852154901)) (lf 1827031) (lf 3424633)) (node (node (lf 14161207443) (lf 9298059833138968330294) (lf 14161207443) (lf 14161207443)) (node (lf 11953868501719538221060) (lf 801722100888240148) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 15973843176) (lf 783705503087034384)) (node (node (lf 8117288054694580748428) (lf 1062926485121916940) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535388872717) (lf 909818389160394790) (lf 44535388872717) (lf 44535388872717)) (lf 115457138689183988937637950) (lf 1134999473395925016))) (node (node (node (lf 13221601413) (lf 819747494782402600) (lf 13221601413) (lf 13221601413)) (node (lf 1044928033423917192) (lf 1099000918718709842) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121510733439131) (lf 115461069619256) (lf 121510733439131) (lf 121510733439131)) (lf 3195211)) (node (node (lf 86321394720907) (lf 1008908577555300396) (lf 86321394720907) (lf 86321394720907)) (node (lf 100617327796375) (lf 6789068428839538032652) (lf 100617327796375) (lf 100617327796375)) (lf 13060808272824844697634) (lf 79169333854224)) (node (node (lf 954848892909928580) (lf 9298167929425630068808) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117661167575174) (lf 115458653700116) (lf 117661167575174) (lf 117661167575174)) (lf 16712114389) (lf 7600842263873569800208)) (node (node (lf 1826959) (lf 1004413778584485924) (lf 1826959) (lf 1826959)) (node (lf 53331750412365) (lf 1044928579018031146) (lf 53331750412365) (lf 53331750412365)) (lf 3293443) (lf 927837185984806936))) (node (node (node (lf 1122313) (lf 9150368779262130241576) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 630578717843881992) (lf 26941055082509) (lf 26941055082509)) (node (lf 68725718605853) (lf 1098987168514834502) (lf 68725718605853) (lf 68725718605853)) (lf 3424597)) (node (node (lf 11745222795) (lf 1135020364117164076) (lf 11745222795) (lf 11745222795)) (node (lf 16711622825) (lf 765688907835981836) (lf 16711622825) (lf 16711622825)) (lf 1908841) (lf 819734300642705424)) (node (node (lf 10330428896601853558792) (lf 1135026961187029068) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 128106595131529) (lf 8707628904894762926116) (lf 128106595131529) (lf 128106595131529)) (lf 13872528070710259515448) (lf 927820693310636048)) (node (node (lf 319523) (lf 122609103093808) (lf 319523) (lf 319523)) (node (lf 102158438002440724053245970) (lf 9003001993354556440618) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3424537) (lf 123151745384472))) (node (node (node (lf 110512261111941) (lf 927833887450169384) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941189365777) (lf 747672308155727880) (lf 26941189365777) (lf 26941189365777)) (lf 121510733455517) (lf 3260771)) (node (node (lf 79724190736521) (lf 9298059828740921819182) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980074653) (lf 8707691942095406694412) (lf 16980074653) (lf 16980074653)) (lf 7181262891) (lf 7822122127965194256400)) (node (node (lf 1286173) (lf 9127583752) (lf 1286173) (lf 1286173)) (node (lf 119860593516682) (lf 882795692287361060) (lf 119860593516682) (lf 119860593516682)) (lf 16980598971) (lf 85764859985944)) (node (node (lf 100066833784966) (lf 909834883244310596) (lf 100066833784966) (lf 100066833784966)) (node (lf 64327672045637) (lf 108857020432432) (lf 64327672045637) (lf 64327672045637)) (lf 3162407) (lf 837755296490553372)))) (node (node (node (node (lf 4630585349) (lf 963856087936237596) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 1044946171204460618) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211661586583) (lf 16375513136) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 11476885643) (lf 954858784151683116) (lf 11476885643) (lf 11476885643)) (node (lf 7852040213) (lf 107761266884616) (lf 7852040213) (lf 7852040213)) (lf 12986944728738600452128) (lf 3219847)) (node (node (lf 1220629) (lf 8265042167208377647162) (lf 1220629) (lf 1220629)) (node (lf 47834058006599) (lf 81369229557780) (lf 47834058006599) (lf 47834058006599)) (lf 7852679251) (lf 79169937834000)) (node (node (lf 221199) (lf 81370236190740) (lf 221199) (lf 221199)) (node (lf 59929625468997) (lf 1098969576328527910) (lf 59929625468997) (lf 59929625468997)) (lf 2023663) (lf 109955994976280))) (node (node (node (lf 2617319431) (lf 927833887449907240) (lf 2617319431) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 15571083368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956933029675210) (lf 134152767569976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440975)) (node (node (lf 79174300680324) (lf 954873077803057196) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515577) (lf 6789140486433576091660) (lf 1515577) (lf 1515577)) (lf 1908901) (lf 95662008287256)) (node (node (lf 5838675991) (lf 1008919572671742028) (lf 5838675991) (lf 5838675991)) (node (lf 57729259987013) (lf 747687701318516772) (lf 57729259987013) (lf 57729259987013)) (lf 8121147507) (lf 6863008529720864587792)) (node (node (lf 2214830097) (lf 14966620196) (lf 2214830097) (lf 2214830097)) (node (lf 53331750412305) (lf 101166478721066) (lf 53331750412305) (lf 53331750412305)) (lf 3178761) (lf 900819985864507416))) (node (node (node (lf 22541666230281) (lf 7822239234749645635624) (lf 22541666230281) (lf 22541666230281)) (node (lf 1433647) (lf 9002641686692668473352) (lf 1433647) (lf 1433647)) (node (lf 68725987057741) (lf 15838576720) (lf 68725987057741) (lf 68725987057741)) (lf 3359067)) (node (node (lf 13892968591) (lf 1135030259721961516) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957909034) (lf 801717702841729036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1621353597059530792) (lf 954842291477086224)) (node (node (lf 1946378259) (lf 8265096221399022469198) (lf 1946378259) (lf 1946378259)) (node (lf 127556839325832) (lf 891802890870849572) (lf 127556839325832) (lf 127556839325832)) (lf 136905775456441) (lf 1116971880478769168)) (node (node (lf 10773096719422698307588) (lf 1826864) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 119861130461395) (lf 101160438923312) (lf 119861130461395) (lf 119861130461395)) (lf 3375389) (lf 1135020364117164056))) (node (node (node (lf 7379454313395251101828) (lf 1116985074618302504) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11215841098488869093392) (lf 765686708812726280) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1135030266232520916) (lf 3211625)) (node (node (lf 87970662170764) (lf 1116988373153185838) (lf 87970662170764) (lf 87970662170764)) (node (lf 516151) (lf 9002920912068589207564) (lf 516151) (lf 516151)) (lf 1639378441399517228) (lf 9297861653864642740240)) (node (node (lf 10478164982626875817996) (lf 1062924286098661384) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 44535388921925) (lf 909817290051633188) (lf 44535388921925) (lf 44535388921925)) (lf 14020102025499227619436) (lf 1116978477548142616)) (node (node (lf 31338833174565) (lf 14966882372) (lf 31338833174565) (lf 31338833174565)) (node (lf 12544308438262509764628) (lf 111056043720752) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3506473) (lf 954848888547016732))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1134992876326191132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 909835982755938374) (lf 57727649128487) (lf 57727649128487)) (node (lf 134705007206597) (lf 1098989367538040880) (lf 134705007206597) (lf 134705007206597)) (lf 3211569)) (node (node (lf 2885787659) (lf 9298113868637915480104) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 909801896485978120) (lf 102816619585683) (lf 102816619585683)) (lf 1826911) (lf 3342701)) (node (node (lf 5570256915) (lf 8265105211006091182126) (lf 5570256915) (lf 5570256915)) (node (lf 581699) (lf 129751768203276) (lf 581699) (lf 581699)) (lf 7449960495) (lf 7379454313390888255504)) (node (node (lf 10805813397) (lf 882782499154460684) (lf 10805813397) (lf 10805813397)) (node (lf 59928551710789) (lf 127554355527716) (lf 59928551710789) (lf 59928551710789)) (lf 16980549869) (lf 92364077334552))) (node (node (node (lf 4630814725) (lf 8265096193911231774748) (lf 4630814725) (lf 4630814725)) (node (lf 101716168335497) (lf 1826896) (lf 101716168335497) (lf 101716168335497)) (node (lf 1794139) (lf 1098976173398556722) (lf 1794139) (lf 1794139)) (lf 3293509)) (node (node (lf 42333143932939) (lf 837769590141796396) (lf 42333143932939) (lf 42333143932939)) (node (lf 93696104730989123407855638) (lf 9127460872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709958095008) (lf 3506557)) (node (node (lf 5704458261) (lf 1008916274136842312) (lf 5704458261) (lf 5704458261)) (node (lf 98531217821732469624815622) (lf 97866467393556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 68727597867093) (lf 1008885487811002384)) (node (node (lf 1319055) (lf 9932890132) (lf 1319055) (lf 1319055)) (node (lf 44535523139655) (lf 1044926379995037734) (lf 44535523139655) (lf 44535523139655)) (lf 8658067553) (lf 123151745122328))) (node (node (node (lf 11208302727) (lf 1134999473395957800) (lf 11208302727) (lf 11208302727)) (node (lf 12483649674) (lf 1044956066809110620) (lf 12483649674) (lf 12483649674)) (node (lf 53332555817045) (lf 13153992772) (lf 53332555817045) (lf 53332555817045)) (lf 3244369)) (node (node (lf 3154255887) (lf 116553870311468) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136281) (lf 8707601870102859120652) (lf 66524279136281) (lf 66524279136281)) (lf 2007205) (lf 123151745122339)) (node (node (lf 12282159239) (lf 1117009263874179148) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874309) (lf 9002758795676143108132) (lf 57729796874309) (lf 57729796874309)) (lf 7986667575) (lf 9297978747454954586128)) (node (node (lf 10805813393) (lf 14966636582) (lf 10805813393) (lf 10805813393)) (node (lf 12396644407632502292552) (lf 9002920928561263624234) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3375377) (lf 927851479636181016))) (node (node (node (lf 79791760605864921497911300) (lf 8264979106917989695528) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384971431) (lf 6272631650169745866760) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718556701) (lf 134154512400466) (lf 68725718556701) (lf 68725718556701)) (lf 3408225)) (node (node (lf 44531361882121) (lf 9150404811357684154414) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550824091) (lf 9395634188) (lf 12550824091) (lf 12550824091)) (lf 1908905) (lf 6198808649475800924176)) (node (node (lf 85232590957988797898440714) (lf 9150593983432754987092) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 43435877294091) (lf 1098968476816900132) (lf 43435877294091) (lf 43435877294091)) (lf 136905708339384) (lf 9298086833846011674640)) (node (node (lf 56628540153895) (lf 1004418177570586674) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 909834881834975280) (lf 1744981) (lf 1744981)) (lf 3359007) (lf 6420223628153316507676)))) (node (node (node (node (lf 1138823) (lf 9150368772665060474908) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 990900776048754758) (lf 26940786647049) (lf 26940786647049)) (node (lf 1098999269653364932) (lf 129749620490288) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3424565)) (node (node (lf 5033517067) (lf 9150593959243499175976) (lf 5033517067) (lf 5033517067)) (node (lf 12483715218) (lf 1044909887320358920) (lf 12483715218) (lf 12483715218)) (lf 778319) (lf 3252619)) (node (node (lf 12013707411) (lf 900819986133090358) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 8560027921910960783380) (lf 46734412161093) (lf 46734412161093)) (lf 16040714415) (lf 8264898028930557345808)) (node (node (lf 121506572181645) (lf 9396019212) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551710733) (lf 765703199339659302) (lf 59928551710733) (lf 59928551710733)) (lf 1056891) (lf 981877083783626776))) (node (node (node (lf 13221568645) (lf 8265123215508996046876) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160329) (lf 1044950569250971730) (lf 128105521160329) (lf 128105521160329)) (node (lf 104576584825608357357895706) (lf 108863999754296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293511)) (node (node (lf 42334217805837) (lf 1116992771199516716) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669491) (lf 8707854069482969071624) (lf 135802102669491) (lf 135802102669491)) (lf 942187) (lf 3408255)) (node (node (lf 954848892909928580) (lf 9150512912042392404040) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 117661570236615) (lf 909808493958610964) (lf 117661570236615) (lf 117661570236615)) (lf 13724936103172250681428) (lf 6862972500923845558288)) (node (node (lf 1826971) (lf 1004410480049553444) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 882798990016774186) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3219847) (lf 837765192095219736))) (node (node (node (lf 11208417415) (lf 7600842277067709333544) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 1099008066416705644) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398294605) (lf 134153572876356) (lf 51133398294605) (lf 51133398294605)) (lf 3277139)) (node (node (lf 9731956871) (lf 138546787221548) (lf 9731956871) (lf 9731956871)) (node (lf 66524279021593) (lf 765688905688498188) (lf 66524279021593) (lf 66524279021593)) (lf 7047274535) (lf 756683904919994384)) (node (node (lf 84626873552489231146975240) (lf 1135024762163740748) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12101532530700077023240) (lf 7305676355290286866468) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 2039929) (lf 900799095412162576)) (node (node (lf 15100813457) (lf 1062972119015325738) (lf 15100813457) (lf 15100813457)) (node (lf 12396644407632368042000) (lf 1098971775352045610) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3490065) (lf 113254932774936))) (node (node (node (lf 110512261111943) (lf 8265042157312772997160) (lf 110512261111943) (lf 110512261111943)) (node (lf 130853629149326) (lf 90169080578056) (lf 130853629149326) (lf 130853629149326)) (lf 139103322218715) (lf 3514795)) (node (node (lf 82209907356971112272592904) (lf 900815588086579246) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1126002723126591642) (lf 1098955282677366796) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638012073) (lf 7379400270195359711248)) (node (node (lf 12550627475) (lf 882780300131205128) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233316286277107722) (lf 101166076067876) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8389615707) (lf 9298167898639304491024)) (node (node (lf 100617059377319) (lf 12348809272) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135158341) (lf 1044942872669356080) (lf 64327135158341) (lf 64327135158341)) (lf 3227941) (lf 9150341751067296202780)))) (node (node (node (node (lf 1089541) (lf 8265042150715703230492) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 13556768842) (lf 57727112224777) (lf 57727112224777)) (node (lf 12617996332616565440534) (lf 14764703792) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3522871)) (node (node (lf 13624254603) (lf 900815587817930796) (lf 13624254603) (lf 13624254603)) (node (lf 3825508373) (lf 8560117987306438590472) (lf 3825508373) (lf 3825508373)) (lf 1827023) (lf 3449251)) (node (node (lf 12013756563) (lf 1135007169977614390) (lf 12013756563) (lf 12013756563)) (node (lf 11953868503918561476612) (lf 882786895388868628) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1949932) (lf 819734300642869264)) (node (node (lf 270363) (lf 1062972117002059788) (lf 270363) (lf 270363)) (node (lf 59929625501773) (lf 91264834207782) (lf 59929625501773) (lf 59929625501773)) (lf 2056439) (lf 95660598984728))) (node (node (node (lf 11074183301) (lf 837761893560320040) (lf 11074183301) (lf 11074183301)) (node (lf 1044936279962468488) (lf 14764728412) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510733373595) (lf 120958627840056) (lf 121510733373595) (lf 121510733373595)) (lf 3457357)) (node (node (lf 86321394720901) (lf 1116994970222805036) (lf 86321394720901) (lf 86321394720901)) (node (lf 1107986675685277846) (lf 81373255860236) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1941737) (lf 2953076760)) (node (node (lf 116558702747780) (lf 9298276015816687157320) (lf 116558702747780) (lf 116558702747780)) (node (lf 117661570228358) (lf 120956211920916) (lf 117661570228358) (lf 117661570228358)) (lf 16980549845) (lf 8264925050528321617936)) (node (node (lf 999887088542466190) (lf 122606553006116) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 44535523155985) (lf 1062942977795948586) (lf 44535523155985) (lf 44535523155985)) (lf 3318163) (lf 1008901980485435416))) (node (node (node (lf 13745036271623) (lf 9297942731852075089960) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926672416805) (lf 630578719991365640) (lf 59926672416805) (lf 59926672416805)) (node (lf 53332555767885) (lf 127556637229126) (lf 53332555767885) (lf 53332555767885)) (lf 3359063)) (node (node (lf 13892706443) (lf 1117010363385823276) (lf 13892706443) (lf 13892706443)) (node (lf 136351858475176) (lf 93467883945996) (lf 136351858475176) (lf 136351858475176)) (lf 66527500755017) (lf 837748699420622864)) (node (node (lf 10330428900450345598984) (lf 1117015860944044108) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 127556839325892) (lf 801730896981262372) (lf 127556839325892) (lf 127556839325892)) (lf 13872496543863466164280) (lf 954842291477512208)) (node (node (lf 352291) (lf 14965932080) (lf 352291) (lf 352291)) (node (lf 102158438020455122562727954) (lf 11945787440) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3473689) (lf 136347495530520))) (node (node (node (lf 110512261177481) (lf 954855485617045544) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941189333009) (lf 91268592222216) (lf 26941189333009) (lf 26941189333009)) (lf 139103322218709) (lf 3309923)) (node (node (lf 88520417976457) (lf 927837185985052718) (lf 88520417976457) (lf 88520417976457)) (node (lf 2072733) (lf 9002839847275296391180) (lf 2072733) (lf 2072733)) (lf 1941613) (lf 8043483056850111528976)) (node (node (lf 10477894764999764770828) (lf 14966390792) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13826089098) (lf 8707745998485074772004) (lf 13826089098) (lf 13826089098)) (lf 16846119099) (lf 783712100156669976)) (node (node (lf 100067236438150) (lf 1004413780731969604) (lf 100067236438150) (lf 100067236438150)) (node (lf 51132995510293) (lf 13288128560) (lf 51132995510293) (lf 51132995510293)) (lf 3211559) (lf 900805692213264412)))) (node (node (node (node (lf 2483134469) (lf 981870486714155036) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 1062960569982378058) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108007568553951430) (lf 1098999263142838320) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178821)) (node (node (lf 13624369291) (lf 981880382318559276) (lf 13624369291) (lf 13624369291)) (node (lf 1387172460663029796) (lf 8560172030501967134728) (lf 1387172460663029796) (lf 1387172460663029796)) (lf 12987084341976450695200) (lf 3375485)) (node (node (lf 1677893651) (lf 981886979388571706) (lf 1677893651) (lf 1677893651)) (node (lf 56630151028807) (lf 9932505108) (lf 56630151028807) (lf 56630151028807)) (lf 7852679219) (lf 927820693310373904)) (node (node (lf 188431) (lf 909808494965243924) (lf 188431) (lf 188431)) (node (lf 51132458639373) (lf 101166210285606) (lf 51132458639373) (lf 51132458639373)) (lf 2023647) (lf 5100634136))) (node (node (node (lf 4764803079) (lf 954855485616783400) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 15838576735) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9224371956933029675162) (lf 891820483728162884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457359)) (node (node (lf 85771571798154) (lf 1008916274136809516) (lf 85771571798154) (lf 85771571798154)) (node (lf 3825655849) (lf 7231862344203410636812) (lf 3825655849) (lf 3825655849)) (lf 2007277) (lf 85766403620892)) (node (node (lf 5838659603) (lf 1117005965339246668) (lf 5838659603) (lf 5838659603)) (node (lf 40136939708425) (lf 6789149506826970382372) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495) (lf 819734302119346192)) (node (node (lf 6509830173) (lf 1044925280483532836) (lf 6509830173) (lf 6509830173)) (node (lf 53331750395977) (lf 8707691958588081111082) (lf 53331750395977) (lf 53331750395977)) (lf 3211529) (lf 100060658843672))) (node (node (node (lf 40133852274697) (lf 7896026211044618059816) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189349415) (lf 666607514862911496) (lf 26941189349415) (lf 26941189349415)) (node (lf 53332555702301) (lf 16375513168) (lf 53332555702301) (lf 53332555702301)) (lf 3391835)) (node (node (lf 7600842263877932630150) (lf 1135043453861691436) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11585104751532957909018) (lf 828739301008605196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 13282196222757367775272) (lf 981863889643962384)) (node (node (lf 1946378251) (lf 9150593980134220103758) (lf 1946378251) (lf 1946378251)) (node (lf 127556839309448) (lf 909817289648767012) (lf 127556839309448) (lf 127556839309448)) (lf 136905641238713) (lf 1134986279256686608)) (node (node (lf 11275640964) (lf 120952655151152) (lf 11275640964) (lf 11275640964)) (node (lf 981902380739747986) (lf 12348489776) (lf 981902380739747986) (lf 981902380739747986)) (lf 3391773) (lf 1135026961187029016))) (node (node (node (lf 900812293645844612) (lf 1134999473396219944) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1369121227708629008) (lf 8707628889501600137224) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 1008927827197329564) (lf 3228009)) (node (node (lf 87970662170760) (lf 1135002771931103278) (lf 87970662170760) (lf 87970662170760)) (node (lf 516143) (lf 9395896332) (lf 516143) (lf 516143)) (lf 1639370194860736556) (lf 756683905188560912)) (node (node (lf 10478164980977407000588) (lf 1099000913752653832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 51132727140427) (lf 11006509092) (lf 51132727140427) (lf 51132727140427)) (lf 14020102025499227619420) (lf 92361929850904)) (node (node (lf 22542605918217) (lf 1044942872669577284) (lf 22542605918217) (lf 22542605918217)) (node (lf 134705007206611) (lf 13556596784) (lf 134705007206611) (lf 134705007206611)) (lf 3162411) (lf 963856087935975452))))))
set_option maxRecDepth 524288 in
private def p18487 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x335a016c003005a00542618c3b099230b415a8c3d03ba2bcc1d080210bee038466d86210b5e077c30381f9044a2e7c5ef825904fa097412f82451779336e1828c9f062e2cac1f7811118693366279825309fd17de2648c2d0042130c61d83a102060c1401682b5187a17dc595810f0222308c61a851f07de0c5c30f86210b5a16bc325867d07aa10541ce8cd786720cf4669c335185d17de2648c2d098630ec1d08305005a0ad461e8c9f0c4216bc33e8cd519a617da66ac02d03bd33462d7867d073b17dc0ef41dd800600b400a84c9185a0c142618c3b056a30f44f88cc903ba2cac6688169032630dc1ce8c9f0c4216bc33e829503be308c0fc822502262e7c0db84cf01ea1374669c33900f5334601680c08bef07e411284dd099e2e7a0eeccc9031a043407a80b88007002400881dd000613246168021004a2bcc595818d01722edc0ef400383ba27c45b7801f15e6000c6688bbc800707745b78047173e08046618c3b03aa012461784cd00762f7c12f85f70005330e26184c116de009c61641dd93e2330c5de81dd15e6334612380450086002466483e185d606da0eeccc3177a0f840238b9f197a30b40ee8b6f098630ec0248c2f067a1334183803b00220e84189861f0b5a18ac19283a5098630ec1d081d5056a30f466784f106ee30c2667c3130c3e16b433984b50a3e14962928c228a030c4c2808ccd8c46332e347868499870f840238b9f197a30b40ee8b6f098630ec2798049185e0cf40ea83071982332c57983a1010e0c4c30f85ad0bfe330c11e4ccb808e2e7c0228043002200244f88cc9036e060c05c8bb700da2f7c10388389993062c663c0f7017133061268bde83bb011c5cf81d500220ad461e820103ba0a4c611828f05ca2ef41248bde997b075415a8c3d099213045b78c3b040207741288293197a2ef21f0c049185e00ec00883e1185a3304662c4c916dd330601d8049185e17ac2d685f5008e2e7c0ea84cd040207ac6608bbd1987097c5ef43e18be216dc31385eb0b5a18ac2668307056a30f419e8327062a10541f383ef07c230d2660c049185e13340238b9f0bd616b42fa803b03aa08040f5825d048932ee1468c22856b12fc61d82b5098e2dbc2628c2d004e32ec2638b6f097e30ec65fc25717bd32f612382e5184501f619c807c997731ac1088bde99730e1c1d08cb59862025c57942b58be216dc31384c716de13146168027060a32d415a8312996b131461684b919690ad61c98c32830f30dc2198c34807312ec61c89f1053a31ac59581f9042e080401c810f152a2e7c147828d008e0ad40f982e7002a03540db8187025932c65b7825b09ee007c61e81d3060a0c341d084cb19620a746118b2b021e0a3c16c82e5177a021c279823f0bfe16b430f8683062e14b42804cb1897a12e45b78293187932b62a6814b056d1496172828e80fb01f461880a1012e2ef457985250c03094c1278c3b09862dba292c07d186232c431185b10b86025c5798cb9010a32b4058407d99720c14042800f0c02187c31185ad0b6218cc339868500fa30e425e84b709722dbc61d8c3d03a6329c278850106da14941d284b506660c7c617407d9972180430f85ad0c660c14042800f067a30bc19983a506da13d42788bbd187602542618af316de01f412a8bde80fb13d45de809515e6188c2d885c3010a01f40584cb9804e2dbc25e8cb598660d1c61c4601860a02140078cb5187a12fc25c84c7187630e45b784f1067a329c6178333074a180265bc6330b5a1a0c27f4cb5860a0c5c1f38c9f07ea0fbc5958c37186a32d4617833b186532d600983e302e20f84007800b13e20ccc20e80d7036e062409a4cb1860a004c04b8af300420c5c1f38cb1185e0cf461c84b9187a0fd41f78c37196730d421983e299630f9c009800f06660dc461983e3068e30d461c83ef097230f203ec6270b6e17c431185b10d0a01f45b784c3187632be27884fe80fb0384007800b18d607e403e8a9501ca2f7a656c09715e630cc0748bde9957004c26284c9187a2dbc149828f184532a62608c3b09922dbc6538085061230cc652860189fe18041b64ca784a2096c5de809515e5329600783a5074e0ccc6174ca38042075c12781dc99430c1464f8b2b0026002c188831307ea008461b8af3031e04ba64fc02507f60c5a64ec54d0296108264dc1bf0342127c2f386ad0cc904162138433186a0c2c28e810507ad326609e854102ae156464bc5d90cde1a6264ac50b0a2d324e0d381a504e2167415c4c918a1a09c209bc573087d04c609b800d0261020e041825704aa296a041ca5304b229ca040c08300120202647c491095532361148c8b8562013c0fa4c89821a04b21c5c4f107161402643c0a106ed0436086810b036d000e1268002990b088c0ef4c7d98fa17d21d7c497075d18be331862e990706340614c818d3618ca63fc5ad0c5531f634d867a8c6f1a2c31b4c7b8d3617fa327c62d0c69000e001800109e608f22d9c5b30c9d31e6266832498ef16bc33e462d8b5e18b2300c6330d361a0a2fbc1eb0bee1a743004c758cd6173634585cc828f05140a480148287051c0a1801498e7145c25b851898e3014c0fa4c6f821e0a325dbc06b00e20052567cad9159e096c5db4ad984ae09541248ad898db2e245b18259158931ae0e981dc98d30efc1e083b30ec5) (ReplayFast.packedGroup 6 0x146188c3d18d617ac2d685f50ce607b466b82a30a3e17dc65d4187839e323a071c003152a01945b78217005a038c2608c3b197e31ac2f785b10d0a17ac2d68673000a30c427881d309aa0ad42b48c3d0472211427e85270a4620fc66b831909ae20e2071c003152a01945b78217056a30f461680e3053a0a4c5958c23021e0a3c1728bbd19462bcc097c031031a04b2071c003152a30b41a582b5005a00146188309187a17c42db862706260c541c4838507ce0fec0718af3186e2cac0298031031e077409740e380062a54616834b00ca2dbc10b802d000a30c418482b5187a30bc266813f0b5a038a09fc61f0cf60c5429584de81c7000c54a8c2f007e133426a835b185a0d2c03282b509962dbc10b81d30ad200b40028c31061230f4315867318f2140c11c886b10e621c41b28523096901960018a9500ca038a084c5750b4504160c980c081c7130c61d82b5187a000c54a84c9185a0d2c016800518620e1c2788309062618842d7867d0c4616c434284e10a5213ea016c01d003633146164005805a0ad461e8005060a0c2c6168c35098230ec1bc8433087230dc619857b072e16343654005805a000c54a82b5187a001461684c909822dbc61d837701c62bcc01a829d0182063459540e3874a085c12d8c6b0bda16bc3228c33069a0e6c0c34005805a00141bc4065843a2f7a01cc6570d5a1742002c005186e0ad461e8109005a000c54a834b061a13541bb8c3306be0e44491840f08260f4421d83d9023a249401c803b007e334a01cc4d5061a000c15a8c3d005a2a541a580390c3e16b4315835f074a18842d785bf18f230bc0328335027a014c034820b173d01960018a9513e227bc6178417066a0eb432b805100a616ec0db8b9f0ba206e4105815300d1001615a8c3d021200b40018a95069600e431085af0b7e187c2d6864b061a13544f689ef04fa109c2198105186a2cac28e83d707a6001409f810718660d7c032839507262bcc61d8031031e02ec26180e116de085c0334065888a248c23a847308da20544958927037e169c24f8c9b0cd2038c2dc80650baa054a13ec02d06f1061e07383ca82130fec1fa83ef165630dc61a81110a4900e618a83f507de061c1bc402d80062a5415a8c3d0026025c5798019007230b4182834b005a0e7418a84150a4a30da016c003152a025c579801901422ef430086270b6e17c40168c3b09862dbc03ec21718d500b631185b10b86000c54a809715e602845de8601010a00b201cc003152a025c579801901422ef43008085099213045b78c3b042e31ac2f785b10b8600b661980190736039c0584003856a30f400181090a3e308c03e8c2d099213045b78c3b194e09f4618809715e6007c01c85eb0b5a17fc016427d800601f461684c1187613245b78ca7056a30f4084851d186a12c42578085002632a418c83e31866109c1c08cb706dd01f615a8c3d021212c40018633186e0fd420a807d0622187c31385ad0b6e17fc2f8827d15e602545de84b30986330c1ea427d821212c415a8c3d0c6630dc1fa8003082a01f4188861f0b5a17fc256827d186212cc0508bbc8c670ad461e8109096212bc00180130c6630c405080970a4a2ef4579860118660e541a3827d062230ec3118ca18b621a1427f46339942000c2568af3012a2ef415a8c3d0212147461a84b1095e0214009807d073a187c31385ad0b6e17fc31985f106de109c1f184011656009425984c307ab0f545b744b3856a30f4084851f184612cc2578003010a004c61d8cc1195512b615a8c3d0212147c61184b3096212bc2568003010a004c1c4807d04fa0e7461d861f0b5a17fc6528bbd04a632ae11f82d9051d32960108cce882b0e7c1c28cb48213042461d8415098230b40018ca51862025c5798395186532960848c3b082a13046168ca186fa30ca292c3e707de32ca20ac1091876130461684c316de330c00182b5187a01f41ce86270b6e17c413e8af3012a2ef41eacbdf04220924635427d856a30f400184c1185a01f41ce86230b62170c2618b6f1986004c13e8c3107aa2ef4149852487ab189c2db85f10c3e16b42ff84c316de074c2608c2d010a003c651824f09ea07e4100823d173e09740f9427d810a004c00580a1177a093c059829d02ea04b4595410980060ad461e827d16de13246168cb900fa0e7431185b102121a1461880a1012e2ef466c8af2873b0c1418883e719410426278800304fa2dbc2648c2d19720c1404284d518660d1c1ce85ad0c6604241b6835719490e76001800b0cf60e72084c2b5187a13c4001827d16de13246168cb9068e0c140428013001e002c319864b06de0db421383a5066e04241f183e7062233443104109882a1324616830513e230d464e83ef07aa042465d427d89ee000c15a84d503a6076465384cb04fa0c242788ca906a230cc6178381099a13fc25a86830d3619ca654c4f119520e04619427d89aa13dc15a81d90996000c6538c3d1862025c579801f005a17fc2d685eb00720a4c611402d800630c40508bbd09e6135427b82b503b2132c65381d3010a08fc16c8caa80070ad461e8003005a09f45b74cd7861213c425a45f78a3a147c61a811b184509f614e82931656308c015810f0029077608185f10b6e189c2f585ad0c960c1415a8c3d021e04446118c350a3e0fbc1ea8315082a)) (q (ReplayFast.packedGroup 6 0x5046524cc9812a0912662c2450132025407e4751876a0f0c1df8750998709e40548aba998303240de83bd180e31d407849ed838a27b40794ca78a1e329a0a7c17b0336053a65fc5d90c2932f61498a928d0b1a140c04cbb805601ea65cc3a90c7f18fc3354cb788b2070c2bf4cb5821e0a22659c14b084515fe31386770afd165615386170b2932c606480c7120516062d38580995719dc1834ca981b209c2653c0dd04e132962a382a6993f0044096468b8d1605da5decbbd0c79172e2e5814e993b0b441814c9b829e1a2c0c04c8f8baa0682365c3d90c05048609086ca990b31dc3104c798056176c00a4c578bb601e2626c6770c4d30f60d680fe87ab0cac1d8416b816e0f520b4c16902d6005261dc1e1046d30de09d8156986b128c2f881588d0f17143434c3187122fc2616c363184714241d442618a12098260acc770bd9301e23085a7060d2fee28680d10a322fec07f4ad584aa2b52318c6310cd52fee1158c90977b196420d4b3580be03ca595c1c500be2bce25185f102ad2ba6123826a8b9717542e54aab82fa0e5c333849c93df17cc31449ed98ea128a492c3a50b8d248e27785188d9705740bd4485888611041ec84848d63151c0a0841a8d5f2b0c56a824915c915d62ba86a88d5b011c0f946ab8b4e117427c85818b020c1a351c13d02ad1a862858c728d3b06b407d469b81a2179234bc58f060d1a565f6839515d11a3e04b80c08d1b0e4c570468b872e174a344c2bd0605072e0e584a884c7142413144fb8b6213ea342c5cd0bc119f62d98624885b15bc216467b87122dd2319c66d0c6519e631385818b0219de33686668ceb082c5b244d789ae179a339c13d02a519c60e483028bb7010c02281b6800f001c2ed466f8a160ec2331c00f00f1144e28585128c83153419484228c3b032407945018a161462257c11b051d11e623c81f289430c142804179837e05e224fc5a9093d10ee1d0843a882b0bfc25743d3860a105211ec4f504790ad624582b4864300a4664426185fe098211fc1d7047d0c1e24484a085530c1c19041ed85fa0aa20eac1d503d907ae0ea81ea84c70bfc131436d86120db2152c2fd05490b7617d82dc84cb0bfc1324313860a0c4a188c30506210c5e182831686470c1c1914325860e0c92185c30b07a50ea624783a88c2f187430b45e38cde178a30dc66f0c81173e33785ce8bb319bc2ec41678c36059a305c61b0c1517ce30d85f28b8b186c2e240078cc6001a324c6630c9118fe345863e8c631a2c31846558d2e1952307c6970c1d196634b86588cdb1a8c350465f8d46197a329c6a30ca51836351860c8bd31ab42f445b58d5a16d232ec6ad0cb9195e35686568c731ab431c46198d5a1862308c6ad0c211986344868c8cb71a2433046478d1e191a304c68f0c11191634e86448c0f1a7430345ab8d3616aa325c69b0c95165635885948c671abc2ca45e98d56165225ac6750969179e33c84b48bb719dc25a41a18bd206822dac5e70341059e2ed8166800f16d400345ab8b56001a315c6ad0c320a5416f42e385f60b8a16fc2fb05bd0b8617d82e08863122c218442d891610b220cc48d0831106e246841a8757123c1d5436b86120daa1b7c30906dd0da6184836887af0c2c1eb46278912127a24dc48909351276244849c826f124c09b443989ea10e2309c305193d07760e581dc81c70c1c0714605806e321221ec49308790ec624b83b0884b12542124423892a108a210c4950841107e24a841e8887124c221443f892610fa220c4930881129624884a4895312442544603892a3272300c50d0a3117fe07f804b03e517de0e683028beb054c2f8c6690bab1a5c2ea45eb822204d22f2c50d04dd177e337865a8b871a5c30945bf809606da2ddc50d0a2916e6023805306b516de029833681b3036406a8014862b0c1418a45b18b620fcc1f78b2c8b632cd41fd8c4c8b5f034464845ad8ce205ec2bac61d0bc9128e24484a28a4b19a4291c6970d2913f6023802b00f113ee5f98b2307e2305226bc61b0c05132e08883e28967124c24a83dc89632fec60383a7182112be0638262895b1694294857e89571d3c40a80a91171129e1a5833f18ad11e611182b703ed11d62cb85668877008418b443983ae023c11f442f8cc6189a019c03303bd109e1828393062508f6047823c83a312440e884aa882f046c1f242a785fa0a9a032c0650c41105600e831286eb025c1ba43d5892a051c00a8169036d0e96356860482f312242508179073b199c1cbc6a30bbd0de60e680d101fd030e5b08b9703fe2a2205fc0bf0016030a193c09706ed0c6616983028203073408042b582c610ba151c09706f109f654d8aab0742295a12ec66f0cd907762488479094d074e24985770b4506e60e88302827f046c146412f81a2073407c40e389a6010419340658d3a16fa016c50d0a2d0016018812c8007000c61c84bb185a12f425c84b7187632c45798b6f187a0a741498b2b1846043c0974003856a30f40018a95005a0014618830900ca2dbc0e9821701c62e7c267803d037230b41a5813f0b5a17d40f682a3053a0a4c5958c6f184506e62608c3b0372130461d8003152a038c5cf803d099e01945b7821703a600b41288ca7177a32f412285eb04ba16b42fa81ea8373000c54a80e3173e00f4267806516de085c0e982b5005a) (ReplayFast.packedGroup 6 0x3ac573467394b203a454644a7929619cc25383450d0519ce4a5867315360d0454f494b92ca129c4a5868292cb19cc54c494b894e0d3461f46838d063122416c33d068e2de2415c82b067a0cec631482b98b20d1c62a482990520a4414e8c2690532ccc1498b248fc71f8c615829d16511f8e149829116751a0e1a68343188519ce3398aa9067a2a82339c34706762a92330c49701a606da302c45b166d17160e081c30ed9167e0fb82348aa3130c28d452f812a091a28fc5990b1913fe0b1817c89fb06fc0bd417d837e05f2259c5a919a511fe511837b13a111f66908a1888a31254249845f089a252a1f6c491092a124c40e882b089220b20f5c4c509aa07ac23e43e5892a124c1f241eb93fa07ac228843d004a0c543108c7707d90fce291855487db0f7c26e84c7137a08444ee41eb83d60f9c4d741eb83d60fc44fe41eb87ce131426484b303d627141f989b883d711441f384b3098a0fb4260847f1a4228644c88a2714820e9c0f584fc87db0fb452583f314590fb61fc83ed146913f612d84fe88fb26a403289910062063423e4481892a125c68f43e987d20e1468a447d86da030221ec33d13f910ee4c2837b13110a3614682ee8417130c105440b9a52276a203c1a90605100e510842914650ffe1ff84b287bf133c266845086db004c096435b84b6093c4e740659a420192105c5a10a2901961058a4100ca26a424884930322162c2414325874e0c9217ac5611199082e2d084f70a2907ae3418c8106d904ce1a583d2807b133c01e820b03d503ee0c884910926102c24040b38922124c203847c80cb26a40598a3900ca286407d83df0b3e15841c68493145610a44a940fb947202cc0328a19071a0f7c51e8495092604cc5228551145610a417a835b01f6252c20184a281f7124c24b893b074e03ec506440389260d6c15e86690baa19cc3e9435b83861f4a07dc0a3036a06a4249840312ee289c07d80e70eb10bd6248849312a104ce522855313e102c61de80c913d901964fe859f0166158451c8a3d00420e7c21d87e30c3e18a463f85c5148a0bd42a989f1016204cc4bb820b007a349403280e7144d04ce015835b137a0a4c4f48d29021e103c099435b805608b40ef40b1943202240108a3d092a125c4e385b7087a0d6c11384fd01c202c44ee82550c0a26f221ec451138e286421e89771a1e0e9c5134451892a125c4e385b7141910f60158227008e01fa21dc3f514890bd652280210922124c1fa87e30c4a198421d840f12ca259c225844d0a5e25a4414851f0a3a0bd41c589e6887712542498d2286df0a4c4f440b38166131451c836f0b3610ec21e89ae880b12442498451080926be2598a2a887b0fa421e443b871a12cc2cd8491092627e4214843d12a211644aa858714062324263825b135d0dbe2598a15143627dc1cf83e906de2884248849312862514225858712910dbe2598a15143627dc1f4839f06de231a206c9b704aa275a202c45b12a102ce05989a88717043c14740b3880a10341f384bf148227f451c83050876188c66586290b8a187c64083a1004202cc50c436f84b6131c4da40b3811213c41c5836f0166096c26389b881670224059447d8b1211f2192c04109a60c92697c5250ab134b609e81c30b4e17d43134d2b859e326223fc4910926064c23f4403892a125c024835106610f7e20183de88f3003c23c437b8926125c050837a890316242404d29892a124c20b4d27889a1f4a3f1c39f062d1f863f185290fc109860658260929f1254249894b0896253a692c339092a125c51e8977068a0cbc5064d2382220f921efc495092604441ef4d218926125c1b94d1f80920cc268ec5a70b05346e22e85550a4a189a68cc48908b2149c24f85250aa9321664284dc9a2f087426e469d83461a722cac5430b290e2e044838d071510f61e88445087a10a41c689429a2b10a44a14d1381120e3c0584d1182da110a27fc4f109fd0db604484f106d9343e2668345007e0c92686c2ab03e9342e266834509bd0db61c7836c99bb153466e4135806204d4684c0130181341e21984ca9a0b004c05e4d0384b631aa1c5c42906dd02ce05984550715340626684dc8c9f193c1b64067831a0302032c01d062a0194033443989ea135c21c4cff992e054a034c03f00d113fe1c084fe8ea713d41b647518ea231a449683b70ea533f602981f699f713ac2b040bb801e02ea650cca10bdd0aa626682a899f310cc1514cf780920cd267ac087016533ce009813299e3044409942fb85f615c42f449ef93de31aa254c1cf095133be292855a9847032c6114ced8a8204f420d4cb9838a032465c84a2887f05cc2bb843e8aff169c2bf415f819a033c00a40a7814e057c0be4ceb838a0f142514ce9839a339e16a830299cb04f42a0841899c7084c5b246778cee160a54bc44b12a529ae5358a9716e2083c5f04a97843a085c5ac4a6b95062a5c1088a6a99c3051c2114119858e046266fc2c70276150c0f648d999be2364226880699bf112c230880098db31b466f825b04ae2b9a66fcc1b04aa2c1a66ec14b0849336e2b7858099af070c0ab4cd38a82155208cc13b199d045608c8115036d33462b886aa999f16a4579c1c315e530de16881b88ecb30dc3b683b50ec930de1e183b712bd0f5606d850b07a9143e02f8c3681bb143c06e83b0994b))) (q (q (ReplayFast.packedGroup 6 0x11c40bf4a618efe1bfc41e883907762e8c0408aa684fb143433b80810a1602fc5a38d391a66048c585871f0e3a1c6c1d98ba314c200dc53684bb0a2209f2585c50d04ee017444c889707822c2a5a3c0bf0102142c3bf88390dfe20f441d87e517460eec585c0ab14ad13f609189d108c219a433385d5072e05440cd84fc8cef139433b851a90ab169c0e1827700ba226c44c8895019211742b883070b02199433586390b9a2de2391c71d08be048c2bc89d11a5a199433387230c720e5c61189d709fa0d84392815b09091a1634280ee8cef34d428684e5098234fc28184c3097e13dc285859d0cee215413c82730ac21ce242ac50d10aa09d4550871090ab2a8442a470d824602bc1ce46778cee09e40ed82730e7614a45c68207168d19de38985290cee0bc41218b0b1a7a1c0438587090e1e1c140e5823b06e62f1c3864d3d84ea214c427884d094a0edc0568d3783262c0a585c4991a6e1b3c38587090e0a2c2c1da8cd09a6f09d40e289691092334442646778a5202fc33b8d3703a21c3a69bc2750fce213c42680a9076e2c0a389c85704ea1c4a33bc5a90a5219dc4b486cf1a3a1b9a4b4c499078625a233bc67716061b9c05687ea9a6b143427284c11a7e140c26184bf09ee142c2ce8d3705e2090c69a8d431a6214a46318d3d1a8a1c7c1da871c9a8b09dc1de889a9a871bfc4238833107a20ec29483b71a832f3c12f8ba89a7f1ab453883589a6f1434285859d1a6a34dc6988d330a5234e468e8d3d83a234ee3938277114134760dd85a508c231366268d1c9a731b4413b87969a6f02fc37f8847107a20ec3f28529076e02ac5814d358ac221143948277114534ce37482770fe1318e6318211170934c63958277114934be2d485290ced34a6222817e8833050420c467788c219dc4e846338c6615f254ec1231539349602e811896db04ec6918cd69443141417882f70e961dbc2b882fb0a5228825b4c1c30946199c1cb81231656286c0cd80e502ed2c3e16985629617070c0e0870e8fc71f8c5878b6d171920a64148b8516160a545b44d238a5216942e985d90cda1a645a5c57d0b261552569c23b050614a45dd4abd96962af41248ad2969709541258b4a9a3f06ec68f4d2198aa06da68fc12302a52db614a829d16d9346629488dc9a2b167416a8562978b14a42be4bbd977a0eaa416c82d170100e601c8156828b05141f14b7582b20d842228440955320b41248bc5067a2f02416c82d16e9106e09e841a82f3066c0bc4a6d955208741088a6c9a1f04ec4b24aa99702083c5544d0382761a2e091868a88370c742a0841a961f1f8c587468b83761a2c0a94ccb99961742574cae9036d323e647815299df045c0db45ef98d617bc304827e99c7314c19f8c46992f16a40ab8c970aa92de65bc80ee99b7052c15c4cd382460e720cbc027032d2f1e1b18bc698eb07142518c7501dd332e30881ec9973045c62a4bbf8c0e17b463541998a6a15820cbc9ef138905fe62c844082b305fc0cb818082ab05640cc815496f733bc251414f837a11844e8839d0cd2199c07285d5072e053a5bbc19b02f52bd622e883a958f02ac41d4a218d3e15f21cec46113a2086e1ce81808407086c1018b448e8b1d1416682c30da91d163a282c10dc511e62ce826714420b9423c824484b3096457a824b177d096612c824d15a52ae655c8ac688db11b42524b4d969a2dda5a7cb4f049a2dea05cc093017132de25782ba9967320c6364c8580522cda641c22d19a92d361268b4c98fb3324636417382e60bba538c05303e52996532820714e130ae6158a6e96ab2e241268b52958f2d541258ac697072e0c64182590a5e2b0a01ec4cf007a31f426e4a739992299e539824d14cd2ae612c824d1571320e5c1824d16a12a8e2cc8aa298d314ac0938b3895d306b4574826a98b305cc0b682f898ab0b9c1474c498386150c09d85a9094619a4621c5d50b86148c4b28153052a1552620c59d0acd30fe2d285290aa92e1e005800f00fd2d0e5c38207168501160238045057530d62d48c2d8386128a05dc009017530ae1028b428173060c05c4c27870e0f4a603c031190518be09d8af28bf3002459b40e38bf218bc0714ba380be018c37f4b79871e0ea259dc05306652cde0498183018118c631884a295d30bac04e8ae8953f16a454f4b33832204c2595c5f509452ca6179828e964b0bdc05f4aa5836203e2551c4770b192a862ce8560953f34bc2514a9d824e1ff21a9c3531481149629284a2953703440e380fe826b063c09a4a99805202f2525c13d15e529060248332946732141894037806e077a516c6910aa92886133824288730c2421c4a1b838630d250ac5a51a31280e2258cda93f30ef465c49f78b4e32da287c1c10a1d27b61e28b2a89ff113427f49db803e340a4ebc0cb1859127e244849e80fb006c03e440588ca10124e8c1bf180d08f60eb823c939f034c33749c5804e0c4a4dbcbcb04be2e9a4d7c1a3035a03f24c4c4cd099e2e8a4c2ca6b041a086c538496990ea0ef443d49678a9a32ca4b2c543054d08c611884bd046d072e23881ca92970254048826e8c7f0c1c31f83aa8eab018c1628cd686871d541a4834318811d56551833b15391a0e2ce84950292108c02681b68ce731a4339875b077624f2339c3c507721d5210fc219043e338a073c67301ce) (ReplayFast.packedGroup 6 0x29e17882f70f5e33443dd4069838a0324056845f0c7e0c1c333866b072e1734053806901dd02ae003827502ee02ac09481d10a1a053c48441298156001c13a817709ce143409482f105ee072418182d10516118c0c0c2cd11f6239447581810276259430b890b09f215c435485a5178904a6055800704ea05dc2868129015a02a4405412989ce14342e481288303239414188ea825304a40e8880c8253048c094815d03a2242a0aec5a50a520392094c1d111f5039627c846902b215d42c140ab8382001c13a8177015604a4072815c8253143417882f7039204a467388fd19a223b2072c1c104ea139c285850d024603940548cd302520e8c47e8cb108be1a12072c1230382139c28680e519a604a41d188fd08be086a0aec50d029e203a094c50d029e2432055c1c1000e09d40bb850d024202ac0e080590cd6173413a82cd04f6333c405819f015a03ba090c50d05e20bdc0e48303057a0b4462488e111d2334447140ab80aa001c0bb80bf03820164333866d04ea139c28682cd189209ec405880900b60b444088303047208c428181a508f2096202dc5a909f214a422e858280b316a4251405781561fda003c27902ee139c285800701d603a428d84bf1a2a015c02d812900b21e841db879e80b3139c28d85030982130c25f82ff0a16048402c412987760f0446241218a16141405f82f10392064c18184a505a2057202dc05700b60edc4694059859a01640e88d1880b307e452e8ac915f62bdc1138197159a0df412f8afd190e2b6a02bc3bd07862312003c1770a16141402b87a1091e001c17882f703921e6c3d5830319ce0af416887a90f32150c2d2852905f628b2003c50b00ae1e8435c86b7030209e4063817709ce14143ba827d0f4e30dc0dc8799057a0b543d485430f3e001c2e487aa800f1694294855508d202ac0de848f018e0bfc34c86910bc6173c30d85e90242029c0ac80ef075615ac2b6812900b20c7c003427d8b3a172c13e87a88b971dd43d085050b5233ac332863907561e7c05f80ab0b7b31d41a28b0082bb0b340ae45ad82c20d9e2d6849c830309e40bb8057030207443d34181829e1ea43cf81c50b5206043ba82f105ee1e6c3d5857108ba32ac2564181829e1ea42d481c50f3e142c3d086b90d6e031c0fc85050156117c183863f0cca199c3358639072e173461180ef06ce01a601f8181024204a42d585bd00d1015e13c82ff02ee139c0e0805705e20bdc0e4830319ce0af4168808d05e20a2c2e5846311b5172e0e48303057a0bdc178850b0a0a16540aec15d11b91656178828b08c7146c25284bf09860644414415d8b4a234445a88ad091e15c4141813b0b29023604688b711be233445785710506169c22e813b060e19a433285c30c320a9412f82dc811b312445888ab114e14a422e85710afd015e0bb8279017e015c0a78805011a0744401414f89ce167413e408d859a31243f982d10005015e0a784e70b3a015c0e8827d11b5016e46588cd05aa06e202bc1230382031c273850b059a118c2f080ab03a2234446e815d115a04ec02b85cb01dd015e0e080c700b6015c046415d8b3a0b441818ab505e606941c582b6811b1b1c36482cd0246141409d808d0ba2054a046c5430276123c16682ff0c2218e42da8cdf054e308c1d5808d02ba134c1428365000d178646785c98a06146a231c123038216942948463015611a40c085e30d4e160c27b851a88c70744465414f89ce048c0a7827b08c60e8c46680ab08be070410dc21b093911c62fa849c88c7167446f827d85aa159a13dc2cd0b522da20a7c1230b3a09f40a782bd059a159c466427982ee07e413d86070bda142c286889b09ce22641db82790a350e8e2988d1482f3048c16685a902f22caa13ec1c1024602ac1ce427989ce07e428684bf098613042818d15114a228c2948b85189607760138c6a82ef077433b80810a1614340bb827903b609cc36987310e6a018c39983b304fa0bc417b82430e7613e444f8a6714fe00cc1258a5a84fb1ccc37580bf024602bc529803714a105de0ee86770102142c28681770e021c2c383827d05e20bdc12187050e2608ec38483b309f229f45e884b709822f2c1a58bc0861f052c15d427d8a1a19dc0ee81770e02142c38580cb0e0e1b3c04085050dce048c0dd80bf0e120ecc057827d0e2605fc52b427d8e02140c17982430e0a2b6411d8ab9006e2ac20bfc0af076611a427c81810bba178431c863707560cfc1d141778a1a142c2cc850504ea1e04425884f0382017c1dd80c902ee1f9c17882f7039221243898303057a09f4429884d015a03bc2e3863907520d841b1817f10a109f62b8805f0382169c5798ceb0336199433586190b9a0b8412580ee82ef03240e085990a0a02a409180ef0b8e172431c8397075206040bb8361088a056c0b1844110a1077633b80810a1614342cc827d05e20bdc0e48303057a298469c8d3108e21c7c38a871d0e361c641d98ba30c5634ec42a863d0caa07743908127061e14b423183fc90ab275c6118b0b0e4918ae2b881c30b4e117450d84a315e615fc332819b0c5511c6285850d0a0a09dc02e81c11136226444b83c110aa34ec44e8471113f12dc2618a6c913b055409381dd113911c606485d10bae18e42e683a901de0d8c1c6838f113e11c45574a618a162982585c36102ff)) (q (ReplayFast.packedGroup 6 0x9941d482db09a2151421c41e9800e13940bf84c1040a07a20bec7a107661e7a0aec21b02ba23441d988ca82bb0efc10e414f897e20ac0a7415983a20574273824d0a16146c25f84c3098205f410d8159148214a412cc82b18a20d04622421b917e22ec1da88b882fb0574273851b000e0384294817c82ef05dc10d424d800e13940bf84c102ba081603b835e82bb07440ae41e989ca001c0bf84bf02ba03840f4859d0ac2236a0f4c4bf09ca142c2ce81e9040a0ed42b088d2840b143427284c11a7e130c25f8339049a2e045d381fb040909360bb827f09c2182433f42058b3a158442241e98b3a0bd20bfc4e50a3505760ae800701c2142c28685f7039a0af428d8199097212ec27284bd04b20934294817f03d2081212cc7a10f4e1e741dc8529040909360ae851b097a139425d84b90a1a001c0e6819901c2142c2948205119622e410ec3b9118908166258b851752009c0fd85ee82ff169422e81c30afe164c68d415d898612dc25f80070a1614342fb81cd057a05740bf8199040a1dfc3d087a70f3a0ed426d821b970207ec5d34205800e057428584bf096e130c2fb82bd02fe038429484f70a1605f40de81e991a20ecc45f41bd8b4a065a0ccc6ad0bfd05fe2d2883b118a232c45c879f09b60ee40318b8114360a74631415d800e17dc26084c3096e12fc27b850b0a1a34fc0ae817f0efe1e843d383b50a52318a0bfc4f7097e12dc26184c1000e17dc2868d3f02ba0af42d2835f00aa14a40cb817f1085065e22e81c3189905fe29485a51a460554091880305e222d42b8857d0d4a148c2ad8211171505f626184b7097e318c0a78b8504fe009c5df41778422081c5a0415d857a153c2ce883b11961e7c05581c3118e056c16b85291a4634740aa81570ff2047409c82f1057612bc208415b843a08141078b44810729cc0414159894e2cec11a414f897e13046254129954212fc28d41218a6e2a8a055c1c3142a149c2c989f6814f16740cc405b8386169c25186690caa049c22c852d14360cfc1fe400782ee139c003805b0a3613dc25f8503029e074428580a70eca1d72053c50b014e143405582f10392090c18182bd05a20a2c09481210b4a14a40ac87630e82150c36d81c31a35056624783b50e86150c51041298e661d7c3a48ad30e7d03be11d8283177502ae05580ef0242169429480690db60ed437041218ece0ed43b740ef8df20ed437940ab8eb61b64378875f0a523472053c71f0e3a0ed4393405b824205dc0a780ab000e016c0e880a681cb02bc0dd846902fe326a053c75d0dc617143b680a705e20bdc3a68cd10ee1029e3b686e30b8a1d7437d80af0246117c66981590ee217741cb82f30c32199c3a68307047605842c782e080b704840bb814f0156001c273850d00b630dc3a280e50b2a1b542a186d9017e1b3405780a70dca0bcc12186d7051604a2072c17700b630dc273859502ee053c003805b186e1d1409080ab0a1614342cc80bf01ca140c179824315b22ae42638aa3026231a437a8757015e048c55b40e581ca1d7c3b386fd0e8e06ec05781230276340c0a9815b02c617442e9876b0c720e5c5ba8c2281cb169429480e50276150c07784f900d21bcc2aa86990d26186c3368c2313ae160c1b08d290ded03be37881bb024633fc2aa40e58dda1cfc034c0af0246039202dc12101560bfc00381770a16166428280690db61b64370848f0b52057436682f105ee072436b86e50606016c2b882d10d3e03bc2f4415d8b5206fc057845f060e19943338639072e19b461189d702b205f402d83610dbe04ac0ad86e5088211cc36e40698242001c0bb850b00d20bc417b81c906060b440ae87630eb61d0c3b7848f0a86169427c8a2082bb0b340e18c490e7e1cf4668874680d30b3409080ab000e05dc286859d017e01a41688303034a0adc0ae817985ca090a0aecabd09860962034c0bf0a1a01a43ad86f90e8602bc091815d0ede0bcc121828b0e9604a611d828315a101a616681c318921bb4034873e824305dc0a780ab000e07e413f860b0e521c74285871f0d661ad436882cd024230dc38b813b0a8604a42e8869102f20bdc61f872a82f31b441668d1f0dd104a609d82cd0c2218e466f8965184607a414283650bcd0486166871d0b32167439381c31892016438b866505a218e418189d71846068c0d281c90e4a0d8415b86e9088612bc39182f30e5503be2a186d48157001c28687330a161cd424786d30e2a05dc28280ab186e06e439682d505fa1ce42a180ef05e20bdc39781290e7503be0bb84e7000e143439987150da602ac61b80ef03720b5439c872d02760af4375812302ba1cec34582f302c21cba077c50d0e2a02bc2ca86ea8157143439b80ab029e1ce2055c1c30a1a1ccc09086eb00d302bc22f8178800f001c13a80690a1a142c0e880ab11f60edc48040ab877a0f0c47b4069800e09d40bb850d015601a40a787b880d3001c13a850b0a1a02ac3da848f0f6605dc27381f90a0a01a43db8c3703721eb415e82fd0a8603bc17882f70f5e1eec094c5710b4a14a427c863281df09d43d685430f6602b43bb80bf01de029c3dd40ef8f5a140c17982430f5e0a2c1418af1049a2b42053c5a50a5211a427c858307e61a92034c50b0a1a1ed406487b3015a1aec35e8505038a16a40538777017e117c03485bd0c7d) (q (ReplayFast.packedGroup 6 0x1dc067406984e6066444388930a5601a20a7c87f04e6233a046c2bd118624d449b827310e60b446248914810707440a784bd09ce144427284bb00b6142c28681e904b20bcc0ae808d0486076c5a6821d00c60cec0418a41169d087647988f1076a23ba0f4c50d00b6053c28884bd043a0bcc13e81e8843b14340a784bd0a22016c10e415982b22d5212cc90511ea0ee4485421d914a317412b8b7e829f016c00381d10a16143428d8503120a23fc2fb82bd12160ed40a78ce905a20872126c13b0ea90876485890d189223a20f4c8a1113222940e182f705e61fc444a845f024616b20a7c51b0a06143410288568283070c09d847080b7074402d4129828207a2046c84f109a0ecc4254069970a350412a8cc91605016e02d84e30251016e00385f700d215e4285850d011a139c168851b0986033c03b8a4100b61f6c3f087d50f920ecc0a7405b800e023428684e70a3617dc16884c3019e01dc034850b00b6071e0e383b5077e1f1a0e3c7c507721f3a02dc007011a1434273851b0bee0b4426180cf00ee0af4034827b08ba142c520821d044e130427b805b038e1f2c132814f04aa0a7412681bf050a1df2126c581073a15c43be82f10f85071e28d84c3097e13dc2948d2f029e2e1463081c70ef10876285850d0f6a1ee43d883b90a52053a046c06900b61434046879104e61eda046c06900b6142c286808d0972139428884bd049a09cc3c98789043a1e12126c7b50f721ec410ec3b90a5209e2046c06900b6142c28d84f7097e130c04682730f261e243c383b508ba14a46978b8518c21dcc0e3c2551a6d0236285850d0f021ecc04687b4819f04042cf80cf0303002400781c7018103be2b882dc80d3167403480e589c6146c055c4bf0ac102361da820480d3016c00380ab030209cc2fb82bd039a142c286808d09ce0b4428d84bf0986130406780771482089c10e80e500d224cc1d9895e80d31694294806904b2205c48882f104860a2c077891c81cb146c10e84c10986142c2868505049a24cc4af8919029e20b4065813b053a0394418828585e2090c13fcaa9136d093628d84bf0a1a169429480691752053c40b825f05e2090c5e7421d898212fc4ab89270a5209640a7408d8bee143444782d70b4a14a404684bf098221ec03487ed05e2090c433823b179e2f0c1ca839115b6064c5ea408d8a16220428681cd033217dc15e859d02fe146c43784d50ab61a6434985df0c1a106c444814b011a0aec2128281095e0a8417881230fd90606286850b1202123c48485a50bee0af40e685050b3a14a447d84f900d2060440682d105e2066442988eb03b615c42be86a50d3e183c17d829f0a820a0418789068157001c02d824d04e6087405542658a36130c260882c843b13e40e685f70a1614340de826509ce0b4428d84c3019e015403b8a41043a0ed41df892e84cb13e40de81c311060ed4355857110d20bc438687ee8157001c2fb82bd039a016c285850d0156139c168851b09ee12fc26184c1019e015403b8a41043a09941dc82590a5224fa132c92916da243a10ec51b0982130c2d385f7057a08740a7882d053a286a067c0ff019e167a055c2730a161434055826510d60ee443a426582fe13dc25f887d0a5234743f582f10486219411d8bd2815709cc2fb82bd04ca02ac25c8511097a09e4294887c84f3319412b8b848157070c28585990a3613dc435887d015614a443b814f04f20cba132c1c30b4e05fc27b887d00b219a433385230cda0992126c05b0a16143412684f9038606f448183b50d5615c447682f10e1a203a0dec529037909f61218b830492095c5e6424d800e17dc15e805b0a16143413e827f05a223bc47b83b9049909fe286800700b617dc15e827d0386169c28588ef11fa23dc42685290772136c5bd427d89ca05fc47e84bf09861304294835f00ee21340ed8b8a84f7169c24485050f7e1f5c2a185290aaa1a64348825d05f627443e082f10ef506062bc89090302169429482f100d2203213cc5a70946199c33686650c7219a429185791406099449f8953184631641ec8361088509962948b4a849b070c2d3826509f21aac0cb85930386169c25186690b8614a412688e684cb23f462488e2843b070c10e84f90d56164c2d381970386169c25186690b8614a4489824d82760a9c14a8b2a843b24a4624890e83d30c742a38bbc82b3092412b8bd0811b16842ce8a7106660aec008804d1a41016e0e8800702b207a4285805b02ba0232102c51b098614340bb86ad113d016e0f48159000e142c28681cd0332016c3bf87a10f521e9c3ce84e30772146c261817680b7143400381cd033217dc15e81e902b2142c282821d09c6146c261815d040a05dc02d421d857a142c28685050b3a211445188d311b6230403180cb0b4e070c1dc84a315e6199409c813b027a18e445788d707560aec18d8cdd09fa12bc1788804811b15e428685f719d20b4415e88a30f52236c45785a7038604ec0468b2b05e2048c40240f994820cbc1998009009a03e4341421b842207ec53c40f9966e03e2053c5a715e5016e2828833107a086c06580a700b5086e57a884280b7210c41f85a70386016c31f4205857a1e7445f88970d8a22ec46088b9107212242d381c308ba0bfc06582d3060e18fc45486690cca04ec0f185c3074a18e42da81ed054a) (ReplayFast.packedGroup 6 0xe441c9837d06a60eb421bc3150cfa0c2a1d6c371096e264c5238a1d19f228ba1b8ca49132a287c67c8a308617122c246851d06150d4e0138189062f12dc25e89c0839f123c24483c909660c420c4c0270aa226fa028c05113f60d1c51d409f80520a8c1d68097086e331c0db405193f612f425b8339090e0d2419d85550ab225d450589bb06a6012401385571452014404f83170c260f9c1fa89a7099628dc0158111086a005406b81b7031217aa04fc0510092122c24384890c3e32041b48a17075a0a744d3802b0222005404f8371036e25440e7807a8aaf122c24683ef0a3a155c18b446b8af611aa2acc4b7147d155e33e830a8aab0e4c51f4369891e122c27883688553123c24682a8811302241b544fd891e12244e2823f89660f220b2c48f091213f2045cc7b011608fc0b285aa847b075c11e436586ca1d4449383bd124111be23784a48a9b152c2d145458a7616740f681e104e114e60e0805d1a55149e0038c7288c700346824057815a015a0a2c14508c50bb617682468a4b2524294894689fb271426bc4b3078d13463a7886b00ba1f12259c6470c45098e0658262895f27c40db44a18a12078c20a44698a9a128219ac5490ac10856275856684130ca406e4051883a014419a41fd88d207f410a8209167908360fd820d174110962128bea87ef0fdc5f68c1f07f62c82234cbe108d22d62256c59909ce1452250c14b12ce180c5388cb683d707ac51e447b95d6093c5da447997de2bac1c48c0288e70b1c68744718a9a336a0fecb9b03fa2d92234c201172105460e1815080ff0034008807e88370e441bf8be682ef05dc20d446396c630641008b9888a7114c22f896287f32b0c1be8ac0873f2bac1008aca87330e641cf8be887ef0fdc59183f5162d0fde1fc83f717e5106e5b08c0d04022e5a1f4c3e908c508f627a84d70479056e0ad841a87d30fa45a982531589118e5e88b07049e2e22221c06302ad086e047875282b7056c10d8a648883009c25044399766094460d4425983a0fec58f441b884a2a3c20d8a68884b109433a8b3c884b085c0ff8b9a88472a3c10a8a68883f0034684441b842e080453a43f3951a2e640ff8b6287770eec60441bf837e2aaa049c093151230341a58be88127024c1a3834d1509024e547834917dd013604981a301fe198402643e984a22b3a1ddca8d06922faa19ec33d07762fbc19d8bf8867b2fa45fa833d18190f86226894287832bac2a98aee877f305c5f58bff07d2304a1ddc341068e2f921d5cbdf1832154c60e4125824a181216fc5290b52149425941d592ca066c16f4041808207521d1c539167101660e28058865f0cbc00a439d8b420c1e18385bf03ed0d9e237858c86cb1d44339874e86c7169c31f4361855a0bba1a7c303034a0ae20a6caa7029a30ca1a1c5a10b3a0aec0db8c55065f16840898cee82c706ec0b1431f8c620d3a187c1c3192d008e013802316590c1e02781f6843b0b3410e42fd8686338c553414d829a2cc2170c013051d09ce0d28aa4812706941394091812602440db426992d20b8438542678b42099c1348ae885eb168412180e507c10b861da8708809b013419942dd850632920d1c1a318790b6e1a58a58856b070c166805a82c7048c0b142a78b4a117431342a5876a127212cc477095105ee0d2825882c715bc22a816302f5016e29485a900b50a8618181c905f10a7e26a8558851704ec2a18c42850b0744421427f96fe07ec5d2427d8b3a33ea094c0cb077204a213dc1c5077a128a107c20f14ed05ee0bd8575095909e6260835e84e706c407f426589de146a12cc1b101f908762d281bf0439054e0dd86270cd2199c2ea839716ee054a10ec4610a52016e02d862684330b442fb4205858e31220a8c5f102a107a602a8c988293108420f81490665071e1688c9d03de324a0bec02900fd053e14a8b6a828b2d0c10881fb175504862ad85910aad037e2c48538819f261410c8a6a80d31174034408d81be06da034c5290b52126c02dc6690cce148c33685550b2612b2003c00702421434046851a800f0484034805b000e142c28684b70986130428187d90f761f7413987950bee073416881e9198a033c3e68a41044e0ecc13f412180d2016c285850d0b321eac3cb87a10a0605fc0a281210a6e1e9c0e3879f0b1a1114239847b0f4a1dd44eb8363037e18ec31c865f0cca1a5c15a414580d2001c02d87ab0a0605fc3ce850b0f461e8417b82f30eea04c43cd812b02c205143d384a908de05f43cf83730f4a0d8c5974145877206fc22d836681f3108c0a2841e81cb0264122408d897a03e2034c1d100d1020e295895a80d316740728083000e0734285850d00d2023428182f30a36090c27384bd033203e40ae8ba504be2f22046c06900b6142c046814f126a25841d98958829f053c1df83b91281053e49583b5126103e663e8158811b016c0418069000e17dc0468007039a016c285850d029e12dc26080f918b6311c19e8c52829f146c62e84e7097a06645bf8ba504ae07ec42340698106001c2fb82bd00b6142c28684e502fe12fc26184c10a0607a40a78259040a211c034835f00aa087212cc25904e622441da888484b323741da88d4843b139428582051122224c44281c300b20464667866510c604f431c888b13ae1b2c4464069839a01a20f4c5f705a2))))) (q (q (q (ReplayFast.packedGroup 6 0x11464f48447852226f2202c8c90896233a1f0c37f09261014223845b07c1111e40f84471035113e1bf84910926125c49d893d089a20621bfc37f08f909264ee89cb049226f21bfc37f144d10162488493080a209c410844f105d10162488493080a114c4a243ed88a20fb226fc5a713d910662a3841889af002c33144d38052315a0c0c199030207ca265c50b124512ce55d8add05262bba078c1c501e112b65348cbd150112860918ab2891b2c8c58a82931611010609d813d008105a60b4819481b7036c00a40e38b3a158a020c0e30081092e125824915a9092e5a8824b1585073e0e78b5688cb2ed41008b8e86cb166428c42c38ce60d92152c2770941099e13382f4850f070c152416f82de0a1a0f7c50d03dd00060008a2485170b0c14541978b4e065a152c4570549114e232845289170b1c28740218712008467a448780ba0552177c2d501010a1e14382ee88d714cc2cb8cfa81a7034c07f441b899e080426f4385870a106c600837d17d90e165fe8c0b070a2fa221ccae317ce0e8460241298a1204a215cc54b057110de2d3862683ab0f0c0e28059015a19ac2e681d4884f0af42fb4401957a2eb45ac824f15bd0a9e0e182a687fb078413143fb87f62d8a0acc15908722d8a1fdc3fb15ae09545d943fb8492093c573420f853230720fdcc2b03f6083a1fac529183901062698040840716c46278b3907e2319a0fec20303f90fbe15981f487af0724673405b8386016a1e9c1db19850f3627583348793073418c43c785ae17da18fc4db063d083606980fc840f12142414203841a080c10343af8a1629021d6c04902f90dc628c80ab8b3a02aa1b6c13b058e335a1b5c30b0a310236048808c86d32ce45868293164d0d4e653837685db0bb42d1434d8236180a1a4c02713de0c521a3c1cd01f90d061db88808677034c0668376840f083459f820716e108460038518841b084410643238b3a146218bc3bd02ed00e609e803919d90c2e28583368113034c04442a9800e145213ac27505521bfc03186d08553018402f877e84eb20e438d805d0f3909c65ec82911645015e02b871a83df07bc138423f8c4e0ff4329866683ab09d406380f0839f0a545b3418f8b0a12b20c4c2d30a96159a0b2c2c9059a21f2041c5250a5a020a09ac1350cf62df209ac383072a2dca085c59d0d5a0ae2075c54b056d021e65089da80cf075c04385aa806300c403340e98b4e3132050c51d07ad021610b807d182a342a028c2c30506150c2b880510d2230fa028c6110c320752000c1d1010a014419c8001097e131c26280eb091e122419380a1127a000425f84c5021502864ca89810142261a042c0eb091e1224074893c80a3000425c84c501d6123c244892d010a29040284111845e17da085c39b072a2802028c10b00a227fa085c347069a25ba042c085068e0d044f940eb81d613dc64a40eb800212fc51f40e9800212fc26280e9143e0df450040e987020e4c4fa409f89d6146204bc00b06d9022628583ae810b284419d89fe80a30d244bd403b8c8a18d2000c001003b12ec260851a800327ec52180510002007451b839107ea0c443108645147e123c24481ce803b00741c88a36803b01442618165137500065218051091e122400083950042135c1894001810a00ec5218051090e263c00083ef062e0c2c00b801d004a19342d9862d0c4a0aa4188839306fa025c26189ab142625f450f818f075a022204bc48712da266c4d889b30092063c044c097064e0054085809e8003021400084c3137500065218051131e1114000839306fa0dc2000c48f091210dc24784890002135c1884001891e12241e3848f0916190c3228c810c420c4c000836b01d1021601d8a4300a2021404440e989d20622044c16506fa009c18b8089131e02fc0c7829d03110226013848f091203841e686450c921884340831507ce0fec4c7852b026a1384108899c810b01440138317072a0c4c27e861f01d2320404289d3053a2764259899c810b123c24580888077290c028803b147612dc25e81110c3e03ac640808512fa25b41c98369004e155c4b889730866100414e896a810b1884322848f0912007418b8085039f0e4c1e34189933e33e44d14111822200741e98317084e0d4a088c97d12da009c21340eb8c4a196c075897d12f20e4c1fa83c881d703ac1fa8a3681d7189432d811107260f240e780eb13bd044600e8317010b08fc1a984fd01d6278201dca4300a228ec0428393091e12340c4803b009211ac188861f0c4a31fc640864b0cb60c8c1b4830b079228245038a0f09660442200c401099511ae25e808507260fbc235861f190204441b484e888d70e4c4e289ba83130624088802b08d513a61f383f5146e28a46838a1689671004683446b80f213a403d4111810a0e4c25e848f091204444cd843789ae184a1e4c48b091211aa088c08501430e4c0b24085831208fc013831706a6271430f8629190217cc63f8a3b096e28c41d68085053a26aa042c48f091600ac0888015010a0dac50f8097014226544e68ca303f201e21d6c48f091a00ec024832314250d4e1c883ac862f0fbc21b423f862e293426189be83130384247848909660fd41f7823f072613f41e486450c42109c0c484bd137508fe070848f09120d4c1d6823f06250eb61ca837d075912ce07081cf072a) (ReplayFast.packedGroup 6 0x2c6c5598b1902e62c4a0c8c4b7022b045428d4027804e133c1008a3282e70e0c01d41598516077a01dc3a7079600ec10d414f865a0052097c1cd0331023e27a808f074e193c1924115897a056418e802d199104460ef800b06ed03963ca82cd1125022607a80f7139e022467b816b0d1d008e01184e70aa1008e07280230d36139c11c823503460452072c0e5097a1542072c02301ca04442fb851b06ca03d407b807100d62cdc16885190a0612fc09780b5031a0cbc0a7412f883e0a3417c4115839a0642072c1150986039208ac02301f50416128839506fa2b8a07dc52707f5039601185271766306c1298ae6812b2eb45f1825315bd008e18f80e5199216bc1bc8cc901a214bc04a81f90a4e01dc03884c3045603dc5db80fb098204141498115087e33dc151833d17ee30645b1802317d60e1412f40e581ca04bc139817281cb17dc11385af01ca0d1a18fc31f0a1a16bc2fb82290a290c7e66485f7039a0c7428a8267196609ca18ec4bd18d90016014866300090c560d4800b001e004c0fa8ca8861b1c4402f8870800b0c840024173839a05ca183c8fd0f6623fc225805a85db1e1c43f887d09d2016a175c10d02f90ba664281a281f703d407d8bb685b70d346564173848a027406680b282d702d40b540b98aee05ca002c02901720012060c091018109f629a827c817b1c0c16086ce811b060c048808d001202f20fbc5b903ed06461688190856f08d40fb82b385a208e2158c59705d20ada025c04b03e9095617981df0016091a0a7c36904aa053c5c5415182a230b2149c247028e0bac0594281815e02b4377427f960a0b6c57c4035806a14344a580bd1536030212fc4cd1465073e12f81ce84e3167428b425f853a09c20a4c5490291021e12d84f1010d095e5bf8c5f05263092125c27f1811028e35780a304962d841278bb084ab0da414e8291185109465708be907062f9a124c33d1482024a10fc04d05f9082e27685ba83d716a40e28061063d013e027804b016507663408027085e0c520dbc1cd0bee03442d781b7191602ca0dbc69b013b0bac04e8246836b0acc15881a90367027405941af8a962c3a002c00509a50236002808c835300141764091800a02420c8c005060d04ce002854c821300140844115800a0452096c00518f1043600285da81ff001464440fb800a0432067c0050b4502ce00281b680cb0af410f80cf084500f63b2893f0eba0ef44ab402b8bda31dc68040058a1200f44f480b31352043c07f8a39032200ac4bb89bd080e2ccc198800507ce10244c889fd00ca095c0998a0d138e04b40ff81a8805700f407f8a39016627a44d4810f032200aa059c0b3148a0a744de40b38166131c4de40b3897228f40d780b301f627f41a5897681f703ec4fe41af835e02cc4fe41af897228f418680fb067210f412840fb897207ac51e8201063a076407d80ff14720ffc51583f1035309241a440fb81fe28e407d89a8826708a468640218b82008201ec455036a06cc0d481af095e082c14084511906082c263803c816703fc0598a38807b0cfc51e8295050225fc09981f9044627244f183df0986132423e8a050696137401e868104be10bc613847e82670cfc51e83df052a0a042648033098628144cc847d06960e84099862118ee095219fc4bd088d0c7607f8a390b12124424981930905082e4d4820b063a12f44de43318012327a18ec0ff147203ec18e420b81fe28e407d820b063b0a4c522420b841626f2145c00903e5095e24a8497066d04b64bb833f13f900ae015812c84ab345c4f1425189022832124c991137a09544ee41e98cd6173407840ff863a131c24984950492105c0f4849106fe03fc4a888cb092e09441ba84030516095c205842913a90c7624984950492105c0f4849106fe03fc4a888cb088a166c24b858d12b214241288375080615ec5118429146909260f4831d0492168425e8514863b07a4248837f01fe125c49e88cb092a2534263835b07ca00444de81db10f609944938331063a28321adc4c703d21244249837f01fe2544465836f04a309441f0837b06b6270c12989ac87c3100c12d828a86df0dbc263849109260dfc07f8951092e0dd414583e10852279c0c6829113490f864f2818d05222682128c99713062634128842908750dbe1f0853708a507a625f81e8851726d421489b883d3130c124837f01fe1244249849706e6254424a841703d109264de836f148903fe1bf80ff08a60fb4249828b089e092440f813d036a06a4179891f02c2289c1de87590bee03f415e80a30d1510161688cb484930dfc07f844f08a611343fc85a1036a06a428c82f3097a101407e852f049110163fc86f1017e0ef4206898a8517349c3bd40ff88aa0bdc1bf8493080a03fc0da81b3035206bc257828b09c213a2145c2d509f907a650c8429145503fe1bf84910b5216840d48493092e143c18182d105ee253c2308541038607a43348c350a3203fc27782c283d3148c1458c3f122d03fe2d081b50352146407f84d503d1143e287837f09260bdc274450f89260dfc17b840509c31424270444b91fe112c47c4509897a082a27eca9712b513a643f844b10f113860ed89bc88ab06a4344445386fe1244249845312b2254422a882088a7114c412844b103d11f64f58295149d11863ec844b0fa5114e226846112a9)) (q (ReplayFast.packedGroup 6 0x1e402183d5008e32441bb824503a2005c033821100d5019e03f852700d1009e0e8801709ae01cc28c850b06ee001c033850d048a009c00284c301f601fe41d88cb0e3a0c5c4624069814601a403b839f049e119203bc26910f501ce25b800480d72b9c604838317fd01a65ae8b3d00d62d7a033c10504a22ff41c48ae4800b005c002851b097a01a41aa833900e6145c003806716c62b9c5f58c1b176627146668cd880e7005c01684d7048901c64a28939077a1d5a035c08f169101a600b808080cf019c576868d15c9019e0338be90742303a033c39b072a2fc2026c00f03e501166898687195d00ee494891b125601444874029828e1082011c067040e104a00bc0170bed007627685190a36161c0714017802e0734011801d044e088c11482b317f6068c1ce85188047011c011401d839a005c0cc83ef0d36143406881b50629005e00b803b005208bc27784ed00d208640e680d3003a12a412c846f0202013425d858b01be0dd428b8007008900760e684ef009a034c2768017003a057417e806a80d30744034406d823a073a034c03b005213b4277822f057a073402686a1002e00740ae82fd00d100a601d85af057a00a400b88330efe0bfc036807700e601c417b8c9505e61f9441e88370376048c0b0848f0196323c09e8469108101de00b80290efe135415e884700e6211429481210d3209741428029002e0a9c41d407385a601b625e8017005220cc41a82d7039a157c275810b03a220e441e884302520ee44208149027e095a01dc1cd0a3600ec03684c3046901b628d82790052005c41c84c1043d00ee0e6803b0a360b4c03682d100e30af401480170efe211441d82f70b161f942548123108616a422f815280db00ec168851b05a600a400b84c3108a211c41d84bf0a52149c3508b9d182230845b3883d0766133c26084dd00e62fca035c79d118222a410288be807701fc01d851b00da01ac19380770982005c28c8007075e092446088bb11720e1425f84b10b16005c29488c280d701dc038806b011100ee0368077045a03f410680cd0052005c00e83770a32001c1d78249117200ec23c8251020a262403984dc80ff33a40364073982a0772036c2d7002e00a43bf88350276015415e851b00da146441c810b0982001c124406d8052005c03685190a1620f2036c0170052061c28c884304fa20fc66b85d50cd20a1c41d404585fa230445d8045117901a646088b9117e01a4461405b8b76056201ac50d03e100a60e881f9005204046398033002e001c28680350d42060406140458a5612c201ac4e503f200d4014c1f900b603dc014817d05d20432014c1f9008a31cc66a805b0a1a33243568017000e167407a80f7005215e40a1833900da02d407f80730a2212ec1258bb318362fac5b184f307261102039c0450286146c08a80c1055a161c0e787e316120804588405b808a0bcc0fc814300b606dc03f817b18e61674356828f0575016e281817e808b0744022805b18e6142c00b80070a1a07e4080812f0066030a022c1d103f2050c639859d00b60734039817d05d601140c182e705f101ce63981cd00b607e403f8b8719aa142c00b8007135e04b403984b902ba2d8458e829d182101ce639805b03f214343568cd50a16005c0a2405b98e6016c286810103f204bc01984e502b5016e0e8806d18e614340fc86ad0b3216740a185f7039a016c07a8cc9016a0be41a181ab06c1016e63985f719060af40a181cd00e601b428681f90d5a142c00b80070b3216740a5817b068e0aec17a80cd002a05bc08782f902d21114272817f02ee0ddc2608105119a232c3cf805b119d057e0fd83f2806b146c08084c302b60d741af803514e1052e1e48142828b05740bb40c382ba030a0a1c1f9078e046e27181f9023604d628d811f8986051208dc1f10a1a31ca08ac51b098607f2085c20d139e0eb406941038992056a05bc573019d005e08a84c3002d02d605a80b7028600540598117057500ee09a803b157d005e08a819106e2005a049c5a70cf1019e2098411030a10d4241406580ca29aa00bc187002d008e0048067009d005e00b84c10229005e00b819106be005c0e680d30322045427b80230a4e06dc0498101064e06640ad886b0206162c1c2410390d621bc3c28871037a21ca033cb370d3900ee09a83f8804f1434356402596ce093c5dc4017822a130400b802500da0ba40c880f501ee094c059802702960c2c1ab4027822a005c129850b064e03dc17480f50166143401186ad004a01b419c819106ca149c01384bf00760cdc0e8816b090a1074241840f077d00ee00b802503220d5a013c023084e064408a85270b160e1416b8b9117c22d640138bda804b0ba407b802305d5005e08a84c1002e01cc0368339022a094c0bd850d00461ab42cc859d0a4e038411584bf023e042c15d82bd068e05e40af833b0146086c081816f021e046c082830505f2344427d83110c3e1884301864506160f2c1e78173007612c41768307004a0a740f28066823f008c1e3401784a626bc28680230d5a142c0c8852701c20ebc00e8b8700fe0cf412283770146086c0828305068e07343e288ef10d600ec0af812d03ca005c0b983130c3e076c08f80679576019c5a442538322146201dcb95172600ec5c7422b8a06045210dc52715c22d6c1278bae82e7) (ReplayFast.packedGroup 6 0x16a454e8a1a807f0b542b4402f827a110a010c081151900663ba81d1100600fc40280190ffa005c285827d004200ba01fc803000e142c28680210ff601643f8402f8dd21fec06481c5000e14143fb805f016218742d485a70b8e173440288070c7219ac29983a9093a04b43fc80bf071a020452b40198932001c09580190fee005c374805f0a1605143fd80c1100d008600b850b0199006619c83e70386126424480070a0a1afc00b850b0a1a051437487fb0fe2201c02980c905fe169c065836301c602c44fc8665007e006402e83a50fca1054130812d008213d429085b5153a00bc010823e828b200c0e18007002e142c28686e9019a1fec3f880c900b22014298812d0fca017407985cd0cd60a1c3fc412d89da345202cc0170dd216a402c80b10cca015402f805d074a1fdc3f2826309de04b461d41438fee0f14092412f900604ae09487f880f30b340948c350cd2148c03c80070b5204ac403818f0a06033c28a853b053d01e6094812d00f21dd2096c2d10eea08143f9412b88ba0ad43ba41298786049600b86e882330b2466b4117810202b208ac0050159044e02b8ae6821b122c65f8472820b1dd440187f3100a017c08c4101809e0fba044c2e50111014e080845b08b2201a00ac0530029040646e8467100503fe037817e81a3169c251406f80de0414080822d00ea089c11781f90646043408980d1097e109419c80fe82270414080822f067207e4113822d021a0f9c07f402988f62d92009c01307b600a207fcb6317d6076407f406f820a0404037822f06d60d5a086c10509de0842085c5e5009609b2082c005020312dc1af40938ae2024a05cc0b9055e074a07fcc191732133c26e40fd81fa1da41db895c81fb0ed41e1876081a30344678802881ef0d64538806481eb0ce412440d38656034a078c2cf090d03a622487de8113022414440e799720652069c0d30761030e0618ae081cb2d9c5ce81ff1525038e0f4849a81bf0f7410140db85222a0206cc0d90d2a302a06cc39915c20e4457240d781b209ba069c0d701b503460058cf2813302640d9405789560a0402b406583720192066c8030dd20ef43fd408b81161fac05487088197071421b40c395d60d2c52a40658462019205ec5a9016102be46588c5077a1c7203bc07704d20d0438740ad83720192045c0af015a1b9a03fc017017d01ce5488a6904b62952032c07300ca01fc00140658116032c03280cb017a149c00b80730d9e1e4c3c880c3022d032e29384bd0196034400140cb817a000c00b86cf097a149c5b18c0901ce0a5c6038b1e818704a41d540bd80060b3403980030592005c447871102ca02b41e18aff180e0532032c35f09920192042c52717b901ce04583390a9e03342b48c4108ea131c03980cb18722a545b7807d010a17b46178c7708362e7c0c48c7080e7022c0668c41042a152c00b85690a4211d40618003017a034c06f853300e60bdc3c58787026202fc3b980ad02562ada06fc017017a071406f87950f0e13e422e80e881bf0b04431885b09f2065a039c58900e5034e3c882c101fd030e06680c281a32a341098b62819b13ac04540c3822615a2045c08b019a030a045c0cd01a6034429380f7088a000c04580df002e038c3c987910d9e16a41e28ceb0cd6173407a80e505ee1dcc05481bf033a03c2069c0d1019a03f400140d1819a043400181150f261e4425c812902490336069800301a212e408984c701ee111406687910312159c3c185490f1a005c36783c5038a042c24e40cd8bee162406640d1800603440c4854b09721592068c0d1057e0b243de40f7820a03dc061c07f018503de07b81050202000c0898129022a1e4c092879082531434093c4bf0a29049600b86cf022f1e040ea8786822b005c29380e31519022e04582c905961f2a089c4c700c9030e00b80c2820b000c07b84c7020a0404032410d898e12e4032410581ee04143c282c110b212e40c441058bee03dc2638101188211d406581050f221b3c2b381330a921e0c3c6810d0f2a0bdc3b980a9017e131413f410d8d9e07141e285a70946042e33486590d620c6c26284a6820b11d462082c101fe01cc066c1890ace02f42a4805f019a0a5c5374101897203da039c2c1026614cc42e82f700e61fa207fc18910c103de00180d301ee03fc07ec01701f903fe00b852701be038c3c984b7075503de069801701ee03f616482cb01be1f2c03086e281ef034c03f801701be038c3c286cf0f261e441e280590cce0e5c07a80e50b1a0bdc2b987730f1e02a427f40f58a4e0fd2071c2cd0619037e5568299053629bc01b8a6280ff01fc16482cb0f51022e045887081a7000c2b484bd0a4e083c5b140d18f0a0b0442c40cd8582017c431886110be0f142d3813d02a1032e09980cb05920afc3cc40cb8efe0b0441a40c384ea2a52060c5a7016102d609581270ef502ce15682e70165023e20e835681170b343c24089822e044c059406980d210e203fc845059a1dfa03cc2cd17bd01ce098812480cf152c033406d80da1232035c07300f201ac576407987360e04571407395ca2ff41c78c0e80d70e0c602406980d230c45764069870e0e3c570406785a60d3a023c3c503d5010e17282e1048d00be0eb808a804f0c2411e4005802e135c54c8073000a130c00b80810672135c0138351005e))) (q (q (ReplayFast.packedGroup 6 0x202c01a820a8097005c378805d0ef5010e411802f002e1bc401e83bd038a149c30e85c7074a173433580630fd6012c40983030a4e06940d382b901d60784131880b00861792031c03d002e1bc40e28823003a0344412404b8a4e07e4002877b058a2a0a017c03d002e1bc441182d305aa1dec40987eb00ba00bc00b86f1038a149c286850b1016206415283bd124a1872017c82305a6204c3bd813b002e1bc416a87eb00ba0af401e81c50a4e335c2e885d70baa18442e6866900c620541e28ceb009618742c880c7103207b4017880a80c7027c411403d83a2208201dc477058500ae29380728053149c1dd402580623022000c00105f5007e00081a0800f12dc28c850b0a1a14441b980250866001c260806f0986007c01a80f6803f1444037850d0a16003e1ab8063003d001e2858377001e002c1938c87002e1304261807b0a22142c00380f50a1a005c014802b014500a6288850b01ea0ccc2868017005200ae15b81f3026a01e4435402996c230345fa802b1511009601d8091002e142c25f8327190e14442608007098601bc06c80990802028c01484a5007a154c01283c081330eac46640918a2202aa01dc50b064e1444260800701b203d401d4089857a19c2041c05f038219a433585d50b9a055c0cf804a80cf0d74538813480a306e40458264809f1bc44118819017a2082025c1c1166900d626184c100de08e2018c0170585009e01382d105aa22ac4668031119e014445982f101060062018c02705aa23343cf82d111560bcc459801709de0a0c38e810d1171009e01880271076015425e815e804f12e441d8031097a0c04293800514ea012c01388ab03c6226401a826a804f20ec01884bd0a4e29d4072804b1156078c0f3889901aa0d4c543852714d212b414e813f14be2a2c65a851d05ca009c53d404b897a20ec293803101ca29a403388cd095a0a742948a5f119e043c59440358a4e02242564031845200c441d81e1097a135415e8527002e1c74002879f00ba29a411085fd0bb200d40278154806b135429382bd045200c441d81e10f3e005c38e805d044217ec30881f5115607c40258035001e04ec08585450351013e29382ab01b500c66468229097a0c042938099012200c402782ab097201b2027c1f50bf2013a04cc4b7191a08a425e830107d2099c04c81a9013a0402041c0b50105030625b802c816f081440940b58f3e233410e8163119611b4464408382ea04c405a8083074502d60ba8123016a1f42031ccfd0c0616da00ac2db002901860fc84d100c2018c36c40798e0e0edc4364013802e01e2006c00d0025002600480d2815f15cc1b3408b898201ba02bc08b00322b1c37f403b802e22e42938503125600ec435805705f2130c0ed81c9060612fc5b3852912520bbc2688a6880af00ec43588b90e9e0bc42618815017e0f4a01dc5030a4e12dc01d891b05e202fc02b80af0662130c65d82b318de12fc259403b85b20be433883d705a200ea058c4b7192901161c78044815f015c3e284a11029029e00b8b2480fb118422e80e880f302bc03c8727076a1c7a03cc3b707862342015c21700fa0d14015404f809e07d202cc013029d011e07c80de8083017c384403f81ce118c147401f8466001200dc01f00362952017c1e1194d00663ba81d1100600bc40385a70032005c374812f007e201402387ff00b201043f2805d00f21fdc26f862f02721fcc09982d305620be203cc4eb024e0f3202cc03f100a011c3ff8549057a01e42768566808f074409780170dd2200c01788070b4e070c09e84a30cd2175402087e500ba0462020c03f100a13b400c8518807f074409780170dd2200c0178807007e1ffc09e80470081014e0e182de808f017416780a6807f074409781d11006005c374803f008301643f2403f83a2200c01788070b4e070c25186650cba19a42ea805d059e349407880a70fe6066c54e860307b20f4440088d9085900be0e888030386006401f87e500a61fdc0a18063002e1ba40178805020a16a4167804709b602c454f8c3515e6286c18d87ff0a76164c29f853d0cd21994335819f0336337405b81090a46186432e85cd01e60f4440087f5024209dc2188295004e0b8a017c0410a6600bc3ff84e3066900be0e8880300a600fc3f280410a6603243f980c10fee070c01785d10c220bcc16e87f48193138c0d740c1807e01e616487e480a7014c0e8880300f220142d481c3094619ac2e6803f0fca0b3c00b84e50dd20174579819f01e6140c15440b1807e1f9416781d1100616a40298a4b00ba049203cc03f0fca01040e88803003211ac09987f3019e04ec162853b0a921ffc03c861503da07842758019019e15243ff803f0fca04cc3f982c50276010429981d11006030422280b10ff219a409485d50cb2050466b8419023a01541e881030821030608f858c8163074440181c300a6127203cc13b0bbe17643588cd706360154056855d06b900fe01f8079100900fe27380410a6600fa03cc1d100b2200a020c1d1100601043f2801d100a016603c87f8803b0b5400e4041802e014c0e888030ffa070c0fc8041100a02c43fb80c10fe6016412640c185a6045a02cc5d50cd2016424e40b180a6010440284eb03a2200c3fe8189153a1fcc164814100b3115c3fc405383a204ba020c2cf002e1ba402e81d11006) (ReplayFast.packedGroup 5 0x142c012403783a200dc021403f82360b5a01bc4b7006e005c2808076806f180401b800500cd00de25b80338a0200c2017c04303a2005c350804e802302c4018804280130044004402d8316023200ec3e7008d000601682f70002005c36c879f015202fc1798527005e2aec0ed878709ce00743eb80330b0e0fa42dd824280672aec2598aef07820a7456f8405156500be01682f70002005c36c879f015202fc29384c9098e2bbc25e8aeb005e00743eb855315be320c07f80c30f8900be01684bd002e0bdc05f879f0f0e130c12a8051026900b601681d10fa900b63ec852700a60724178879f0f8200b4222807d02da00bc01f82830f7e012c3c381db00aa2d9c0198037032901563cf878703b6149c2638b62807f005c0e482f1007e149c5eb403f871600fa017c5290fae339c3c38319023500b62b880170db207142bf85290fae339c0168283005d00b600b86d9038a169c31386650c32024c27b80ef047600b43d940538fb200043cf80170db2149c0548cc10d421f3a028c05b07d101060208064809b1434285804d06ed0056238801519c1013e07e807080970b4433840438a4e3022020c0c103e500f6268806100821e1a01cc08b037100be18c811b0f0500866568336803f139c28d400180321dec0178021103a005c378803d0fd6017402181c10d46174432b8ce507a2175433485d70b9a00e418d813d0a82153c36086c30a4e0744410804f093e19bc06e8445018a06b440580ed05fe029400f85a9061e0fac08385390856147405084d9103e19442d9813702ce12d44128507000100f6025877b186e014401e8812809700bc3bd80170de202fc00c8021103a04f402185271042015440a84cb10320ef40298205104a204c28182f3038e0b441218094808700bc166877a8043012c01082bd008606e44104043808600bc01082bd00c6204c40a85270b5207141e28ceb06061dec33581a700be0b3c2e680f30fd6031c0f7880a8043010c40a802f0a4e008441085a9078a33ac041877a8043038402188150ef6017c02180631026149c61b802080c7010c3bd803d902a00bc163813b007a015601785a913da012e00b86f0808700bc0e888210b52005c37880430ef6132c40c83bd04f619941d280b70a4e0b440e3847107fa202a021c1d11042005c378802f0a9e149c3f5877b00ba013c19482090cde202c0d880430c82204a021c2cf0a860db409d81e3199500be3bd882300862064285809f005e01543f5804b002e020429382c91505015602188190a16139c28c4043805e005c378803d1046149c1de804300aa012c3f584e700c608dc3bd866503c2017c1d28263102a)) (q (ReplayFast.packedGroup 4 0x5c09a8015007d005e00c800d0a4e000c00b84a10efd005600a8527097201b417c83010165007600a800d003a0be427180b905ad008e006811080430014011400b8042000c00383e9001a001c25e81df0016144c1bb4021990e000c003831d0a01000e0018005801a0012001c021001a003c00180890051008e00680ac8013003c01884e70a16002400284e700810086293800f00fe063401084b903260fdc209802e804312ec01d4017802e015a00fc017007900760038514802b003c2728527003a0bdc05380170225003e003851a801b007c003c00d000e12dc2608356801b12dc02180470065001e01b8503096e001c01284c30465001e01a8049096e0dac0128035044a12dc19183650096001c03a8017002a003402c800f0a1a035c12082a0801f0ca41a880390092009400781f7011e008425f8179005a025c011402d804a00b404480fb009d00560258329004a00d411284b706460d94003807506a200e4300800f03ee0b6c00a83e302e219c4242404f80260212025c035075e31ca01ac035096e009411b86a1167500d625b8034808f00940dc403b804a146a018c025192900a600b80bb0081007625b8339002e145c25c851f04e2325425d8527181200ec0188029005e2ccc05783af003900a625d8028804b022c0e88c730a4e) (q (ReplayFast.packedGroup 2 0x2a006c00f000e149c004800300d212f40088021000600340038027003e00aa008c0ff0041002e001800700162a345ff8ae716c6306c043805d0089002e00d8b6280130024280800a8013074400580090021002e0068115002a002c1b980430396004a00ac373001a321c011800b003a01341bb809b012e) (ReplayFast.packedGroup 0 0x5001a132429380090006001c035800118da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18487 : (runProg 6 (evenMask 217) (s18487,get4 s18487 0) p18487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h26 h44 h76 h86 h88 h90 h94 h96 h102 h104 h108 h114 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s18487 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5083 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,Z6563,Z974,Z974⟩,⟨Z2169,(R Z7542 u88 88),Z2169,Z2169⟩,Z3519⟩,⟨⟨(R Z192 u76 76),Z5288,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1235,(R Z6793 u88 88),Z1235,Z1235⟩,Z2397,Z3799⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5484,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z7019 u104 104),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,(R Z2778 u50 50),Z4769⟩,⟨⟨(R Z697 u30 30),Z6035,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1927,(R Z7275 u104 104),Z1927,Z1927⟩,(R Z3201 u30 30),(R Z4922 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5161 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,Z6624,Z995,Z995⟩,⟨(R Z2238 u108 108),(R Z7565 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3633⟩,⟨⟨(R u65 Z239 65),(R Z5323 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z6849 u104 104),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,Z2478,Z3874⟩,⟨⟨(R u26 Z465 26),(R Z5753 u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1786,(R Z7091 u88 88),Z1786,Z1786⟩,Z2965,(R Z4792 u86 86)⟩,⟨⟨(R u15 Z741 15),Z6140,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1943,Z7340,Z1943,Z1943⟩,(R u127 Z3260 127),(R (R Z4944 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5202 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,(R (R Z6684 u44 44) u108 108),Z1063,Z1063⟩,⟨Z2345,(R (R Z7736 u44 44) u108 108),Z2345,Z2345⟩,Z3686⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5380 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1397 26),Z6909,(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u114 (R u113 Z2573 113) 114),(R Z4153 u102 102)⟩,⟨⟨(R u15 Z531 15),(R Z5795 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1824,(R Z7181 u104 104),Z1824,Z1824⟩,(R u63 Z3024 63),Z4830⟩,⟨⟨(R u15 Z763 15),Z6227,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2043,(R Z7446 u104 104),Z2043,Z2043⟩,Z3372,(R (R Z4993 u76 76) u102 102)⟩⟩,⟨⟨⟨Z160,Z5243,Z160,Z160⟩,⟨Z1153,(R Z6741 u104 104),Z1153,Z1153⟩,⟨Z2364,(R Z7829 u104 104),Z2364,Z2364⟩,Z3746⟩,⟨⟨Z353,Z5431,Z353,Z353⟩,⟨(R Z1471 u30 30),(R Z6949 u88 88),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2673 u50 50) u56 56),(R Z4747 u76 76)⟩,⟨⟨(R u15 Z621 15),Z5834,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1871,(R (R Z7208 u88 88) u104 104),Z1871,Z1871⟩,(R (R Z3118 u108 108) u128 128),Z4876⟩,⟨⟨Z917,(R Z6395 u88 88),Z917,Z917⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z7509 u88 88),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3455,(R Z5052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5089,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z6579,Z979,Z979⟩,⟨Z2180,(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),Z2180,Z2180⟩,Z3547⟩,⟨⟨(R u1 Z201 1),Z5299,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6799 u88 88) u104 104),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u63 (R u15 Z2411 15) 63),Z3823⟩,⟨⟨(R u1 Z426 1),Z5504,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7039 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z2826 63),(R Z4775 u102 102)⟩,⟨⟨Z710,Z6072,Z710,Z710⟩,⟨Z1931,(R (R Z7285 u44 44) u108 108),Z1931,Z1931⟩,(R u94 Z3222 94),(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5176,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,(R (R Z6655 u44 44) u108 108),Z1005,Z1005⟩,⟨Z2300,(R (R Z7626 u44 44) u108 108),Z2300,Z2300⟩,Z3641⟩,⟨⟨Z261,(R Z5342 u86 86),Z261,Z261⟩,⟨Z1366,(R Z6866 u104 104),Z1366,Z1366⟩,(R (R Z2504 u104 104) u128 128),Z3879⟩,⟨⟨(R u26 Z476 26),(R Z5759 u102 102),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1796,Z7104,Z1796,Z1796⟩,(R u26 Z2978 26),(R Z4797 u86 86)⟩,⟨⟨(R u79 Z746 79),(R (R Z6152 u44 44) u108 108),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2001,(R Z7382 u104 104),Z2001,Z2001⟩,(R u63 Z3270 63),(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5210,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1077,Z6695,Z1077,Z1077⟩,⟨Z2350,(R Z7751 u104 104),Z2350,Z2350⟩,Z3694⟩,⟨⟨(R u15 Z309 15),(R (R Z5385 u86 86) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1408 26),Z6916,(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u114 (R u113 Z2577 113) 114),(R Z4299 u86 86)⟩,⟨⟨(R u79 Z556 79),(R Z5801 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1831,(R Z7188 u88 88),Z1831,Z1831⟩,(R u127 Z3050 127),(R Z4840 u102 102)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z6292,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2052,(R (R (R Z7469 u44 44) u104 104) u108 108),Z2052,Z2052⟩,Z3393,(R Z5017 u76 76)⟩⟩,⟨⟨⟨Z165,Z5256,Z165,Z165⟩,⟨Z1171,(R Z6750 u88 88),Z1171,Z1171⟩,Z2368,Z3760⟩,⟨⟨Z369,Z5442,Z369,Z369⟩,⟨(R u94 Z1480 94),(R Z6955 u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u114 Z2689 114),(R Z4752 u86 86)⟩,⟨⟨(R u79 Z645 79),Z5852,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1892,(R Z7220 u104 104),Z1892,Z1892⟩,(R (R Z3123 u108 108) u128 128),Z4885⟩,⟨⟨Z935,(R (R Z6432 u44 44) u108 108),Z935,Z935⟩,⟨Z2141,(R (R Z7524 u88 88) u104 104),Z2141,Z2141⟩,Z3463,Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5101,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,Z6591,Z983,Z983⟩,⟨(R Z2186 u108 108),(R (R Z7551 u88 88) u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3572⟩,⟨⟨(R u65 Z221 65),Z5309,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1296 26),(R Z6804 u88 88),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u127 (R u79 Z2437 79) 127),Z3858⟩,⟨⟨(R u65 Z441 65),Z5613,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1733 u50 50),(R Z7054 u88 88),(R Z1733 u50 50),(R Z1733 u50 50)⟩,(R u120 Z2886 120),Z4782⟩,⟨⟨(R u94 Z716 94),(R (R Z6084 u44 44) u108 108),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1935,(R Z7308 u88 88),Z1935,Z1935⟩,(R u63 Z3233 63),(R Z4933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5188,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1017 u88 88),Z6667,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2321,(R (R Z7662 u44 44) u108 108),Z2321,Z2321⟩,Z3656⟩,⟨⟨Z270,(R Z5351 u86 86),Z270,Z270⟩,⟨Z1375,Z6886,Z1375,Z1375⟩,(R u49 Z2521 49),Z3886⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5767,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1813 u97 97),(R (R (R Z7153 u44 44) u104 104) u108 108),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u114 Z3002 114),Z4803⟩,⟨⟨(R u79 Z751 79),Z6199,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2028 u104 104),(R (R Z7404 u88 88) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3322,(R Z4956 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5217,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1083,Z6713,Z1083,Z1083⟩,⟨Z2355,Z7767,Z2355,Z2355⟩,Z3706⟩,⟨⟨(R u79 Z334 79),(R Z5393 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u96 Z1425 96),Z6933,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u49 Z2608 49),(R (R Z4735 u76 76) u86 86)⟩,⟨⟨(R Z587 u44 44),(R Z5807 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1848,(R Z7195 u104 104),Z1848,Z1848⟩,Z3082,Z4860⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6348,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2083,(R (R Z7481 u44 44) u108 108),Z2083,Z2083⟩,Z3432,(R (R Z5022 u76 76) u102 102)⟩⟩,⟨⟨⟨Z179,Z5275,Z179,Z179⟩,⟨(R (R Z1180 u88 88) u95 95),Z6761,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,Z2378,Z3764⟩,⟨⟨Z377,Z5465,Z377,Z377⟩,⟨(R u96 (R u94 Z1529 94) 96),Z6969,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,(R u49 Z2706 49),(R Z4759 u102 102)⟩,⟨⟨(R u79 Z659 79),Z5999,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1912,Z7235,Z1912,Z1912⟩,(R u63 Z3128 63),Z4903⟩,⟨⟨(R (R Z965 u81 81) u115 115),(R (R Z6476 u44 44) u108 108),(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨Z2145,(R Z7529 u88 88),Z2145,Z2145⟩,Z3495,(R Z5073 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5157 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z987,(R (R Z6612 u44 44) u108 108),Z987,Z987⟩,⟨(R Z2212 u44 44),(R (R (R Z7558 u44 44) u88 88) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3589⟩,⟨⟨(R u65 Z232 65),(R (R Z5318 u86 86) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1303 26),Z6839,(R u26 Z1303 26),(R u26 Z1303 26)⟩,Z2454,Z3863⟩,⟨⟨(R u65 Z450 65),Z5648,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u114 Z1752 114),(R Z7086 u88 88),(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128),(R Z4787 u86 86)⟩,⟨⟨(R u15 Z727 15),Z6100,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1939,(R (R (R Z7315 u44 44) u88 88) u108 108),Z1939,Z1939⟩,(R u127 Z3254 127),(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5198 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1022 u88 88),(R (R Z6676 u44 44) u108 108),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2338,(R (R Z7679 u44 44) u108 108),Z2338,Z2338⟩,Z3680⟩,⟨⟨(R Z294 u86 86),(R (R Z5373 u86 86) u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1392 u95 95),Z6902,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u114 (R u113 Z2569 113) 114),(R (R Z4059 u76 76) u86 86)⟩,⟨⟨Z512,(R Z5789 u102 102),Z512,Z512⟩,⟨Z1818,(R (R Z7166 u44 44) u108 108),Z1818,Z1818⟩,(R (R Z3014 u90 90) u121 121),Z4811⟩,⟨⟨Z758,Z6212,Z758,Z758⟩,⟨Z2035,(R Z7410 u88 88),Z2035,Z2035⟩,Z3333,(R Z4964 u76 76)⟩⟩,⟨⟨⟨Z148,Z5237,Z148,Z148⟩,⟨Z1092,(R (R Z6726 u44 44) u108 108),Z1092,Z1092⟩,⟨Z2360,Z7795,Z2360,Z2360⟩,Z3719⟩,⟨⟨(R u79 Z343 79),(R Z5411 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,Z6944,Z1447,Z1447⟩,Z2656,(R (R Z4742 u76 76) u102 102)⟩,⟨⟨(R Z591 u44 44),(R Z5813 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1867 u104 104),(R Z7203 u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z3096 u44 44),(R Z4871 u102 102)⟩,⟨⟨Z864,(R Z6379 u88 88),Z864,Z864⟩,⟨Z2110,(R Z7500 u88 88),Z2110,Z2110⟩,Z3437,(R (R Z5028 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5280 u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1194,Z6776,Z1194,Z1194⟩,Z2387,Z3774⟩,⟨⟨(R Z400 u88 88),(R Z5476 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z6996 u44 44) u108 108),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,Z2773,Z4764⟩,⟨⟨Z693,Z6015,Z693,Z693⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z7258 u104 104),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,Z3177,(R Z4911 u76 76)⟩,⟨⟨Z970,Z6548,Z970,Z970⟩,⟨Z2155,(R Z7536 u88 88),Z2155,Z2155⟩,Z3505,(R (R Z5079 u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5084 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z975,Z6564,Z975,Z975⟩,⟨Z2171,(R Z7543 u88 88),Z2171,Z2171⟩,Z3525⟩,⟨⟨(R Z193 u76 76),Z5290,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u26 Z1236 26),(R Z6794 u88 88),(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R Z2398 u102 102),Z3810⟩,⟨⟨Z406,Z5486,Z406,Z406⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z7021 u104 104),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,(R u120 (R u114 Z2790 114) 120),Z4771⟩,⟨⟨(R u94 Z705 94),Z6036,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1928,(R Z7276 u104 104),Z1928,Z1928⟩,(R Z3203 u30 30),(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5163 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,Z6628,Z998,Z998⟩,⟨(R Z2240 u108 108),(R (R Z7573 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3635⟩,⟨⟨Z247,(R Z5325 u86 86),Z247,Z247⟩,⟨Z1341,(R (R Z6851 u44 44) u108 108),Z1341,Z1341⟩,(R Z2479 u44 44),Z3875⟩,⟨⟨(R u26 Z471 26),(R Z5754 u102 102),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1787,(R Z7094 u88 88),Z1787,Z1787⟩,Z2966,(R Z4793 u86 86)⟩,⟨⟨(R u79 Z742 79),Z6147,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1950,(R Z7363 u104 104),Z1950,Z1950⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z4945 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5204 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z6687 u44 44) u108 108),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨Z2347,Z7738,Z2347,Z2347⟩,Z3689⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5381 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u26 Z1398 26),(R Z6910 u104 104),(R u26 Z1398 26),(R u26 Z1398 26)⟩,(R u114 (R u113 Z2574 113) 114),(R Z4155 u102 102)⟩,⟨⟨(R u79 Z550 79),(R Z5797 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1825,(R (R Z7183 u44 44) u108 108),Z1825,Z1825⟩,(R u63 Z3025 63),Z4834⟩,⟨⟨(R u15 Z765 15),Z6228,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2045,Z7452,Z2045,Z2045⟩,Z3375,(R Z5000 u76 76)⟩⟩,⟨⟨⟨Z161,Z5246,Z161,Z161⟩,⟨Z1154,(R (R Z6743 u44 44) u108 108),Z1154,Z1154⟩,⟨Z2365,(R Z7831 u104 104),Z2365,Z2365⟩,Z3756⟩,⟨⟨Z360,(R Z5434 u102 102),Z360,Z360⟩,⟨Z1473,(R Z6951 u88 88),Z1473,Z1473⟩,(R u120 (R u114 Z2684 114) 120),(R Z4749 u76 76)⟩,⟨⟨(R u15 Z622 15),Z5843,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1873,(R (R (R Z7210 u44 44) u88 88) u108 108),Z1873,Z1873⟩,(R Z3119 u128 128),Z4879⟩,⟨⟨Z922,(R Z6400 u88 88),Z922,Z922⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7510 u88 88),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3456,(R Z5053 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5093 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,(R (R Z6583 u44 44) u108 108),Z980,Z980⟩,⟨Z2181,(R (R Z7548 u88 88) u104 104),Z2181,Z2181⟩,Z3551⟩,⟨⟨(R u1 Z211 1),Z5302,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z6800 u88 88),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,(R u63 (R u15 Z2417 15) 63),Z3830⟩,⟨⟨(R u65 Z434 65),Z5505,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7046 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 (R u120 Z2840 120) 127),Z4776⟩,⟨⟨(R u94 Z711 94),(R Z6076 u104 104),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1932,(R (R Z7286 u44 44) u108 108),Z1932,Z1932⟩,(R u94 Z3223 94),(R Z4930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5178,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1006,(R (R Z6656 u44 44) u108 108),Z1006,Z1006⟩,⟨Z2302,Z7631,Z2302,Z2302⟩,Z3642⟩,⟨⟨Z262,(R (R Z5343 u86 86) u102 102),Z262,Z262⟩,⟨Z1369,(R Z6867 u104 104),Z1369,Z1369⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3880⟩,⟨⟨(R u26 Z478 26),(R Z5760 u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1798,(R (R Z7113 u44 44) u108 108),Z1798,Z1798⟩,(R u26 Z2981 26),(R Z4798 u86 86)⟩,⟨⟨(R u79 Z747 79),Z6163,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2002,(R (R Z7389 u44 44) u108 108),Z2002,Z2002⟩,Z3317,(R (R Z4951 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5212,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1079,Z6700,Z1079,Z1079⟩,⟨Z2351,(R Z7753 u104 104),Z2351,Z2351⟩,Z3697⟩,⟨⟨(R u15 Z320 15),(R (R Z5386 u86 86) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1409 26),(R Z6918 u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u114 Z2593 114),(R Z4619 u102 102)⟩,⟨⟨(R u79 Z557 79),(R Z5802 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1834,Z7190,Z1834,Z1834⟩,(R u127 Z3051 127),Z4845⟩,⟨⟨(R u79 Z788 79),(R (R Z6332 u44 44) u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2053 u56 56),(R Z7471 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3394,(R Z5019 u76 76)⟩⟩,⟨⟨⟨Z173,(R Z5268 u102 102),Z173,Z173⟩,⟨(R (R Z1176 u88 88) u95 95),Z6752,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2369,Z3761⟩,⟨⟨Z372,Z5450,Z372,Z372⟩,⟨(R u94 Z1481 94),(R Z6956 u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R u120 Z2690 120),Z4753⟩,⟨⟨(R u79 Z646 79),Z5959,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1893,(R (R Z7222 u44 44) u108 108),Z1893,Z1893⟩,(R u63 Z3125 63),Z4897⟩,⟨⟨Z940,Z6444,Z940,Z940⟩,⟨Z2142,(R (R (R Z7526 u44 44) u88 88) u108 108),Z2142,Z2142⟩,Z3488,(R Z5064 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5118 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,Z6595,Z984,Z984⟩,⟨(R Z2188 u108 108),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3575⟩,⟨⟨(R u65 Z225 65),Z5312,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1297 26),(R Z6805 u88 88),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u127 (R u79 Z2443 79) 127),Z3859⟩,⟨⟨(R u65 Z446 65),Z5615,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1735 u50 50),(R Z7068 u88 88),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R u120 (R Z2906 u104 104) 120) u128 128),Z4783⟩,⟨⟨(R u94 Z717 94),Z6091,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1936,(R Z7311 u88 88),Z1936,Z1936⟩,(R u63 Z3237 63),(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5193 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1018 u88 88),Z6668,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2326,(R (R (R Z7668 u44 44) u104 104) u108 108),Z2326,Z2326⟩,Z3661⟩,⟨⟨Z272,(R (R Z5354 u86 86) u102 102),Z272,Z272⟩,⟨Z1376,(R Z6887 u88 88),Z1376,Z1376⟩,(R u49 Z2522 49),(R Z3985 u86 86)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5784,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7157 u104 104),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z3003,(R Z4804 u102 102)⟩,⟨⟨(R u79 Z753 79),Z6203,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2031,(R (R (R Z7406 u44 44) u88 88) u108 108),Z2031,Z2031⟩,Z3324,(R (R Z4957 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5218,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,Z6714,Z1086,Z1086⟩,⟨Z2357,(R (R (R Z7777 u44 44) u104 104) u108 108),Z2357,Z2357⟩,Z3708⟩,⟨⟨(R u79 Z335 79),(R Z5395 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u96 Z1427 96),Z6934,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u49 Z2610 49),(R Z4736 u76 76)⟩,⟨⟨(R Z588 u44 44),(R Z5809 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1854,(R (R Z7197 u44 44) u108 108),Z1854,Z1854⟩,Z3086,Z4864⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6371 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2104,(R (R Z7482 u44 44) u108 108),Z2104,Z2104⟩,Z3433,(R (R Z5024 u76 76) u102 102)⟩⟩,⟨⟨⟨Z180,Z5276,Z180,Z180⟩,⟨Z1183,Z6762,Z1183,Z1183⟩,Z2380,Z3765⟩,⟨⟨Z378,Z5469,Z378,Z378⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z6977 u44 44) u108 108),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,(R u49 Z2707 49),Z4760⟩,⟨⟨(R u79 Z660 79),Z6007,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),Z7249,(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,(R u127 Z3153 127),(R Z4904 u76 76)⟩,⟨⟨(R (R Z966 u81 81) u115 115),Z6535,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨Z2146,(R Z7530 u88 88),Z2146,Z2146⟩,Z3496,(R Z5075 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5158 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,Z6616,Z988,Z988⟩,⟨(R Z2214 u44 44),(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3613⟩,⟨⟨(R u65 Z233 65),(R Z5319 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1304 26),(R Z6841 u104 104),(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R Z2475 u44 44),Z3866⟩,⟨⟨(R u65 Z452 65),(R Z5663 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R Z7087 u88 88),Z1765,Z1765⟩,(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128),(R Z4789 u86 86)⟩,⟨⟨(R u15 Z731 15),Z6103,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1940,(R Z7317 u88 88),Z1940,Z1940⟩,(R u127 Z3255 127),(R (R Z4940 u76 76) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5199 u86 86) u102 102),Z88,Z88⟩,⟨Z1025,(R (R Z6679 u44 44) u108 108),Z1025,Z1025⟩,⟨Z2339,(R (R Z7680 u44 44) u108 108),Z2339,Z2339⟩,Z3682⟩,⟨⟨(R Z295 u102 102),(R Z5374 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1393 u95 95),(R Z6903 u88 88),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u114 (R u113 Z2570 113) 114),(R Z4061 u76 76)⟩,⟨⟨(R u15 Z518 15),(R Z5791 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1819,Z7171,Z1819,Z1819⟩,Z3018,Z4812⟩,⟨⟨(R u15 Z759 15),(R (R Z6215 u44 44) u108 108),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2037,Z7422,Z2037,Z2037⟩,Z3341,(R Z4965 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z5238 u102 102),Z152,Z152⟩,⟨Z1095,Z6729,Z1095,Z1095⟩,⟨Z2361,(R (R (R Z7824 u44 44) u104 104) u108 108),Z2361,Z2361⟩,Z3722⟩,⟨⟨(R u79 Z344 79),(R Z5413 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1464,Z6945,Z1464,Z1464⟩,Z2667,(R Z4743 u76 76)⟩,⟨⟨Z618,(R Z5816 u102 102),Z618,Z618⟩,⟨(R Z1868 u108 108),(R Z7205 u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z3097 u44 44),(R Z4872 u102 102)⟩,⟨⟨(R u26 Z875 26),(R Z6380 u88 88),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2113,(R Z7502 u88 88),Z2113,Z2113⟩,Z3449,(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5281 u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z6779 u88 88),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,Z2393,Z3793⟩,⟨⟨(R Z401 u104 104),(R Z5477 u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7000,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z2774 u50 50) u56 56),Z4766⟩,⟨⟨(R Z694 u30 30),Z6019,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1923 u97 97) u117 117),Z7263,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3194,(R (R Z4912 u76 76) u102 102)⟩,⟨⟨Z971,(R (R Z6551 u44 44) u108 108),Z971,Z971⟩,⟨Z2156,(R Z7538 u88 88),Z2156,Z2156⟩,Z3508,(R Z5080 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5086 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z976,Z6568,Z976,Z976⟩,⟨Z2172,(R Z7544 u88 88),Z2172,Z2172⟩,Z3536⟩,⟨⟨Z194,Z5291,Z194,Z194⟩,⟨(R u26 Z1239 26),(R Z6796 u88 88),(R u26 Z1239 26),(R u26 Z1239 26)⟩,(R Z2400 u102 102),Z3813⟩,⟨⟨(R u1 Z415 1),Z5487,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7028 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2806,Z4772⟩,⟨⟨(R u94 Z707 94),Z6044,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1929,(R Z7277 u104 104),Z1929,Z1929⟩,(R u94 Z3212 94),(R Z4927 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5164 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R (R (R Z6635 u44 44) u104 104) u108 108),Z999,Z999⟩,⟨Z2241,(R (R (R Z7613 u44 44) u104 104) u108 108),Z2241,Z2241⟩,Z3637⟩,⟨⟨Z250,(R Z5326 u86 86),Z250,Z250⟩,⟨Z1362,Z6853,Z1362,Z1362⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3876⟩,⟨⟨Z472,(R Z5755 u102 102),Z472,Z472⟩,⟨Z1788,(R Z7100 u104 104),Z1788,Z1788⟩,(R u26 Z2972 26),(R Z4794 u86 86)⟩,⟨⟨(R u79 Z743 79),Z6148,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,(R (R (R Z7378 u44 44) u104 104) u108 108),Z1977,Z1977⟩,(R u63 Z3265 63),(R (R Z4947 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5206 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R Z6688 u44 44) u108 108),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨Z2348,Z7740,Z2348,Z2348⟩,Z3690⟩,⟨⟨Z300,(R (R Z5382 u86 86) u102 102),Z300,Z300⟩,⟨Z1402,(R (R Z6912 u44 44) u108 108),Z1402,Z1402⟩,(R u114 (R u113 Z2575 113) 114),(R Z4273 u86 86)⟩,⟨⟨(R u79 Z551 79),(R Z5798 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1828,Z7185,Z1828,Z1828⟩,(R u63 Z3031 63),Z4836⟩,⟨⟨(R u15 Z767 15),Z6232,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2048,(R Z7454 u104 104),Z2048,Z2048⟩,Z3380,(R (R Z5012 u76 76) u102 102)⟩⟩,⟨⟨⟨Z163,(R Z5249 u102 102),Z163,Z163⟩,⟨Z1155,Z6748,Z1155,Z1155⟩,⟨Z2366,(R Z7832 u104 104),Z2366,Z2366⟩,Z3758⟩,⟨⟨Z365,Z5439,Z365,Z365⟩,⟨(R u94 Z1478 94),(R (R Z6952 u88 88) u104 104),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R u120 (R u114 Z2685 114) 120),(R Z4750 u76 76)⟩,⟨⟨(R u15 Z630 15),Z5845,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1874,(R Z7212 u88 88),Z1874,Z1874⟩,(R (R Z3120 u108 108) u128 128),Z4881⟩,⟨⟨Z923,Z6420,Z923,Z923⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7522 u88 88),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3458,(R Z5057 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z981,(R (R Z6584 u44 44) u108 108),Z981,Z981⟩,⟨Z2182,(R (R Z7549 u88 88) u104 104),Z2182,Z2182⟩,Z3564⟩,⟨⟨(R u1 Z212 1),Z5306,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z6801 u44 44) u88 88) u108 108),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,(R u63 (R u15 Z2420 15) 63),Z3847⟩,⟨⟨(R u65 Z437 65),Z5508,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1712,(R (R Z7048 u44 44) u108 108),Z1712,Z1712⟩,(R u127 (R u120 Z2841 120) 127),Z4779⟩,⟨⟨(R u94 Z714 94),Z6080,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1933,Z7291,Z1933,Z1933⟩,(R Z3224 u128 128),(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5179,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1010,Z6660,Z1010,Z1010⟩,⟨Z2318,(R (R Z7647 u44 44) u108 108),Z2318,Z2318⟩,Z3644⟩,⟨⟨Z263,(R Z5348 u86 86),Z263,Z263⟩,⟨Z1370,(R (R Z6877 u44 44) u108 108),Z1370,Z1370⟩,(R u49 Z2515 49),Z3881⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5764,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1800,(R (R Z7132 u44 44) u108 108),Z1800,Z1800⟩,(R u26 Z2984 26),Z4800⟩,⟨⟨(R u79 Z748 79),Z6176,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,(R Z7399 u88 88),Z2016,Z2016⟩,Z3318,(R Z4953 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5213 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1080,Z6703,Z1080,Z1080⟩,⟨Z2352,(R (R Z7754 u44 44) u108 108),Z2352,Z2352⟩,Z3699⟩,⟨⟨(R u79 Z328 79),(R (R Z5388 u86 86) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1410 26),Z6931,(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u49 Z2597 49),(R Z4733 u76 76)⟩,⟨⟨Z579,(R Z5803 u102 102),Z579,Z579⟩,⟨Z1837,Z7192,Z1837,Z1837⟩,(R u127 Z3063 127),Z4847⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z6343,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z2055 u56 56),(R Z7472 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3395,(R Z5020 u76 76)⟩⟩,⟨⟨⟨Z174,Z5269,Z174,Z174⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z6757 u104 104),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,Z2375,Z3762⟩,⟨⟨Z374,Z5452,Z374,Z374⟩,⟨(R u94 Z1482 94),(R Z6957 u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u120 Z2691 120),Z4755⟩,⟨⟨(R u79 Z648 79),Z5963,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1894,Z7224,Z1894,Z1894⟩,(R u63 Z3126 63),Z4899⟩,⟨⟨Z941,(R (R Z6473 u44 44) u108 108),Z941,Z941⟩,⟨Z2143,(R Z7527 u88 88),Z2143,Z2143⟩,Z3489,Z5069⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z5148 u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z985,Z6608,Z985,Z985⟩,⟨Z2189,(R Z7556 u88 88),Z2189,Z2189⟩,Z3578⟩,⟨⟨(R u65 Z226 65),(R Z5315 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1298 26),(R (R Z6824 u44 44) u108 108),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u127 (R u79 Z2446 79) 127),Z3860⟩,⟨⟨(R u65 Z447 65),Z5616,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1736 u50 50),(R Z7082 u88 88),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R Z4784 u86 86)⟩,⟨⟨Z719,Z6095,Z719,Z719⟩,⟨Z1937,(R Z7312 u88 88),Z1937,Z1937⟩,(R u63 Z3247 63),(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5195 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1019 u88 88),Z6672,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2328,(R (R Z7673 u44 44) u108 108),Z2328,Z2328⟩,Z3663⟩,⟨⟨Z275,(R Z5359 u86 86),Z275,Z275⟩,⟨Z1381,Z6889,Z1381,Z1381⟩,(R (R u49 Z2524 49) u50 50),(R Z3987 u86 86)⟩,⟨⟨(R Z510 u90 90),Z5785,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7158 u44 44) u108 108),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u114 Z3005 114),Z4805⟩,⟨⟨(R u79 Z755 79),Z6204,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2032,(R Z7408 u88 88),Z2032,Z2032⟩,Z3325,(R Z4958 u76 76)⟩⟩,⟨⟨⟨Z141,Z5220,Z141,Z141⟩,⟨Z1088,(R Z6717 u88 88),Z1088,Z1088⟩,⟨Z2358,(R Z7781 u104 104),Z2358,Z2358⟩,Z3710⟩,⟨⟨(R u79 Z340 79),(R Z5396 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u96 Z1438 96),(R Z6939 u104 104),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2647,(R Z4738 u76 76)⟩,⟨⟨(R Z589 u44 44),(R Z5810 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1860,Z7200,Z1860,Z1860⟩,(R Z3094 u44 44),(R Z4868 u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6372 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2107,Z7485,Z2107,Z2107⟩,Z3434,(R (R Z5025 u76 76) u102 102)⟩⟩,⟨⟨⟨Z183,(R Z5277 u102 102),Z183,Z183⟩,⟨Z1185,(R Z6765 u88 88),Z1185,Z1185⟩,Z2381,Z3771⟩,⟨⟨Z380,Z5472,Z380,Z380⟩,⟨(R u94 Z1536 94),Z6980,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u49 Z2719 49),Z4761⟩,⟨⟨Z671,(R (R Z6011 u44 44) u108 108),Z671,Z671⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7250 u104 104),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u127 Z3154 127),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R (R Z967 u81 81) u115 115),Z6539,(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z2153,(R (R Z7532 u88 88) u104 104),Z2153,Z2153⟩,Z3498,(R Z5076 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5159 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,Z6619,Z989,Z989⟩,⟨Z2230,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2230,Z2230⟩,Z3620⟩,⟨⟨(R u65 Z237 65),(R Z5320 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1308 26),(R (R Z6843 u44 44) u108 108),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R Z2476 u44 44),Z3868⟩,⟨⟨Z459,Z5668,Z459,Z459⟩,⟨Z1770,(R (R Z7088 u88 88) u104 104),Z1770,Z1770⟩,(R u49 Z2920 49),(R (R Z4790 u86 86) u102 102)⟩,⟨⟨(R u15 Z732 15),(R Z6115 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1941,(R Z7319 u88 88),Z1941,Z1941⟩,(R u127 Z3257 127),(R (R Z4942 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5200 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1046,(R (R Z6680 u44 44) u108 108),Z1046,Z1046⟩,⟨Z2342,(R (R Z7681 u44 44) u108 108),Z2342,Z2342⟩,Z3683⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z5375 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1394,Z6905,Z1394,Z1394⟩,(R u114 (R u113 Z2571 113) 114),(R Z4063 u76 76)⟩,⟨⟨(R u15 Z519 15),(R Z5792 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1821,(R Z7174 u88 88),Z1821,Z1821⟩,(R u63 Z3019 63),Z4826⟩,⟨⟨(R u15 Z760 15),(R (R Z6216 u44 44) u108 108),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2039,(R (R Z7429 u44 44) u108 108),Z2039,Z2039⟩,Z3351,(R Z4981 u76 76)⟩⟩,⟨⟨⟨Z158,Z5240,Z158,Z158⟩,⟨Z1129,Z6730,Z1129,Z1129⟩,⟨Z2362,(R (R (R Z7825 u44 44) u104 104) u108 108),Z2362,Z2362⟩,Z3733⟩,⟨⟨(R u79 Z346 79),(R Z5414 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1469 u30 30),(R Z6946 u88 88),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2670 u50 50) u56 56),(R Z4744 u76 76)⟩,⟨⟨(R u15 Z619 15),Z5819,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7206 u88 88),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3106,(R Z4874 u102 102)⟩,⟨⟨(R Z887 u50 50),(R (R (R Z6384 u44 44) u88 88) u108 108),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7505 u88 88) u104 104),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3451,(R Z5035 u76 76)⟩⟩,⟨⟨⟨Z190,(R Z5283 u102 102),Z190,Z190⟩,⟨(R Z1205 u56 56),(R Z6786 u104 104),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2395 u102 102),Z3794⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5479 u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7015,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z2775 u50 50) u56 56),Z4767⟩,⟨⟨(R Z695 u30 30),Z6023,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1925,(R Z7265 u104 104),Z1925,Z1925⟩,(R Z3199 u30 30),(R Z4919 u76 76)⟩,⟨⟨Z972,(R (R Z6552 u44 44) u108 108),Z972,Z972⟩,⟨(R Z2162 u44 44),(R (R Z7539 u88 88) u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3514,(R Z5081 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5087 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z977,Z6571,Z977,Z977⟩,⟨Z2179,(R Z7545 u88 88),Z2179,Z2179⟩,Z3546⟩,⟨⟨(R u1 Z200 1),Z5297,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1273,(R Z6798 u88 88),Z1273,Z1273⟩,Z2401,Z3817⟩,⟨⟨(R u1 Z424 1),Z5495,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7029 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2821 63),Z4774⟩,⟨⟨(R u94 Z709 94),Z6063,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1930,(R (R Z7284 u44 44) u108 108),Z1930,Z1930⟩,(R u94 Z3221 94),(R (R Z4928 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5174,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1004,(R (R (R Z6636 u44 44) u104 104) u108 108),Z1004,Z1004⟩,⟨Z2295,(R Z7617 u104 104),Z2295,Z2295⟩,Z3639⟩,⟨⟨Z256,(R Z5340 u86 86),Z256,Z256⟩,⟨Z1364,(R (R (R Z6864 u44 44) u104 104) u108 108),Z1364,Z1364⟩,(R (R Z2503 u108 108) u128 128),Z3878⟩,⟨⟨(R u26 Z475 26),(R Z5757 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1789,(R (R Z7102 u44 44) u108 108),Z1789,Z1789⟩,Z2977,(R Z4795 u86 86)⟩,⟨⟨(R u79 Z744 79),(R (R Z6151 u44 44) u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1978,(R Z7380 u104 104),Z1978,Z1978⟩,(R u63 Z3267 63),(R (R Z4948 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5207 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z6691,(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨Z2349,(R (R (R Z7749 u44 44) u104 104) u108 108),Z2349,Z2349⟩,Z3691⟩,⟨⟨(R u15 Z308 15),(R (R Z5383 u86 86) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,Z6915,Z1404,Z1404⟩,(R u114 (R u113 Z2576 113) 114),(R Z4297 u86 86)⟩,⟨⟨(R u79 Z555 79),(R Z5800 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1830,Z7187,Z1830,Z1830⟩,(R u63 Z3037 63),Z4837⟩,⟨⟨(R u79 Z786 79),(R (R Z6276 u44 44) u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2051 u56 56),Z7467,(R Z2051 u56 56),(R Z2051 u56 56)⟩,Z3392,(R Z5013 u76 76)⟩⟩,⟨⟨⟨Z164,Z5254,Z164,Z164⟩,⟨Z1168,Z6749,Z1168,Z1168⟩,⟨Z2367,(R (R Z7836 u44 44) u108 108),Z2367,Z2367⟩,Z3759⟩,⟨⟨Z366,Z5441,Z366,Z366⟩,⟨(R u94 Z1479 94),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u120 (R u114 Z2686 114) 120),Z4751⟩,⟨⟨Z643,Z5848,Z643,Z643⟩,⟨Z1875,(R Z7214 u88 88),Z1875,Z1875⟩,(R (R Z3122 u108 108) u128 128),Z4882⟩,⟨⟨Z926,Z6428,Z926,Z926⟩,⟨Z2136,(R Z7523 u88 88),Z2136,Z2136⟩,Z3460,Z5058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z982,Z6587,Z982,Z982⟩,⟨(R Z2183 u108 108),(R (R Z7550 u88 88) u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3566⟩,⟨⟨(R u1 Z213 1),Z5308,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z6803 u88 88),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,(R u63 (R u15 Z2421 15) 63),Z3854⟩,⟨⟨(R u65 Z440 65),(R Z5608 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1723,Z7050,Z1723,Z1723⟩,(R u127 Z2852 127),Z4780⟩,⟨⟨Z715,(R (R Z6083 u44 44) u108 108),Z715,Z715⟩,⟨Z1934,(R Z7293 u88 88),Z1934,Z1934⟩,(R u63 Z3232 63),(R Z4932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5183,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,Z6663,Z1016,Z1016⟩,⟨Z2319,(R (R Z7655 u44 44) u108 108),Z2319,Z2319⟩,Z3649⟩,⟨⟨Z267,(R Z5350 u86 86),Z267,Z267⟩,⟨Z1371,Z6879,Z1371,Z1371⟩,(R u49 Z2518 49),Z3882⟩,⟨⟨(R Z507 u76 76),Z5766,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7145 u104 104),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2986 u50 50),Z4801⟩,⟨⟨(R u79 Z750 79),Z6196,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),(R Z7401 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3320,(R Z4954 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5214,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1082,Z6712,Z1082,Z1082⟩,⟨Z2353,(R (R Z7762 u44 44) u108 108),Z2353,Z2353⟩,Z3703⟩,⟨⟨(R u79 Z331 79),(R (R Z5389 u86 86) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1414,(R Z6932 u88 88),Z1414,Z1414⟩,(R u49 Z2598 49),(R Z4734 u76 76)⟩,⟨⟨Z586,(R Z5806 u102 102),Z586,Z586⟩,⟨(R Z1843 u44 44),Z7193,(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z3071,(R Z4859 u102 102)⟩,⟨⟨(R u79 Z793 79),Z6344,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2056 u56 56),(R Z7473 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3397,(R (R Z5021 u76 76) u102 102)⟩⟩,⟨⟨⟨Z177,Z5273,Z177,Z177⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z6759 u44 44) u108 108),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,Z2377,Z3763⟩,⟨⟨Z375,(R Z5464 u102 102),Z375,Z375⟩,⟨(R Z1499 u95 95),(R Z6958 u88 88),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u120 Z2692 120),Z4758⟩,⟨⟨(R u79 Z656 79),Z5991,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1896,(R (R Z7233 u44 44) u108 108),Z1896,Z1896⟩,(R u63 Z3127 63),Z4900⟩,⟨⟨Z948,(R (R Z6475 u44 44) u108 108),Z948,Z948⟩,⟨Z2144,(R Z7528 u88 88),Z2144,Z2144⟩,Z3491,Z5071⟩⟩⟩,⟨⟨⟨⟨Z35,Z5153,Z35,Z35⟩,⟨Z986,(R (R Z6611 u44 44) u108 108),Z986,Z986⟩,⟨(R Z2211 u44 44),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3579⟩,⟨⟨(R u65 Z227 65),(R Z5317 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1302 26),Z6826,(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3861⟩,⟨⟨(R u65 Z449 65),(R Z5624 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1737 u50 50),(R Z7085 u88 88),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128),(R Z4786 u86 86)⟩,⟨⟨(R u15 Z726 15),Z6096,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1938,(R (R Z7313 u88 88) u104 104),Z1938,Z1938⟩,(R u127 Z3253 127),(R (R Z4937 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5196 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1021 u88 88),(R (R Z6675 u44 44) u108 108),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2330,(R (R Z7678 u44 44) u108 108),Z2330,Z2330⟩,Z3675⟩,⟨⟨Z284,(R Z5361 u86 86),Z284,Z284⟩,⟨(R Z1390 u95 95),(R (R Z6896 u44 44) u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u114 (R u113 Z2568 113) 114),(R (R Z4057 u76 76) u86 86)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5788,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7163 u44 44) u108 108),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u114 Z3008 114),Z4809⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z6208 u104 104),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2034,(R Z7409 u88 88),Z2034,Z2034⟩,Z3326,(R Z4962 u76 76)⟩⟩,⟨⟨⟨Z146,Z5221,Z146,Z146⟩,⟨Z1089,(R Z6724 u104 104),Z1089,Z1089⟩,⟨Z2359,(R (R Z7788 u44 44) u108 108),Z2359,Z2359⟩,Z3716⟩,⟨⟨(R u79 Z341 79),(R Z5406 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z6941 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,Z2655,(R Z4739 u76 76)⟩,⟨⟨(R Z590 u44 44),(R Z5812 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7202 u88 88),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z3095 u44 44),(R Z4869 u102 102)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6376 u88 88) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2108,Z2108⟩,Z3436,(R (R Z5027 u76 76) u102 102)⟩⟩,⟨⟨⟨Z186,(R Z5278 u102 102),Z186,Z186⟩,⟨Z1188,(R (R Z6774 u44 44) u108 108),Z1188,Z1188⟩,Z2386,Z3773⟩,⟨⟨Z390,(R Z5473 u102 102),Z390,Z390⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6981,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,Z2753,Z4763⟩,⟨⟨(R Z692 u30 30),(R (R Z6012 u44 44) u108 108),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),Z7255,(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,(R u127 Z3166 127),(R Z4906 u76 76)⟩,⟨⟨(R (R Z969 u81 81) u115 115),Z6540,(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨Z2154,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2154,Z2154⟩,Z3500,(R Z5078 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5160 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z6623,Z990,Z990⟩,⟨(R Z2236 u108 108),(R Z7563 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3632⟩,⟨⟨(R u65 Z238 65),(R Z5322 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u26 Z1310 26) u30 30),Z6845,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,(R Z2477 u44 44),Z3873⟩,⟨⟨(R u26 Z462 26),(R Z5675 u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1771,(R (R (R Z7090 u44 44) u88 88) u108 108),Z1771,Z1771⟩,(R u49 Z2921 49),(R Z4791 u86 86)⟩,⟨⟨(R u15 Z735 15),Z6139,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1942,(R (R Z7338 u44 44) u108 108),Z1942,Z1942⟩,(R u127 Z3258 127),(R (R (R Z4943 u76 76) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5201 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1048,(R (R Z6683 u44 44) u108 108),Z1048,Z1048⟩,⟨Z2344,(R Z7734 u104 104),Z2344,Z2344⟩,Z3684⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5378 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u26 Z1396 26),Z6907,(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u114 (R u113 Z2572 113) 114),(R Z4127 u86 86)⟩,⟨⟨(R u15 Z525 15),(R Z5794 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1822,Z7176,Z1822,Z1822⟩,(R u63 Z3023 63),(R Z4829 u102 102)⟩,⟨⟨(R u15 Z762 15),Z6223,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2041,Z7432,Z2041,Z2041⟩,Z3352,(R (R Z4982 u76 76) u102 102)⟩⟩,⟨⟨⟨Z159,Z5241,Z159,Z159⟩,⟨Z1130,(R Z6734 u88 88),Z1130,Z1130⟩,⟨Z2363,(R (R (R Z7826 u44 44) u104 104) u108 108),Z2363,Z2363⟩,Z3735⟩,⟨⟨Z349,(R Z5417 u86 86),Z349,Z349⟩,⟨(R Z1470 u30 30),(R Z6947 u88 88),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2671 u50 50),(R Z4746 u76 76)⟩,⟨⟨(R u15 Z620 15),Z5833,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7207 u88 88),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3112,(R Z4875 u102 102)⟩,⟨⟨(R (R (R Z911 u81 81) u86 86) u90 90),(R Z6387 u88 88),(R (R (R Z911 u81 81) u86 86) u90 90),(R (R (R Z911 u81 81) u86 86) u90 90)⟩,⟨(R Z2131 u97 97),(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3452,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5284 u102 102),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6791,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,(R Z2396 u102 102),Z3795⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5480 u102 102),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7017 u44 44) u104 104) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2776 u50 50) u56 56),(R Z4768 u86 86)⟩,⟨⟨(R Z696 u30 30),Z6028,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1926,(R (R (R Z7273 u44 44) u104 104) u108 108),Z1926,Z1926⟩,(R Z3200 u30 30),(R (R Z4921 u76 76) u86 86)⟩,⟨⟨Z973,Z6559,Z973,Z973⟩,⟨Z2168,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2168,Z2168⟩,Z3517,(R Z5082 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18487 ok18487)
