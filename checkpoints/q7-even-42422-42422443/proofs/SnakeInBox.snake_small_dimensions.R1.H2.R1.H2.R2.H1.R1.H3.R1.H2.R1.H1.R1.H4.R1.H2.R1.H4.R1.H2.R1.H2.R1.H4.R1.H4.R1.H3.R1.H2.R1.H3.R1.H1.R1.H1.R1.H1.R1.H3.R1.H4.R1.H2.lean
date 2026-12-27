import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s11338 : Store4 := (node (node (node (node (node (lf 90117) (lf 6241869909) (lf 1116998268757737488) (lf 945837293393559572)) (node (lf 1400875) (lf 16175194347) (lf 963869282075574312) (lf 828760195756130354)) (node (lf 35737953558569) (lf 140754468946140) (lf 1135026961187029076) (lf 35737953558569)) (node (lf 12175328519692063694914) (lf 3293509) (lf 122608700784708) (lf 12175328519692063694914))) (node (node (lf 3691192343) (lf 106994141370981130044981282) (lf 5637472280) (lf 828752496087728164)) (node (lf 11142328850567594819598) (lf 16846315699) (lf 1116998268757737516) (lf 7748515317645549535288)) (node (lf 106115288719541) (lf 8658067577) (lf 122605479460884) (lf 106115288719541)) (node (lf 130856783569098) (lf 3539297) (lf 122610311397468) (lf 130856783569098))) (node (node (lf 188431) (lf 15906676933) (lf 864791188308672536) (lf 972867686445547556)) (node (lf 31339638579237) (lf 16712130743) (lf 927840484922605620) (lf 990893080876646456)) (node (lf 68723839311931) (lf 3490065) (lf 122609640030246) (lf 68723839311931)) (node (lf 64327135158341) (lf 3252619) (lf 945837291111497748) (lf 64327135158341))) (node (node (lf 29140078370853) (lf 16040943787) (lf 136347495596056) (lf 107759119400998)) (node (lf 64325524299797) (lf 136905708208312) (lf 9298086860234290741312) (lf 129749620686908)) (node (lf 17248559289) (lf 3440943) (lf 972882535221231672) (lf 17248559289)) (node (lf 1777753) (lf 5637472272) (lf 828743703081713684) (lf 1777753)))) (node (node (node (lf 2483200005) (lf 16980353243) (lf 1135020364117164048) (lf 1062930883705405460)) (node (lf 12483674283) (lf 1974385) (lf 1135007169977434152) (lf 882803391284674610)) (node (lf 66524279136297) (lf 2105591) (lf 9150666042126304673878) (lf 66524279136297)) (node (lf 128657491869899) (lf 3227975) (lf 1004421477716131914) (lf 128657491869899))) (node (node (lf 10330573028833030774806) (lf 133056612319460) (lf 98959536521240) (lf 8707691955289546227748)) (node (lf 1573038) (lf 68727597867093) (lf 1117005965339246636) (lf 8707746009480191049784)) (node (lf 136351858475188) (lf 8658034753) (lf 122606552662052) (lf 136351858475188)) (node (lf 925713) (lf 3260771) (lf 6272631656766815633428) (lf 925713))) (node (node (lf 122058542678170) (lf 7047274535) (lf 1135007169977434136) (lf 990882085760368676)) (node (lf 64325524299827) (lf 16577781943) (lf 963869282075836468) (lf 6979895356)) (node (lf 68723570810925) (lf 3490073) (lf 129757338239014) (lf 68723570810925)) (node (lf 64327403610133) (lf 3187075) (lf 765693308298412052) (lf 64327403610133))) (node (node (lf 88255274414894044026257412) (lf 68727060930605) (lf 1135024762163740696) (lf 118754235842598)) (node (lf 99517816152213) (lf 16980599027) (lf 981897974504915022) (lf 945863681672626244)) (node (lf 614467) (lf 3522871) (lf 1062972119954849848) (lf 614467)) (node (lf 66526426882073) (lf 5637505040) (lf 990873288056471572) (lf 66526426882073)))) (node (node (node (lf 3154255887) (lf 1827031) (lf 138546787287056) (lf 1062939679260983332)) (node (lf 33538124898341) (lf 17248952557) (lf 131948912214056) (lf 97864320352306)) (node (lf 66524816023605) (lf 2056431) (lf 122605478920212) (lf 66524816023605)) (node (lf 1810635) (lf 3162451) (lf 122609103437898) (lf 1810635))) (node (node (lf 1269909) (lf 7047258181) (lf 5637505048) (lf 90166933291044)) (node (lf 102816619602099) (lf 112434676543674628493180980) (lf 136347495596076) (lf 909828286778523704)) (node (lf 33539064487979) (lf 17249018097) (lf 1004421475165995044) (lf 33539064487979)) (node (lf 14631485651) (lf 3309929) (lf 7231862348601457147924) (lf 14631485651))) (node (node (lf 270353) (lf 13282196226605860044900) (lf 105558753935384) (lf 882806686598234150)) (node (lf 33538930286629) (lf 66528306077753) (lf 7600923349557583544374) (lf 115456506216508)) (node (lf 516143) (lf 3260709) (lf 122606955954218) (lf 516143)) (node (lf 64327135043605) (lf 98959536357392) (lf 7231952420594004721684) (lf 64327135043605))) (node (node (lf 15302295717) (lf 13429788191944845590572) (lf 100059182366760) (lf 7969822195638356869162)) (node (lf 101167217803412) (lf 16846250171) (lf 9298140911126400680014) (lf 8117540281008563880010)) (node (lf 1459221259480481796) (lf 3408193) (lf 129757338239036) (lf 1459221259480481796)) (node (lf 8120901657) (lf 138546786959376) (lf 7748515297854340235284) (lf 8120901657)))) (node (node (node (lf 5570453523) (lf 876645) (lf 2953117720) (lf 801730897652367396)) (node (lf 1351112876580225060) (lf 7718199347) (lf 864790088797028396) (lf 990893079265771576)) (node (lf 35737953443865) (lf 2023615) (lf 1004410478975811604) (lf 35737953443865)) (node (lf 1941725) (lf 3318163) (lf 122610042863704) (lf 1941725))) (node (node (lf 1810581) (lf 7315693605) (lf 95663149137944) (lf 882795694703280164)) (node (lf 133053390684339) (lf 7986667575) (lf 1135039055815114796) (lf 972878681561825336)) (node (lf 138001260109979) (lf 3219847) (lf 14965768230) (lf 138001260109979)) (node (lf 48933972369429) (lf 3285391) (lf 738671710534139924) (lf 48933972369429))) (node (node (lf 319523) (lf 7315742763) (lf 1117005965339246616) (lf 118753161871398)) (node (lf 64325255864357) (lf 136905775325369) (lf 864793388674187322) (lf 118755041148988)) (node (lf 1564847) (lf 3162411) (lf 105015306780722) (lf 1564847)) (node (lf 122060287959250) (lf 131948911722512) (lf 7969822183543728963604) (lf 122060287959250))) (node (node (lf 31338833174565) (lf 16175177957) (lf 136347495268392) (lf 8707836073776157229098)) (node (lf 135802102669491) (lf 68727329235005) (lf 1080981565829988436) (lf 8707854113463434182744)) (node (lf 1468229559387742274) (lf 3178821) (lf 1004418178778546244) (lf 1468229559387742274)) (node (lf 51133398278219) (lf 1080962874132037648) (lf 81371645657108) (lf 51133398278219))))) (node (node (node (node (lf 286725) (lf 8389369947) (lf 1135012667535654928) (lf 972858891157831700)) (node (lf 32438747504683) (lf 16175194319) (lf 1135006070465789992) (lf 972875381952970802)) (node (lf 35737953558553) (lf 139105000063196) (lf 1117024657037197396) (lf 35737953558553)) (node (lf 12175328513094792527882) (lf 3342661) (lf 122610311200838) (lf 12175328513094792527882))) (node (node (lf 5838675991) (lf 1925349) (lf 117653515862040) (lf 7453313358275015016484)) (node (lf 16040452267) (lf 16309182643) (lf 1135012667535654956) (lf 7969876246530466807864)) (node (lf 136902151184567) (lf 1056893) (lf 1062972117538930708) (lf 136902151184567)) (node (lf 15973728463) (lf 3162467) (lf 129757338239080) (lf 15973728463))) (node (node (lf 1826977) (lf 15906676901) (lf 100061195714584) (lf 8707836070477622345764)) (node (lf 64325255864371) (lf 16577880279) (lf 8855364995867386429492) (lf 1062950674377801784)) (node (lf 68723570860077) (lf 3277077) (lf 122610042732582) (lf 68723570860077)) (node (lf 46734814781461) (lf 3424633) (lf 81371645394964) (lf 46734814781461))) (node (node (lf 88255274414894044227608610) (lf 16846250155) (lf 138546787287064) (lf 107759924707366)) (node (lf 64324987297813) (lf 1153058410315055288) (lf 1116998268757901376) (lf 7785480252)) (node (lf 1153027620231119008) (lf 3162419) (lf 1004421476508172344) (lf 1153027620231119008)) (node (lf 5973401685) (lf 131948911853584) (lf 882786895388966932) (lf 5973401685)))) (node (node (node (lf 4630683653) (lf 1810651) (lf 119852807913488) (lf 90163980320804)) (node (lf 15704899755) (lf 7584194665) (lf 1116998268757737512) (lf 97864320073778)) (node (lf 66524279136281) (lf 2105583) (lf 9298276023513268551766) (lf 66524279136281)) (node (lf 14832722117) (lf 3293511) (lf 1004423676739420234) (lf 14832722117))) (node (node (lf 1532059) (lf 1876069) (lf 100059182366744) (lf 828752499174735908)) (node (lf 1966254) (lf 68727597867061) (lf 1135020364117164076) (lf 882806689819557944)) (node (lf 136352328261814) (lf 17249050873) (lf 122606552842276) (lf 136352328261814)) (node (lf 102158438020456222141603906) (lf 3309923) (lf 6567779561946705330196) (lf 102158438020456222141603906))) (node (node (lf 2214797329) (lf 6912794663) (lf 102260219002904) (lf 1062939679261524004)) (node (lf 29140480991253) (lf 16577650871) (lf 1080962874132299828) (lf 972888576092618812)) (node (lf 532543) (lf 3178789) (lf 14966226982) (lf 532543)) (node (lf 64327672045637) (lf 3416479) (lf 801722101559345172) (lf 64327672045637))) (node (node (lf 1474725) (lf 13429788193594314408036) (lf 1135026961187029016) (lf 129749620686886)) (node (lf 101716973625493) (lf 16980599019) (lf 1080977167783460942) (lf 990899677946413124)) (node (lf 680003) (lf 3391803) (lf 122607895478328) (lf 680003)) (node (lf 8120901717) (lf 117653515894800) (lf 81370840268820) (lf 8120901717)))) (node (node (node (lf 149535729000462) (lf 1827023) (lf 1135026961187029008) (lf 7969759141945038684196)) (node (lf 59926403964965) (lf 140753663541484) (lf 136347495596072) (lf 1062947376379822130)) (node (lf 31339638497305) (lf 2056415) (lf 1004396185324437524) (lf 31339638497305)) (node (lf 1941707) (lf 3277139) (lf 1004423677276291154) (lf 1941707))) (node (node (lf 1810587) (lf 7047258149) (lf 117653515894808) (lf 90167738597412)) (node (lf 133603213631667) (lf 112434676557187076642734132) (lf 138546787287084) (lf 7969939296925250109496)) (node (lf 94905178124558541550600218) (lf 17249018049) (lf 1004423674189283364) (lf 94905178124558541550600218)) (node (lf 16242098387) (lf 3342697) (lf 7748371182666264117268) (lf 16242098387))) (node (node (lf 532513) (lf 13282160193960349040680) (lf 1116998268757737496) (lf 909828284765110310)) (node (lf 33538930286613) (lf 66528305946681) (lf 9150449851752004452406) (lf 990910671452045372)) (node (lf 1581247) (lf 3309861) (lf 1004410480989077554) (lf 1581247)) (node (lf 1761367) (lf 105557411430416) (lf 828743699994705940) (lf 1761367))) (node (node (lf 30239724216359) (lf 13429788193594314358828) (lf 105557411594280) (lf 972870983906459690)) (node (lf 1499191) (lf 16846119099) (lf 9150666037728258162766) (lf 8707836095766389784658)) (node (lf 11953940565910645915652) (lf 3440961) (lf 14966227004) (lf 11953940565910645915652)) (node (lf 16711885015) (lf 864790088797028368) (lf 8117450179329202356244) (lf 16711885015)))) (node (node (node (lf 83418980840614172431630340) (lf 876647) (lf 98959536488472) (lf 801730901410463780)) (node (lf 1351139265865949226) (lf 16577880275) (lf 1116992771199516716) (lf 101162049568824)) (node (lf 66524816023593) (lf 1958111) (lf 1004413777510744084) (lf 66524816023593)) (node (lf 129757137682628) (lf 3440993) (lf 1062972122102333528) (lf 129757137682628))) (node (node (lf 120957017735316) (lf 7852564549) (lf 864790088797028376) (lf 7969939285930133831716)) (node (lf 133053390700723) (lf 16712130803) (lf 810743596075876398) (lf 8707836081472738623544)) (node (lf 1126004372998078618) (lf 3252619) (lf 122608700391462) (lf 1126004372998078618)) (node (lf 51132995625029) (lf 3375473) (lf 828743699055034388) (lf 51132995625029))) (node (node (lf 352291) (lf 7181262891) (lf 117653516222488) (lf 120952453562406)) (node (lf 64325255864341) (lf 141303956054201) (lf 9298122885732774887482) (lf 120953259130940)) (node (lf 11806492703664705601568) (lf 3391789) (lf 122607895019576) (lf 11806492703664705601568)) (node (lf 1108007568621101266) (lf 136347495104528) (lf 8117396136133673811988) (lf 1108007568621101266))) (node (node (lf 57727112241189) (lf 16980517101) (lf 864790088797028392) (lf 8707854088174666743850)) (node (lf 135252682408119) (lf 68726792364093) (lf 1117010363385823316) (lf 1062968267100749912)) (node (lf 1777861) (lf 3195205) (lf 1004423676336767044) (lf 1777861)) (node (lf 138003542139091) (lf 1116991671687872528) (lf 909808496374530068) (lf 138003542139091))))) (node (node (node (node (lf 548869) (lf 8389369941) (lf 113255335444496) (lf 990873289667346452)) (node (lf 90068884478223274941366282) (lf 16175194287) (lf 864791188308672552) (lf 97863514685490)) (node (lf 66524816023607) (lf 140754468831452) (lf 1135039055815114836) (lf 66524816023607)) (node (lf 12175328519691862294538) (lf 3162439) (lf 129757338239046) (lf 12175328519691862294538))) (node (node (lf 5838921751) (lf 1990885) (lf 136347495235608) (lf 7969822192339821985828)) (node (lf 130854635823274) (lf 68727597867123) (lf 113255335444524) (lf 8117450199120411656248)) (node (lf 136902151184565) (lf 8658067521) (lf 105013293514772) (lf 136902151184565)) (node (lf 925775) (lf 3195235) (lf 14966227048) (lf 925775))) (node (node (lf 1564827) (lf 15369543845) (lf 1080963973643681816) (lf 972867687250853924)) (node (lf 33538661834789) (lf 16577880247) (lf 9150512901047276126260) (lf 1062950674914705464)) (node (lf 35738221977645) (lf 3326229) (lf 122610311200806) (lf 35738221977645)) (node (lf 64327135158293) (lf 3449251) (lf 6789167512429386874900) (lf 64327135158293))) (node (node (lf 88255274378863047984037892) (lf 15772246187) (lf 1080981565829988376) (lf 115456506216486)) (node (lf 101716973740197) (lf 140754200232120) (lf 1135012667535818816) (lf 8117513256112264724548)) (node (lf 565315) (lf 3424567) (lf 1004423675531460664) (lf 565315)) (node (lf 8120901719) (lf 105557411594256) (lf 945837291111677972) (lf 8120901719)))) (node (node (node (lf 4630814725) (lf 2072797) (lf 131948912214032) (lf 882795691481808932)) (node (lf 15704998059) (lf 13577380161132323242088) (lf 1080977167783411752) (lf 909824989048946738)) (node (lf 35737953542185) (lf 2105567) (lf 9298276025712291807322) (lf 35737953542185)) (node (lf 1663173) (lf 3195211) (lf 122609103339594) (lf 1663173))) (node (node (lf 1794203) (lf 7315726437) (lf 102258474057752) (lf 972867685371576356)) (node (lf 1966272) (lf 112434676557187077582389332) (lf 117653516222508) (lf 972878680487936056)) (node (lf 136352328261812) (lf 17249050865) (lf 122606552924196) (lf 136352328261812)) (node (lf 102158438020455122562727954) (lf 3178857) (lf 6789140490831622602772) (lf 102158438020455122562727954))) (node (node (lf 4362346521) (lf 16510730471) (lf 1135009369000722456) (lf 97864319909926)) (node (lf 64324987412517) (lf 2039929) (lf 1135006070466052148) (lf 972892974139195452)) (node (lf 516155) (lf 3195173) (lf 1004403883382341674) (lf 516155)) (node (lf 51132995510293) (lf 3383707) (lf 801722105317441556) (lf 51132995510293))) (node (node (lf 1867941) (lf 13429734148749317144620) (lf 1117024657037197336) (lf 801734199945347114)) (node (lf 101167217918100) (lf 16980599003) (lf 1117005965339295822) (lf 107759925002308)) (node (lf 1613893) (lf 3440955) (lf 122610311200828) (lf 1613893)) (node (lf 5973385241) (lf 131948911886352) (lf 1062930883168141332) (lf 5973385241)))) (node (node (node (lf 3422724115) (lf 761945) (lf 1117024657037197328) (lf 8117333094534983532580)) (node (lf 59927477723179) (lf 7852679251) (lf 1135026961187029032) (lf 882806686598266936)) (node (lf 66524279119913) (lf 2023663) (lf 1004400583371014164) (lf 66524279119913)) (node (lf 1810629) (lf 3424599) (lf 122609640210514) (lf 1810629))) (node (node (lf 1319061) (lf 7852630117) (lf 136347495268376) (lf 7748515306650433257508)) (node (lf 102266796671155) (lf 8121147479) (lf 1117010363385823276) (lf 945857084602859576)) (node (lf 102816351084699) (lf 17248952513) (lf 122606553202724) (lf 102816351084699)) (node (lf 16242131155) (lf 3178861) (lf 7969732111551181389844) (lf 16242131155))) (node (node (lf 1581217) (lf 13282196222757368004648) (lf 113255335444504) (lf 972878680487821350)) (node (lf 64325524332597) (lf 66527500640313) (lf 9150666024534118629430) (lf 118754235842620)) (node (lf 1564859) (lf 3326245) (lf 1004423675128807474) (lf 1564859)) (node (lf 12618104419557713788950) (lf 113254932348944) (lf 7453313349478921994260) (lf 12618104419557713788950))) (node (node (lf 10847144907794660253730) (lf 16175177963) (lf 5637505064) (lf 990885382684377130)) (node (lf 31339772796967) (lf 68727329366109) (lf 9298276019115222040654) (lf 990907374527807570)) (node (lf 11953940565910645915652) (lf 3506497) (lf 122608700407876) (lf 11953940565910645915652)) (node (lf 16644776150) (lf 927840484519739408) (lf 882786897804951572) (lf 16644776150)))) (node (node (node (lf 10182981059645083369476) (lf 942187) (lf 100059182333976) (lf 828752495416639524)) (node (lf 1433647) (lf 16577880243) (lf 927847081589604396) (lf 1062950674377441336)) (node (lf 66524816023577) (lf 9445859000902036996286) (lf 1004418175557320724) (lf 66524816023577)) (node (lf 5302214727) (lf 3490145) (lf 122610311299164) (lf 5302214727))) (node (node (lf 221207) (lf 7852564517) (lf 927840484519739416) (lf 945846089486581796)) (node (lf 1482805) (lf 16712130791) (lf 819754093865517108) (lf 972878682367131704)) (node (lf 1126004372998013082) (lf 3285391) (lf 14965850150) (lf 1126004372998013082)) (node (lf 64327672045651) (lf 3277173) (lf 81367887298580) (lf 64327672045651))) (node (node (lf 417827) (lf 15906726059) (lf 119852807913496) (lf 6979813414)) (node (lf 33538661720085) (lf 140754200477912) (lf 9298276008120105762874) (lf 1062970465587003452)) (node (lf 11806492703664705568800) (lf 3359023) (lf 1004413779926663224) (lf 11806492703664705568800)) (node (lf 135254830153943) (lf 98959536488464) (lf 828743702276407316) (lf 135254830153943))) (node (node (lf 57728185999399) (lf 1135039063399416036) (lf 927840484519739432) (lf 828760191998033970)) (node (lf 135252682399922) (lf 1153060609606910172) (lf 1135024762163740756) (lf 135252682399922)) (node (lf 1769668) (lf 3227973) (lf 122608700686404) (lf 1769668)) (node (lf 9224371956933029609626) (lf 1135006070465789968) (lf 8117513229723985657876) (lf 9224371956933029609626))))) (node (node (node (node (lf 155659) (lf 1567320846287716436) (lf 1117005965339246608) (lf 81371645935636)) (node (lf 90068884532266470469812234) (lf 16040714415) (lf 1116992771199516712) (lf 97864319991858)) (node (lf 31339772715033) (lf 2105595) (lf 1135043453861691476) (lf 31339772715033)) (node (lf 14698537163) (lf 3211591) (lf 14966227014) (lf 14698537163))) (node (node (lf 84628054252200188107210772) (lf 1990891) (lf 138546786926616) (lf 828752498369429540)) (node (lf 16174817455) (lf 68727597867109) (lf 1080977167783411756) (lf 882806689014251576)) (node (lf 105565532897460) (lf 1056889) (lf 122605479559188) (lf 105565532897460)) (node (lf 647185) (lf 3228003) (lf 129757338304620) (lf 647185))) (node (node (lf 1826971) (lf 7047274567) (lf 1116992771199516696) (lf 8707854084876131860516)) (node (lf 33538661834773) (lf 16577781975) (lf 9298086853637220974644) (lf 107759119401020)) (node (lf 68723839311917) (lf 3424537) (lf 14966128678) (lf 68723839311917)) (node (lf 51133264076821) (lf 3506553) (lf 8707628896098669903892) (lf 51133264076821))) (node (node (lf 88255274414891845003001860) (lf 1941613) (lf 1117010363385823256) (lf 990910671452045350)) (node (lf 101716973740181) (lf 8389615675) (lf 9298140903429819285568) (lf 945863680867319876)) (node (lf 581699) (lf 3506487) (lf 122607895380024) (lf 581699)) (node (lf 5973401625) (lf 113254932512784) (lf 972858889278554132) (lf 5973401625)))) (node (node (node (lf 5033517067) (lf 1827035) (lf 136347495596048) (lf 972867685371396132)) (node (lf 128655344124075) (lf 16175194349) (lf 117653516222504) (lf 990889782341763122)) (node (lf 35737953542169) (lf 2056439) (lf 1004392886789505044) (lf 35737953542169)) (node (lf 15906611403) (lf 3244363) (lf 1062972121162809418) (lf 15906611403))) (node (node (lf 14698373275) (lf 7852597349) (lf 105557411594264) (lf 990882084149493796)) (node (lf 92487031301390908245950482) (lf 112434528969722038816768052) (lf 119852807913516) (lf 7969903268128231079992)) (node (lf 1531963) (lf 17249050817) (lf 1004413778584485924) (lf 1531963)) (node (lf 133055538446547) (lf 3211625) (lf 738671706776043540) (lf 133055538446547))) (node (node (lf 270361) (lf 66528037642281) (lf 927847081589604376) (lf 101159096746022)) (node (lf 64324987412501) (lf 66528306077785) (lf 9150666023434607001652) (lf 115455700910140)) (node (lf 516151) (lf 3227941) (lf 1004423674591936554) (lf 516151)) (node (lf 64327672045589) (lf 1080977167783411747) (lf 828743699323617300) (lf 64327672045589))) (node (node (lf 15302295717) (lf 13429788193594314407980) (lf 1135043453861691416) (lf 7231952432688632627242)) (node (lf 99517749035156) (lf 16846315707) (lf 1135020364117213262) (lf 990910671452045382)) (node (lf 1459221260487139394) (lf 3350935) (lf 14966128700) (lf 1459221260487139394)) (node (lf 66526426865689) (lf 136347495268368) (lf 81371645575188) (lf 66526426865689)))) (node (node (node (lf 5570207763) (lf 1585337443753328672) (lf 1135043453861691408) (lf 6789203550022498926628)) (node (lf 59927477723173) (lf 7852679219) (lf 1135043453861691432) (lf 972878680487854136)) (node (lf 66524279119897) (lf 2023647) (lf 122605479100436) (lf 66524279119897)) (node (lf 1941701) (lf 3244381) (lf 122609640308818) (lf 1941701))) (node (node (lf 1810593) (lf 7315693637) (lf 138546786959384) (lf 882795693897973796)) (node (lf 133053122248883) (lf 8121147447) (lf 1135026961187029036) (lf 8117540271112959230008)) (node (lf 138001260109995) (lf 3187075) (lf 122606553301028) (lf 138001260109995)) (node (lf 133055538446547) (lf 3244397) (lf 8707601874500905631764) (lf 133055538446547))) (node (node (lf 303139) (lf 7315742795) (lf 1080977167783411736) (lf 1062950674377408550)) (node (lf 31339638464533) (lf 113643749955258445950812216) (lf 9298276005921082507318) (lf 1062968266563715132)) (node (lf 1564855) (lf 3162407) (lf 122607492726834) (lf 1564855)) (node (lf 1108007568621101266) (lf 5637341200) (lf 7748461254658811691028) (lf 1108007568621101266))) (node (node (lf 10847144912192706764834) (lf 139104396091621) (lf 117653515894824) (lf 8117540263416377835562)) (node (lf 93696104730989123407757334) (lf 68727329366077) (lf 981902372551442516) (lf 115456506396754)) (node (lf 1468229558850871362) (lf 3547567) (lf 1004413780731969604) (lf 1468229558850871362)) (node (lf 1794139) (lf 98961684070416) (lf 882786898610257940) (lf 1794139)))) (node (node (node (lf 1474709) (lf 876611) (lf 105557411561496) (lf 7231952429390097743908)) (node (lf 11142112669538808283150) (lf 16846315731) (lf 963875879145439276) (lf 101162854875192)) (node (lf 66524279021593) (lf 2105473) (lf 1004423673115541524) (lf 66524279021593)) (node (lf 14899863754) (lf 3514795) (lf 1062972122370768988) (lf 14899863754))) (node (node (lf 221199) (lf 6778560549) (lf 98961684070424) (lf 8117540260117842952228)) (node (lf 33538930286643) (lf 16712130775) (lf 7600923348458071916596) (lf 8707854095871248138296)) (node (lf 35738222026797) (lf 3318163) (lf 122609103093798) (lf 35738222026797)) (node (lf 51132995624981) (lf 3309941) (lf 882786895388786708) (lf 51132995624981))) (node (node (lf 1351717) (lf 16040943819) (lf 131948912214040) (lf 945863679390810150)) (node (lf 64325524299813) (lf 140754200477880) (lf 9150512907644345892928) (lf 120954064437308)) (node (lf 12953526433) (lf 3408175) (lf 1004418177973239864) (lf 12953526433)) (node (lf 135254830145746) (lf 113254932480016) (lf 8707691946493453205524) (lf 135254830145746))) (node (node (lf 57728185999397) (lf 7584210991) (lf 98961684070440) (lf 7969822200036403380274)) (node (lf 1515577) (lf 140754468946156) (lf 1117012562409111636) (lf 1515577)) (node (lf 1663051) (lf 3260741) (lf 1062972120760156228) (lf 1663051)) (node (lf 1810525) (lf 864791188308672528) (lf 945837292588253204) (lf 1810525))))))
set_option maxRecDepth 524288 in
private def p11338 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14840b580190aae0c3418b84c5015e0b7c279c0e7003d13b60e0848489a707e417a8500878f0f1c1bf44cf81aa15ba262c20f061a0c5c2cc82dd03ca13fa00dc01b0705121e107821308d709940c4441d8796165420e8195007211ac2be81c30a4111ae20e831b061a0664149846a890b0f2c2ca446b842611540d2845e888f084410781b688830c4c1868300883b0c4c18683010b3a10742ce820f08d6081422e441d840608042314415801a002c29a86170a410f2e108820f03610d6616f80ae85e708441e58358827b0b34057402f85e600bc09e44078752094a1fdc33105ba0f3618a829287970b340fa42e984ae0a2c136401b85d2006a1a5c2cb03bd0a6611e829700ce0174172834a8033006414c81ac87930ca404343c584b209b2031c06304d90e1e123825283070e1c0c1410585ea04121e1c067073a05c21c5c38b02990f061cc82ae873f0e7c12943a384660e8c09743a1854602ea175c2eb003507a60ab8153024d07560f481d485730e74060429d85420a72012c2b9004a03da0eac023056a07521b6c35d06d90da61b483a0877f07c40f3850a877b013c01443bb805604f21dcc4ed034e103a1dbc3b7082a069c27943b7835206942034287850e068a038c0e900e10ebe12e808a807b00f4099434986920d9a1d5c02b00750ea633e837a843f055410f43a7874e0fec0d3817509890e9e26781a907f50a0e14183cc874b0b0c18e429d853a0c721d1c255073f19f41a6439d86aa0e0a1cdc225016d0dde01180288487090c03841fd805a07f20c3c187005e0bcc0fe436f83460c540ee4271850a0a4a0d5c2f1029905d614181a282bb0a0c1494151854602e2082c16504e104060828100829f05940ba414b82ce1a02097c057025d021e0a5815c80b7016c04340f7829e03da03bc05900ed02860a880a0813f054404f418382d2060a033c05700cd01a602b806882e305940b8416f82ca05ba0bbc16702ed05ae0b581aa86d30ddc1b44341873e0d021a4c39f06910d561b78354872b0f141ca436b87960daa1adc3cb06b50e661dc83bc872f0f041cb438f87820e3a1c8c3c9072108861d48220870b0e9c1104381874a08820a6c3ab044104ce0a68132830b05a40c2418182d206020d6c16b03590cbe0a9832e836f0a8c0db434382ca0d0a052c1590149067e109819e8347084c0d140fb82ae03ea07ec15701f9077e10881de83bb08440ee41d78422075a0ecc21103b1058e0a9816283fb083c0fe41db8422076a1b2c02706c70e6c1a3c3c5068d0d761e2836486b30abc0b982f1077d04ee1ac813a82e705940b9435986b217040e8865e86b307140e085be86af0714372435383a207143734351878a0f0a082c35106a6107c082841c86a70474085848486a3047c084811b08810916122806c868b181437581c30de9040e15181b28203040c080413b8b8619940e186628233055409d4103868a04640818486868b122c08384d28203111c212810108a502be10881f480bb0174057432f865e058a19ec24300d90cee1dd835c827b055409e433984ca023219bc23104a905d611b817485e30e641c0406f848a01ba175c11f055d0ba61b7834485670acc195831c85cb0f241b142e183c6079c23142b385d60ba411441a184260682120c39f073908ae0aa82f105020c720bcc2a3016d04be1198066806b00d435c407585ca0c241704065865a0bf2031c1d3069d00d634b80650caa016435e822b006a189403d800d01be1a8c12086bb0672025c031403580ca15842b182450d46002c2ec8031806200d402440658caa1af411582230ac2158c09780650d4605e431282430d760d44338808b011a027434b8075043f00ac024407585ee1ab432a8059048e059c01a81710bb20de41be837f01c2074419b833b067a087c1ab83b7077a09ac03a824f05650d46097865500ca1a8c0bc862504861aec12c86ad02ce1af41158697012a0bdc138c17104e20cfe1be81d387820eda0bcc65500b21af4115807b06a2019a032c0590456091412086250d7601ec37e8064825f1ab40bc86a3025e0914312412f8d5a05e435182410d760d2c19b83a306b20d5c32a8059048e059c35e822b044a01ec03b80f3075e19c412c809304420a5c33f80bb025e021c007818d0d5d05e61a9833f07020d2c19b8385048e059c35e822b044a05e40b981d3038206cc35943af8d5a091c32a834b066e0d5c02c807b00ea0274111808a8673195403d822b069a0ce41d786ad0e07091c14582528e031aec37ec0970d2d087e12b86af03a2087c10e819106861adc1bf82f5078f0cf41de82b086a3037c34b43438476002c0e8817483b70b2c0ed401d803a0d44139c3b9068509be1a4839f078d0866139821904dd086e10d82528c2b092400182550dfa0d5a0d0c28703410c1604a861486070c0c1838304879b084c0d04085812a02121c5c39907150eee1e683ba8dff0cdc1c240038006092403a46fd87920eb21c6c3c906b10e1e1c3838c810b000c000825901090e4e19e8392800b0014340c24702ed19f619c83ae870f0ce41c3461781d601aa233c3c906ad056e0a5815a818707b40f581e308cd030602b8064817f02fc33e80c30c66030434340bf8c2e035405f80d10c35030e06180d90c3119f633e86178d02032406f86168d0318ac06286808cfb187433e80cd0d3d) (ReplayFast.packedGroup 6 0x10c035833d017a167c122822d0af6002c20e80f50b420dfc286839900e20ac207ac0f50b41007600c82330a2200742bd81190516065c2cf4119803a15ec0c6858b036e094c1d686ff0b0606740a5401d847e003400e8511057103d60e080f4803b0074289854e81eb0f2c2c9401d8b4208f418980470ada037c04b859f075e0974046809d0a8a04642238593003206dc03d801d01ea159416886150745007606f823d0a16071400e4513812215b2285c017002a142a288c019020b01ec082450d852e0a54285c555088e164a0d6c295035914260918162872f0afc0f981dc872b0a3c18e435186620a4a194c33105af0afc16e418584ae061214dc29f05360c720adc14702b50756199812502c5009e01182b50652021c1b98347072a0d4401381d5038a0b5a103c397040d0cee19c80a481430cec05041c383861bb2188c311060e0a4a283c2cb01f5125635c862500f61952238c47100fe01f430744718c8201e433444238846125423843d1867e05ba061c0c307a213a60f884e8895b10c40f384ac8867078c0f684328a0b01ec0e145018daa196403d862c872f0e5c1be43c3847e00341e141c38dee070c30344ff8382074427f807b0bfd130e261807b06a61bb2278c4ff09e216e227fc1c103a216ca261c5b10b7e01ec2fa44658986117c0f18464898707b426144fb884207c424944f98ba217840e085d689eb01ec1d144f389e607440e186b489e71aac0e286a089e3070c31e44ed8c6a16c40e28638890f024436b42a3854606d2228c48703e21142253c23f094d11460f5845089d70c2c18a82de87a313ec0f38460821f0f440878401022e0f4a087c10f02220f6a1e8c3a707e604741e843f987f207c40f2846489d3079422d44e782f6066a269c10f074d12c626984b108690d8e1b1821689c700ac058811884c3098404544d383d612c421844cf81c2191224cc02d03690aa615482ab087d10a624c811d022210a224cc42f022e12621f3c1a9034a0f9a262c323040a085a261c1e709f105ce0068172896307b40f884b089730bec17b86c0896b07c4193826f805209bc16b4067801a019a253c00d057112560f8842285730ae417e40c1801203021d4c337075205ba1fcc46d03ce14221f1c4c3034e0fe21efc3e3034a0f7a243c45303da138a238c1e50865108e21a81e70969105e085811f08e110562388479021610620d5c1ab068510360d384a6880f092412983ad0762119c178800302e10e6e203817080bb005402e43818586077214cc0cd05310d96116870285d308b417442fd847e0bf21acc1050a8d0bf60068170829b08c4006814c85e70b2c0ee425f84be0622157c29d0171009e026802682c701540b1405d852e017200ec009003a019a09ec4eb034e1032082c3cb0a8204142a581c1037a0abc29d410586b2150c08280430a5204f41e585410466152c14a82fd0a760d9417942fd8a960f2c2a08313061a083c0c68195032e14fc2a2854905fa134a09ec54b01be14e2082c54b020a0e0429d8365046205cc1bf8399079615041ac8543052a04f4070853887030d640bd854286cb002c00680430a510d661ac81e102f90d6610a82af832a1512082c3cb020a150209ec13d055d0c5e21181e3084108be0e282ae836f091c124853c829b01fc0334105838a152a07ac4f300ad03a6274820509e1015e29380570a460064021850f01d2065c28c40e9846600340b8838306aa06dc03380df0a2d015e00c80430a1e08cc074852700ae146c243818d0a26064428c80930a3e003408240578086143c02b8019046603a41b2852701ea05a41c281d3070219f4145825104d6053417a8519032a147a0dbc07b0a2103a612b82590a36121c289404381d2149c07480f5003208bc1b28043032206540cc851b0a32148c0b48257051606dc1c0814d06b106de02c8510829b0e140a681d305e209ac154816e81eb08441078295052e14740db851481d300e4021c313061a0cf417e833d008603a42d385a105f615ca074c0e905ea0be42b840e98b3e01c617b856c8087131419e8019061a0c5c30b82df008616842b282d10aca0c5c07d854509ae03d42aa80e9073601c2021c30d062e185c16f801900860f2c25c8417082a080428344178032084c0fc84950ae60b4427a81a7082d125600c831b061a133c2d38591090e12542a844cf85a206f428344b98ab6157c25c81f90ab912e62b4801906360c34243854d092b0a4c04a828b0971010e0218617061a058c107850d09ce0f2c20a84950ad606f42804495841e046c24a44c58086011c01d44ab834e12aa156c19d0559121611980c0883b08c40b844158b2e0b442af439184ba02321b2c2490a2102be16780af0b110d6633e8250855b092c0bb4019803215f40ca859d055a169418d8313061a084c0cb85a305fa0a4c17a84ef034a1412156c5a5079616540de81950b3900662d284ed00320ab420a8566855b0ab42cc830d062e03fc1ac42ad8032003429a800b0a42169411d830d062e078416e816f06fe0e6420a856705a6133c15783a7052e03a42ab4019883a006416680af03e2166200cc5a5090a0a5400c823b02e60dfc1cc82ad06ca0e442d182f70add0e460cc859c86cb07e417a858d0326168a00cc019090905ae011804f03ce0c8c1b282168033169411d817306f20e4414a81ad002e)) (q (ReplayFast.packedGroup 6 0x27e214843509a61282024c09f009105060a0842e859303a40464141886e0504216411b82361874305807d0c61046e08d807f00f21972154c2c105b9009e2398479083211dc013847482bb0a4c0ae825e8237193c03d869a822b11741018462821b0aa408d810d022a114a08dc11b074d0b1e163824c858b194430f807b0d4d0b0e03e807f0c19046e08f811b08750afe18483cc856703ec07e80e50259096e006824900f606ea0c1c4870cf1003e12d800f033a060c156429f8836107c088842482ab0414077401b83a2006a02bc1550092015c14f416582ca06ca0ebc23f009105e60bc81d6855f07340bb42a582ee07441a2429f85de08a204fc09f058e08a2027c04f07a50a760d2840485370ce42734297852e07340e786aa852f1a940e886c08397072c2ed423f85920b14114422b8116088c03640598456016437182d30da9016616882d50db1001e02c8249000d08ae34f869b059e1a5a110c32b05fd087e187830705bd084e01b80330071084618284ca83f31a7c07185ce837708c41cd41b781b618ca002c231033a00140b841ad81c61b620b4c105016d001e11a825702d207e414a838504420e3c1c98006835700bc15140a181420b0c2d741858a0e040a0bbc2a502ee18040e585f082ef06ec0de85f682e70afc0f982e2803300641af40838032020a0b3c019055d059600c829a820b006414e40e98032087a018c019006102be00c82b280af0064115404980320c7201cc0190091007618b81ed03ce123a00cc17300ae061400c801d046206dc005841d06f619f401c80e90b1e0a2c12882cd015e1642074c039003a002c00c841d06f21bfc0db80e9051604142c240e9807203a400c853d00b2007411881b7001610741bd867d04a20df40e981650b0a161c12b81ab04d503a600e800b003210741bc86ff055a0d6201cc0e9067a00e400e800b003210741bc86ff02ce0ab42964167803a002c00c841d06f21bfc0db853d020b06740bb40398032041401c40e9803200e419e81050a5d00e600e800b0072107400c403981d20dec33e8039003a00640db823104a614dc00c828b067a169a074c03906f619f4074801d042200640db833706ca0b3416781f50b360cf429840e9803a08ec1bd867d007214b400c81b704a60a2c19e8584807300e41e1801d82ce03a40ca801c82cf059c07481990039059e2ba81850aee059c2c083610afe08d412b819d06360c341098019052606dc14583cf053d061607481910039059e0b281670ae900e60d680390a6e15cc06e81730a4d00e601c81ad0a56038c0c24039835a03a400e80df01c200e428741ad817a01aa0c2c51702e703a401c801c80bb0d0c1bc82e5002a0a5c02e823b0686006c1bf810b0781019e11f80d700cd001e0c280070359019e0b9839d00cd006e1a1800b00350d8e00484f4840b12cc10184ae8403081410084b681d30d8c10980e90402080c107c4ef034e1042074c20f04260d9c0d380e886cf102c102841286c707fc2204361852a0a5c2bc84470aa50d7e148839486bb09d413c822884cb099424981ed0849053e11d81cb05ea0f1c0a742eb886612b2058c4e301620d72161c633019e18620ebc1d705e60b0c05b429f871605da139c0db073209cc17541d583aa0d42023c5dd00f616b2022c045008d046614f811886bb0c3c07e4323846e09aa15ac0230646047c15a84b5077a0be41b1432f88e21252194c1eb09890c8632b86c300f618a2189c249046601ec12a430583520fda173c31506160b72165c2bd04990ae6310819d0c450a9e1b48024842f0c8c10b42a58bfa17cc0e0834483570a9c15281aa85630c540ef42a98226047c1d3424b866a058a023c0470639019e11f8066818b037c06e860280ef092c03b40a1818a0282146c055065d09fe13f86dd0cea024c317427f84fe0c14323427f8122025c33d41af853e06ba13dc1f30651032602a803a818f031c06f80a0818f031c2dc80c90b55031e06380e10c35045e08b847a84cb07ac27d403f807e16d2127c40d07d908660d3848c83ab0c5418582e2830f0f4410c4149801605c2099c231080d03de0d38456819b0b2c07e40cb84ca022a062c0cd01be038c2e540a18142032c06e8686814317bc06285cc813f08441d24083853a02ea01fc03f039e071c322403f8c92072431f40118106117c053801108c2075421f843104f6118c0a4803f084210e42218073087e1084218806100d6182a01ec33302c500460088163066a0ac2008c03d0242110c15880a70021020e0d483d6807b10c413d82a8802303fc15b827b08c60c8421c84310022117c04f842107ae116c274807300a2009401e8367089609040d3821708aa07fc101818708b90046218827b08c60c8421c826904fe1084039824f00220284146403f86661422008c01107ad00f60a182e7010600f401f804102660db407b427b84f6029c158c3d70352117a13dc0ab047b09ec1068302813f118c2108431047a0cd40b180ff014e10e41eb8011084210c402a82110242110c15b8073007a087c225403d8286020c173809f06c20d7c1ae836b007a03da154c463084208f621f82a900c20524035863283f70484283411983f606ba073c4f309f10136073812c804f013401340f5847e08cc35340718492094a021c1f106e60d1c08e80230779007600e85330032) (ReplayFast.packedGroup 6 0x1122018c029006102be0ad816304960c2c057415b815a02a414280a482af00a401c4149837a1a7c34c82f50d39040e00c8102820b0b0c1624045820a01120a1c28b0c4d04ee02683a682470a5411740b1816202aa00dc0db003502fe091861b017e0034344813b0246186c05f800d0d121934348824900f608cc1458253075a1bfc34582ad031a1a3205fc64d0d220924091861b00f608cc05f86930516094c1d98355090a025c34340bf8246186c348864d00f604640cb86890786048c05f413b832e1a4a091c06b024603b42ac803082470cf434985590d0e048c04a806d0c2e19b4111808d0056032401b803881930324020412380d61a4c12286890d2208b434380eb0b9a048c1be81d3028604ec347414383220ba4346413b85f6073406641238292173208cc1970021033611b828b030d02be05280aa81070cc402d404f8056013a022c045016d01ce02a81530071016e16f829305760af41ae405384b2016a028c1850355013e04680a4809706240cd402580f21982009c0530025008e25583f080330bcc0bc401380a2013a008c08300220cac00c817d0106033400f801103d2090c16c802301560a1c06f802500260862012c1af036208240eb402384ee0a3c0574011810601041998011003307cc16b4011810601041998123019a007c0f48243059a03fc0088019004a008c05581b302b605da012c28f02ca05a40bb81c302ae04ec05081ff056605aa00cc47f014205a4147827c8023020c066817d00820ccc091801f03d2090c07f81e105b20464053828f003205940b481770142004425e84bb09920fdc0258073004a0d241bb4119803e090c01181b3016e02840098210803307fc0538019051e04640b48013014212f425d84cd09920fdc03982a7028505ae241841b02d612020adc18f0341056626081a707ed033604181250081020e06a817d0106010405383af0199020e01480310082079c147829100520cf40aa835d051e00a4148833d01de020c05383af049a0c3c1dd413d8cb60b84317412f8db21b340e285e6825b04bc119839e81f30c940ad40d5832e03540be40e1803e013206fc13d03520a7206cc0e7038601f409d40d787ce093a06ac33d015a07d406a819901ae048402a8153006200e40b080ef075600b404182a30561035e07880ab02b200c206ac0d5015a015400f8199007600ac1c880cc81ab066405681f5003e0a3402a8163004600ec184802d036a077a069c12d01f210fa026c04d01a3034406981b70b5d034e06a80d30b71013602680df0c5603842d6404986120122068c0d701a203642f740c5835a031426785b481c717a431780e30dbd06b62f381ad0c5906e60dc81c90da104e611883a880430adc010826e815f0b2c05740cd819a04a207cc1f1074d011607c8139008a00e20f5c6310c5a0b3c31940cd83ea0334017834a83b70a841dd4139807204e405c41af85da06ba0a8c1db018500be151802f02a1001e092800680930c3c18a83190091079e0908040835706ac1d041e585ce05a4050413f827e09b20e1c1c306a617fc0e085f4839f11f40d383dc825704ac20a41cb89d60a4a0dec4b90d8a0be435f418389d60d420a1c051042d050614b85d10396178209fc33f02e104de1ed81a708b101a623481e508dd018e11c806300d104b60f583a6822b04541f7412b839e10d4084842a81630a1c10c40938162060c04b80930ce502c60588642824f0a1c0554115834e12a207ec0a304c102c630980950c5900a60a98028810f0ccc19880ac809b07e430e40418082001c021c24502f901060208007067a02b415f82ae8083001c16d833d018d001e003802982b202a2013c11503ce0b52011c2270449004e0118156800f001c0968013015a0cc4063402382760b8c1144013800e02b40968127051e0cc416082cb06ba041407e4007800e004c09582f302f604dc05680a9050a0a7c058833a8027001c13d80ac800f02a40f6812b015a04dc15f804d062203fc1388285063e0cb405280b104260ce427381fd018606c400986d50cb21b2c36b86d905a61b3400386d28027004c011802709b2050c272402785ca025c37c86fb037a1bca011c053010e04fc0a384dd09b6010c2264013804e050400983e50942128c24f804b0569004e029808706e60dd41a3834100520104011801307d504de0f681370159055e27884ec826f0a44147812b04f209d4054823f02ae013409b80a48453130c09d41ed83da02b419880a9018e0a1413c8275020a08a20f6c03101dd06960d281a90811078e0f181ed08d10b9631d85b5038a1912171c4ff0a090b8603d86da818f02a413880ac8143031c05042dd85c213f216ac4fd040613da152c1a70939098e1e981a7089d03de13181a901ed0a7e109819a839f105c083849a837f041c26b4177854a05dc0e781be84fb12440d483e0822f0f8c0d481a507e90436086829f022e047608e84d2822f045c24541a183420862131c3d9034a0f520ebc32b0601055e0ab81d680bb074402e413784c604dc0464229859608a2112c22504f908661ef821903520f7a169c6d90bce073c36940cf87d2069c252404d81f6013407e405d819e017215ac1e505690ace1248362801f19dc3778667001e1bc2157c2b30255037e06e80df0bc106fe0df82af0dd104de09b80ee854b0d14152835702ed))) (q (q (ReplayFast.packedGroup 6 0x5e00b801b81fe022c00386c703a200843184017800e1b1c045805d0d0a005c367820b0545005e00b80710d35005e01180070d8e0d0c1bf839906f2119c00581c5002e0a5406d801b04e6048c085865d00ee1b22011c23b046a1b1c0cb86e08043017c34d811b00cd004e009808d0042008c125810c8047092c009800d011a010c01084b108a2034c0a2826500c21872010c04903a9004e12580bf011a027c0108013023a043c09b81a7022210f2009c0130046008403280f906e20d6c0a3817b010a02a418580a50102026c04c86950d3603243274065811a08f4048808d00d60382010c04906220084032809c8043078404f8089064e098c009808d011e02cc0d384bf00421342059c3f307fe00861558020813f0cc4042409d89c2069c2014091898e069c1fe40238092060c12580490622008c032c20d00c9008e05f808d013e004c011408f80920afc07d4023820a0454067802307920dd41208328811b00d401880f0811310040d384de810f012415f4085818e01260cb80488107037c1db81ef01ed01a61df806880fb078c16e401d803a0e5c1324075812e001a02cc33500b101be044809280b7021404540198242006202cc0fd0525015e018813880a7089c059808e80a3108c283812a801f003c055402182160082024c01102f900ee02a802d006200ea023c161008100d6035804b008e08f401a40478662016c0e54035806a01ac19e804b04960afc025833d048a00c414380fb0262040400082970292083a01ac06b009605aa012c2a9004900ae03e832080230044020803501520a3c14880a504ba023413c8083005607d201ac0ad002300d40bd8010806b05ec018833d01e2013401a808702e613ac07781a302b203640e740358496035200cc0bb019500560a18628801f0a1c06b400780620914003817b01e2003a003c015072e01bc003801f011605ec0cb8131031a067c1fd8018804f071c0134019803214040584019803a04f40e380de802b00540bd8029018607641c08498802b0054037817b0a0205ec03780bd0daa18b432c80b1051204b4004803101150056037817b002a007c00c8103018604bc062821102ea056200ac01f011605ec0378035014207ac06980090db21a0c00a812901e6140414c4035874e02840628103025e03441dc82150506062c071400f80b201d409d40038006003a006c0350d72011c351800d0d7619540648048808f00d4024805105121ae4119818d032e1abc0ca86bb0d6e011c3564051806a049c06b806d0c4a065c3804047833a011c32a83890559003600681970d45003635c800d0d76014431280c90ca9014601a806c801b00d4006804980da1892006c05f001a02441bd867d0d72195412d80530625011605a81db016d00de05e8045009900ae163804900ad000e1008204800300042e88197000217442ee818d032a04fa000c0030bbe05b42ee85d10b7603242d68267005601ac2e280010b9e03b417b8095019a0144073402b8bbe05342e8822d00da088c04680010056055c2e78037013a0bdc2ed819b028211ac0b781f7040d05362e885ad019216ea09fc5db0bbe17542e9828b045a067402383890295011e12b838f03a60604101826a80070cf402381970ba20cf400185ac827301541d5413383c2054202dc197051e0cc4008805a808b0114050412f811606e40974105854a0f92002c2c5020a001203ec07d00f201fc335407d8c9601f4308403982f60044020816102be055c016802b0066139c0ae833901560a1c12f80a4805300a401c404580520112012c029004904c6014821281df00a40b240eb80520552072c02902cd034620781a90a05032e077804b01d902fe14380a8813b0a1c065819e8117022c2f181950bd2022c2f1817b042a179a045c5bd0bd6092406880bf0bda0a2c036806b0446012c00080ed0b9e0b4403e81390266070404e85e501160142068c5bd017e17b42d785eb01930a2c12d40bf832e17ac19e85af0466178c006817107060d5400885cf01a20532048c2fd02e208c43134047808e16ea042c085012e02442e340858b6e02542d4406f809601ba01cc04102be00e2038c06b0097091419e804102a60a7c075804102be01b401c8223005602340c880c902b600b40b0818902ba049a012c0bd03c900160128636800701341e140018b8600041d686ff000a17dc2fc82ad031a17ea000c607000216e400186070bf200042dc8233070e0a2405840058c0e00042dc823302da012c30480110bc201fc2fc8247000a09541c38053859a0a2406a40058bf2012c3048607075a0ec437f82f1000a064c2fd404b809600040b485b8809700042dc8607094e000e03d85c28003181c19e860905160cf412285f7000202ac04e80ad00da088c30385250b86000c2f0815f00720a1c019802d0095000e03e813280030cf43048607045a0a2412285f700da088c00085c90b86092402985e100fa06ec03883ad0456119c04e800280a7022c053804080030cf43048607045a0a24035813f000202142f085ef01ca025405f83c502620ed41c68052810b04fc19e86090c0e08b414480ff0bde02541e283b5071a021404e816b849602a209fc33d0c12181c1168289048a17dc12c813f012a17ba0b4c0970bdd04b6124812c82c7058c21384890216125a0b1c163037e11ba0b1c11f0212) (ReplayFast.packedGroup 4 0x4c4074829a803b01f4134801c8007000c058400f8006003a016c00301ed00a60018116804f000c06f40238006035a00ec00308c9006e00183f8802f000c236401380061112006c00309a9002600180aa800f02b4001c035000e05d41cb8331003603f4140823d009200c40428013026200e401d81890006024c02d802704fd000e1758002800f004c0388017010e05d411e80490082011c01480a700b2006c1dd8281005a00cc0c484e7001201bc001400581d60062000c007001a012400286a70d52187c07a8001012e1a52000c28b00620004060834f069a074c33e821b04d900360038035067a1aa4006866f001e025434a400d806a01b411580fd015a088c0278072800f09140bd8007059a003400ac01501860dbc0414015810e0022003c007003900260ee80c2800f06340038013004602c2003c049000e0054313822d02fe0ae4310824704a20eb437f814a800f001c03a825702fe00c4000800901ba067c1f380628047194c311807b0d6100760bd8049001a00ac00e402180920c0c110821f0042057c019815680430cac042401b80920a4a00bc0490621002e00386c700621b8c0b6800b0d3600e40be400b8116006c00b80db000e1b1c1a1837d03a6002c19e86e10db6001c3638267029e0bd4181821d06460a2405582870349)) (q (ReplayFast.packedGroup 3 0xbc0998044801305840af8033017a02840128129001602e407280a300a500160088031002e05f40028007024a00240258287002a009c0ca803e800b0014001400b826a055a002c00b00020464008805f000e0024018803500260494002801901460e040618093001d004e0048287002e0184011400b80f201fc07f805f0022012401586690016025c003803d01fe0142006c003001a047c0848012800b00b40b0815f006e001400b40358262015a016c04d01e2005a014c009050e00b200bc009050e00a2000c001002205b40be400d801a041c00b403380e201b41118007015e01541644011800e004401c8055015e) (ReplayFast.packedGroup 2 0x1400380290006044c0004007800a003c0038003002200040198049065e00ac005800d04d20a34004400d8036141c0064009800e058c00480688017001c010833302e60072004c1fb002d001600280bd003e01040b080110066031405080250012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11338 : (runProg 5 (evenMask 217) (s11338,get4 s11338 0) p11338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116 h122
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u4 := (R u68 Z141 68)
  have u6 := (R u70 Z247 70)
  have u72 := (R u88 (R u70 (R u68 Z391 68) 70) 88)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u67 := (R (R (R (R u68 (R Z188 u66 66) 68) u72 72) u76 76) u84 84)
  have u100 := (R (R (R (R u68 (R Z193 u66 66) 68) u72 72) u76 76) u84 84)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u78 := (R (R (R u70 (R (R Z294 u66 66) u69 69) 70) u72 72) u86 86)
  have u102 := (R (R (R u70 (R (R Z296 u66 66) u69 69) 70) u72 72) u86 86)
  have u14 := (R u78 Z671 78)
  have u38 := (R u102 Z1924 102)
  have good : Claims4 f s11338 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u48 Z2349 48),(R Z4857 u72 72),(R Z7162 u122 122)⟩,⟨Z1023,(R u127 Z2834 127),(R Z5229 u84 84),(R Z7577 u122 122)⟩,⟨Z1399,(R (R Z3226 u94 94) u122 122),(R Z5846 u106 106),Z1399⟩,⟨(R Z1892 u38 38),Z3639,(R Z6568 u122 122),(R Z1892 u38 38)⟩⟩,⟨⟨(R u15 Z518 15),(R u49 Z2524 49),(R (R (R Z4930 u76 76) u84 84) u106 106),(R Z7229 u99 99)⟩,⟨(R Z1154 u24 24),(R u113 Z2956 113),(R Z5371 u86 86),Z7646⟩,⟨Z1421,(R u63 Z3265 63),(R Z6160 u116 116),Z1421⟩,⟨(R (R Z2027 u71 71) u104 104),Z3764,(R Z6700 u122 122),(R (R Z2027 u71 71) u104 104)⟩⟩,⟨⟨(R u15 Z735 15),(R u113 Z2573 113),(R Z4980 u76 76),(R Z7284 u116 116)⟩,⟨Z1290,(R u127 Z3051 127),(R Z5559 u106 106),(R Z7684 u122 122)⟩,⟨Z1504,Z3397,(R Z6272 u83 83),Z1504⟩,⟨Z2144,Z3854,(R Z7062 u83 83),Z2144⟩⟩,⟨⟨Z875,(R u113 Z2739 113),(R (R Z5040 u76 76) u106 106),(R (R Z7359 u83 83) u116 116)⟩,⟨Z1307,(R (R Z3121 u116 116) u122 122),Z5731,(R (R Z7730 u94 94) u116 116)⟩,⟨(R u88 Z1650 88),Z3539,Z6474,(R u88 Z1650 88)⟩,⟨Z2242,(R (R (R Z4777 u72 72) u84 84) u106 106),(R Z7117 u122 122),Z2242⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u102 Z2382 102),(R Z4882 u72 72),(R Z7172 u122 122)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2859,(R Z5246 u84 84),(R Z7596 u122 122)⟩,⟨Z1403,(R u127 Z3249 127),Z5860,Z1403⟩,⟨(R (R Z1923 u69 69) u97 97),Z3645,Z6612,(R (R Z1923 u69 69) u97 97)⟩⟩,⟨⟨(R Z590 u4 4),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z4938 u76 76) u86 86),Z7236⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),Z2977,(R Z5395 u86 86),Z7650⟩,⟨(R (R Z1444 u76 76) u84 84),(R u63 Z3271 63),(R Z6172 u83 83),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z3771,Z7038,(R u48 (R u40 Z2050 40) 48)⟩⟩,⟨⟨(R u79 (R (R Z757 u71 71) u75 75) 79),(R u49 Z2598 49),(R Z4990 u76 76),(R Z7289 u122 122)⟩,⟨Z1295,(R u127 Z3062 127),(R Z5566 u106 106),(R (R (R Z7702 u94 94) u99 99) u116 116)⟩,⟨Z1518,Z3437,(R Z6288 u83 83),Z1518⟩,⟨Z2152,Z3866,(R Z7081 u122 122),Z2152⟩⟩,⟨⟨Z889,Z2768,(R Z5046 u76 76),(R (R Z7389 u83 83) u116 116)⟩,⟨Z1322,(R u127 Z3151 127),(R Z5818 u106 106),(R Z7758 u122 122)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3579,Z6488,(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2252,(R (R (R Z4792 u72 72) u86 86) u106 106),(R Z7124 u94 94),Z2252⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R u127 (R u79 Z2446 79) 127),(R (R Z4888 u72 72) u106 106),(R Z7186 u83 83)⟩,⟨Z1081,(R u88 Z2900 88),(R (R Z5295 u84 84) u106 106),(R (R Z7631 u116 116) u122 122)⟩,⟨Z1407,(R u127 Z3254 127),(R Z6108 u83 83),Z1407⟩,⟨(R u102 (R u70 Z1959 70) 102),Z3697,(R Z6628 u122 122),(R u102 (R u70 Z1959 70) 102)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R u49 Z2544 49),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R Z7245 u94 94) u116 116)⟩,⟨Z1262,Z2990,(R (R Z5401 u86 86) u106 106),(R Z7664 u116 116)⟩,⟨Z1452,(R u127 Z3295 127),Z6216,Z1452⟩,⟨(R (R (R Z2131 u73 73) u97 97) u106 106),Z3799,Z7043,(R (R (R Z2131 u73 73) u97 97) u106 106)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z2668 u36 36),(R (R Z5005 u76 76) u106 106),(R Z7333 u83 83)⟩,⟨Z1299,Z3086,Z5600,(R (R Z7722 u94 94) u122 122)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3493,(R Z6348 u122 122),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2156,(R (R Z4737 u72 72) u76 76),Z7108,Z2156⟩⟩,⟨⟨(R (R (R Z915 u66 66) u81 81) u86 86),(R Z2778 u38 38),(R (R Z5195 u84 84) u86 86),Z7429⟩,⟨(R (R Z1340 u94 94) u122 122),(R u127 Z3165 127),Z5831,Z7808⟩,⟨(R (R Z1735 u36 36) u38 38),Z3615,(R Z6528 u94 94),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u48 Z2261 48),(R (R Z4798 u72 72) u86 86),Z7131,(R u48 Z2261 48)⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R u49 Z2510 49),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z7216 u94 94)⟩,⟨(R (R Z1097 u6 6) u24 24),(R u49 Z2932 49),(R Z5329 u86 86),(R Z7639 u94 94)⟩,⟨Z1411,(R u127 Z3259 127),Z6132,Z1411⟩,⟨(R u102 (R u70 Z1970 70) 102),Z3756,(R Z6680 u116 116),(R u102 (R u70 Z1970 70) 102)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R u49 Z2548 49),(R (R Z4959 u76 76) u106 106),(R Z7256 u122 122)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u63 Z3037 63),(R Z5416 u86 86),(R Z7679 u116 116)⟩,⟨Z1492,Z3320,(R (R Z6252 u83 83) u94 94),Z1492⟩,⟨Z2140,Z3823,(R Z7052 u122 122),Z2140⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R u49 Z2707 49),(R Z5034 u76 76),(R (R Z7348 u83 83) u94 94)⟩,⟨Z1303,Z3107,(R Z5656 u106 106),(R (R Z7726 u94 94) u122 122)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3517,(R Z6446 u122 122),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2237 u75 75) u99 99),(R (R Z4748 u72 72) u76 76),Z7113,(R (R Z2237 u75 75) u99 99)⟩⟩,⟨⟨Z972,(R u102 Z2791 102),(R (R Z5206 u84 84) u86 86),Z7481⟩,⟨Z1371,Z3196,(R Z5840 u106 106),Z7844⟩,⟨(R (R Z1789 u3 3) u36 36),Z3632,Z6548,(R (R Z1789 u3 3) u36 36)⟩,⟨Z2300,(R Z4823 u72 72),(R (R Z7144 u99 99) u122 122),Z2300⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u48 Z2351 48),(R Z4858 u72 72),(R Z7166 u122 122)⟩,⟨Z1025,(R u127 Z2840 127),(R Z5234 u84 84),(R Z7583 u94 94)⟩,⟨Z1400,(R (R Z3228 u94 94) u122 122),(R Z5850 u106 106),Z1400⟩,⟨(R Z1894 u38 38),Z3641,(R Z6588 u99 99),(R Z1894 u38 38)⟩⟩,⟨⟨(R u15 Z519 15),(R u113 Z2526 113),(R (R Z4931 u76 76) u84 84),Z7230⟩,⟨(R u88 Z1159 88),(R u113 Z2958 113),(R Z5372 u86 86),Z7647⟩,⟨Z1427,(R u63 (R u48 Z3267 48) 63),Z6164,Z1427⟩,⟨(R (R (R Z2028 u71 71) u99 99) u104 104),Z3765,(R Z6704 u116 116),(R (R (R Z2028 u71 71) u99 99) u104 104)⟩⟩,⟨⟨(R u79 Z746 79),(R u113 Z2574 113),(R (R Z4984 u76 76) u106 106),Z7285⟩,⟨Z1292,(R u127 Z3056 127),Z5563,(R Z7685 u116 116)⟩,⟨Z1509,Z3417,(R Z6276 u83 83),Z1509⟩,⟨Z2145,Z3860,(R (R Z7067 u83 83) u122 122),Z2145⟩⟩,⟨⟨Z886,(R u113 Z2744 113),(R (R Z5041 u76 76) u106 106),(R (R Z7361 u83 83) u122 122)⟩,⟨Z1308,(R Z3122 u116 116),(R Z5736 u106 106),(R (R (R Z7731 u94 94) u116 116) u122 122)⟩,⟨(R Z1655 u94 94),Z3553,Z6476,(R Z1655 u94 94)⟩,⟨(R u48 Z2243 48),(R (R Z4781 u72 72) u84 84),(R Z7118 u94 94),(R u48 Z2243 48)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u102 (R u78 Z2383 78) 102),(R (R Z4884 u72 72) u106 106),(R (R Z7177 u83 83) u94 94)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u40 Z2871 40),(R Z5266 u84 84),(R (R Z7604 u99 99) u122 122)⟩,⟨Z1404,(R u127 Z3250 127),Z5862,Z1404⟩,⟨(R u102 Z1955 102),Z3649,Z6616,(R u102 Z1955 102)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z2541,(R (R Z4939 u76 76) u86 86),(R Z7237 u122 122)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z2978,(R Z5396 u86 86),(R Z7651 u122 122)⟩,⟨(R (R Z1445 u76 76) u84 84),(R u127 Z3291 127),(R Z6192 u94 94),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2104,Z3773,Z7040,Z2104⟩⟩,⟨⟨(R u15 Z763 15),(R u49 Z2610 49),(R (R Z4995 u76 76) u106 106),(R Z7290 u116 116)⟩,⟨Z1296,(R u127 Z3063 127),(R Z5569 u106 106),(R Z7707 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3488,(R (R Z6292 u83 83) u122 122),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2153,Z3875,(R Z7096 u94 94),Z2153⟩⟩,⟨⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u86 86),(R Z2774 u38 38),(R Z5050 u76 76),(R (R Z7395 u83 83) u116 116)⟩,⟨Z1328,(R u127 Z3152 127),(R Z5820 u106 106),(R Z7765 u122 122)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3591,(R Z6492 u122 122),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2254 48),(R (R Z4793 u72 72) u86 86),(R (R Z7125 u94 94) u116 116),(R u48 Z2254 48)⟩⟩⟩,⟨⟨⟨(R (R (R Z374 u4 4) u6 6) u24 24),(R u127 (R u79 Z2447 79) 127),(R Z4897 u72 72),Z7197⟩,⟨Z1083,(R (R Z2906 u104 104) u116 116),(R (R Z5296 u84 84) u106 106),(R Z7632 u122 122)⟩,⟨Z1408,(R u127 Z3255 127),Z6112,Z1408⟩,⟨(R u102 (R u70 Z1960 70) 102),Z3703,Z6660,(R u102 (R u70 Z1960 70) 102)⟩⟩,⟨⟨(R u78 (R u70 Z706 70) 78),(R u49 Z2545 49),(R (R Z4946 u76 76) u86 86),(R (R Z7247 u94 94) u122 122)⟩,⟨Z1274,Z2991,(R (R Z5402 u86 86) u106 106),Z7673⟩,⟨Z1471,(R u127 Z3297 127),Z6220,Z1471⟩,⟨(R (R (R Z2133 u73 73) u97 97) u106 106),Z3800,Z7047,(R (R (R Z2133 u73 73) u97 97) u106 106)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z2670 u36 36),(R Z5010 u76 76),(R Z7335 u83 83)⟩,⟨Z1300,Z3087,Z5606,(R Z7723 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3495,Z6412,(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2189,(R (R Z4740 u72 72) u76 76),(R Z7109 u99 99),Z2189⟩⟩,⟨⟨Z922,(R Z2779 u38 38),(R (R Z5197 u84 84) u86 86),(R Z7439 u94 94)⟩,⟨Z1341,(R u127 Z3166 127),Z5835,Z7835⟩,⟨(R Z1736 u36 36),Z3616,(R (R Z6532 u94 94) u122 122),(R Z1736 u36 36)⟩,⟨(R u100 Z2276 100),(R Z4815 u72 72),Z7133,(R u100 Z2276 100)⟩⟩⟩,⟨⟨⟨Z483,(R u49 Z2514 49),(R (R Z4923 u76 76) u84 84),(R Z7226 u122 122)⟩,⟨(R (R Z1100 u6 6) u24 24),(R u113 Z2952 113),(R Z5350 u86 86),(R (R Z7640 u94 94) u116 116)⟩,⟨Z1412,(R u127 Z3260 127),Z6140,Z1412⟩,⟨(R (R u102 Z1971 102) u104 104),Z3760,Z6684,(R (R u102 Z1971 102) u104 104)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R u49 Z2549 49),(R Z4968 u76 76),Z7278⟩,⟨(R (R Z1287 u73 73) u81 81),(R u127 Z3045 127),(R Z5424 u106 106),Z7680⟩,⟨(R Z1496 u94 94),Z3322,(R Z6256 u83 83),(R Z1496 u94 94)⟩,⟨Z2141,Z3826,(R Z7056 u83 83),Z2141⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R u49 Z2719 49),(R (R Z5036 u76 76) u106 106),(R (R Z7349 u83 83) u94 94)⟩,⟨Z1304,Z3116,Z5697,(R (R Z7727 u94 94) u116 116)⟩,⟨(R Z1630 u24 24),Z3528,(R Z6452 u94 94),(R Z1630 u24 24)⟩,⟨(R Z2238 u75 75),(R (R Z4749 u72 72) u76 76),Z7114,(R Z2238 u75 75)⟩⟩,⟨⟨Z974,(R u102 Z2793 102),(R Z5224 u84 84),Z7484⟩,⟨(R (R Z1392 u75 75) u83 83),Z3197,(R Z5841 u106 106),(R Z7848 u122 122)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z3633,Z6556,(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2327,(R Z4824 u72 72),(R Z7151 u122 122),Z2327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u48 Z2360 48),(R (R Z4876 u72 72) u106 106),(R Z7169 u122 122)⟩,⟨Z1046,(R u127 Z2841 127),(R Z5236 u84 84),(R (R Z7585 u94 94) u116 116)⟩,⟨Z1401,(R (R Z3229 u94 94) u122 122),(R Z5851 u106 106),Z1401⟩,⟨(R Z1896 u38 38),Z3642,(R Z6596 u99 99),(R Z1896 u38 38)⟩⟩,⟨⟨(R u15 Z531 15),(R u113 Z2527 113),(R (R Z4935 u76 76) u84 84),Z7233⟩,⟨(R (R Z1181 u71 71) u83 83),Z2966,(R (R Z5390 u86 86) u106 106),Z7648⟩,⟨Z1433,(R u63 Z3268 63),(R Z6166 u122 122),Z1433⟩,⟨(R u48 (R u40 Z2038 40) 48),Z3767,(R (R Z6708 u116 116) u122 122),(R u48 (R u40 Z2038 40) 48)⟩⟩,⟨⟨(R u79 Z749 79),(R u113 Z2577 113),(R Z4988 u76 76),(R Z7286 u122 122)⟩,⟨Z1293,(R u127 Z3057 127),Z5564,(R Z7687 u122 122)⟩,⟨Z1511,Z3420,(R Z6280 u83 83),Z1511⟩,⟨Z2146,Z3861,Z7070,Z2146⟩⟩,⟨⟨Z887,(R u113 Z2745 113),(R Z5044 u76 76),(R (R Z7387 u83 83) u122 122)⟩,⟨Z1316,(R (R Z3123 u116 116) u122 122),(R Z5737 u106 106),Z7755⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3575,Z6480,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2248 48),(R (R Z4788 u72 72) u86 86),(R Z7122 u94 94),(R u48 Z2248 48)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u102 (R u78 Z2394 78) 102),(R (R Z4886 u72 72) u106 106),(R Z7178 u83 83)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R Z2881 u24 24),(R Z5289 u84 84),(R Z7611 u122 122)⟩,⟨Z1405,(R u127 Z3251 127),Z5868,Z1405⟩,⟨(R u102 (R u70 Z1957 70) 102),Z3663,(R Z6620 u116 116),(R u102 (R u70 Z1957 70) 102)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R u49 Z2542 49),(R (R Z4940 u76 76) u86 86),(R Z7243 u94 94)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),Z2986,(R (R Z5397 u86 86) u106 106),(R Z7655 u99 99)⟩,⟨(R (R Z1446 u76 76) u84 84),(R u127 Z3292 127),(R Z6200 u99 99),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2108,Z3793,Z7041,Z2108⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z2645 u83 83) u99 99) u116 116),(R Z5001 u76 76),(R (R Z7331 u83 83) u122 122)⟩,⟨Z1297,Z3071,(R Z5571 u106 106),(R Z7718 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3489,Z6304,(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2154,Z3881,(R Z7106 u122 122),Z2154⟩⟩,⟨⟨(R (R (R (R Z913 u66 66) u81 81) u84 84) u86 86),(R Z2776 u38 38),(R Z5054 u76 76),(R Z7422 u122 122)⟩,⟨(R (R Z1337 u94 94) u122 122),(R u127 Z3153 127),(R Z5821 u106 106),(R (R Z7767 u116 116) u122 122)⟩,⟨Z1712,Z3593,(R Z6520 u94 94),Z1712⟩,⟨(R u48 Z2255 48),(R (R Z4796 u72 72) u86 86),(R Z7126 u94 94),(R u48 Z2255 48)⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),(R u48 (R u40 Z2465 40) 48),(R Z4901 u72 72),Z7198⟩,⟨Z1085,(R u49 Z2920 49),(R Z5306 u84 84),(R Z7633 u94 94)⟩,⟨Z1409,(R u127 Z3257 127),Z6120,Z1409⟩,⟨(R u102 (R u70 Z1968 70) 102),Z3719,(R Z6664 u116 116),(R u102 (R u70 Z1968 70) 102)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R u49 Z2546 49),(R (R Z4950 u76 76) u86 86),Z7251⟩,⟨(R (R Z1282 u73 73) u81 81),(R u63 Z3024 63),(R Z5406 u86 86),(R Z7677 u122 122)⟩,⟨Z1490,(R u127 Z3299 127),(R Z6224 u116 116),Z1490⟩,⟨(R (R (R Z2134 u73 73) u97 97) u106 106),Z3810,Z7048,(R (R (R Z2134 u73 73) u97 97) u106 106)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z2671 u36 36),(R (R Z5029 u76 76) u106 106),(R Z7338 u83 83)⟩,⟨Z1301,Z3091,Z5650,(R (R Z7724 u94 94) u116 116)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3496,Z6436,(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2212 u47 47),(R (R Z4743 u72 72) u76 76),Z7110,(R Z2212 u47 47)⟩⟩,⟨⟨(R Z940 u3 3),(R u102 Z2782 102),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z7440 u94 94)⟩,⟨Z1343,Z3194,Z5837,(R Z7839 u122 122)⟩,⟨(R Z1737 u38 38),Z3618,(R Z6536 u99 99),(R Z1737 u38 38)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z4818 u72 72),(R Z7134 u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨(R Z484 u14 14),(R u49 Z2518 49),(R (R Z4924 u76 76) u84 84),(R Z7227 u94 94)⟩,⟨Z1129,(R u113 Z2953 113),(R Z5365 u86 86),(R Z7641 u94 94)⟩,⟨Z1413,(R u127 Z3263 127),Z6148,Z1413⟩,⟨(R u40 Z1978 40),Z3762,(R Z6692 u116 116),(R u40 Z1978 40)⟩⟩,⟨⟨(R u15 Z731 15),(R u49 Z2550 49),(R Z4971 u76 76),(R Z7282 u122 122)⟩,⟨Z1288,(R u127 Z3049 127),(R Z5514 u106 106),(R Z7681 u122 122)⟩,⟨(R Z1497 u94 94),Z3324,(R (R Z6260 u83 83) u99 99),(R Z1497 u94 94)⟩,⟨Z2142,Z3847,(R (R Z7057 u83 83) u94 94),Z2142⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R u113 Z2733 113),(R (R Z5037 u76 76) u106 106),(R (R (R Z7350 u83 83) u94 94) u116 116)⟩,⟨Z1305,(R (R Z3118 u116 116) u122 122),Z5707,(R Z7728 u94 94)⟩,⟨(R Z1631 u24 24),Z3536,Z6464,(R Z1631 u24 24)⟩,⟨(R (R Z2240 u75 75) u99 99),(R (R Z4770 u72 72) u84 84),(R Z7115 u116 116),(R (R Z2240 u75 75) u99 99)⟩⟩,⟨⟨Z979,(R Z2801 u86 86),(R Z5227 u84 84),(R Z7567 u94 94)⟩,⟨(R (R Z1393 u75 75) u83 83),(R Z3224 u122 122),(R Z5842 u106 106),(R (R Z1393 u75 75) u83 83)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),Z3635,(R Z6560 u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨Z2345,(R Z4825 u72 72),Z7159,Z2345⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z2373 u14 14) u38 38),(R Z4881 u72 72),(R (R Z7171 u116 116) u122 122)⟩,⟨Z1048,(R u127 Z2852 127),(R Z5245 u84 84),(R (R Z7587 u94 94) u122 122)⟩,⟨Z1402,(R u127 Z3248 127),(R Z5852 u106 106),Z1402⟩,⟨(R u102 Z1899 102),Z3644,(R (R Z6600 u99 99) u122 122),(R u102 Z1899 102)⟩⟩,⟨⟨Z588,(R u113 Z2534 113),(R (R Z4936 u76 76) u84 84),(R Z7235 u116 116)⟩,⟨(R u88 Z1217 88),Z2976,(R Z5394 u86 86),(R Z7649 u116 116)⟩,⟨(R (R Z1441 u76 76) u84 84),(R u63 (R u48 Z3270 48) 63),(R Z6168 u122 122),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z3769,(R Z6712 u122 122),(R u48 (R u40 Z2039 40) 48)⟩⟩,⟨⟨(R u79 Z750 79),(R u49 Z2597 49),(R Z4989 u76 76),Z7288⟩,⟨Z1294,(R u127 Z3061 127),Z5565,(R (R Z7694 u94 94) u116 116)⟩,⟨Z1515,Z3434,(R (R Z6284 u83 83) u116 116),Z1515⟩,⟨Z2149,Z3863,Z7080,Z2149⟩⟩,⟨⟨Z888,Z2753,(R Z5045 u76 76),(R Z7388 u83 83)⟩,⟨Z1317,(R u63 Z3128 63),Z5746,(R Z7756 u116 116)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3578,(R Z6484 u116 116),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2249 48),(R (R Z4791 u72 72) u86 86),(R Z7123 u94 94),(R u48 Z2249 48)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u127 (R u79 Z2443 79) 127),(R (R Z4887 u72 72) u106 106),(R Z7183 u83 83)⟩,⟨(R (R Z1075 u69 69) u81 81),(R u88 Z2889 88),(R (R Z5292 u84 84) u106 106),(R Z7629 u122 122)⟩,⟨Z1406,(R u127 Z3253 127),Z6104,Z1406⟩,⟨(R u102 Z1958 102),Z3665,Z6624,(R u102 Z1958 102)⟩⟩,⟨⟨(R u79 Z660 79),(R u49 Z2543 49),(R (R Z4941 u76 76) u86 86),(R Z7244 u94 94)⟩,⟨Z1259,Z2989,(R (R Z5398 u86 86) u106 106),Z7662⟩,⟨Z1447,(R u127 Z3294 127),Z6204,Z1447⟩,⟨(R (R Z2130 u97 97) u106 106),Z3794,(R Z7042 u94 94),(R (R Z2130 u97 97) u106 106)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z2665,(R Z5004 u76 76),(R (R Z7332 u83 83) u94 94)⟩,⟨Z1298,Z3085,Z5584,(R (R Z7720 u94 94) u116 116)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3491,Z6336,(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2155,Z4637,(R Z7107 u94 94),Z2155⟩⟩,⟨⟨(R (R (R Z914 u66 66) u81 81) u84 84),(R Z2777 u38 38),(R Z5056 u76 76),Z7424⟩,⟨(R (R Z1339 u94 94) u122 122),(R u127 Z3163 127),(R Z5822 u106 106),(R Z7787 u99 99)⟩,⟨(R (R Z1733 u36 36) u38 38),Z3613,(R (R Z6524 u94 94) u116 116),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2258,(R (R Z4797 u72 72) u86 86),(R (R Z7127 u94 94) u122 122),Z2258⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),(R u48 (R Z2477 u47 47) 48),(R Z4903 u72 72),Z7215⟩,⟨Z1094,(R u49 Z2921 49),(R Z5312 u84 84),(R Z7638 u94 94)⟩,⟨Z1410,(R u127 Z3258 127),(R Z6128 u94 94),Z1410⟩,⟨(R u102 (R u70 Z1969 70) 102),Z3745,(R Z6672 u122 122),(R u102 (R u70 Z1969 70) 102)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R u49 Z2547 49),(R (R Z4951 u76 76) u86 86),(R Z7254 u116 116)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u63 Z3025 63),(R Z5411 u86 86),Z7678⟩,⟨Z1491,Z3318,(R Z6232 u122 122),Z1491⟩,⟨(R (R Z2135 u73 73) u97 97),Z3813,Z7051,(R (R Z2135 u73 73) u97 97)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R u49 Z2706 49),(R Z5033 u76 76),(R Z7341 u83 83)⟩,⟨Z1302,Z3094,Z5652,(R Z7725 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3498,(R Z6440 u116 116),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2236 u99 99),(R (R (R Z4744 u72 72) u76 76) u106 106),Z7112,(R Z2236 u99 99)⟩⟩,⟨⟨(R Z941 u3 3),Z2790,(R (R Z5202 u84 84) u86 86),Z7479⟩,⟨Z1366,Z3195,(R Z5838 u106 106),(R (R Z7841 u116 116) u122 122)⟩,⟨(R (R Z1788 u3 3) u36 36),Z3620,Z6540,(R (R Z1788 u3 3) u36 36)⟩,⟨Z2295,(R (R Z4819 u72 72) u106 106),(R Z7136 u122 122),Z2295⟩⟩⟩,⟨⟨⟨(R (R (R (R Z509 u66 66) u73 73) u76 76) u106 106),(R u49 Z2519 49),(R (R Z4926 u76 76) u84 84),Z7228⟩,⟨(R Z1150 u24 24),(R u113 Z2955 113),(R Z5367 u86 86),(R (R Z7642 u94 94) u122 122)⟩,⟨Z1414,Z3264,Z6156,Z1414⟩,⟨(R (R (R Z2025 u71 71) u99 99) u104 104),Z3763,Z6696,(R (R (R Z2025 u71 71) u99 99) u104 104)⟩⟩,⟨⟨(R u15 Z732 15),(R u49 Z2551 49),(R (R Z4972 u76 76) u106 106),Z7283⟩,⟨Z1289,(R u127 Z3050 127),Z5534,Z7683⟩,⟨Z1502,Z3326,(R Z6264 u83 83),Z1502⟩,⟨Z2143,Z3848,(R Z7058 u83 83),Z2143⟩⟩,⟨⟨Z864,(R u113 Z2738 113),(R (R Z5039 u76 76) u106 106),(R Z7356 u83 83)⟩,⟨Z1306,(R (R Z3119 u116 116) u122 122),Z5730,(R (R Z7729 u94 94) u122 122)⟩,⟨(R u88 Z1649 88),Z3538,Z6472,(R u88 Z1649 88)⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z4776 u72 72) u84 84),Z7116,(R (R Z2241 u75 75) u99 99)⟩⟩,⟨⟨Z985,(R u63 Z2815 63),(R (R Z5228 u84 84) u106 106),Z7573⟩,⟨Z1394,(R (R Z3225 u94 94) u122 122),(R Z5845 u106 106),Z1394⟩,⟨Z1871,Z3637,Z6564,Z1871⟩,⟨Z2348,(R Z4827 u72 72),(R Z7160 u116 116),Z2348⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11338 ok11338)
