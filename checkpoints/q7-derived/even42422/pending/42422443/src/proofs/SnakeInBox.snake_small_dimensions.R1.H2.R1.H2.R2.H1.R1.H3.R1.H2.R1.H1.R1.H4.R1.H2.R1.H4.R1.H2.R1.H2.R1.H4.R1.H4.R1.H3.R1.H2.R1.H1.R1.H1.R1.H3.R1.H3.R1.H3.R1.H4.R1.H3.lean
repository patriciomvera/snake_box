import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s23192 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848888546983964) (lf 90117) (lf 90117)) (node (lf 64325255864371) (lf 9298113881832055013440) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045589) (lf 103359999082504) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950943320) (lf 9003056050843736145988) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537246853) (lf 1116988373152940072) (lf 10537246853) (lf 10537246853)) (node (lf 12953559227) (lf 127556167467016) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 846753703007846412) (lf 6241755165) (lf 6241755165)) (lf 2105535)) (node (node (lf 12349341846) (lf 1117024657037197352) (lf 12349341846) (lf 12349341846)) (node (lf 40136939708425) (lf 1099000916034355242) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 9002956945263654748180) (lf 16577781959) (lf 16577781959)) (lf 3326251)) (node (node (lf 30239724216359) (lf 1080973869248479284) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858267791) (lf 122610311331932) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192074449) (lf 882806687940509752) (lf 132507192074449) (lf 132507192074449)) (lf 3162467))) (node (node (node (lf 873778601320824964) (lf 954848888547082268) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 135802102669491) (lf 9298113886230101524552) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 108858899480584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 1044946171472969802) (lf 2056315) (lf 2056315))) (node (node (lf 663565) (lf 100060658843688) (lf 663565) (lf 663565)) (node (lf 1564859) (lf 122604942458892) (lf 1564859) (lf 1564859)) (node (lf 6241853521) (lf 8560226075896518934540) (lf 6241853521) (lf 6241853521)) (lf 1056889)) (node (node (lf 33537050976269) (lf 7379562416274619760686) (lf 33537050976269) (lf 33537050976269)) (node (lf 57730333745161) (lf 990896933999181884) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 882796792335859750) (lf 136904835915977) (lf 136904835915977)) (lf 3350935)) (node (node (lf 57727112241161) (lf 1117024657037197364) (lf 57727112241161) (lf 57727112241161)) (node (lf 663625) (lf 1044912086343319560) (lf 663625) (lf 663625)) (node (lf 16577880275) (lf 7674728343549600366652) (lf 16577880275) (lf 16577880275)) (lf 3178869))) (node (node (node (lf 4764803079) (lf 7896071240443822080028) (lf 4764803079) (lf 4764803079)) (node (lf 66524279119913) (lf 1117012562409111628) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973401673) (lf 1099005860212703240) (lf 5973401673) (lf 5973401673)) (lf 68727732084845)) (node (node (lf 14161436819) (lf 963875879145439272) (lf 14161436819) (lf 14161436819)) (node (lf 1630403) (lf 1004418175557320724) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 7748434233061047418900) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 121508719730837) (lf 9298122879135705120814) (lf 121508719730837) (lf 121508719730837)) (node (lf 981897982089117834) (lf 122608834773062) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 7674728333653995716650) (lf 16846250187) (lf 16846250187)) (lf 3293511)) (node (node (lf 12617859212) (lf 7822284280641524072506) (lf 12617859212) (lf 12617859212)) (node (lf 102158438002440724053245970) (lf 846767993437601800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 990895279363031100) (lf 139104664576213) (lf 139104664576213)) (lf 3383707))) (node (node (node (lf 10403029131) (lf 9150539909450900865052) (lf 10403029131) (lf 10403029131)) (node (lf 9224227824150620029098) (lf 9150566962934502342742) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 9002758782482003574796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153060609606975708)) (node (node (lf 5838921751) (lf 136347495530536) (lf 5838921751) (lf 5838921751)) (node (lf 47834057990151) (lf 122606687453222) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908965) (lf 7453367392674450538516) (lf 1908965) (lf 1908965)) (lf 3277077)) (node (node (lf 1269911) (lf 963872580610506804) (lf 1269911) (lf 1269911)) (node (lf 59929625501773) (lf 1044957723055947856) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194347) (lf 9002920932959310135346) (lf 16175194347) (lf 16175194347)) (lf 3391829)) (node (node (lf 7583834153) (lf 900825483691229248) (lf 7583834153) (lf 7583834153)) (node (lf 64327403610195) (lf 1098971775351734280) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130791) (lf 936856480538820676) (lf 16712130791) (lf 16712130791)) (lf 116553870311459)))) (node (node (node (node (lf 90119) (lf 1116978477548240924) (lf 90119) (lf 90119)) (node (lf 33538930286613) (lf 9298140903429819285568) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206611) (lf 1098981670956531720) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775554793) (lf 8560226107782356140102) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 647183) (lf 105557411659816) (lf 647183) (lf 647183)) (node (lf 16980091067) (lf 1004384090159480844) (lf 16980091067) (lf 16980091067)) (node (lf 139103053766869) (lf 8117450174931155845132) (lf 139103053766869) (lf 139103053766869)) (lf 2056383)) (node (node (lf 3959660571) (lf 864786790262145070) (lf 3959660571) (lf 3959660571)) (node (lf 57730333745223) (lf 1004418177570586674) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642343) (lf 9003056024455457079316) (lf 66528037642343) (lf 66528037642343)) (lf 3375413)) (node (node (lf 88858040197222780681601030) (lf 117653516156980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8781650092016033906830) (lf 1099005867393450088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507124957392) (lf 891813887195267128) (lf 132507124957392) (lf 132507124957392)) (lf 3342691))) (node (node (node (lf 4630585349) (lf 1116978477548339228) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 9298239987019668127816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 114355115524104) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 1044949469739286608) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 864793387331960872) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705601592) (lf 105012756578316) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 193522637176912) (lf 1044912086343942156) (lf 193522637176912) (lf 193522637176912)) (lf 17249050873)) (node (node (lf 10478164998020038606868) (lf 7896071250339426730030) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128107132035271) (lf 122608163848252) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 909818390100131878) (lf 136905372803273) (lf 136905372803273)) (lf 3506497)) (node (node (lf 10994736874783047434250) (lf 864791189114060854) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027440328) (lf 765693303332175880) (lf 14027440328) (lf 14027440328)) (node (lf 16309182643) (lf 9002893916859104002108) (lf 16309182643) (lf 16309182643)) (lf 3375481))) (node (node (node (lf 11208417415) (lf 8855337961075482624028) (lf 11208417415) (lf 11208417415)) (node (lf 16711622839) (lf 1135043453861691468) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 7453151215494289850380) (lf 8120901705) (lf 8120901705)) (lf 68726792364093)) (node (node (lf 46732801187861) (lf 1135012667535654952) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681115943860034904130) (lf 1044957719029415956) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 828743701202665492) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 8117414157133615939732) (lf 9298239972726016966702) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 44535388921925) (lf 1099000917913403462) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930667) (lf 8560181056392919564330) (lf 68727060930667) (lf 68727060930667)) (lf 3244363)) (node (node (lf 131403384938639) (lf 900822185156345914) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211795902611) (lf 91265370996744) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664461525) (lf 1098981670956924988) (lf 139104664461525) (lf 139104664461525)) (lf 105557411659811))) (node (node (node (lf 13624270987) (lf 9150666010240467468316) (lf 13624270987) (lf 13624270987)) (node (lf 1548349) (lf 127558314950719) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 801717706734059532) (lf 1810525) (lf 1810525)) (lf 1139548161054572732)) (node (node (lf 1761431) (lf 1117005965339246632) (lf 1761431) (lf 1761431)) (node (lf 113812943986823) (lf 1004406082405629994) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892455) (lf 8560172037099036901396) (lf 1892455) (lf 1892455)) (lf 3391773)) (node (node (lf 1564823) (lf 900825483422728244) (lf 1564823) (lf 1564823)) (node (lf 51132458639373) (lf 1044957723190165586) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 1098976173398622258) (lf 16040943823) (lf 16040943823)) (lf 3473751)) (node (node (lf 32439284441139) (lf 8855337980866691924032) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 1098976173398310920) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 9002947964452679057476) (lf 16577880247) (lf 16577880247)) (lf 138546787221571)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822203199355556839452) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716799950966136882) (lf 954873077803089992) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134704470319253) (lf 945863679390810120) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303956283577) (lf 9003056051943247773766) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11745222791) (lf 116553870114856) (lf 11745222791) (lf 11745222791)) (node (lf 139101174472861) (lf 1004406080392364044) (lf 139101174472861) (lf 139101174472861)) (node (lf 138553297944788) (lf 7674755338759085572108) (lf 138553297944788) (lf 138553297944788)) (lf 1958111)) (node (node (lf 10537361547) (lf 1080959575597154350) (lf 10537361547) (lf 10537361547)) (node (lf 57729796874309) (lf 1044957721042681906) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 801732000385220646) (lf 62129453998121) (lf 62129453998121)) (lf 3424567)) (node (node (lf 100617059360903) (lf 1135020364117164084) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465225) (lf 765688905285599240) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 945857082723811384) (lf 1990771) (lf 1990771)) (lf 3309929))) (node (node (node (lf 10000375941) (lf 7379535384781250838556) (lf 10000375941) (lf 10000375941)) (node (lf 35737953558581) (lf 963886874261880908) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 115455969345544) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 1098993765584666706) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 954865381221548072) (lf 10134659219) (lf 10134659219)) (node (lf 9445602264933595545760) (lf 1004393986301149204) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942181) (lf 1098955282677858316) (lf 942181) (lf 942181)) (lf 17249018049)) (node (node (lf 121506572230805) (lf 9298023799943902789678) (lf 121506572230805) (lf 121506572230805)) (node (lf 127556839325892) (lf 1004413780731969604) (lf 127556839325892) (lf 127556839325892)) (node (lf 1117024664621465800) (lf 91266713583654) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195205)) (node (node (lf 15772016811) (lf 7822320307239519846454) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 891794094777597960) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 8560199080687033729084) (lf 68727597867061) (lf 68727597867061)) (lf 3539321))) (node (node (node (lf 4899020807) (lf 963856087936237596) (lf 4899020807) (lf 4899020807)) (node (lf 33539064487979) (lf 9298276019115222040654) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 6272640659568023879692) (lf 51133398212635) (lf 51133398212635)) (lf 114852675792886373586534460)) (node (node (lf 10537312403) (lf 1080973869248479272) (lf 10537312403) (lf 10537312403)) (node (lf 97926681115943859833552900) (lf 860285396503117862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 7674692292762348781588) (lf 7315726437) (lf 7315726437)) (lf 3326217)) (node (node (lf 221207) (lf 100060658843700) (lf 221207) (lf 221207)) (node (lf 59928551710789) (lf 122609103208522) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749317144652) (lf 8560136024794692288562) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408207)) (node (node (lf 1071961176664227982) (lf 9298059835337991585850) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929206034056162730178) (lf 1098969576328445960) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135041812513980628) (lf 891820485607211076) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 131948911951907))) (node (node (node (lf 7453250302387237781643) (lf 864786790262095912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064504349) (lf 105014769303560) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869853) (lf 828739303156154380) (lf 6241869853) (lf 6241869853)) (lf 1056879)) (node (node (lf 14429642887) (lf 1117009263874179112) (lf 14429642887) (lf 14429642887)) (node (lf 7896134315035445444742) (lf 1004418177033715754) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274535) (lf 8560181044298291658772) (lf 7047274535) (lf 7047274535)) (lf 3490079)) (node (node (lf 1319069) (lf 963875879145439284) (lf 1319069) (lf 1319069)) (node (lf 44535523139655) (lf 122610311200856) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 1098976173398786098) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163)) (node (node (lf 102816619585683) (lf 954868679756578880) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076869) (lf 990893079265738760) (lf 51133264076869) (lf 51133264076869)) (node (lf 9150697582724241866934) (lf 9002956971651933814852) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135043453861691459)))) (node (node (node (node (lf 1597573) (lf 837755296490618908) (lf 1597573) (lf 1597573)) (node (lf 93696104730989123407855638) (lf 9150512912042392404040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 1098986069003108360) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284664) (lf 1044946171204403274) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122893) (lf 136347495333928) (lf 122893) (lf 122893)) (node (lf 516155) (lf 909832137485139980) (lf 516155) (lf 516155)) (node (lf 138553297895580) (lf 909804097791148044) (lf 138553297895580) (lf 138553297895580)) (lf 8658067569)) (node (node (lf 12550627467) (lf 8855256906177794457646) (lf 12550627467) (lf 12550627467)) (node (lf 57729259970569) (lf 101160975851576) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 7674692302657953431590) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440955)) (node (node (lf 126455515504774) (lf 1135023662652096564) (lf 126455515504774) (lf 126455515504774)) (node (lf 7583965263) (lf 882782497342062600) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 1098979471933505592) (lf 16577896691) (lf 16577896691)) (lf 3309933))) (node (node (node (lf 13221666949) (lf 9297996768450533867548) (lf 13221666949) (lf 13221666949)) (node (lf 66524816023607) (lf 981902372551442508) (lf 66524816023607) (lf 66524816023607)) (node (lf 1108007568553853078) (lf 134148203937800) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 127550597431384) (lf 16846250171) (lf 16846250171))) (node (node (lf 12013723795) (lf 900825483422728232) (lf 12013723795) (lf 12013723795)) (node (lf 581699) (lf 1004410478975811604) (lf 581699) (lf 581699)) (node (lf 876611) (lf 9002758786880050085908) (lf 876611) (lf 876611)) (lf 3219847)) (node (node (lf 121506840682645) (lf 1080959575597350958) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233316286277107722) (lf 1044957722250641476) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 801734199408476202) (lf 7315742763) (lf 7315742763)) (lf 3342661)) (node (node (lf 1548459) (lf 1116992771199696950) (lf 1548459) (lf 1548459)) (node (lf 63228026216531) (lf 81371108376584) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434528969722038816768052) (lf 8560235109484052758588) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3416479))) (node (node (node (lf 2885787659) (lf 7896134290838605381660) (lf 2885787659) (lf 2885787659)) (node (lf 138001394393267) (lf 9150566961834990714964) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 7453232280287582666764) (lf 138003542139091) (lf 138003542139091)) (lf 141304224719069)) (node (node (lf 14295474325) (lf 116553870311464) (lf 14295474325) (lf 14295474325)) (node (lf 1026930679425286276) (lf 122606687289382) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 8560136008302017871892) (lf 7315693637) (lf 7315693637)) (lf 3457297)) (node (node (lf 1319063) (lf 864793387331960884) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 111063493083210) (lf 59928551710733) (lf 59928551710733)) (node (lf 1957999) (lf 882803390747803698) (lf 1957999) (lf 1957999)) (lf 3195219)) (node (node (lf 532527) (lf 8855392020763685584954) (lf 532527) (lf 532527)) (node (lf 8929206034056095482002) (lf 891806189405683720) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 8117477227315245695044) (lf 8121147447) (lf 8121147447)) (lf 900825483422728227))) (node (node (node (lf 1946263557) (lf 954858784151683112) (lf 1946263557) (lf 1946263557)) (node (lf 68723839311925) (lf 122609103093768) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241820749) (lf 7453331359479384997900) (lf 6241820749) (lf 6241820749)) (lf 2105595)) (node (node (lf 101165808402580) (lf 1135024762163740712) (lf 101165808402580) (lf 101165808402580)) (node (lf 1646665) (lf 1044940128319766570) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 9002920916466635718676) (lf 15638257863) (lf 15638257863)) (lf 3162411)) (node (node (lf 352291) (lf 1135012667535654964) (lf 352291) (lf 352291)) (node (lf 12322920481182758518798) (lf 14966161496) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129722695761) (lf 8560136028093227171896) (lf 62129722695761) (lf 62129722695761)) (lf 3473761)) (node (node (lf 133053122240658) (lf 1116998268757835840) (lf 133053122240658) (lf 133053122240658)) (node (lf 48933972254741) (lf 891816085010481160) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077785) (lf 1098986069003272260) (lf 66528306077785) (lf 66528306077785)) (lf 837755296490520604))))) (node (node (node (node (node (lf 155653) (lf 963856087935942684) (lf 155653) (lf 155653)) (node (lf 33538661834773) (lf 8855401031261475225664) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 990895278289027080) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 1098986069003436100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85771370446980) (lf 1135002771930857512) (lf 85771370446980) (lf 85771370446980)) (node (lf 106115557187741) (lf 127558314950664) (lf 106115557187741) (lf 106115557187741)) (node (lf 8389369885) (lf 7453367388276404027404) (lf 8389369885) (lf 8389369885)) (lf 2056439)) (node (node (lf 12349341844) (lf 1135039055815114792) (lf 12349341844) (lf 12349341844)) (node (lf 48933703852103) (lf 882810542271004722) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781927) (lf 990873288056700948) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 56628540203047) (lf 1117002666804314164) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405532684431) (lf 1098999268176199772) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419314385) (lf 8117450199120411656248) (lf 141303419314385) (lf 141303419314385)) (lf 3195235))) (node (node (node (lf 1089541) (lf 963856087936040988) (lf 1089541) (lf 1089541)) (node (lf 101717107859607) (lf 9150548940839411433544) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 1098987168514752520) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615731) (lf 9003056054142271029322) (lf 8389615731) (lf 8389615731))) (node (node (lf 663561) (lf 954863182198259752) (lf 663561) (lf 663561)) (node (lf 1564855) (lf 1004423672578670604) (lf 1564855) (lf 1564855)) (node (lf 8657805401) (lf 936825695555420172) (lf 8657805401) (lf 8657805401)) (lf 8658034753)) (node (node (lf 51129237020685) (lf 864786791067549742) (lf 51129237020685) (lf 51129237020685)) (node (lf 99135754527527676485877768) (lf 1004423675799896124) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803301) (lf 8117450189224807006246) (lf 136905372803301) (lf 136905372803301)) (lf 3375425)) (node (node (lf 3825541129) (lf 1135039055815114804) (lf 3825541129) (lf 3825541129)) (node (lf 925777) (lf 76973061799944) (lf 925777) (lf 925777)) (node (lf 16577880243) (lf 882808886963765308) (lf 16577880243) (lf 16577880243)) (lf 3277173))) (node (node (node (lf 4765048839) (lf 8855301932278463594524) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023593) (lf 1135026961187029068) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120901719) (lf 134148204101640) (lf 8120901719) (lf 8120901719)) (lf 68727329366109)) (node (node (lf 1220629) (lf 981890277923356712) (lf 1220629) (lf 1220629)) (node (lf 1663171) (lf 105013293285396) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 801722103438393364) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 121508719730829) (lf 8855419035764380090414) (lf 121508719730829) (lf 121508719730829)) (node (lf 1053955576127045770) (lf 1004423676470984774) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250155) (lf 8117450191423830261802) (lf 16846250155) (lf 16846250155)) (lf 3342663)) (node (node (lf 1433647) (lf 8043645209526441345082) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 882796790993436680) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 9003002003250161090620) (lf 139104933028069) (lf 139104933028069)) (lf 3506559))) (node (node (node (lf 11476770955) (lf 9298113862040845713436) (lf 11476770955) (lf 11476770955)) (node (lf 9224227824150620029082) (lf 9298239996915272777818) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 7674611223571009454092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609606975676)) (node (node (lf 1237139) (lf 138546787221544) (lf 1237139) (lf 1237139)) (node (lf 98531217785703672605851654) (lf 1098983323579875366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 7748515297854340235284) (lf 16443547845) (lf 16443547845)) (lf 3293461)) (node (node (lf 1269903) (lf 1080966172666970164) (lf 1269903) (lf 1269903)) (node (lf 51132727140365) (lf 115461539430482) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194343) (lf 936846586276347954) (lf 16175194343) (lf 16175194343)) (lf 3424597)) (node (node (lf 925737) (lf 7600959383852160712768) (lf 925737) (lf 925737)) (node (lf 48933972369429) (lf 882803388063301640) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 8117504248913009967172) (lf 16712130775) (lf 16712130775)) (lf 117653516156963)))) (node (node (node (node (lf 155655) (lf 1134992876326158364) (lf 155655) (lf 155655)) (node (lf 64325524332597) (lf 9150666030031676768320) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330785941) (lf 891820483057057800) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775554745) (lf 9002947965552190685254) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301985295) (lf 109955995041832) (lf 5301985295) (lf 5301985295)) (node (lf 139100906021021) (lf 1004393985764278284) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510733455517) (lf 8560172032700990390284) (lf 121510733455517) (lf 121510733455517)) (lf 2023663)) (node (node (lf 6107144219) (lf 900815587817979950) (lf 6107144219) (lf 6107144219)) (node (lf 48933166964745) (lf 105015306551346) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500754985) (lf 1098959680724369428) (lf 66527500754985) (lf 66527500754985)) (lf 3424565)) (node (node (lf 88859811084653856798556166) (lf 119852807847988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 134155384815724) (lf 1712209) (lf 1712209)) (node (lf 140753663541456) (lf 909828285704781880) (lf 140753663541456) (lf 140753663541456)) (lf 3178857))) (node (node (node (lf 1409392645) (lf 1134992876326256668) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651826838) (lf 9298276015816687157320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788998) (lf 1044949469739221000) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980599027) (lf 114356457766992) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570224147) (lf 900822184887795752) (lf 5570224147) (lf 5570224147)) (node (lf 106115557171361) (lf 122604942622732) (lf 106115557171361) (lf 106115557171361)) (node (lf 193522637144144) (lf 76973062422540) (lf 193522637144144) (lf 193522637144144)) (lf 17249050865)) (node (node (lf 10478164998020038606860) (lf 8043645202929371578414) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128107132035269) (lf 1098983325056270396) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465828) (lf 8560199068592405823526) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522881)) (node (node (lf 10994736881380117200906) (lf 8855301946572114755638) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16107839694) (lf 801722100888010760) (lf 16107839694) (lf 16107839694)) (node (lf 9224480056519836713138) (lf 7674737350748855124028) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3424633))) (node (node (node (lf 13355901063) (lf 9150485866255372320796) (lf 13355901063) (lf 13355901063)) (node (lf 16711688377) (lf 7896161339924160348238) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 7674512144379207122956) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419804)) (node (node (lf 10182981046450943836164) (lf 109956263641128) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97926090784102505085681668) (lf 122605479493652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 7231970434992514236436) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 8117414157133615939724) (lf 9298276001523035996206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 59928820162635) (lf 1004417079669555274) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930637) (lf 8560199070791429079082) (lf 68727060930637) (lf 68727060930637)) (lf 3260747)) (node (node (lf 855780147877691534) (lf 7822320309438543102010) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605361361107) (lf 990883183660941320) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982863588) (lf 7674737355146901635140) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 105557613084724))) (node (node (node (lf 11476885643) (lf 9298275991627431346204) (lf 11476885643) (lf 11476885643)) (node (lf 35738222026805) (lf 105012755791880) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241869909) (lf 9002812825677532119052) (lf 6241869909) (lf 6241869909)) (lf 1153060609204125884)) (node (node (lf 12282159251) (lf 1135020364117164072) (lf 12282159251) (lf 12282159251)) (node (lf 127008023060679) (lf 882810541734133802) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 882786898073387028) (lf 7449944167) (lf 7449944167)) (lf 3490077)) (node (node (lf 1826967) (lf 105558217064500) (lf 1826967) (lf 1826967)) (node (lf 59928551661581) (lf 122609640243282) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 990889781804892210) (lf 16040943791) (lf 16040943791)) (lf 3359067)) (node (node (lf 63225878470707) (lf 9150485886046581620800) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158341) (lf 846777889042399240) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 945863679793578052) (lf 16577781975) (lf 16577781975)) (lf 1080980466318344227)))) (node (node (node (node (lf 1106053) (lf 8855220867485170778140) (lf 1106053) (lf 1106053)) (node (lf 11363716799950764785684) (lf 1080973869248512072) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 134705007206597) (lf 107758045659144) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 8560226109981379395658) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13892706439) (lf 117653515960360) (lf 13892706439) (lf 13892706439)) (node (lf 16980091037) (lf 882810539720867852) (lf 16980091037) (lf 16980091037)) (node (lf 121510666338460) (lf 909804096448970764) (lf 121510666338460) (lf 121510666338460)) (lf 1958079)) (node (node (lf 12550643867) (lf 1116988373152989230) (lf 12550643867) (lf 12550643867)) (node (lf 44535120437257) (lf 105015306715186) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 828753596807315494) (lf 66527500509225) (lf 66527500509225)) (lf 3506487)) (node (node (lf 127005875364007) (lf 963886874261880884) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465225) (lf 801717702841434120) (lf 5436465225) (lf 5436465225)) (node (lf 7852679251) (lf 990893079266000952) (lf 7852679251) (lf 7852679251)) (lf 3178861))) (node (node (node (lf 1155205) (lf 837755297698627612) (lf 1155205) (lf 1155205)) (node (lf 31339772813353) (lf 981901273039798348) (lf 31339772813353) (lf 31339772813353)) (node (lf 1108007568553951430) (lf 1098993765584617480) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 9003002015344788996178) (lf 16846315739) (lf 16846315739))) (node (node (lf 10403094675) (lf 1080966172666970152) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231151776) (lf 1004396185324437524) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876647) (lf 6936723450620822208532) (lf 876647) (lf 876647)) (lf 17248952513)) (node (node (lf 121506572230797) (lf 8855337970971087274030) (lf 121506572230797) (lf 121506572230797)) (node (lf 127557309112516) (lf 1004418178778546244) (lf 127557309112516) (lf 127557309112516)) (node (lf 1117024664621449416) (lf 8560280133385698639910) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227973)) (node (node (lf 12550758539) (lf 8855337975369133785142) (lf 12550758539) (lf 12550758539)) (node (lf 50033618231379) (lf 936830091722391560) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 909830486070214716) (lf 66528305913909) (lf 66528305913909)) (lf 3187075))) (node (node (node (lf 4899282953) (lf 981870486714155036) (lf 4899282953) (lf 4899282953)) (node (lf 94905178124558541550665754) (lf 8043744303011894837332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696388745191374874) (lf 6567788564747913576460) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139105067245789)) (node (node (lf 14295408787) (lf 1117002666804314152) (lf 14295408787) (lf 14295408787)) (node (lf 125908377215173) (lf 860288695038050342) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 7748479269057321205780) (lf 7852597349) (lf 7852597349)) (lf 3178765)) (node (node (lf 221199) (lf 963870381587218484) (lf 221199) (lf 221199)) (node (lf 42336231399437) (lf 1004423676739420234) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408012) (lf 846774593728774194) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3457359)) (node (node (lf 4362461225) (lf 963872580610654266) (lf 4362461225) (lf 4362461225)) (node (lf 8043744303020015894674) (lf 801734195516096520) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982748884) (lf 9002902928456405270596) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 131948912074804))) (node (node (node (lf 1155085) (lf 900815587817930792) (lf 1155085) (lf 1155085)) (node (lf 68723570860085) (lf 105015306240008) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294557) (lf 8117396131735627300876) (lf 51133398294557) (lf 51133398294557)) (lf 1007735)) (node (node (lf 14429905047) (lf 1135023662652096552) (lf 14429905047) (lf 14429905047)) (node (lf 8486430125394151096454) (lf 105014769680426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 9002902902068126203924) (lf 6912794663) (lf 6912794663)) (lf 3162407)) (node (node (lf 12953329821) (lf 981890277923356724) (lf 12953329821) (lf 12953329821)) (node (lf 61028197556295) (lf 127556167467096) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 7231970454783723536440) (lf 1974385) (lf 1974385)) (lf 3375457)) (node (node (lf 133603213631667) (lf 963875879145537600) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672078421) (lf 1044936275599491080) (lf 64327672078421) (lf 64327672078421)) (node (lf 2039929) (lf 990899676335767620) (lf 2039929) (lf 2039929)) (lf 783712100156768284)))) (node (node (node (node (lf 1138823) (lf 864776894657495068) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407757334) (lf 7896161336625625464904) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 936857579513495560) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1121531563521933496) (lf 111057922883658) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5435940873) (lf 138546787024936) (lf 5435940873) (lf 5435940873)) (node (lf 516151) (lf 1004413776973873164) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 9002920912068589207564) (lf 1827035) (lf 1827035)) (lf 1056893)) (node (node (lf 14698373275) (lf 7084387489496965791790) (lf 14698373275) (lf 14698373275)) (node (lf 57730333810761) (lf 882810542942093372) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751488355205353373736) (lf 8560136018197622521894) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506491)) (node (node (lf 126456052375686) (lf 1117010363385823284) (lf 126456052375686) (lf 126456052375686)) (node (lf 5436448841) (lf 909804095508938760) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 990893080339775544) (lf 16846332147) (lf 16846332147)) (lf 3342701))) (node (node (node (lf 1613957) (lf 7379562406379015110684) (lf 1613957) (lf 1613957)) (node (lf 66524279136297) (lf 1117010363385823308) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798001593970114710) (lf 1044956066809085960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 1099005860212703320) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161207443) (lf 105558217064488) (lf 14161207443) (lf 14161207443)) (node (lf 614467) (lf 1004411578487455764) (lf 614467) (lf 614467)) (node (lf 942115) (lf 6936741465019331723284) (lf 942115) (lf 942115)) (lf 3252619)) (node (node (lf 121506840682637) (lf 8855392014166615818286) (lf 121506840682637) (lf 121506840682637)) (node (lf 129207314800843) (lf 122608700719172) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 828755795830571050) (lf 7181262891) (lf 7181262891)) (lf 3162439)) (node (node (lf 1400973) (lf 9150548930943806783542) (lf 1400973) (lf 1400973)) (node (lf 50033618214931) (lf 1098959680723648520) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676543674628493180980) (lf 1044938474623008828) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3506557))) (node (node (node (lf 5033271307) (lf 9150512887853136592924) (lf 5033271307) (lf 5033271307)) (node (lf 102816351084699) (lf 9298140914424935563348) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139083) (lf 7674593209172499939340) (lf 138003542139083) (lf 138003542139083)) (lf 141304224719037)) (node (node (lf 14295408773) (lf 117653516156968) (lf 14295408773) (lf 14295408773)) (node (lf 1026937276495052932) (lf 1004423674323501094) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 846758101054357524) (lf 7852564549) (lf 7852564549)) (lf 3178773)) (node (node (lf 1319055) (lf 900822184887795764) (lf 1319055) (lf 1319055)) (node (lf 51132727140421) (lf 122609103372362) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211023) (lf 9002893911361545863218) (lf 7584211023) (lf 7584211023)) (lf 3227987)) (node (node (lf 7583834159) (lf 9298113878533520130106) (lf 7583834159) (lf 7583834159)) (node (lf 1744981) (lf 936842186350477320) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 8560199085085080240196) (lf 7986798647) (lf 7986798647)) (lf 900825483422752832))) (node (node (node (lf 5167620109) (lf 963865983540641832) (lf 5167620109) (lf 5167620109)) (node (lf 68723839311901) (lf 12818513928) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369941) (lf 7674692288364302270476) (lf 8389369941) (lf 8389369941)) (lf 2105591)) (node (node (lf 10738647188) (lf 1080983764853276712) (lf 10738647188) (lf 10738647188)) (node (lf 44535120453701) (lf 1044957720505810986) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 9002947938064399990804) (lf 15638257831) (lf 15638257831)) (lf 3195179)) (node (node (lf 417827) (lf 109956263641140) (lf 417827) (lf 417827)) (node (lf 114912858300615) (lf 134153237332056) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194665) (lf 846777892263657528) (lf 7584194665) (lf 7584194665)) (lf 3490145)) (node (node (lf 133053390676114) (lf 1135012667535753280) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327403610133) (lf 909830483788398600) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077753) (lf 990899677409542212) (lf 66528306077753) (lf 66528306077753)) (lf 864776894657396764))))) (node (node (node (node (node (lf 286725) (lf 981870486713860124) (lf 286725) (lf 286725)) (node (lf 64325524299827) (lf 9150548936441364922432) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 1044938474622779400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950812216) (lf 8560199086184591867974) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1171471) (lf 100059182432296) (lf 1171471) (lf 1171471)) (node (lf 139101174472891) (lf 12818677768) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718556701) (lf 7674728317161321299980) (lf 68725718556701) (lf 68725718556701)) (lf 2056431)) (node (node (lf 1269787) (lf 1135043453861691432) (lf 1269787) (lf 1269787)) (node (lf 57729796874311) (lf 1004410480989077554) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 1098959680724205588) (lf 15503777959) (lf 15503777959)) (lf 3227955)) (node (node (lf 56628003266567) (lf 1135017065582231604) (lf 56628003266567) (lf 56628003266567)) (node (lf 8781650092566125297806) (lf 1099000919389798492) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731804368) (lf 8560172056890246201400) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3228003))) (node (node (node (lf 872488965) (lf 981870486713958428) (lf 872488965) (lf 872488965)) (node (lf 135802102669479) (lf 9150566955237920948296) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 1044946171204288520) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 1098989367538319434) (lf 8389615707) (lf 8389615707))) (node (node (lf 1225023080049508360) (lf 1080963973643681832) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1564847) (lf 1044940126306500620) (lf 1564847) (lf 1564847)) (node (lf 1585337443753328720) (lf 9002947933666353479692) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 1056881)) (node (node (lf 51131384569877) (lf 7600923345159537033262) (lf 51131384569877) (lf 51131384569877)) (node (lf 114912455614661) (lf 1044957721713770556) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 8560172046994641551398) (lf 132506789388489) (lf 132506789388489)) (lf 3408193)) (node (node (lf 7046766601) (lf 1135043453861691444) (lf 7046766601) (lf 7046766601)) (node (lf 132505178595529) (lf 1098955282677071880) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846315731) (lf 8560172059089269456956) (lf 16846315731) (lf 16846315731)) (lf 3309941))) (node (node (node (lf 11208351879) (lf 9150449837458353291292) (lf 11208351879) (lf 11208351879)) (node (lf 12953526455) (lf 1117024657037197388) (lf 12953526455) (lf 12953526455)) (node (lf 5973385289) (lf 6936642381429482881036) (lf 5973385289) (lf 5973385289)) (lf 68727329366077)) (node (node (lf 29139004465171) (lf 1080969471201902632) (lf 29139004465171) (lf 29139004465171)) (node (lf 1728707) (lf 122605479329812) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 8560090972305744085012) (lf 1876163) (lf 1876163)) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 9298140893534214635566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173196812426) (lf 1044957722384859206) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 8560172049193664806954) (lf 15772246187) (lf 15772246187)) (lf 3457353)) (node (node (lf 3154468903) (lf 8855301948771138011194) (lf 3154468903) (lf 3154468903)) (node (lf 120410953392339) (lf 909818389160312840) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 1044938474891575356) (lf 139104933028053) (lf 139104933028053)) (lf 3539327))) (node (node (node (lf 13624254603) (lf 8043744272225569259548) (lf 13624254603) (lf 13624254603)) (node (lf 9224227824150619963546) (lf 9298276025712291807322) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 7231925394598193938444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345000124)) (node (node (lf 1237127) (lf 954876376337989672) (lf 1237127) (lf 1237127)) (node (lf 98531217821732469624815622) (lf 1099000915765919782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 882786896731209748) (lf 2007269) (lf 2007269)) (lf 3326229)) (node (node (lf 1826971) (lf 1116994970222805044) (lf 1826971) (lf 1826971)) (node (lf 59928820162573) (lf 122609640079442) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194319) (lf 945853785531105330) (lf 16175194319) (lf 16175194319)) (lf 3359063)) (node (node (lf 925761) (lf 7822320312737077985344) (lf 925761) (lf 925761)) (node (lf 51132995625029) (lf 1044932977064558600) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 8560226106682844512324) (lf 16712130743) (lf 16712130743)) (lf 117653516156995)))) (node (node (node (node (lf 155659) (lf 783712100559470620) (lf 155659) (lf 155659)) (node (lf 64325255864341) (lf 9298239982621621616704) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 909834881834975240) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775456441) (lf 1044943972181147718) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11745222795) (lf 5100699688) (lf 11745222795) (lf 11745222795)) (node (lf 12953559197) (lf 860280996711710732) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766813) (lf 882782500026875916) (lf 139103053766813) (lf 139103053766813)) (lf 2023647)) (node (node (lf 6107389979) (lf 954858784151732270) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 990896933328093234) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 8560054953404329705510) (lf 66528037642313) (lf 66528037642313)) (lf 3506485)) (node (node (lf 88859811120682653817520134) (lf 131948912148532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465229) (lf 666609712007053320) (lf 5436465229) (lf 5436465229)) (node (lf 1153054011731804368) (lf 909828287046959160) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 7379517370382741323804) (lf 4630618117) (lf 4630618117)) (node (lf 9076653868811560468630) (lf 954876376337989708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713690646) (lf 114356457701384) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599019) (lf 990906274479308880) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570256915) (lf 102259682132008) (lf 5570256915) (lf 5570256915)) (node (lf 869299194305118368) (lf 1099000914021089292) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 843877) (lf 990868891083964428) (lf 843877) (lf 843877)) (lf 17249050817)) (node (node (lf 10478164998020038557708) (lf 8855301942174068244526) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1044949476249747652) (lf 1099000917242314812) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1080992019110461640) (lf 8560226090190170095654) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567)) (node (node (lf 12550791339) (lf 9150449851752004452406) (lf 12550791339) (lf 12550791339)) (node (lf 131955422773448) (lf 846758097832804360) (lf 131955422773448) (lf 131955422773448)) (node (lf 2007157) (lf 891816086218522684) (lf 2007157) (lf 2007157)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 9298059818845317169180) (lf 13356032135) (lf 13356032135)) (node (lf 136352328261814) (lf 8043744299713359953998) (lf 136352328261814) (lf 136352328261814)) (node (lf 51133398278219) (lf 666609717912698892) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672658288700)) (node (node (lf 10182981059645083369476) (lf 954873077803057192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 97926681079912863791333380) (lf 1098983322371915796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1089999768121016514) (lf 7305757411287486660628) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3260681)) (node (node (lf 8117414155484147122316) (lf 837769590141796404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535388921869) (lf 1004418179181199434) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630630988) (lf 7231970451485188653106) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293515)) (node (node (lf 1071961176664260774) (lf 8855337977568157040698) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410819158163) (lf 1044926379994693640) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863572) (lf 891820484265033796) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 117653515960355))) (node (node (node (lf 13624369291) (lf 95661001654312) (lf 13624369291) (lf 13624369291)) (node (lf 35738222026781) (lf 122604941836296) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869901) (lf 7231952416195958210572) (lf 6241869901) (lf 6241869901)) (lf 1056891)) (node (node (lf 14429642899) (lf 963886874261880872) (lf 14429642899) (lf 14429642899)) (node (lf 118210990497927) (lf 1004410480452206634) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 9002893894868871446548) (lf 7986815079) (lf 7986815079)) (lf 3522845)) (node (node (lf 1826959) (lf 927847081589604404) (lf 1826959) (lf 1826959)) (node (lf 59929625468941) (lf 1099000918718709842) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 9003001997752602951730) (lf 16040911023) (lf 16040911023)) (lf 3391835)) (node (node (lf 92487031301390908245950482) (lf 9298059838636526469184) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 882806686598234120) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 8117513256112264724548) (lf 16577781943) (lf 16577781943)) (lf 1117010363385823267)))) (node (node (node (node (lf 1138821) (lf 9150368772665060474908) (lf 1138821) (lf 1138821)) (node (lf 11363716799950966136852) (lf 1117002666804346952) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330671253) (lf 1044942872669356040) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956185273) (lf 936859780415881290) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13892968591) (lf 119852807651368) (lf 13892968591) (lf 13892968591)) (node (lf 1135012671898730652) (lf 1004410478438940684) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135028616763703452) (lf 8117477196528920117260) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9445859000902036996286)) (node (node (lf 14698127515) (lf 1135002771930906670) (lf 14698127515) (lf 14698127515)) (node (lf 57730333745221) (lf 122607492759602) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820872) (lf 8560118003799113007142) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522871)) (node (node (lf 100067236438150) (lf 1080980466318344244) (lf 100067236438150) (lf 100067236438150)) (node (lf 7583965263) (lf 828739301008310280) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 1044936275599753272) (lf 7852679219) (lf 7852679219)) (lf 3244397))) (node (node (node (lf 13221601413) (lf 8855274910680699322396) (lf 13221601413) (lf 13221601413)) (node (lf 66524279136309) (lf 1117009263874179148) (lf 66524279136309) (lf 66524279136309)) (node (lf 999917328870719638) (lf 127550328864776) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 120953527566424) (lf 16846315707) (lf 16846315707))) (node (node (lf 12013707411) (lf 1116994970222805032) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231119008) (lf 1004400583371014164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942183) (lf 8560036929110215540756) (lf 942183) (lf 942183)) (lf 3162371)) (node (node (lf 121508719730843) (lf 9150485876150976970798) (lf 121508719730843) (lf 121508719730843)) (node (lf 50033081294923) (lf 122608700555332) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925227) (lf 1044926380263669798) (lf 1925227) (lf 1925227)) (lf 3260741)) (node (node (lf 15772115115) (lf 9150485880549023481910) (lf 15772115115) (lf 15772115115)) (node (lf 63227757764691) (lf 945837291111350280) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329169461) (lf 936852082492309564) (lf 68727329169461) (lf 68727329169461)) (lf 3219847))) (node (node (node (lf 9740205152082650513412) (lf 1116978477548535836) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 94905178124558541550600218) (lf 8855401042256591503444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388745191309338) (lf 6936723446222775697420) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 139105067245757)) (node (node (lf 117108525670547) (lf 1135017065582231592) (lf 117108525670547) (lf 117108525670547)) (node (lf 1026937276696404162) (lf 1004410480183771174) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047258181) (lf 846758099712180244) (lf 7047258181) (lf 7047258181)) (lf 3244301)) (node (node (lf 1288063580033433614) (lf 1116992771199516724) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 59929625469003) (lf 1044946177043005514) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944845590604) (lf 9002857882564526833714) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490127)) (node (node (lf 385065) (lf 1080966172667117626) (lf 385065) (lf 385065)) (node (lf 8929188018558074372242) (lf 846770192460890120) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 7674755369545411149892) (lf 2023543) (lf 2023543)) (lf 136347495456820))) (node (node (node (lf 1946263563) (lf 95662612267048) (lf 1946263563) (lf 1946263563)) (node (lf 68723570860061) (lf 107764957872136) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 828739304498331660) (lf 68725718605901) (lf 68725718605901)) (lf 1007727)) (node (node (lf 12416376981) (lf 1080981565829988392) (lf 12416376981) (lf 12416376981)) (node (lf 8486466154191170060422) (lf 122606955724842) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 8560199058696801173524) (lf 16040927463) (lf 16040927463)) (lf 3211559)) (node (node (lf 1581217) (lf 1080969471201902644) (lf 1581217) (lf 1581217)) (node (lf 43435743043599) (lf 127558314950744) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856946281) (lf 7453331383668640809016) (lf 62129856946281) (lf 62129856946281)) (lf 3408225)) (node (node (lf 102266796662930) (lf 981890277923455040) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133264076821) (lf 101162317971464) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621122665) (lf 1044942872669519940) (lf 70926621122665) (lf 70926621122665)) (lf 85765396955164)))) (node (node (node (node (lf 1204359) (lf 900805692213329948) (lf 1204359) (lf 1204359)) (node (lf 101717107957927) (lf 8043735289215570313288) (lf 101717107957927) (lf 101717107957927)) (node (lf 990909030104334484) (lf 108857557303304) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315186360) (lf 8560280153176907939914) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 106505) (lf 864791188308672552) (lf 106505) (lf 106505)) (node (lf 516143) (lf 1004418175020449804) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 936825694213242892) (lf 1827031) (lf 1827031)) (lf 8658067521)) (node (node (lf 8043618171440365453450) (lf 8855274920576303972398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933703852041) (lf 1004413780195098684) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905372803303) (lf 7305793449980110340134) (lf 136905372803303) (lf 136905372803303)) (lf 3522875)) (node (node (lf 2751782921) (lf 1135024762163740724) (lf 2751782921) (lf 2751782921)) (node (lf 7583965261) (lf 936825693675814920) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 7305793462074738245692) (lf 16443662547) (lf 16443662547)) (lf 3285391))) (node (node (node (lf 1105927) (lf 864776895462899740) (lf 1105927) (lf 1105927)) (node (lf 35737953542185) (lf 1135024762163740748) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973401685) (lf 120953527566344) (lf 5973401685) (lf 5973401685)) (lf 9298289549712696230074)) (node (node (lf 12013756563) (lf 927847081589604392) (lf 12013756563) (lf 12013756563)) (node (lf 680003) (lf 1004413777510744084) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 9002776801278559600660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260675)) (node (node (lf 121508719763613) (lf 9298113871936450363438) (lf 121508719763613) (lf 121508719763613)) (node (lf 129206509461643) (lf 1099000917779185732) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 8560136020396645777450) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 12684976269) (lf 7379562422871689527354) (lf 12684976269) (lf 12684976269)) (node (lf 102158438020456222141603906) (lf 765703198936973320) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 1098981670956761148) (lf 139104933028083) (lf 139104933028083)) (lf 3539325))) (node (node (node (lf 5033517067) (lf 8043735265026314502172) (lf 5033517067) (lf 5033517067)) (node (lf 138001260109995) (lf 9298239993616737894484) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733373595) (lf 8560036924712169029644) (lf 121510733373595) (lf 121510733373595)) (lf 141304224522429)) (node (node (lf 954848892909928580) (lf 119852807847976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1630279) (lf 1044940128051331110) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 9002857866071852417044) (lf 16443580645) (lf 16443580645)) (lf 3195157)) (node (node (lf 1564833) (lf 102259682132020) (lf 1564833) (lf 1564833)) (node (lf 59928820162629) (lf 1099000918181838922) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927727) (lf 891810590002561074) (lf 7449927727) (lf 7449927727)) (lf 3277139)) (node (node (lf 925743) (lf 9150566947541339553850) (lf 925743) (lf 925743)) (node (lf 51133264076883) (lf 1044928579017981960) (lf 51133264076883) (lf 51133264076883)) (node (lf 7986667575) (lf 909834884116725828) (lf 7986667575) (lf 7986667575)) (lf 1080973869248479267))) (node (node (node (lf 9887797112474035109892) (lf 981880382318559272) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 68723570810909) (lf 14965997576) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241820701) (lf 846753701665669132) (lf 6241820701) (lf 6241820701)) (lf 2105583)) (node (node (lf 101165808402580) (lf 1117012562409111592) (lf 101165808402580) (lf 101165808402580)) (node (lf 48933166964805) (lf 105014769844266) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911047) (lf 945837291514511380) (lf 16040911047) (lf 16040911047)) (lf 3244331)) (node (node (lf 1867908) (lf 954873077803057204) (lf 1867908) (lf 1867908)) (node (lf 114912858300559) (lf 134155384815704) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194641) (lf 9002857885863061717048) (lf 7584194641) (lf 7584194641)) (lf 3514795)) (node (node (lf 1089973376620322962) (lf 8855365002464456196160) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045637) (lf 936852081955274760) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305946681) (lf 9003002007648207601732) (lf 66528305946681) (lf 66528305946681)) (lf 900805692213231644))))) (node (node (node (node (node (lf 548869) (lf 1080949679992406044) (lf 548869) (lf 548869)) (node (lf 64324987412501) (lf 8855419045659984740416) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330785989) (lf 103361341259784) (lf 121510330785989) (lf 121510330785989)) (node (lf 113643749955258445145505848) (lf 936857580050448454) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 385039) (lf 102258474123304) (lf 385039) (lf 385039)) (node (lf 12685107357) (lf 14966161416) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 882782498684698636) (lf 68725718491165) (lf 68725718491165)) (lf 2056415)) (node (node (lf 1946378251) (lf 837765192095268910) (lf 1946378251) (lf 1946378251)) (node (lf 44535120453641) (lf 1004413779524010034) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 9003001981259928535060) (lf 1908841) (lf 1908841)) (lf 3309875)) (node (node (lf 56628540137479) (lf 116553870311476) (lf 56628540137479) (lf 56628540137479)) (node (lf 8781650092566125265038) (lf 127558314983528) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541480) (lf 882806689282687032) (lf 140753663541480) (lf 140753663541480)) (lf 3309923))) (node (node (node (lf 1409359877) (lf 1080949679992504348) (lf 1409359877) (lf 1409359877)) (node (lf 7010591510958326464662) (lf 9150666034429723279432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 111057922768904) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615675) (lf 990906273405534288) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422724115) (lf 1116992771199516712) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 1044957718492545036) (lf 1581121) (lf 1581121)) (node (lf 193522637176920) (lf 990868890010189836) (lf 193522637176920) (lf 193522637176920)) (lf 1056833)) (node (node (lf 10478164980977407000588) (lf 7822284274044454305838) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595147973) (lf 105015977803836) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 8560181054193896308774) (lf 136904835899593) (lf 136904835899593)) (lf 3440961)) (node (node (lf 1400875) (lf 7379562420672666271798) (lf 1400875) (lf 1400875)) (node (lf 131955422773448) (lf 747678904554258440) (lf 131955422773448) (lf 131955422773448)) (node (lf 16846315699) (lf 882808888305942588) (lf 16846315699) (lf 16846315699)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 9298023790048298139676) (lf 13355835527) (lf 13355835527)) (node (lf 136902151184567) (lf 1135039055815114828) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120901717) (lf 7231790286609372577804) (lf 8120901717) (lf 8120901717)) (lf 68727329235005)) (node (node (lf 29139004465157) (lf 1116998268757737512) (lf 29139004465157) (lf 29139004465157)) (node (lf 1613893) (lf 1004423673115541524) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9002812830075578630164) (lf 1925351) (lf 1925351)) (lf 3383707)) (node (node (lf 8117288054694580748428) (lf 9150666020136072118318) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8634058124478159274122) (lf 122608834936902) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126030764498567338) (lf 7674737340853250474026) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3162443)) (node (node (lf 131403384971431) (lf 9298023806540972556346) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 945847186716147720) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641205973) (lf 9003056046445689634876) (lf 136905641205973) (lf 136905641205973)) (lf 105557411561507))) (node (node (node (lf 11476787339) (lf 9298140883638609985564) (lf 11476787339) (lf 11476787339)) (node (lf 9224227823600260169882) (lf 122608700391487) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 7674647252368028483596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1153060609606779068)) (node (node (lf 1499287) (lf 1080977167783411752) (lf 1499287) (lf 1499287)) (node (lf 118211393167559) (lf 860285396771553322) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876165) (lf 8117450179329202356244) (lf 1876165) (lf 1876165)) (lf 3375389)) (node (node (lf 1237135) (lf 1135009369000722484) (lf 1237135) (lf 1237135)) (node (lf 59929625468997) (lf 1004423677276291154) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 9002956961756329164850) (lf 16175194287) (lf 16175194287)) (lf 3424599)) (node (node (lf 1466419) (lf 7896107289032050409536) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 97863783038984) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 936856481880997956) (lf 16577880279) (lf 16577880279)) (lf 131948912148547)))) (node (node (node (node (lf 286739) (lf 7084333436405832597532) (lf 286739) (lf 286739)) (node (lf 64325524299797) (lf 9298276011418640646208) (lf 64325524299797) (lf 64325524299797)) (node (lf 117112149942421) (lf 936856480001851400) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956283625) (lf 108858899628102) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 13892706443) (lf 113254932578344) (lf 13892706443) (lf 13892706443)) (node (lf 16980123837) (lf 1004396184787566604) (lf 16980123837) (lf 16980123837)) (node (lf 139103053717661) (lf 9002893890470824935436) (lf 139103053717661) (lf 139103053717661)) (lf 2023615)) (node (node (lf 10537361555) (lf 963865983540690990) (lf 10537361555) (lf 10537361555)) (node (lf 48933703852101) (lf 1044940128856637490) (lf 48933703852101) (lf 48933703852101)) (node (lf 66528037642281) (lf 8560090982201348735014) (lf 66528037642281) (lf 66528037642281)) (lf 3359031)) (node (node (lf 88859811120685952352403462) (lf 138546787221556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465229) (lf 747674506507681800) (lf 5436465229) (lf 5436465229)) (node (lf 140753663492304) (lf 936849883469054008) (lf 140753663492304) (lf 140753663492304)) (lf 3228009))) (node (node (node (lf 4630683653) (lf 7084387479601361141788) (lf 4630683653) (lf 4630683653)) (node (lf 1515577) (lf 963883575726948428) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1098992666072973320) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 990907372917162066) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570453523) (lf 927843783054671912) (lf 5570453523) (lf 5570453523)) (node (lf 1153027620231151800) (lf 860278798225293332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 1044912086612508684) (lf 876645) (lf 876645)) (lf 17249018097)) (node (node (lf 86322065875085) (lf 9150449847353957941294) (lf 86322065875085) (lf 86322065875085)) (node (lf 114362699792580) (lf 1004411581708681284) (lf 114362699792580) (lf 114362699792580)) (node (lf 1117020816129425608) (lf 1044926379995103270) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178821)) (node (node (lf 11745452171) (lf 900819986133090358) (lf 11745452171) (lf 11745452171)) (node (lf 16107839688) (lf 882786895388639240) (lf 16107839688) (lf 16107839688)) (node (lf 68727597867093) (lf 8560181066288524214332) (lf 68727597867093) (lf 68727597867093)) (lf 3506553))) (node (node (node (lf 891803995751956615) (lf 954848888547278876) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1531963) (lf 9150548944137946316878) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 9002677717688710758412) (lf 67626206978123) (lf 67626206978123)) (lf 114852675792889672121417788)) (node (node (lf 83418980840616371454885892) (lf 963880277192015912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97926681115941660810297348) (lf 1099000914557960212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 7453331363877431509012) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 8117414157133615890572) (lf 864791188308672564) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 51132458688581) (lf 111063492919370) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408036) (lf 846774592386596914) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3359055)) (node (node (lf 1071961176664260750) (lf 9150485882748046737466) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092909203) (lf 91266713174024) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498644) (lf 8560181070686570725444) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 117653516083252))) (node (node (node (lf 13624500363) (lf 837765192095219752) (lf 13624500363) (lf 13624500363)) (node (lf 68723839311931) (lf 122605478772744) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369947) (lf 7453313345080875483148) (lf 8389369947) (lf 8389369947)) (lf 1056887)) (node (node (lf 12282159239) (lf 1080980466318344232) (lf 12282159239) (lf 12282159239)) (node (lf 8486466157489772093634) (lf 1004413778987139114) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7047274567) (lf 7674737328758622568468) (lf 7047274567) (lf 7047274567)) (lf 3359007)) (node (node (lf 8191210140627507527822) (lf 954868679756480564) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 120959097602136) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 9003056040948131495986) (lf 16040714415) (lf 16040714415)) (lf 3490139)) (node (node (lf 92487031319405306755432466) (lf 927847081589702720) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135158293) (lf 101160975794184) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 8560235113882099269700) (lf 16577650871) (lf 16577650871)) (lf 1117024657037197347)))) (node (node (node (node (lf 1204357) (lf 819740897712701468) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 1135017065582264392) (lf 1499191) (lf 1499191)) (node (lf 134705007206549) (lf 107759387836424) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284712) (lf 8560235117180634153034) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 927837190347636870) (lf 131948911951912) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 532543) (lf 1004411577950584844) (lf 532543) (lf 532543)) (node (lf 138553297944732) (lf 8560199054298754662412) (lf 138553297944732) (lf 138553297944732)) (lf 8658067577)) (node (node (lf 12550627475) (lf 7084369475098456277038) (lf 12550627475) (lf 12550627475)) (node (lf 48933166948361) (lf 1099000916571226162) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 7305757421183091310630) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035)) (node (node (lf 126456052433063) (lf 1117009263874179124) (lf 126456052433063) (lf 126456052433063)) (node (lf 663631) (lf 846753699786227720) (lf 663631) (lf 663631)) (node (lf 7718199347) (lf 101162318233656) (lf 7718199347) (lf 7718199347)) (lf 3260781))) (node (node (node (lf 1220741) (lf 9150422815860589019164) (lf 1220741) (lf 1220741)) (node (lf 35737953558569) (lf 1135023662652096588) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 7248478216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 1098999263142838360) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161191059) (lf 1135009369000722472) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 1004406080929234964) (lf 565315) (lf 565315)) (node (lf 942187) (lf 747678909252026388) (lf 942187) (lf 942187)) (lf 3187075)) (node (node (lf 88521223348365) (lf 954858784151928878) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979639883) (lf 1004423676336767044) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 9003056034351061729318) (lf 7315742795) (lf 7315742795)) (lf 3293509)) (node (node (lf 1053944579064422538) (lf 1080963973643862070) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 63228026200147) (lf 1044916484389896200) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389332) (lf 8560226102284798001212) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3391869))) (node (node (node (lf 1138699) (lf 1134992876326453276) (lf 1138699) (lf 1138699)) (node (lf 103916399648923) (lf 9150548947436481200212) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439179) (lf 7231871351402665394188) (lf 121510733439179) (lf 121510733439179)) (lf 139105067049149)) (node (node (lf 10537312389) (lf 113254932774952) (lf 10537312389) (lf 10537312389)) (node (lf 954873085387358340) (lf 1004413778718703654) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852630117) (lf 8117414150532183326740) (lf 7852630117) (lf 7852630117)) (lf 3326221)) (node (node (lf 1319067) (lf 1135007169977434164) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 1044957722653294666) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314358860) (lf 8560172053591711318066) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3162451)) (node (node (lf 7583686697) (lf 1116994970222952506) (lf 7583686697) (lf 7583686697)) (node (lf 8929206032956583854226) (lf 882798990016725000) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 909834882774548548) (lf 8121147479) (lf 8121147479)) (lf 136352529055796))) (node (node (node (lf 42333143932939) (lf 927837185984806952) (lf 42333143932939) (lf 42333143932939)) (node (lf 35738221977629) (lf 122608700391432) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605853) (lf 7231970430594467725324) (lf 68725718605853) (lf 68725718605853)) (lf 14093889000144529899582)) (node (node (lf 12416458901) (lf 1117010363385823272) (lf 12416458901) (lf 12416458901)) (node (lf 8486466157489704943750) (lf 1004423674591936554) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 909808495837659156) (lf 16577798375) (lf 16577798375)) (lf 3309863)) (node (node (lf 319523) (lf 1116998268757737524) (lf 319523) (lf 319523)) (node (lf 12322920481182758551566) (lf 12818677848) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 70926084186217) (lf 846777890921480248) (lf 70926084186217) (lf 70926084186217)) (lf 3440993)) (node (node (lf 133053390700723) (lf 1080969471202000960) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327403610181) (lf 882808885621522440) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926621122649) (lf 107759388000324) (lf 70926621122649) (lf 70926621122649)) (lf 819740897712603164)))) (node (node (node (node (lf 1204363) (lf 85767007666204) (lf 1204363) (lf 1204363)) (node (lf 101717107957911) (lf 9150539933640156676168) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 1044943972181000200) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153058410180968632) (lf 990902975944425546) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5435924489) (lf 900819985864507432) (lf 5435924489) (lf 5435924489)) (node (lf 1581247) (lf 105012756414476) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 8117504218126684389388) (lf 1827023) (lf 1827023)) (lf 8658034801)) (node (node (lf 1286173) (lf 9150422825756193669166) (lf 1286173) (lf 1286173)) (node (lf 57729796874249) (lf 105015977639996) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 7453367402570055188518) (lf 132506789404873) (lf 132506789404873)) (lf 3244349)) (node (node (lf 7046766631) (lf 1135026961187029044) (lf 7046766631) (lf 7046766631)) (node (lf 663629) (lf 76971719622664) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 7453367414664683094076) (lf 16443662515) (lf 16443662515)) (lf 3482023))) (node (node (node (lf 2617319431) (lf 7822284264148849655836) (lf 2617319431) (lf 2617319431)) (node (lf 66524816023605) (lf 1080983764853276748) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882133) (lf 127550597431304) (lf 66526426882133) (lf 66526426882133)) (lf 2072701)) (node (node (lf 14161240211) (lf 954868679756480552) (lf 14161240211) (lf 14161240211)) (node (lf 1614019) (lf 1004417076045676564) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 7231925398996240449556) (lf 1892581) (lf 1892581)) (lf 3285391)) (node (node (lf 121506572181645) (lf 8855401021365870575662) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173398212802) (lf 1004413780866187334) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 7305793452179133595690) (lf 16040943787) (lf 16040943787)) (lf 3260743)) (node (node (lf 1548429) (lf 864793388137316410) (lf 1548429) (lf 1548429)) (node (lf 102157552558725185994768402) (lf 828753594659684360) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905641320661) (lf 8560280145480326545468) (lf 136905641320661) (lf 136905641320661)) (lf 3359103))) (node (node (node (lf 9597722763) (lf 8855392004271011168284) (lf 9597722763) (lf 9597722763)) (node (lf 7010609527555859234970) (lf 9298276022413756923988) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 747674511205515276) (lf 138003407855819) (lf 138003407855819)) (lf 139104664395965)) (node (node (lf 5838659603) (lf 131948912148520) (lf 5838659603) (lf 5838659603)) (node (lf 47834058006599) (lf 1044957720237375526) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 7305793440084505690132) (lf 15638241477) (lf 15638241477)) (lf 3227925)) (node (node (lf 1826977) (lf 954865381221548084) (lf 1826977) (lf 1826977)) (node (lf 44535388872717) (lf 122609505861712) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 8560199075189475590194) (lf 7449731119) (lf 7449731119)) (lf 3342675)) (node (node (lf 532521) (lf 9298239979323086733370) (lf 532521) (lf 532521)) (node (lf 48933972369477) (lf 93465736462344) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130803) (lf 9002920942854914785348) (lf 16712130803) (lf 16712130803)) (lf 1080973869248479299))) (node (node (node (lf 10537246859) (lf 1080959575597105192) (lf 10537246859) (lf 10537246859)) (node (lf 11658900736126696718364) (lf 122610311200776) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8389369933) (lf 8560136003903971360780) (lf 8389369933) (lf 8389369933)) (lf 2105567)) (node (node (lf 12349259924) (lf 1135026961187029032) (lf 12349259924) (lf 12349259924)) (node (lf 57729259987013) (lf 122606955888682) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 8117513229723985657876) (lf 16040911015) (lf 16040911015)) (lf 3309867)) (node (node (lf 1368103) (lf 963880277192015924) (lf 1368103) (lf 1368103)) (node (lf 131405666967751) (lf 1044957723861254236) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584161873) (lf 7453367412465659838520) (lf 7584161873) (lf 7584161873)) (lf 3539297)) (node (node (lf 31339638579221) (lf 8855392024062220468288) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 945859281344233480) (lf 51132995510293) (lf 51132995510293)) (node (lf 66527500640313) (lf 1044942872938086468) (lf 66527500640313) (lf 66527500640313)) (lf 85767007567900))))))
set_option maxRecDepth 524288 in
private def p23192 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aac35b43d5858a0f5228cc51900aa1e443b886ce9ddf039c1154eed89f6065a132c2a104c93bae150863104c93ba634b85b10c99074615281d09dcf0a7c0b982ac9dcb0734771c56d0ad61332165c2b705953b860bc805903553b76199833106fe0bda706ce0d1bea0c346e64e0d86320c047064c95992a3b74644835119593b7664a8edd069e323276fc31909aa0b3a76ec355192b326464a836719053b6e34186790c3928fe51f846f148d31760d2819d18b93b665e7819f187d1a6634c864c9daf06940ce8d249dab03a421b4ed386ae0d4c6fd4ed1805a3b1a767c15702c203ea766c17900ba06aa765cec11d9317342ce841c9d8f136416846f986d6136429c82b702f2016401681ab0df20b4239bc7710e6d3b160ab816102013b0e273803b02f93b0627285ca9d7f1dc43714ebd8e721b9639086e49d770d9c1b48ba2914f14144534eb9819204a275bc447094d3ad6356866685230a44759c6ad05653ac634e82a89d5f1a941d184a88cd701fc335804500413ab626b86450aa93aae2ca83fb014e03340f68ea98e061b6a752cca30d521a5274fc2c1093e127417b4e958c1a185434a4e9187f60332746c05d03511c0e3d98702820700dc0be40ff81fe05640814e8981820f6210cc29b043139f62bc87309cb30b04023809505ed38b610e88a69c4f37841b38e269c2b01941a041278952049c6f1c7751bab1ee43744d9182ea33260748100994718b431584cc992301941a147b59922379c3da8dd4992332441a983511945324670a836b1921327e2a0833f0c66133258cc29f0569284626e86130a551fa6317848d0ccd1f9e08584548f6b0d641a88c848f2b01941a2478d8f1a379c1b48ca28f1b0d9c1b68c848ef7327c716836b1bc51cee39486cb8efa1dea363c28f0cc51aee0738175048a040235cc629021a094a35bc5610d2919060be803b006e108a30fc5c50cc9053e2d480c103f105360a68157029d186e25e8ea50aa917d61038403014e033a2bcc7b50d95146e2b3858a8137026c2708d9489d700c404144a58036020a1dec3b10835026e5f781a5013502b630f867b0c35026e6cb8b1909ca36645f784e71b020c64056809b1b160d4429b82bb099e0b3439886b90f1a1ccc35d8795077a15ec26785170a36153427684eb0bea190c32086770f7e1b1c3b984a4877b139c28384cf071615e4199851b0a9a16c44bd40ad805202b204dce8909ca366426284c101360ae415e8d891b22365c1a2834308ae117c1bd8d931b1e190c1b085790fd21f9c06fc6ab0cc1026e04d80ad89ce360204dce89098a13041a2809b1b2613946cc8e8d1d122fbc18c8e910e5e1adc39d82c70a0e131426084bf06863a546c7833306b6284420d83c5015a00f40208e9e815b141c16384e51b323a245f783191d221cbc35b873b1d2a0ccc1b787310d721b2c72c8bef098a12fc6c482f5009a344c0d08054813713946cc8e8d1d122fbc18c8e910e5e1adc3ab873b058e141c26284c116323aa422584571cfa3644664859307860ef406f80ad06863a546c7833301360d7c6388e7f806204fc041409b88d228442448a170d36026c73f4ea99d12131426083449d1b100c1fe83eb1992364c6c880b71d193a4626784c509820b3c1fe83eb1d220d12744c0651d1231c2753c64306da1552746c4c509860f6c1f58e8c9d4b1e4c3d987809d4714e42a84ea18c8a154a74fc2f51b111b860b880fc8d7f1cd435f86e101953a761668e9b8aaa3a663998e978f4e1e52745c6450b751be674586f89d273a4c6c04e9586de0dec6c484ef00820b8a749c31917dd3a466c984571b213a3e2f780f304513a366c8845707ad1d1e3a38e8b8f661cba744c09d17dd3a1e05480cc9d0b136c017840305a13a0e2d3863b03f53a062f780f3086d39fe0aa84a70dde1f043b94e7d8896115c6c882bd0b2602a41e14e7b8f3a1b8273cc6090c1e1a5273bc03505b139d62b2858a9ce7159c0e84e718c0e1c3c3e087a89cdf18bc2314e6185863982736c4fb0447088c2abc0490335154e2ab84af0aa5163e07b80f502dd16262c4867d0b1d39ae29b83550aa939862a2806f068502c605980b102dd1bce73086f29cd30a940e74e43893e15bc1c4466b825e04dc03f816f0162390a334c6690cf219aa721c083004204bc09b8e42870b127c1c247418ee21d0272ace550df1399e3d987469ccb1adc39d4e638e7639863d9878a8df70afc37d4e5f8f661be272ec005000214e40d44e5b81d205ba3aec6bf0eb9396627782e29caf1ae43c6474d89be1d3239ec6b90e7939563d987928e9b0afc19582d88df7138c20c82da83970a940e546c38d861d3237ac6f50f6a1bea382c7b30de51bf638287a70df91b663bc879f0db103be07680f1004103ae07780eb0041394e07280e300410ace14f82b2935b18bc08a8462914f01340cd45d3816a07e22e6c5d309861732119c233047e08c411e88a68467394c4d68233118d394e11a824111393946639809d17e1393e05a8e4d8b3e07e2725c17101ce04026c6c111022a0d126bfce4b1b1a0dac6bf4e4b86b20d4c6c34d9f86d6367a724c6810cfe04c409c816e9c8f0bfc18c831518393916340867903660992509c3a3073e0e845094e43809205ba720c447087a298271fc03505b538f601880dc994f329c65583691c69329e1b58367194d) (q (ReplayFast.packedGroup 6 0x214763c175163105560aa8786810b22640428f4c9d6f0b9c21c47e78c4a1f9a758c5650b193aae34d8483094d1f560e88e730ada14aa042c08502fe22640dc81e303aa2684489871d8ace0732267c71d0efd026606085a903f50216155822f134a09a404c84cf02fa040c1468281002620a44b2862702120a7c1178899048a02143ea4ea78026007406e4e9d8ace06f40e64e918c9a135c327466b806219aa0e4c2a503913a361618f00993f05e477d47c5856e3a723e1c2a31ddd1f061528ee48f7f05ec75547b999fa3c323dbc0271d211ece3508eb68f1b135c753477b8f1a1dea3d6c2a11e911e9e1ac8ed28f470dac768479f80523b7a35bc62d0d6d1df61528ef2852f0a5c7584771856e3b1a3b7c53b1d191cb6359858a8c3f0b0c64f45f5805e17d2172c6a90c3d06ae0bc81aa835305e40d4429b85720b9210dc29b043506360bb818c831705dc0c5418982ee06220c7c177031d07be0bd81ee85530a5c15442cd856e0b32164c2b705910b4615b82d087830af41e042e385720b8a1dfc2bd077d1cae396872a8e3b1cb438e47158e5a1c520aac77d02a91bae3be86ea8eab1df43aa47218efa1dba008c72100211b5e39086d68da31c8436846c18ee21b023a9c79f0ea51d163cf87448ec71eb43b1470b8f5a1c2a3b3c7ad0ecd1e763dc87b68edb1ee43b647618f721d823c2c7c10f091b163e086c48ed71f043b547658f821d923a7c7c10e9d1c5e3e087168e1f1f0438747898f3a1e8a3a4c7a70e911c7e3d3871e8dab1e9c36a47818f661e0235ac7b30d691d5e3d987568cef1f1433b47878f8619da3c2c7bf0ced12f63c284bc8f071e0c25e47818f0212f2378c78909791bbe3c384bc82ab1bc40aa46c58dde0552008c6c500211b0636080108d7b1af400846b58d6a0042374c4a90eea1ee4374810902521edc313864d0ee61f0438b820704a53b2e01c841505b5094e14c825284ab0a6412a433985760ce21e1c2bd078539be24d8e6e9c7f0afc71f4ea9857e3be2747c49d1da91b3e15086ce9c5b14147164e898a763b3270ac2c31c293a162d48e888f2b0b0c3ca4e81856e3a1235cc2990d7132461618c909cef0afc73b4e73854a39ca4d6c48d1359073615281cc8713127c1c44d8d858638fa16cc2bf05b1118624d846085af0afc16b42db857e0b6a16ac2bf05a90d1e161834686830b0c1a0433f85860cfa1c3c49f070d08ae151822a845b0a8c11642678542099a130c2a104c1097e150825e87b30b141ec43d3858a0f4a17ac2c105e910ee24e843a8873127421c4437893a10da114c2a304510bde16082f685e70b0417942ef85820bba178c2c105e10d0e1618342868b0b0c1a243d7858a0f5a219c49d086510d624e8434855f0a7c15742b1853e0ac2156c29f0559119e24d846688c7126c2314465893611924cdc2c31b19265e1608f2a9307092479343d1858a0f423ebc4e502050a460b982908e9b1274740471385463a3a388c0350e991bee01c86fa8b7313742e541cf814e07b475480ce810b255414d8f5113361774070821b0e261c443be87ad0de21c640aa8255010a069c0ca819b09fe073a15ac8a7033613ec19840b3816e037204ccec31e8e02cc27281031d963d0c234809901fd02ce7a389a501663d0c14f8175056a3b0c7a185b9132e108c23480988fab03ec0b38f34813309144aa829b02ea3d444cd828d0bba0384414821b0e1e1c4c3e0877d0dce1bc404c45b99e8609144aa829b02ea3d444cd85dd01c2086c38787130f821df437386f1051a20a42428099848a255414d826905022594084812b01320552059cec31e8e1f5444c8983006e05f425f84e1037206fc7a1829f02ea0a3415a80f5048a0ccc19888a701660f6c3eb8bd1179e2f0c5c785b906d63cdc76847d79dae069469b8f391a5d02ce3eb80dd003a02dc0598e9f02de0e0417b84370d1607342c3891303ae26827abc02f059d3d560678ebd059d1b8e3b886e301993d4e26e852b0992172a7a8c0e901f53d3e3d687109e9b077c4bb4f3987ee3ce27a5c5670b0d3d260d6825e9e8f3ccc7a1cf4312ed3d16073824d01fd3d0e0ef88989e8305c407d4f3f8226051279ec12117453cee0ca8197002612fc0be4f39805216e41678f378e6e1e92784c0a71e113cd60f181d5134239cc4894f3382ea0aca798cebf0f493cbe0228f2903313cb6026833083931a540e4816e9e57013428282f69e5302440468020859f0adc1674f278546179407382289e4b1a9c2534e458232391267eccfd07c20fec1fb8ce299fb33f41f783eb19c933f667e84031bd53c0e0748f029e4709b4790c10902513c7e1f78dec9e2b1a84223847d1e2a1dfc09486ed8e5a1bb2229c3b308a53c7627d852e9e37158c2b084cc844f0a8c07382269e33180478bc7770f571eb43d54f1588fa129a788cf1113fd3c4e6028ba102422eda788ca030766281a787c4fb0a55326e1a8836b19353c366768df907c637c2785cd071bfa0fb47194f09856e00bc0668ebd059d3c1e088807f02893c1635586629e0712742f582eb08713c06198833306f60bda77fc2c30a8a1332131c2a104c53bf60b080f89df714e402c84bd03521e24380c7210e013be601d82da9def05c40b0814887a3126c24e83d09deb140c27f86949de706b413041ed82f607b2778c1dd125d1b3e31882628d6f) (ReplayFast.packedGroup 6 0x1b6a81fc6af0c2e1a2c2c2503d8782002c14d4461876211a4230844d06ae28ca81dc5b70a96145281cc545068940de248811509310b8e277830d00820b8a81ac21d033540ce03d80caa06308740fc502f898212fc1bd82f300360d0a816c33305dd40ae0d9811904bd40a635384a8a04f1a8c15487b10c0940961a88aa8a04702bc2cb83c2a04300340f7501f83ba062a3d8c72b0f61060e10081770d121a0415182a50b5a191433189150c36060c4ab501d8dca0332383c0a7005e1c1a80dc017003e020a80cc2d1202f3a642a850158b2207da745c3ef0b263a2a809c2a105463e82743ce8716c5404629c878c9cd7113419c447780fa11dc735500fa01e00a40128a92a01f29d40168a6aa01b13bc28b500b8b3a13323a0c2a3054a3bb2100d00b04011bbe3a086ee8de3040c07d453b8a761bc4744500b85460a9479d5009806e0372784c4031e11401e26585ca955f0a8c14f8aaea00b3a5c7f5500385420a94800c54500de06da7ffc57b0a2d3ff629c87809ff707940ee89229ff3131c1a14f319e621eda7fbc5290c2d3fd622b87949fe7138c2098e3e9fe30a8415181fd818216a40fe4fef9d2e153a7f6c4d11fd715ec2a84fdb9fb625d24b3c26d12cd3fa602c807c9fcf04fc7f2c06501053f8e31f85d09fc309447efc5391dc13f7626e85ce9c7b04fc71e4fdb83b224427ecc81b103209bc4154fd7861a13bc020829a95c713e417a4add8bfa0212568c6810d1e1862383c1ed0dc61c1a557caaf049908067eb820115a22b4e0b4815d01f52b4657182a3053e00dc0be84e115ba2abc042824d0bf62b4a557c6810d1e185a100c68105461a3c14f8fd315a23f5c571820704022abc5698103049a138430b4fd782d205743eb80fa9fab13940be4fd385420a8c0fb81f509863f4600b817c9f9f09e414b47858532189c3c24fcd9f9a25a4137895a9f9b09cc13c89bc879f132417983cf08753dd62d38f748c9f189c3274f9580423ca47ca4fcb80f604aa7cdc3ab06651da633d868b0b0d1d9635081268ea711bc312869b1ec209f47cd467181121da43b287530ee60de4338821a855b05d41564fc9823618ec2314f9d8d52171430c41078d363e7203bc077020e04aa7a7c1090c4e094a775c2891dd5177614682b284370e8425540e18bba038410d4719890604aa328cf4f0e3107ae0f586508e2b1c543bf4fc781de10e270fc40908cd37662eb8604817f32543d38dd906d6387a05dc0bf017605ba7e2c3cd092d3f0e70d8cab06a637da433c47f090211b44334ca7994e37ca7e0c47f090211e44314fbf8542044c0b74fbd822609927ddc6790b153ee62b78095070d277607089dc9f6f044c36745338b3e173a298c531097e14ca7dac091032207427d9c0d301b6008235ec6bd0eba0f0a7d8c3c5086d3e5e2b78f969f5f059c1164fad81b205227d5c4e71d953ea61ce8f609f4f07744404fa585020ab234cc47b0d311de63a987789f4707a435c4fa1816a07d27cfc0f308711a6634c81eb1d5d3e762538f9b83d61932414c69b10513e6679481d09f2f02540e849dd8bba086238dc6270c4a2772375c6eb0e351ba624186e89f2b06bc7344f9381d23ada7c8c1e704513e3e1e2874c9eb30a047ac4913812a244a7c6c6d70e711b0636086fe9f17395c3984f898d12199a7c3cdbd19aa100c6d14f859ca604027a1c4c10996173a3b6c76d0ee902160428f429f0731ec04e8bfc934305c40a248998d56146a042c899010a3d944d04f599eb606b4159815702b63d627c0c6851e4d3dfe270852e84ab042412a4f7d81d210e212ac27504a91d463b687509ef719ec34186669ef301f42aa86d70f353dde2f3869486ef0cd42af83769eeb168c34a4f738d660aca7b8c67d03a13dbe39486cb09553db62a181b69ed70f142318683086d3da60d68f2702c63baa7b3c10904da04aa7b2c6b31e653d8e7b0855d84ea15727b0c4831ebf1a6c2544f5d8d5a3cca7adc1ad0cf219f413281631e4d3d66793868504c9095631382549cb7127472d47258f3a1c927a6c595193d1d163a287789e93035c06880208f0f1d543c34f47878a3a3a314c0c3045e03fa22ac629066a115279cc1b10a8d3cde075822a9e6b022c1bc4e918c76119a2edc46708ca0f1424c40f982b6059c07c442d88820b7c2ee80e10859157631381090532120c34d87730eea1c5c6ea879d04aa094c094812b0c9e193474880590a721654053807b0aa21e4c72f87030f0206a40f685db0aba1e12795c0e704513c9e0d68e689e1b1bb43de4f01821a18a412a4085810a3d0a77dc10d08a93b7e0ad816701f5021676f86b3010920a641484a89df313ec0cc4ef38a0a0bd2777c17101b2051a772c68b08713b7e4d0889983c6226276bc0c301f53b5639d84a89da7039c07e49778256378c2544085810a25dc44c4ec78c5e11924d2c6b50e5d25de0ef828f12ed114e085862508a525962b38e68922715bc7344085810a0be448942d589be0b52489c89903aa078c48989a10ace06e42c381cd09c23c72042c899010a3d324aac0d901f502161468f43010a3b1a414c64f03d71e743ba408591323d34122895510522694241869b010a188c44c82690502259408481eb04a607540f1871b12262684365851b071612a2042c0851e851c0639b86ee8de31c043784ed1806e3b36270817c810b))) (q (ReplayFast.packedGroup 6 0xb2e02d835707b6000c268853705962b042068ab9005a0b4439787390e66399c36b8e9708ed0b2e29b8357000639ac73387930a6e3fb2038c3db00e6000c0b68165083210443a380710e920b2c29c874b0eca093c77086f90dfe2ccc5988b370d8639aa3a5c53909a201640bc841108320f6c525836d0e962d345988b070b2e00b4168872f0e721d5c432474b8d8a2ccc2268e6b0e961d748118b048d8b0db401682d10e5e1ce43998e670dae3a5c3624a4b96a62cdc3d3802d145f15ec82944e989d23a7c5a1486588222d3415e8b5107b602bc1e08011084a00f459f82c11f651d962cf875b816a07ea3a4caed15de2bdc26a802d06a62d1439787390e66399c36b8e970d8a2bfa3a3c41108320f6c33f849d0d1a126c1658747166a2ccc5988b37089a1e9c29b8a391cd6110c3a58a410eba187412490231c9e2c123a3c00309a20adc1b587a30e663a5c3a38b530a6e3faa3a3c2b70f461ccc74b87390dae1cbc733836b005a000c26886c500061a44343867f0372199c58e85870c9215ec52346c580b614dc23bc33900b611da165c0030cfe1274346849b16b62e045bc8b6b16760d4c22684d5005a28e416884430e5e29043ab861d0492408c7278b148157126c24f8e1480bb3c5c30340038eca2d5c5c385370d8a2ce41a880ab16fe0b2c5b4844d07ca1d2402e8b890b260f0c006800306721d1c3b8474986a214dc3ad875d0e921cd419c80010ee1017602e87d7159101763628b3901562dfc1658b6907ca1d945ab844d170e0d4429b802f01521dc439787391cce1b94735833901962a9c02e812515f606f459242cb81562dfc5c3876516ae1b1459c8351093a126c1628e8516220b2c564802f07fe029c3b887390dca032c0918125154e06fc59242cb81562dfc5c386c5167213643b28b5706a214dc1e9841107b62e245ba8643145e3a6c16440ab8eca2d5c055805b154e015c4328a4b1592036406d8082815705ac0af80fb0eca2d5c5c385370d8a2ce41a882cb0e5e399c19c88650156102c5b48b7507762b7c0148a82859721941ed8b870d8a2ce426c876516ae0d4416582c890cb2e1c3b28b570d8a2ce41a880ab0d0e19fc24d84910926047c4328aa7027e050c5648663005e41841e8877114662da439c83bb0dca032a432c49b092612445c386c5167213643b28b570a6e016c01688648d8b126c837906b0922124c3628e40a0d741bc8368b6920d62e245c3876516ae1a1c33f849b16fe19841f3844d0c86296a837d06d16d241ac5c48b870eca2d5c05586870cfe1a3424d8b750c2e390420a8b7f0cc21134321844314c941b60b5815f20ce03ea835c16b02be1bec07d5069903e11c44c54b4586a60b4256fc49f093a02ac2128b45132e2b7c0bb876516ae0aec35a803f1505419e20783d28ecb1d945b49063893a126c24f8341067e007c80ec4cb07b124f680e87388ecb126c24f87651c2a2a9a3c6c63f0b951d9615e8b6101561a440b6867f02be059424d807314962b245c3876516fe418c3c6906702960a347348587127a190c3eb8b88927b24f41d98a0914c625160ed8944927b280452e81db1279419e5b082bd14962b245c3876516fe1e3401b849b093e037400f834720cb13040be478d95f60f6c29c87d717121e343cc87370f463b0c59c506394962b243b286870cfe3de63eb86608ecb292c564849b1ef2050483184930c7e0f6c20a87651671418e24d84969ef32d8403981c090cb18fc5c3811f10ca3de25b0c49b093e01bc2a2834694d3197c24a4a4d8b3e07ea525c0c31c8128be18b8a8290cb126c2488493170e1a1c33f8865167226945ab8359154e050c7f98662934b126c24f8341067e005426082da90cb41941a88b5690b31e242db47e5893a126c24f82ef05e2131c00d83468fc70da416847658936127c70a833f06822a9c29a84c700362e1c74f8b45057213648328e9b0f451b16343867f02821bec33142cb95060c5c5ba40ab82d6057c05580fb093a127c517849b149a11b45bf906316ea0b2c1e98a4b16d20f841ef906717110b2e061849b093e1274526846d0cfe1a3406c841710b2185c085807b0eca293a055c49f20c62d841d482f914d219fc24e868d0936022443287e514721f8c5418e41018641a451880d910a211c40858b7f082e1054205861716720cc45b48a3b132e1a8456f84a9024e1dcc03a86c5015601e4165803f134941a65ba867f093a1a341ed844707a628ec5b4861707be419e37d8b389c8305ac0af80fa90cb05ac0af80fb1c822dfc23688649c83390459c906516ae0d445c350658936127c70a8aa706d62e1a720c49b093e3904765833509820cfc5ab5063893a127c1cb839f145d219624e849b08f2120452980d910c939065ba849d093628e433f868d0df6185c7208a5301b21054432848116fd418620183ed17120f445b4505f8526199a82ec6a70c4a11bc13c8fcf0e4a193282dc49d093616442c98a9d20b302dc1ec43d3893a126c1e943d18b3a0f421e9c0b707a5415e1628e84a03f407c28b4a6d863229b282ac63b02360992829c5372033136480c505182ea092c58c4ef3809a3bca827c3a5070d413623d85af0f663c5c302504b8d5e18727c5cf8b0a2d3ffe0d28ffea093010c0c5504789f640d2735c05b06ae39aa822c24f03f5410e27c82f2a083033c1e186db8eae) (q (ReplayFast.packedGroup 6 0x2dc41dec2b707fa404474c87a2868f2d84001834715ea2cd45be802d06d60ef417c82ff0fca2d021dec5390be613443e283b90c7e164476043478be6000c2688b61077a2bdc59b8b850a7200b41b5831509ca1f141a3878c877b000c5b087d7076d0d1e0b68b610d2239a424d849f0992164426583470036066474f83bd005a0c541dc43bd89a22cbc04f8ad50572071464f43b98a7205e426882b7059a1cbc39987811d2e14242a843b786da134459e8b01005a0c541668539200a1cca012c4e70205001e001800709aa3b0c59d400780060004565906316d62d8457f8007059601cc24d849f067e14d47618b3b005a009439782cd059e0da41f58b8117160ce61b881c0804b05e401242cb893a127c27884ef0779009615e8e5f0f023b842cb8593049e2c543b28b8a800f0be43f28b4706122de2002c5391fd500060128e410596000c348867f0b0e00b40118357085200042138b3280033eac268802d000e0004002849d1662027c29b83590af63fac3c98e670f020ce42c983b9076e2cf420b8a54889f139c75444299676109e20a844e87a7126c248849707b6047c1ddc2d11f1a01f2165c2cb013a2a1a165ce41004a000c16583d307b6105420b8b5d07762cf21e9c427013a29e2165c6910cfe161c00184d1004a39041ab83d308522d3416582bd0b2600dc2bd844f16620dac1f582d10fd61cbc39987811d2e14e42a98aef0c8a06e458e444f89ce0b6a214c003084f134429b8359084e1b5c3cd8fea884f0d6402d849b00fa047c249437589361ce439986d706e90f4e00180251c820f6c20a83d309a212cc25c853716622d442bd87a30bf20c5423b873087a70094720841507b6000c268835707a62d3459882bd0af60dac80b87a287a71a342d6867f004a390430b841507b61a442c3800306ae0aec1ac83bb09a22ccc04f8b350b2617e47f5857b0f261fbc3c043bb86b228ba1bace9700fa155408f863f09290dce278803f0342062a1b8c1410936105c534435788160f4a0a5c17b0f02165c2ca8ac108122b3a01ec31914dd0096039815f02ca00f40128ac7157a051c0a542e1893a127c27884ef1562265c55d414b86ae2b3c001867f0d1a2b1430b85f907760dd2012c03d02960094170837106ae419c33f868d0936185c1b98427085211341ee8a5888532db41f98a34884f0dd406c83bb88e221521bac49b14810dce1ab849b16ca11345204371829600f401282e106ae419c001837106e617e45b2844d09361a1c33f80d910a6120c3308a4286e72df45b6844d093a126c2218a3886e3127424d837116fa2db41ee86c486e3000c34385f916ca0f9c23042e180062d741b882e10bf22d421b8c67f0d1a185a170cb5d20ce2d341f3800316a2419c5a682e106e20dcc1908a7886e7126c5128a1f08e203644254371893a126c1928b3f084a29842368a3a85c32d442508b4a8597127424f84f109de2b5c4cb8b3e82ab12dc259903c813f127424f84f109de2b544cb8b2e804b052c01e809f1662000c59e8b350bf2299c346867f0c2e127424d849f14ee009419082cb15aa265c597833114322894511837506e6128c228844f0852109c0aa42cb966a0c8459e85f909a613c41dd409f8d1a00f433f86170296000c24f84d5005a1b0c3f1872f0e62399472b82cb05c217e41b884f114fa0684274809f07522d7a274c00309aa0be4274833286e3000c24e849f15b2265c198833716a229f4171837116be127c1d442e18c820b8219bc49d093e2b644cb8b408597000c16584f109de0cda165c0030d862d74346867f0c2e0b841658b7d093a126c20d8b6d0d8b11342218a528d870ff41f88b7c8c8300b426a849b096a13c427783370c820ff420d87e314b21cd423788588c8300b424e849f07a60f6c3f187350f1216dc32183bd95c2265c5a34337893a127c572899716910b861b4802d09aa0adc24e849b05c22d745be83f10fc61cbc73383bd0c820b1474283d3162e05ec3c08a41093e0cdc23880d910b5190624d841b16da113452c4519893a126c82c43bd893a126c25b85911cd641645b642e1805a1354343867f09360ff43f187350f120b2c20d8a5908de11c42db8a5f10c216442ca85930cca0a2c3ad8b088597127424d80b707b2130c081414b807a127424d814b05962d9c05b83d909861902165cb53007a052c16582e1077913a624f85170ae60eaa170c003170a134c33f868d20ce2d9c30b8b710bf20b841908a7e85c301c424e849f05c210945a1899715b629fc1ddc03f03421462170c49d0936127c5308a4f066a28ea165c02514fd052e5a983d316ce2e041ac8b85000619fc346861716e20f842fc8a3480e3127424f84f109de2b6c4cb8b42807b000c03882cb0df61b0c0a58b3706a600b400184d507a22d9c02d82bb093a126c24f86c5146228cc51687e105a20ee41dd83370e5e1ad43c0803d05c213a2362c3d116ce0f7c5b8414b8d861a1c0a584d50e8e1b141e883f116c91b161e886c516d51d1e1f2846082970d5c1e880730d0e057c0b2849b16661134230847b08fa290c429829302951b0e1e88b4d16a62cc41f283690d0e19fc24d8a3308de11c451b905f109d0b2e1e8807302be059424d8ac7157a051c560844d059621741ee8ac485972af456383d115821a1c23e846080e301c45638abd05962b2a23bce570a29) (ReplayFast.packedGroup 6 0x12a43bc8378889b0f141e844298d4a152c0f58fa8884f007c00b813b01050f4608a8462879f05c44aa43b98d161a142d58f1a876f0edc18983071b990ede60e82fb18250e6600e80ed079d0dd627e82f28623011c0b74305876e0c141cc830d06e90c161db8311181e0c1460a43b787720e641db837487730c4460543b787320c7c6e5437586ea37921ccc3130731062e278818a87330c641808e0886eb0c7c1838dce86230c4461582ff18350c4618882fb183d0dc618c83011a4d0d5e3eb810309c22aba1a3cf7503f50ce623884a682db110c0b643378a8a01bc246834485c302241cc855b06f10b2e33e86850cc10b0e354861685771ac482841ed821604aa0b6c6a11bb105ae2ca81ec82cb110c476415f8b3a0f620aac59f0b95052e0dc8e68815706b4775409f816a0372000c16b02be3b5c000403d8af21b72003c0c30001000e0bc81c50edd000601e8003000e000404f8acb1fe62ae434886870cfe057c0b2849b093e385455e8351037e06ec55b82b30b0e09942bd89f713aa09ac4c6409f807a127c000849b159e385455e80030cfe1a3456286170bf206fc5658acf0d0e19fc24d849f156e198c3228a5114ca0cd4524403d800e000409f849b0926001c01e800080e306fc331403d882e19fc09f8687093606fc33184968003001c00080030cfe1a345448aab09a201c454b87d7155a416c04f8617154217e42bd803c813f1f5c556800300e22a5c1ab8a9d0cfe12743468617154217e421283e114ad01c65558357153a000c348816d0cfe12740af849b093e265c54580ab00e22ab41b882b30b0e07442bd8f1103b224fc49d83b3128501c624f849d132e2a2c05584d106ae2a7415e905b00e2027c3d0814b0b6e17e4550414b893618fc322849502822a42055c4f109a20d5c54e82bd07b6105420b8a9515422ab453685f920b6027c397878b0f4240ec164409f89e205dc2688781004a14dc5478b61153501c61f08aa0807b13bc1ab8a9d057a12741ed8415152a2a8453684250a2a1fb43c58e650eae05543c0402582f213447fe40078d0e19fc0038f79000e0004012809f037e00f43eb8070813f2a8c55586430fae2ab2038cb8b170a1924596403d807a190c3238aab037e2ca201ecaa3170219140df8b22804b001c00080030d221a1c33f815f02ca161c01e802515462e040df81bb0af60acc5918265141a277c13589a2807b1a440b6867f02be126c531857b155606fc0dd82b31cd225145044025893a126c01e857b15560b2c0df81bb01562ca457f8b5b004a05e415d82c51d0a419c28c8b151676164412884d50a7500f624d846d147d00965ad844d16d5001e5638acb00022a2400186910d0e19fc24d849f1c2a2af41aa81bf0cce161c2bd8a3e800300945628025000e000400186870cfe1a340388acf0c2e17e401e8ac70cc20db43218a48807b2b3c5b08ab30a720b8426882c3007a3b0c1ed849d09362ae420f82b70f463a14397814b156900f65b08ab309a2269455c802d007a0d1c1fb82ce80e300045b080251566000c00384d100e2027c5608337134a2ae4016803d07be0d1c167433796c22acc29c805909a2104c55c802d06d600f41db409f88120f42038c025000e00045b08ab300062b1c0388ac107a2103455c803d084d01c60038025158e0db4039815f02ca051c27283b100e2107401d809f09422afa04fc49d09360b641928abb084a28e4238885080e3001c1b6802509ca00045b08ab30a72000c17084d1134a2ae4016803d08a21f142c88fe2804b000c00384d100022d8424d849f004a01c41ab833706ea0ce4576809f166605e429c82bd0f061cf41a0833f0036131c74f8b2f0612109414d804114ed0ce60018001000e00940388375066e0d5c5b083b906720f7c578433996c20ce42148b0088c3152428a442989a200b41b58315059a1cd43c48b61093617e42db86450c7e2ba40a084968773000c00384d1005a0dac000802500e20cdc18a82cd0e663a5c39c86d70e5e397c15b837508d22d8433f868d093605e429c833907723f7c3e28fe90aa21e0430b8299049e1c6c08482750aea15dc276812907a71bb433b4375866e0d5c2688b61096e16441ba802d06d60c54166872f1cbe0f4c2c9859706722c5c58080b5208a3f7a1e9c4d1005a0dac5b08af100b20ede3e2863f07a50cde1ab833716ca2d842c9833916f90dd61ab868702ca2ccc2c98597167a2c141b882650ec90cde59a8b6115ea0adc1ab84d116c205e429c8b6506722df41f587a30e5e1e0427884ef066d0ce60398338868f14e402c836b005a0dd2038c02500062d841a3807115ea2bb40168af706da134418a83f1059a1cd43c483b708521f5c58044298c8616da1dbc5910a322bc43eb8593076d01c6012800316c201c42c8851908521f5c1dbcb7d076e2e12038c347004a000c26886870cfe1a343eb86610c2e118423b864100e111de15b853902f211443c08b8516e21cbc1fb87a288c314e40bc84d1013e2cdc59e836d0c861fc430d445186d600b415b853902f212f43c0861b0daa1cbc7f484850f4510a629c817909a210a415b83bd00e22d9c1f585930e021e8a214c53902f21344599809f08522cda1a3c025068d10a615e836d0c86164c30d44278a720dac01684d10f8a0b3439c86d709063fa21a3cb6100060d1c2fc8af5166a)))) (q (q (ReplayFast.packedGroup 6 0x2ce6203844e966f22e44698239113d2cc659888c4966b238445d82391141235e27084f4872b0e5446b4b3386320c0470843ef87de2ebc5da83eb17750fbe1f7840307da30ca1f7cc1907de3042598c8b304da201a467c8d30886233a557c449155d2c462d48b1081e31a2c27e80f115a92cbe67f83eb19cd10ae2eb842a857f0b0415f8330965b030420f4b29835a044c1438264899f3d842678254963b3ec424b4a83879612623f4c2930fd11ec653b8a8284a7110c3d842198d42110c362816c82a308640a8825296132c740f28b08964b122433047a78b5e111c23d8106817f325405f87a706da0da46ee497780f612044bb4aff84f22bfa423c27104e6211a591cd731af60d446ba4ad795b62b5a3d8c5b10d2e08fc7e787b11bb12c7658481d91291270e31289c2962f0ebc71440718d0a19f40384aff84e62712325c79d0c9526ae4d581e515fd28963538a24814b0294254405d8d42175c221805c962b0b9c2504b1181820f5a582cde91c160c0461749ab960a26aa1cdc393073627ba584ca0d03ba24c2583c3a3073e27da582c1dd122d2c061478eb48dab1a841d086d495ff076448c4afb9fb607940ee89088d8f1a1433e86c695ef2bdc0ee81d914052bde49481e5127d2bd657a8a0b03b2251a57ac1e51de12bc605b841a95df0ba40274aed9802027463e4ae997de2b960518d8e894b004c2524a8f8d0a19f4547476f85fe40323a2c6930d221a2c116816f0e8a1dba50cc27113791d16349869101722862191c74506451a8e35182a895c313f417b4adf86a633aa414c54b105120d641a8975138a09c4421457989de15e2567c835159d2b6e56d831506422fda56dcda5062e301256cc27d141d2b5e6dd8da3063230024d6c53f036d0ede1db89ad18512b5627e82ee959f28344218275138929fe53f8fc6907309ac13b827910712b2e76e84fd06612b260e08263036d279e224844313cd2b1e2208a04958b20ec53189ec902f1e7c40b42cb8b920b2a4a9c5d712a52b0613b827910d520d641a882704da258a41ac27704d620d255fc26705292af629e83429577167c7604ab980c2017c0b74ab78026005404b4ab5817a095c0fa4ab3808e0bca558c48111b12abe22088f6955b15941d44aab8b6625e2495c46f12552a9e0fd822c954711245314aa186322e7a384c5b10b5e2082108c7090421262e23f846f1315049e24081269513122c5444779a05a0cb2255c67d0d163fda1c8c39105be12ac3bc8f34953b0e5c25549df847e277a54dc5b102d92a5e1e38436952b055c1594a5f890a297a531c69714c52a4608482711d712a3e2e0866094c709f45314a8b81321d32531c4830b62298c25344f589ea14aa33fcdb30cfe369a544c3cb07a12a1e6cb8d8106d631c2541ca7f099903c621b843301e20bca53fc2c5058210ca53ec2c50b52133253cc67d0d1603a430b859d086d29de1e38e8e94df197c2e6485981d22162536c09702dd29a607483ce944b09dc5124a678b6a03242024a658b6616c44794a638eee1dd43d5879d0c0a19cc7744a6186da321a076c43901da10ca3a8ca2b144216cc4c2410d949216cc4c7408b821a1d440454a5f8c9a3c340944a598b6a021252ac5b10b5e2242529c3711a49293e69181c51a85292e35084aa948303cc1164a3f873e14520f5c6a10b62120c7b0827d03d528ee350890094732e746508319190928c6241827b0e3528be6ea812c81db03b41eb4a2589022892516c6a7144b3b5428c479b9c1a1e6a1d3c3a70609286605e816e941335fc63a8c6d06a231ba4efc2770e3526b670383011bc1269608d811707ad1b663c58705134908ae079822a814b1b6405249a589e641224aace7101c125166a08d4706022f6a4a1ce21195e0d4c6ff48ed817a1dba432c27b052d218638c8c3718420bf460b47198e3237441858df68e330c0418b8e0e87a70f4c38c485d81923c5242cc2dd08711fc62418f611bc604b2239c69b08e51fbe2058e3c8fdb265c72c81ca8fd70bcc04881ca8fcb08ec4d547e3918a08e445247a38f46239a3f0c7e117e6067c5df47e1834a067468a47c5813208b23dfc11b04cd1e8e1c688de8de701340cc4373834a13c41b986f30a2d1e7e2ec84928f3730d47238c128f1b308c62082ff18311dbe12b81fa8ecb15ec6f3475d8cfa1a2c30e474b9cda05ba3a4cf2d03351d163a284aa8e8f1764302473b862a30e238dcf250e761462380c6a71ede146237dc56f07551bb605d83d88dd319f434586168dbb069476c46d58892017602e84aa8d8b3c5c25546c39a6e0674620468d9a6a067461f468798f20d4463b467f86a6320233bce031c4a0d4c6584671840e3c22323cf8b0599190601f872f0e621c1472b901e8c371a147dd45dd841e3a2a249c6970925165e1a890528af313447ff44e9872619c2239c2730dd1115610387be86ef0fdc27441ed88e207b2045c08b06ed0436086845488a711cc22945778d662c622bac565209d156e13a8f4e8a930adc3d14545856e1e7a29dc1790edd146635382a88937126c4d64515872e235a284c0590a7206a2276c31707f20b3a274c4db062e0b3a25ec457068912e601b814101b9128e05880dc894317bc7cf449f89ea13dc34a449582e61772249c44720991136245844c8433176410c448d850e11de0d6905480c7018c02f8e6888a3) (q (ReplayFast.packedGroup 6 0x102449e473d8a82116c1a244bb86f62e1225ac5230bc11186037891306810f06034837d06810b660cd8eed008a39a214dc36b1d8602745f1402b889601ba007c42509de0ae42fc83e10b2600ac007800b05361cfc732873d0f121e2c3c184610b6d01d6817837b05b2004c00a8ff905e500ae2c984ef09ae10942fc83c10eb21d5c72b87a12075004605482bd00560104185842514f612ec25a829b0e861b940088075019529ee054802b084a29ec1e04a9f86f60bca3afc2bd00821094008875f078129ee3af86e5206524f62ce882f88ae0f5a16bc03b05ad1e660b3815b01b603ea37cc10904ea04aa35ac6b118f112e656d879a830f078c0c2c1e51191060e76485ca80b7016c7618a74815f3f6441c8847105d016e5bb805b16f602bc0bbc4e5185102be54f802d06d602bc57984d90306047c0e0820105420a7c14a863f182605dc3c9418384023fa436981779cbe05ae0e28508815f06ec54f809d14f5016e02d83eb16c6100c56180b707fa2dbc1ed80af1c7a2a7a057c05b08062b0c1fe8b6f07d62d8c05b83db09722c7c3228ff1161613641b580af169e400c5798c131caa3f82057c05b08062b0c1fe8b6f07d62d8c05b83db09722c7c1b58ff1161602bc2ca82b70a6e060a057c2050f31016e26c82b705420a940578af320022d3c29b81bb153e00b42a4805b0e5e1ce43728185158605ac10781b9163d05ae29b820102d62c2c7f88e8682d71c0c0bb8595014e1e0435a818702d506161008177006e404c58585950f0213c47668b72815f2b4c0c28b63015e0dac1a88367153e2d3c5eb8b6e877b00bc49e4185816e06141b5835106ce2a7c5a78b6f08ae102c7fa84cb07ad06161de8185153d0ef605b8ff116160ef437c8b6f04a2102c3ccc4b9163d061626c82011a8e1e4c3cc8e5f0e6e071472e82d0815f3f4c585859509b20804057818505a2152454f81c51cba397c3c98d46830b14e426c82b7040205dc39787331cbe1e0474b8d47153e01642848185005a1ad26a3c5391d5a06fc58f4d438992130c297449d893a3dda6a0c28f1ee534fe2398084993305cc64c4d37884612f420f4d2789c60b6a691c4b120811d863b08774855f1acc1574d158c623ad24bbc39f12ed2efe1478bbe94ab12fc26485d082a309cc0a846918d0a1a4433e849f142128d652a889a821b28d42d7810c86c70d8c1b08c8c96370d7468a4b03898e13042954aeb8e9a229a115c4a10de608aa549cf1b0b0d29d610082a1054a34dc5758d231a4e2a4c7e98b0314ea06740df8b1b04a221ba69bc1bb1526349e04e8a7480fb00ac090807c8a2f13c428b4d23840207145754d15858e1dec1af835b1959304e29c8554909f213c2418a36819b00ec609403d819a00f402a4cff884a3f5a660ccff198e0fac6604cff88060fb46b34211806a020a0a8c23503d2189c2d8815104211c3e359858682a31c3c38b81508b8f120c08345bf8b8e16fc2664caf854a15b434a42ef89f20bba64cc28d1ee532560748f408e4b193439286a2867718cc266833b08c9320e24c8fc898fb046c31d826298f3092c1574c778bc63ada637c7931d4530e62ce8e8e8c6f046c74846338c6618dc2664c338aca0e122f3c4f70bce1332617c6ab0b1530ae01a8fe4985300cc0be4c1d85f20b62609c4e705b130462f18e8e97af00c47f34bbf8d5a0aba5dac64509ae153a5c5c2a30bca1a52037c06f20712e160268b849713148c28e84cc970f34fc6a2830d17ad2e1628282f294b317ac21c42c5858a0f2479446eb898e13042974255821209543758fca8ea31d442d7897d0b62287a3a5c74b1ce516be2d78a58970339845be83428b4316942d086948877179c34a85a5087528d651b89870b6228d25bfc6b31e952df60468e689567410c27c8ab3009a39ca5bcc4fb033516662cd85990d2929be3098a6e96eb13942e84b718d5e146a2f0c5e10bbe13324eac1e313a91f162f787c496db14a482542c38a422db2076c62f0c561a0c16185c50b8603b41758ca296db149c6514b6b8d5219825b4c2e71f712d9e2de82c2886310c402582f496cb178c21c4b6196c221fc0ec88c496af140434a4a6594ca2d5a4e8cfcd13a1051e767814696c307945afc1dd10e12d7677981d10ade2b525adc0d701a20a94794816f02223d225abc08511e216d44824b53918e0794480415f8846057c20e49c184e609e44e047878c4e1e1c56549d193da09ac4e84b5189922aca5a6c28f1eb92d2e34286790b0d2d2628f852519452d1e54587128f8b03cc250874d0de61f125a0c6790d06185a59fc5230a3a328a59bc0e70459076e3f9880703b61fea3dac2c10f692cd63fd88c904ea22a2276c02709d9177626b85dc952f179c54b4acb8abe3cd21ccc5e707310dde0148376951318cc5444a778bce29da115c5ef04551bce28286f285170a2c7db418389ae060a15fc2bf1595288e59f8b41087a288a4dccb3513722cdc4fc49b9846e090c4dc4b37847626a24dacb37136a08ec12189a6919f2abc46749b5936a08dc4f54b4586fe0dd23dac4fd09990d263da834906ba0d941a58c8296871a8425342c99d320b225a0c447167f287c2218a1a869b14f419f434986920d341af8ddc869332341a48c98967b23441ce88ca8f471ee467e83f907be34021cac7a3073a0e5227fc4ff032d2cee6ca81a517dd) (ReplayFast.packedGroup 6 0x1434288880885a3135401782d0877b0ef47404a3391c611bc46e446b946611ec2358a42946728dc2378a3290a73d3c42b846f10a53d3e238848314853d264c5898e8843116c2104ac39b22162a38dc26f0e351e8623f8a2c8e071bcc25045bb8b2a135c32285390b761e8472f870315853cfe04780931d49055626e861302a93cde355858694bf121c52f4f35878a10d2797c4cd01f53cb626e85d08623012c18845278a4e14842304f29868a15043334ef583b221ea000cef509f60002790c0930041193e313864e9837122c60d43c381520f0a78dcc371bee0c4c715404f89f613e402780209e2b0a4c0a64f118b3a10341ea4b5789ca3f4452644fd804e015207ec4fd16ad006600c80fc9b1f00646c741ff803207fa786c0191f3112d600c84b48eb300643ac45bf803216fa19dc019067518ce00c86328bcf00642f34a9380322a4a161c019058503b600c80ec967f006459f45e1803217825adc01916b53bee00c8f36969300645a44b8980322e22778c0191f090ee600c83b89ddf00647ca4ee380323d22752c0191f65394e00c8ee29c8700647974d9180323c6a3e0c0190f8119ae00c866a994700647524b7d8032328a075c01901d5133600c8e5281df0064077402180320082230c01909990d367308461069a2df268fc5a508b20f6250dc0191cf2150c2df46fd86b20dac68f464d8d5e286a2c6c5b508f619321f9c6850b190f861f983e088eb11d437e4b678bb23bc241cc2a710712c961448f6896370e2c58d46918d261a4208bc62f1649031e08b80c68f071acc28d45df848a1e0a2b4c5df16cd0cf62b4833c80eb0c9403a4d6780323ca21c8c441072110a623f8428908f09ac4234aef81262bba3f6c9130fd9153626c854c98cb356414d8c6487a71a6c1e94cfd822a122c7774c1b822a05c47d6464f8212193a50ec0e916c90cd63138475066a3bea50dc5291d611af612585cc83e3092c6c840c783e2099a062c0c5018e1af20b2c44702c91afe01786be8f7300bc05486bf8d7e0b3a3d1ca1d1396288450d865113610ede67e87b90f46390a181c3b70606359c18782fd18353c261d089e09c1f13ac7a84ded84f2215a6e5c0190c6a18e45c443039ace302c1818c0e9acf0c2c18e83171b951bc60b3815b0de10f861fb83e11bd90f761f983f107ba37c25b0c27512f124b6240839f00f60292431c92d16c12086410827904ee218a410c99904f620826a3cd471acd2d8e5b181df1c1d347626d82ce94a73c9c0b187ac86e3294c1b8830d1a393bf63578ff69dcf11f45484d4986323522745c175048a1ab414282b09bbf18c41448f0499373b9c04146778cee326c6ef8359191d0e363138e8a81170e340454ef18a2608ec36a4eed82ea3502770c5650b0d04a6138847102513b7611f82189daf09e411f85188723157c1c84ed584ea3c82325c64b0ee93b260b88efd02893a2618b8bf898df0a1435a47e78c6e125a37ec3350fcd07be12881ef0dfa3a22579c53b06a2397c637496795e6360241cc9671071324e7e18c931bae0d646434c9386a20dac6494ea98d0619e430c4e439a0a0fb4718408b88da022a3b6c141083d129e23f8f5e88a7120c34d843d08a61db42534e2f844a066a358c6b10929131633c82b28033131400c817c8abb3d84239855c952b1ab41428a950d9d297e03d86f88d731abc7a5464f819216d452f44e984ea193a216c2df085a110427443eb9c5e37cc1f58e368673025472141ff897e132428e8a9282530424350844306721ddc3b987750f561c5c6ea86b9025207fc1038dd89d3f09247694e9b82e23efa4b3c27b015d20e6057883912cd27c60ef89f09d2305d4359824516313a2e13787a69d0f20ec4f684cf1379383e70788de967b0e8459e445f8d2a117c7424b1d963a1262491c1df03aa248a742c5a107ad39c645c81d910e539ae224823f0e01399e1438f3e9cbb1ffc51888e29cab1ff423988aa8fef1fe440581510fed38a6455815111a90c8e224851306452d661b5835316b12b2e23f847911e5108622f842094f721c456588bc85830b04175900b14f5389645d81d910e929b655c8a6c9c2322240ec886c96172c2c1594e0f8ae607945b14d7b9c1a35ec4ba4e0d83ca078c4444e0b83be2832704c5e51f3937367cb8abd1b992d8e5b188ba9c0713048034ddd8e9e2b2a6e8c0c10e99373673081cc9b6708fc44b4da78b3a0f5a19ec08f0679363e2de85c309991d961468ee68aff363c2bf87649b1f37942be8dfe9aff0e8c2394d7b83be225a5a9cd7b16a503f60b88b5b01f935ee0f181df141535d645381d09acf359c4774d739f0e35cc66583f719b935ce1fc83fb1b51359e0ef89fe9a8f078c0f288be938f09f44e348f7888e10f447b4ce78d0a073263ccced07e6339a280c5010bc60bda0c5c1c50a72062c00481a898270d741a58dda96f707540ef892696ef126424b8b7388ae107a5b7cfc509311d662658758925b078c0ea892c96c7078c4fb4b4f888e27c258fc44313e52c2e0ad81d0925b077c4964af39b1e0d746cb4aeb9a26071469d4adb805a135427886469587094481081aa867b0cf41c24a7b8bc610da4a7c23b129d29063558f4a93bb039c2ab493d8bde29023c1c1751da51d660d887c08ca309cc0f48fa30ca227721f1caeb132d00461f180108e870cc41bd83aa8e7f))) (q (q (ReplayFast.packedGroup 6 0x1ff446a827b117126be6bc81a517d525ce446827911c521ae463889d115223240a8888890b72fb41b58bf48c3b1da430e484b92f628544e48a1702a226ba14ec29d10950dc61b88bc2873307d41cc81f6908f17246c8483796c22562416c847138d11d64b5897908ea25ca3c3c4cb0a8617c434a40ef81de10da2a3cd910a8d1b9e59f86131e0907fe35581ff0b0e158480f429d906221340a8882c825704ac40a886b10b620dc14e855f0d361e1a095c12b0fe21b9c5288ddd1295215642a8a4908e6275a629c6771a7e067465b86fd188e081c6294cb7996e081c6884d3f9a7e3c2e5158b9b06a22e8a69fcbaf040e2f8a515c36b06a6309a4e7ca2b109634fc4e745eb9e1617ac78f8b2e909f3f04427441d883a02ec0af4a57944611142248a569a3f347c211504d903a25a413d8984966b20e459a48578932116420f47a38f4625f2427c84f08f611f442b464b8d36192c254449d893a1a52824cb3f1d29411635781fea0831aac333503d8ace13fa81dc4a1049940e62d48198a0671494230425984b20d1a6dac5991fb9090e11e824301092ac63178694940b1a14333431f980236ec18f8db485931364164855085970b2c5024a8f82fe065c000c201000128165478d908e071c0c49e49bba05a03ea44ac8d509061ff2402c46d09022012447c88f0ffe11e4400488f88fa2ac2045c88d110e223c436808b112908de2248441137608dc502443b88762964230476d892e1db42484e5d9cba22ea11cc2a102dd08ce1198238a05f363c331502d809603a417b5023816202ec20f502180d6396a6cfc34b192d345e17680208083010401f8d16929f0d0c1a446878d0e0d646cf423984720214121894e9a3f347c20f45f189ee17c280fcd8f0dd1405e042844912f9191e27883150c8d15de0ba85769d3b13ec74e501182ce39b40e8500b995239ca7d7cfaf1ce5401e2f4822c877b100c1de4f198d423c6410d45478a8e1182541ca83092d401631c86350a4d400e24f8a109fff13742cc85ca9e370fd46834e1b8b32168420f434f869e386a376c6ed0d2937466e887129bcf13e452c430f9e36379c60b830f1859379e18b831d1bcd099e31a82668f7f18ec3df44ab8ac216fc2554ffd800e0bda7fcc5a107a93fde2d8888c87e719e41f94ff1968e265a7f6c00705e923de00f809682cb059447b4feb8b5206527c2cf85017d197632b865c9fcf17a434a4e59854a073473480451cb13f96022819a9fc71c0445c4fe1986e37dc18c8e389fbf1aa45c54fdb8ace0a9435785e10d293966000819a9b570ffc59745eb965e100c785449d893a17ac2304d7d8906207a6a4c153125927be1cb89ee99ef1e9c339849299e30cc419983a5132d337e23c8a2c9953059c0ad8100990f18e42304c49854a03f472c4b5b96b603ea32ec65d0d292b7e56f8cf6988f311c6268351189117b620184011be50fd61fc83fb07ea37f217fc2ff19d22edc1808cf085ff17b418c82ff176117b65d7830d19bd17a62f685e908c115b62b6856b0b7e1ba2610c5410d29184630586110d2917fe6d585ff17f20bec5fb45ff860e0c4c6ce45fd834a191a2fdcd7d0bf6371c2fe8dba8bf717ec2ff8dbc97b31a043498586970f2e1c6108d4917b1308617f830117b91c6638c879b187e0c246104aa199522a846434d7d9afa35e42fc8d769fb31aac5a486629c5f140c7174fd18d52198a7e5c16302b605227e4c8c708862302720c13b026605ba005c3f909da1afc39c800b1c813c261cf8f089f8f05c472d4fc586662e126d5cdab17fa0c046d04fc38d5a2c2a7dfc0a3172d191e26a86469f77005c7ca4fb7816a00827d9c4cd0dc13eb60da85469f5319ec345858a9f470494324882a9f3f04740b7490983aa077c484497f92fe02127cec5bf10cd06062ec81809f330aec4314f959eea07e27abc1d503be24a2376c6330dd9372e1508dcb0d2925fe224897e9d7b0a7c359849e9b5b30041808dac92ab17cc2d7844708f638da0c0c1810476255268ec2a301ce05ba191c6a100a60c8a3f2cee301051f8e3f182430fc916a6024804502dd030606085a920613076273803b183917d626d8f568833100c2fa8ebd1a390b5e20c82d69f1b128c097816e99c708c428c4b2f965e3e3468083fd19c53e361f283e719d92cbe5978d069f1702542ba4f8780d605ba2e3c62704ea171a7c2c343068215042314885838e26b2188c5810b061a5211cc233110a021411c8888800f001c18840fd800e03f250dc007143529b60038a6c88bf001c22f4e85800e3a1274dc0071d3500660038018995f001c657443b800e10ea1a3c007068d2d6e0038b5a8e97001c3a54ab9800e2ae22d0c0070b41166600385989717001c5c544a3800e128a24fc007093d3dd60038f748177001c05d41c9800e072235bc0070d6d19ae003866a9d2b001c74a4ca3800e328a73cc0071cf1163e003858e8163001c0584695800e1a520b7c00702dd23de47b88f08ddb001c2d086ec90cf178430c42f3800e0c44179485390ce214a296c4c9098614b24bfc44312fd295e2208a569327110c4c94f79865e13e42954f77898614aa338c4db0ce1390636884fc804b164c01246418992173a2a2c19f063219042a24007800e39027b7ced101f539f673e84fc9ed313e417b4f4f84960a52521c4fb0a59001e7688006946f) (ReplayFast.packedGroup 6 0x17f2591c37b075118f612e863c95d71abc533834694470bec611497386d625ca504cb8f038a2e423b8cbcf038a2f7a11bc2370ee127460e28372909b213482649af813a31c242dc85b172925fe3418efa92e700b480c47e18a7240621adcde106b60d7471a42cd9d320b323e1c97311751dee636877b06d20dac6cd477b98ea0d9c639454d879a0f4225dc889115209cc46442379d3215320d0c577195203fc76282371c521da4825858907162d2c3e181a10fc23d2c4b286ab035e1dec25d8ef30f36090a3f0c6f30f3639c23bdcb3b1b2a2fbc6c083191fc609a47ad89d0846f15dc65480ff1d8a1dec714876920962d2c2c487c3034225fc7a5856712ca3c9c35581af0976233c3ad8f2b046d1dee2bb8ca901fe3b147148bf30ed2412c5a585890f8606843f08f4b0ace259479386ab035e12ec51188cf01b20a543bd44bb82fe08042198f7d1f8e013445384bb1d4a3cac2ed8b108fc32fcc738477b8ef626ba3e1c1a11c520ccc19883a50de6229c2b38ca91e4e3fc20d0ce290ed2412c2bb87c3046606846548e731c5215dc738860f97e63a4c6ca41a19c521da43e18577209608cc71482f90ae6068471487e10b120e946548e730aee03fc3b4904b15d6059406c8923020612fc260860f003612945044aeb9c521f8465487690f8603fc7628bd91d1e3f1c05b814f20121da474780e90b120e942bb838b16963ec4205841101be040c55f84c104c60cfc59a8b231b5906866ca81a117de365c68984d103762bac1b945c98b8217242304bf397e636141908bec97e70c5418b8bf29b072ae40414c6d9b0e360c1b68c6c812f01a404b4e71a09e39c26f3cef511812d866f384610bce2d8278dc5670a2138a676880fe9b5b223445687ff08e6238a6d1cdad1b4537ee0668d809bdb231c0ec888093df0e7c4f74beb80663b32563c7bf092d234e26c8beb059d155e25085568487090c45c888b047e234a4bfc233045625fc4678241047a2b1c1214993810a111c4c9442f878a10bc6104c3991720794468463d8a8618f23dac001207110ee074849d08761a2c61c87b498170c846054d3182ea3bc252cc0e9094229640cd4ce1873e34c2449c8930886021250dc4f91fd9090e12189eb048225a2281ca1b0a05264e4c9808499470e1c0498ef89913127c2304adb873e232a0d0cbef1b2a360418c8a8717de344c6ca8c711b02068456d42d989f60b62307c33106660e9417b46098de60cba2abc5570871140e30786091946166479644338e9a229c21984350a06155a41fc0b903f52086410883f12dd213642689ed04fa20ea623c6491fdd0fc61f883f4963727ac28789e893a3235445c826f1155213613c827710991dee7e689d113090d8e3bd8b1b06c637ec1b28c88965f185c2d08526954f2a9c4b5881f04f6263a553caa713f609f441e4aa784ee37b2524c56f15c1227e0b08aa6826b04f409a816e8bd700bc7aa40b981722922286c6830899100644f8e2911a50fa62f58b2f08020fa20f0c50d03c128261a18a0895bf311c56f835906d63382610c223067d20be25e84cb105d096e47681fb04b6070211cc41f084634dc22b901c83ef02f405c823903ed150614f82ab05023e7a29ec53d0a823a545814ab18d5a2ac25b9cb730845088e29e8c2083af2af40eb41c9995e088c0e44ee5835a0a52596c0b516592446488889703ba21b2488c1d503c62442541ca83083d38e62a1853f0c211bf61d1898c88773b9421d461f8dfa315a286c5130a1a282a0f0c50d1189076e1518fe683af187c34a41d383a6075c0f081da9c630f541db4d29836234a20e9c1d3108538962648f7687cb0f947184df39a3e3a5251bc8b1117e09bc4794869946e21a42898806928f251c6f9494983c607544a4494783c607544a34df39f4e24026e5ce5303a134c61d188de927307540f189388a233ed4777450d8a22143446341d383b6074c40941d783b6075c4074d2983261182690c6f30a0a1fb24a0c4430b622502672cce51a4234a429b82c89a5338e40cf8d309a4334840cf8df499cb34a40cf8e18954f05640a2400b862e002a533c6af1b951ee62428a668eb3039c55345bb840a16ea327c2730c9d17b61f687b88b1b1a6c2c6400f8612003a255c3fb0bd9121e2b184aa86470e841914419805e1062161c4c10eb103b616180ec84ab121c12a475b806e1d6a5b2c457080e13041a2801f09860f5a000c17f00010b061608b64801f134c007474b854a1d2a579c4d915e5095613a8254828f05c40a349239246389263cc39700b90fc61f88f1a87eb33941fa8c7889e713cc7a64ce59be637e42008ce4a0a3223412988da963f2c7c4fc4f1b87ee3c6a6f0cdf71bc20d846f94b7b96f64142829c41f0846122c1ec5051917e076443c504f83aa077c4904237846e26d280fc1df13c13fde4708ff711c5377641c8ddc9f8324a402e892e941f1a8434d8a0e9f7703ac1144f1f8f7e0a526f8cee3134137767e689ec9b5736ac6ee823f048623826eec8bb048227e26d5c88d048625aa56ccad910891d6e3ad8d3f898605f21f4c3e91b5637c2688c01b033120fe500827d107d32de60181a51b7d1c9634b872497d73a642a74b618b4210da55fc1b9157d294638088ba949302f40b74895912a28b445c4a1793f216c44fd4a158d5e18624ebc59f16e927267dd817c938f)) (q (ReplayFast.packedGroup 6 0x9341108311092e106c04c905709420bb4194802116960464033826486233a0c18883310eb6046c03390548c1321444c443d99eca1e6420d823901a6036c07b80f508b20934162832909421822162c2a306620f642a3870305da19f41628a01204200823ccc239081603d47b283eb0c1311641268ed107b1151e1ec8f4b0e050dfe5a48b4a84730dfc3cc82390d56107c2c4858b0a36147c29285610c1229f42a385e88f3314a481f42398472151c12684a10bde2c5478188ed084508e61bf85891d9a1e6411c832e8f0f1624292851f1f52162c28d856114fa18242d345478d660dfc2c48e750a3e05d44dd832e87b31da4678822c86ff107c2a386ab022e0dfc22c87870b020ca41268ad31c3612841ec80171d991e1e22c841f1bbe026435587691e9609342d387c519e11b1e6d48d4d040e332a2a3c37f084611a41c5822f08b21b1c28f85250b02160c194824d15a6386c25080e708c20f3c5bb854703622fac3c388568d8f0e945ec88930d8e107c2118497078a2a0a553c0331ddd2a0e25283a506620bdc25f8c288d8f2f641d286c7112705c464a8edf1d26408c26490528d8f11641bf841f084611a41c583db045e125c5bb8b6f078a1b1c12687871e361e646788e728f0f248c56f86770f0e083c78c8bcb03be07542fc892e8f0f021444985f917951b1e1c58573045e0be46498aa714a233c4672437f86fe1b1c1478fd90e1d0dfe1bf84598a522a0a1bfc423083e326424b84590d660a7c0ba82450f0e0dfc387498993120212606c53912e508e60098015002e3da411c8c3295071da477e47878b02149428f8423083e386c5bb849708c2151c1e2878690af324c49145478a3e1494541849710ae151a5e5c1d503be3f025aec16312c92cde59b81a5033e2f2a570cc17181a0d645cc43c9803e0f240774ac796ba3e52476d02d079e2c72422c9651fca07323a2cc4903a10e0e349821f11da1d14003838315c12106422844310810dfe19880fb01fa0dfc8164a3d958e0a524e9cd4912ed22de4bb807b02121fc445b490f83aa24ba063c0c71e35215644981d5010a110c487485190aa110c4e9885108e628f24cfc6131ea517866c785e1195d151626a854493173d244c5846d133d3cb623f848110153ca6602819d1a35054e4968153024d2a0e54184989e4312044914f19945a3f22708c1711e5d24264848e109df70274625466b81a219aa77acf69065d296e236847f14b5062e0cf818a8f6312743d842598cf209622a6c48b0a992ac614f8ab090af18bc42b40c5857a03124e4cfd313911e1e29f87869de700c47c6454589e21512770c0651e51096634282589d931aa481745fd88923c621c3c0290bf90ba617483869d4f3d644a34e9395a6395676783311ea23ff271ac89f1e8138ce7298e688cd705fc100866a893b19ec24e49a5891e269241bc837116e09c44054e0b9ef20cca1f0c1ad07c102e605c81f4905b020c030805f0b1d0c6e18d831e863b20b4042431b86360c746024825904a41a24c4c44313112096236848110491f9e3f38294838f071c77c44ff9012110c4014339914e0ce427f484d874221320c3c1871c16240a6f0cedf1cd1276e4ed83aa9a6702d42d345e98bd2093261dc017170b40c42649034870f023c1c34b5d854207d24a9c1af1bc117662ec89529293252444181dd12051fae48987ea85e32d74048809505e12cde61d819d1a651fae59b8b85097e1faa710c09d1909179e2f38f7c9bfb001c7b44af195e2108a6f8c13f15a537ae77c8dbd80263b323fbc7f71011323e60c809d191d35a672a88d49987330c6de8d05040635a26f0cd670395204e0f188129b37067c0d28bd09a9f241424188089987330c10782071a9d330e661820519a9204e40981d5100d30e600a817c91ef020479744a39d4e128c47b80dc96a33b7c0e54b35966a30e2037c91300de0ce2518d0371be212624adc07f010205c47718f2e903b256c4b4826d10391fe613587f88bd317a42d34985930a25a4518881c8fdb34843f64b3583c6077c4f44acf959e078c59a4b3792262e143e08b5103951fb63e084c90fd92c462478f1495b3058c0ad8144958315b4500cd671cd120e682a902b068920de13e8a00905b2b0456c40af906e02bc41c882c89ff1bcc0ca84ff008a0e2241bc839106e02ba500c2730ff1276e1c4808f811e3c824e0c96b107a09c44df49a581b23c52418c26b1061169e59b824c827303ec098c139026205ba1f3cfa10ba6169c7de43df803a40d21eec3dd07bd0f964e08a0104d6276a1eec3dd07ca0ff41f343e587ba0f946fc43eb98221d3412643e1a0aa2c444d243df87d60f846fe83df1c652696130825f0b4a2692071c5d303f2038c07d4d87962211dc04c449d8d061a2c347849c83ef07dc0fc43e787ce37aa37ec39f0df90d4e1a9836b1c411b8607380188aa33b8c37042cd859a154263ac8870fea09b44444b9197223b22599cc750b111e363c68b331ba60c347004d1383b21fca51aca65146a021263acee10751271e03d87fa912b271c44a46c5802a1bac1a246018d421b14350860098db00bc0148bac97e7001c0b782f3011e0082033c00702de019c0104bcf9f0602847df4b91810201fc7d94b3b80ce3e1a550caa116762e8418a8b9896770c5c1908c8a846f0ff4321823685f70bec5d845fd8632) (ReplayFast.packedGroup 6 0xa8c152829f13562bec1b981c515fa2b9c57c857b03d207644e2437385460a7c15289ab04021fa40f48a7316262c3c268857b06e51fa615082a5053e24740f2891a877700b41dd410f82e2043a3bec1711e0e23dc71a45a382e23b3c0a443e788da28ca125c24b1e8203940b8895b1ccd092e1f381b301ea035c06881131d36359c06c828704960a2c131863516ea2d02125c249049605c40718e4f0b46185c357886287cf035c76641b38366392c14383e6836705c406b81b31de10f9e08983e704bd117622e8cea8d873b0c36142218cf6088456347419f021df2135c9c10e8220cc135881e8e8309b413b895c8e770a9440a82f10b4210ca2fac4030be91b0e0d08530870f00a41c3449b8e7635c424d8ed11ade2fa4014838705360d9c1a88c6b1ada2f5c6b0449b893635540df86c289371b0c0198ecd1ade126c39dcec31ab5126e6b886c317d200cc1348cc7004e30a40dd84c1070e06942bd836706a235b46b080651fea20e43ca80831982122c24d813b146e3dcc47746c398d602745f4462d865603322a6c4d906ba0c4c1664387863215ec268838709660b32295c52b18821cec60c452b8a560c5c18c8e3a8a5738041908df889eb13d413e827b111113d63fa82790ff510e66cd86c2879319ec35985a687130cc41bd8332870718b479c41178cd204c47248116858b10bc79b410f80fe23da06aca7f0792345a027c43900fe0204761810f05261d0426e804f027e04dc36782c5160614c429584f901aa0e0c208849b1c161e544ed43838872013c09b810f01021d0403f82c508b1035606a8458858b17142668382809f10e4040874100fe013c3098fb2809f0a4c0878ec3087202043a082c509ba01fc581853109ea14ac78782d509f23bdc70583ab009e2bbc0a4802102b60e243ca862f0a9a1162162cdf105891d061498439010219a409f807f1c21199e31681b688730a4c7688e3485ab196432985991911043e14986ab021e2d24333848f089e1aac149810f1692199c2478f050a4a147c2948c9905aa11842cf8ecd002606842f487411df219dc44c42d58526043c5a48f050d56199c24785291e85043e768843905aa043a21ccbeb1621043e14981a10dce350c7ee810f05260ea419bc61b1e09043e768829309c2043c6148ad8821f0a4c7688565021e123c16a843909c21aac3f4852f0dd613e41c483370f2a070221cc6e70341043e2b286ab0fd20a4c33486671e2a13745be8ee109f23f2c1c4404f82c6043c02744358b7a2a4a1efcb3f16950f7621c84350cf61a0c2328e8487ab0f6c1ea83dc857b130c25f83df2061009615e8024906337745168e86903b295c7528ede902b3e5c55947e7951624f23ccc6a514751e1e77a83328e97323418b8ba2835714e40d546dd96b2409454c466f8cde329a367c67d14091a361478fc28cdf19bc5308df68cff389c71546778b0239e46da467390ca1ca43658f608cdf0da41b38caa8cc713e41948a9e8c8318542c185308c7b159461746099c8e0c5c3044637919622ac3fe825511a9182617e8c1e8b5316a471745f78dba1a322d5cf29034a067c5e045558d9e31f424b454786aa375a2a0c40705b5135e6db8da11a3215145fe44679eea18f434a445d8242323222cce251fb910be33e86850cc5106e3398602870704043098383142103f607e82f4881722142f44311903a0c4413b883087b33c2c57043cb9b5629421e3c6311fa10ee629c82aa870712fc320435385e201ba1a7c2071b8d0cf6621820f17710c4650c883a85db0c0467742c58d023e22155c4d70aaa3a64740411d855611fc08e42ab9afa263a12bc367069d08e61a983591bb50646343867e8257184c6f9411d890220aa08cc1e11635045e3448662812f22cc0ee886e80d7025c03586ab022e08e422c837f0cc6198420580d30232404c07b814107d60934110865d1da2087419882bf0706006c00381f30239046611c806b0d56025c07a8459049a3b442a340979dda01ae11c80db00d62cb406c90130232025c14a82570b1e359c79f80f701ea360c76883310ed2001c7db806901b2040c25f82f7163a02fc4914097847201ac8098b2d02321acc15580f5048a07e455a8ac7152e159404b85891bfa0cba035c23908b204ac0c885890a3e149403582ed065d064611c811902560e940c88af108b2106c06d80f701ea093476882c48323102c0a08a3d1cc21f9a095c11904721acc04b85890b1639d428f85250772364405b83c70796036407a832f05ee006c0238540812f08e4768823901ea0464155829f01b603646c1824501a60e941c586b308b215cc1ed833116961c3c45380fd012e106c09583c5085e214c05f8281166e36b2095c33105560a7c17b801b000e011c55e80bf0a82046c0c84097853e08e419886b3169603f416e8f4b0ed203d408c82ab01b603646c18245074a0e2c22c8269018615cc1ed84690816125c47680970c6e119c082812b032336b43048331114e0be4672412b992619dc42a819103aa13fc45b807b0cde17dc09541919282252c48f84731029046611c81191da20cca035c32f01a6036c07b824d0a3e3ea43c385a70cfa1bcc0c88e4314023a94035874a85db09347d4861b0b4e16ac37983e30322118419e8ea4812f11742c780071e7e025a08cc23901b203d407b80db01a60f647b2901308b2))))) (q (q (q (ReplayFast.packedGroup 6 0xea2077c0430e1e1acc7a581750aca0a7c7a88037094502ce2e683b5053a1d4406480ee808732642bb8e910576010c5a68f65050205ec0598181053e05d40748ab91c1d06067488f650d6615dc15d8043169a0a0464c817b016606f419c80730a0e09a411780850ae60b8c0c085590b160e2c14c896110461f3c3e68f62853301740424181810a17640c082988673159c74e88448533258441182990c4e04241e94181810a1a5c19c8887129a241c22181808673021434b85d90f0a1ea442a860685c7226c4ab899d0d42110c02e81810716146c48a417b810a141c11786b3053e16b42dc86bd1ffe29dc2ac85670aca17640bd899118f226720bdc6970c061ea43c2817a81673b0c059417b920e075444340b385c602cc15d8043010a3a441d4817b06723e5c1ea83d70576010c042844919250f5e44581d512150f564bd888d16ce25420bdc2e3016616045a682bb008602147b282690aee08bc359829f09c205f4081852f0d8a3af422d842102f613840be81030a5e005c27b845f07d2405c33742e3816632645a682bb008602147b282690aee08bc0ba8525065601ac24c817b0cde264c0818f5082f7263c67b898680872d347b282bb0d663a4414f80b30b023ffc270810313920a0464c83dd008629943fb849b05c6032445181e91161010e1ee8e91016616047b281b905b2138464c817d0046005c00a80131d861acc4e48103037e0aec14f8fff02ea15cc1ea86630086014c0bd809d033a31820bdc5811ffe1d441d28f511d9e2ddc0868ff91f09010e1eb82b707de100424d82e317a22f846118c4302f6029c0b5805900861b02200c2b709b610045dc8bb117562ea45d381d509e51006103840317a630345f343ef971a2e4c1038ba487ab3a4405985811eca06e416c84e102fa008c76186b31392040c0df82bb053e3ffc2b983ef03aa10040ce83d507ae2e342018ba48803314462c8c5715e6317a1f7c09d1eca3b0c3598e910166160427089c902060aec14f8fff037e06e416c8c5307ba1c740be801702ea075449b83ef1ea23fe21eec0b30b0215dc270817d002e3b0c359810305760a7c7ff817500d63d442978d1f1d790f5e5f18c8f040e2eba1eacb991746165c5cd43b59442287c4d8828102a2272a059c6b31cea05d41da852502fa040c76180131ea21e1a01cc039081e02ca1dac6b30b16158c15d8f7e87131004445436f89ea232444d827710150d561ed8e30869b24cc0ea88d0859f3b0c6768d0b05c634241678c4f02662eea167cbbb1a160b8c684857b06de0d547618ced09b203bc5668387034a0d741a8836719f633e468383b5059e15143988cb91cae403446888ef19e60e245b9834d0de50b8e5dd8beb05c50ed61ed83b701773fd422b84cb07820f5c21380ba86df34147618ced062e2eea1aacec319da00a45dd430189c2290a077cbbb01de0b8e04e8c4e82670dac1c340ef977604cc0778711014633ea077cd0b01de33e429b8bbb0ae633b401484d906a20f74166413381de33e46858bbb1a1204cc6768351070d04ce6858d0909a22eec0d2858901de33e42b984e71cee06ec17c83251a0a32f4679900d0f161e3c7328e9719fe3a8c68083551672341a077c0331a162eec2b98065060234242c481a509a206ec04181bf197a337429c80ef09ce39dc6c6807505f20e946798341201a122c3c78c471a0d03be68583010b1206ec65e853902f200cc03280831a1213445dd81a50ed215cc5668ced056e00a418c838706ce341c099813b01de33cc3b782e309de1e2c3c8836f0f02399439b83411fae0b3c22b83b51a0103be032837b000e0d041d48c9108ae131c0778e8c860301946858bbb0ae62b3427084d719da0f5467d8583060213e4194837b0a5e075c30681a0860300cc26b80651a1633b45dd8573010606ec65e853909b200a46798301059a0d9c683813b1e5d135e03280331c2230aa1eec3171a090b8e26a81a505c6398c3b743d589b20d741ea8029059a14e40dd8cbc87ab0c4c5dd438386b2384a024c17f0402129402280491c8108a60b382291fc90b265de8bc90a720c5416441f98ad60e0a049d01b01b9011e1ab803103f2040c07a80f7097e144477980470cd6406c721404783f2011c122824906ae03dc07a85111de61fbc0dd803110c607346b3868b1a65011e0df81f901ea00c41ab80f7157206ec3f787d71da23b0c08184bf0982130c28885d31de63f943f283571de6058c12f8ab9003a024c02380911c7a15c4198866906860ebc50983dd060a0f544e58a2112fa09cc26b451186ae07e407b803101ea03646c141f98fde06ec0df8031055a17ec05a875b1852130c0fc881504ca1a142888862902b17ec01880b5037e06ec3ad8c29098607e440a80e706ae055c6c14815806201fc7de866b12fd17ee0188ecd0fae02b40df82ad0fae1fbc0dd8ec51952097c4318b53039639a42fd866b085e2b3a3f7c6651da216241ab803101ea03dc55c84eb025e036477180d102de001c227808f06620ea2332cec3034110de1ab803110590d5e33288150fae05a434782a5053e1fbc02d843706ae2bdc2218af486af0d5c56847ef816e1fba332cfd3102a1f5c3448681054a0a7c0df866516122bec40f8b83161a0814590481f85420a9414f847f1ff62bfc5958643164d205634986811da2161a1b9c2010542) (q (ReplayFast.packedGroup 6 0x8c00b8ed109c2184c0c6814d17ce029c10180cf0dbe1c7c0658e3503a61fd2065c61317d6070476680151d863b442708f0f0246032a0e9ca850142077c616827f0c7e0ed20a6c3d3149a05540a681ad04ba0a6482081d2831b0f6c1f685cf0b3a30c2065c1830d9e3dec2d38eb50d1a2a54333400b813a079c092803d1d9a008c00b8beb1d8632ac3a58c5f033a00fc1fc84fd00161b2436684ad09b61c1473d8cb1031a032c10b80a71c9a31a20f3c125007a3b340098beb1d863b4427d8b79208e3be410b809d19561d2c63483f90832029c35f8cb1096228443838567040632040dc8de0838f197c19741259da22ee45f58124807b2fac768803d1772049604e8c4c82471384309812482432d7455f403d9d9a008c0098beb1d860dc419c803d02422e8c60b8207014e19c41de8861061e198c515412188aa085c5bc8382807b2fac091803d024104967a9869116060b5201ececd0026184c768802315a60dc419c8beb07aa04940f3811f1d8613840e0803d16f2071c77c8f0f1a52294c0d8859905aa1acc2c183dd815e2f3a1eacf3d180d00f604e80a7190232343a58c5f04060fe401f819d0079048e19c81e71da22b4c5f581b9024632c4197828f0cbe196c32a8cad20063b7c4b28f2082470ce40f3812307ba0cbc32f809d18790cbe30981b909c23b445698ec30b96267c701859d1a860ed419783d5007217a21eac4331a410ed62c185811ffd0ce61b88ecd00462fac76184e1076a0f5424d8be71ab231a419c861307f2048c0dc8d6b1a72197c537817900b2172c20485911a863594054875f1aba0ca40508d6287ab3b445698ecd002e2fac27083d507ae32c41eec09d18850f5e526828902a90f5609283d3024337240908cb087a708842cf81550cb2194c34a8d9120050ed61b88ecd002e004c5f58ec31da20ed4134812108ba0ce45d1874b06ee2e1439c8c5f0da200fc0ce84fc876b2fac1da83bf980e027464043b597d60ed45f3809d18d10ed60dc837107f616b47688ad31d9a005c00a801317d63b0c12c8b8504420ed460b8ba317be1dc402c83bf0bea1cbc03d8e5f0a7606a461385351b9a34dc49b43bf85f221841878641168a1a521dacecd0026005c5c28beb1d860e0e04e8c8d0e96317c1bb803f033a39f21b8cbeb186e02746554365922632421b0c37b19210d662218b4286970ea403583aa824b0d2c092812119590d2e64081231b810ce66a9812118d10c464298830839f16540e742ff93ca077c46642fb9262075446442ed83be344a175c3f509560fc41ff8e3685d30ba418982ec85d30bec5d942c98afa1532128c31719a9093e17c83191cee332a11cce0b09c20cca109c2eb06610826164846a83df12e43c6820f05fd06ae10a8213045e3e420acc2a30bde1ada0a1c66d0835024e27d87c080af2d9420382db002a005c417402780d2023c1a14003804e0d641a88ec31916000c0238ce88007009c1a88359191605dc013835106b2322c0df8da5000636141048e011b0a37d40568adc800730540198fd51b4a06ec6a28e010126355c6fa80571bde03040a78d25042e00fc0ce8003038a1bd40c44093841e029c2ca81ee80af02a41078f310bb9009e0138c9706da387411c8fab004e325c0498e1304720db470e8c2519ea033459c83251c2e38640088e04804f2d540138ddb09b2011c67a8e19006606ec6a58539027e309476784ed0e5e397c0a18159099a039c02b81a9038607147f58d2a8287376c67a84d91c323094276872f1cbe0c5c0dd8d4b0a7200cc7a080fb010606fc0ba80571b6206ac0d4824f04a207141888d5f1a5638b4198413f808e03fa013c027008e33d2013c44f0186009c09f81bf0b4504fe7f984070286388c70c8e17067236c2013c44f1c32009c7f9840706e2388a013c0931c2630940668e19004e0c94702844f07b6387409f82e91c46103470b80a9084a032c23686db077d0ba670e85ad037e36c4334820f1f4504fe70e812506c9024e609838b05d20d8470e8093069633d2049c035082a04fc049434b87160ba470c834b18260d8470e8ff31c462ce41b8ce1706720d960df8db0867302a410785dd0f4a3afc3db8c2485d30ba41b28d9e85d30e0c65042e389aa1dba166c68f0b510b2623c8a5a84431a2c110429d874a193214cc2851a2909663448258832b066c26484bf1c660652062c0c90189096e26c82cc817b02f412d423780260ba20ebc367046d06f626e850283033ac42b28db482f7363c5b540ef8b8a2daa059c04f0d562cca021c0d91f6500e676180430e1e158c2b2817502f603ec81680391d2240f43b486b31e960aec7b2829f0ae639546a08281193203bc2fb81bf037206041eb80b307b606f47ea84e5002a212c0eb83d918ba069411c41818f360bfc0c083db07f61734295417b80723a44021870f207a15943598f4b05763d942bb8175053e15cc0df8ec3006e1f5c0dc8c9909460f6c0358ad502f606040dec5f7087206f404e8c5c837b06f45cf8a09174217e449a41bd837a067c5e1836b059106f660a8c0d17b906065508719170e14e44b98371033e067460a417b8072010c387856502ea3a447b282bb0aee1f5c7618c990d663d2c14f8037094601ac56a80ef850235041c48aaf0f3500e6359849500861c3c2b285890ed215dc0ba80ef1d1e3d4401c841100d6) (ReplayFast.packedGroup 6 0xcac01482c3034211847ba85e8805300b428d83a50ace161c19583290716147c292850705f215cc086819f031e05ac6cb8bef1b0200a412d85350a6e2e046c5416b82d6033a0c7c0cf0be636ac0c7419f8ace12842ab8845036212720c7c0cf0be62c7c0ef805d11b5043602d802d0ace161c28f85250a36033c2f9810d0b3211840d88845044a1adc1da410d805a159c2c3822f0a360ca41c58507019e17cc086805d2076236a086c05b005a146c2b3858706560e941a5851f0a4a033c2f989f1088e0934112869506fe18cc0868491041238da0b5c5f31b55033e01680cf02d6063c5b18529038e016c0cf818f035222ec34e80cf02d62d8c28e85230d5e00b42b38845034e06f40d881ad096a3f6c456863304de237478087170e460aa411786188353033c0b5818f16c614a40d4802d038f1abc0e381cf8752146a0e3c5230a3a1abc2b38b8b0c6614a44898f9700de1cec69441a980b6063c0ef802d16c6159c067816b0a3a21140d689bf0a4606c47ed863313ea2e242d284b5135206f40cf8c11142a27cc117865112d5067e0c7819f13f6077c471419f831e05ac067802d16c6159c291851d167e3f6c7ef81b11089063e15d816b91c2078c0ef8a45007227e2067c02d019e23840f181df148a2dfc4fc40cf819e1ae401640cf85762d8a03ec353075100b64918039005a24e446f402d83ba078c43a402b826a02ba012c90900722442004c1e3069900160128005005a071c0e78009033e00ac2fb857b06d61f840dc8bbc805700240cf802509aa073c0e38005005a16ac2fb857b0a920dac4b985970e5e1cd439987e1096e2f143ab87891d2e2ef40d48553087219243eb8fd5166e2e9c00b873f178e00ac1e1400d80720932004c1cf038e0014012816b1db216ac5e6802d00e615241b5872f0e721c1437286d703a610e43eb8fd5176e3c4c00b807d001200340ea81e3019e25cc10184b317ca063c10b8e4c83a715243998e9706d6078c750416b839e2f340e38005004a17dc2a4872f1cbe05ac0dc8bdc839f027400241c7804a071c0d2819d039e32d43eb843907ee34ba0e7c3f91a5d071e01281c7039e2edc1fc8c34839f1f5c21c83f71869071e012819f038e2e9c3eb843907ee2f220e3c3f9179100160128005038e074c0cf81cf171e100c0198fd50871074e0e38025000a2e840198fd50872011c2018bb6838f00940028c5d034a06740198fd50872011c2018cb4804b00940d2819d1d863492012c025033e3b0c5e140259d863052002c1c7004a16ac00281cf1742011c5db41cf833e2e3c0238ba6804b00940cf81bf171d00960df8ba0800b071c0128005174200cc2fb8fd5087206ec32283b917b900160e384d5033e0b445c787331d2e06ec2fb8005177900960e381cf033e2e3c01981bb185217dc7ea8bbd098215ec1a88367087214e45da8bc5166e19140128065097a2f1a0e7c1c7179a2e8401985f71faa000c1b38439037630a40328b370c8a083c5ee84c11b9a07143ca8915091224320e3c05b18ba06940ce8029006606fc68d8d3502fa3f540dd84c1098610e468686450b7614e468782c9008e34b465a82ab00060d9c6488795166e0df482a883f084e07ea0d4c6451d5a154c25b850f0b6d062e15e817c82f3368c0bc830b05fa2fda0bcce891b3905766e58862826715947dc8ca2806b04cc665803b006a3b3466c403599b615ec0c58cd1175a06940ae8cdb09a204cc66584e7007639dc127832519aa0b6c0dd8ccd19760ae480681790a721e2c3c780351cca3a5c66b8cff0a9e334c321840d059d062e0518bac826704cc5d641699cbe1c140c5413384a2336c26c816919b204cc2bd8387188a0d9c1a881bb19ae333c65d89d1196601240c6cc29097e13041b2819882d32fac0aec09d188905361fe82ce827b1b64171403589de00d47f98541059e334c26985930dde33fa09ac1ad04be058c3a041258ace1bea065caad075d02e6009801b1e5d016e76180cb00b62aa404e8a8480b729d415282a1024a400410080b90dba403c0cf857b0c8e016a092c0b914ea04945468a7102662bf2092c6930d0202e42838587040207142788a7509aa0adc15082a3054a0a7c57d87e9135607a40928a6b150a29cc80a8c9e824b1a4c34080b90a0e161c53a83191fa60dca05cc0b901962a9404e8a8081970d5c56940b982d205747b740a18a72100c80c40258f2e1e243c984d30b26009428585b680b3194c32c8000807b30a40e0400b80163b0c5f58c8d013a305a005cbeb00162e8c092803d1d9a008c00984e1014206e45ef80590172184c0c680cb187a0da47f483bb0da612bc72f81a903863be43b840cb9d9a005c1eb81c681732fac0058ba3014206e45ef8059150a049401e8ecd002e00540098c4309b6100c1dd8ebb14560d7c61e873d185a032c1038be7170a1dc46e680b906fa2ada05cc0b910221fcc766801704423b0c0ef8813101e01ac2c08aeb1d7a3dfa05cc13d050e04d410f80b8819706e401e8ecd002a05343b88dcd101a0a3448440a180162fac5d18125007a3b4460380cb18860cf4201814d039e1fd405081d503be078c616880d1036209c2c085831615073e56c81cf1af624447b88494839f32647398908829b049401e8ecd0046004c5bc9047042e073c5f340cb97d607040058c0717462a14092803d1d9a))) (q (ReplayFast.packedGroup 6 0x16e426e86ab1585001e3578beb0b0e15843b49045000e185c2df805f0d5e2fac599405f8662138c19c404b80fe406c09f8329000e06ec01981bf01061da45a5805f00c2259413286f302fa130c0fd80318072169a003c04b0062032c1d28007094a020c280805f00c2063c5b6400781960e9419486af009604dc097828b000e2db407a8f4b0401032e02586af0196068421b80fd0096147409b812f054a08241c081ce81fb1abc59940cb864a1c4473b82d7097e185c07e82b90949012e02586af01960ca424385868197411402586af01960ea459983810a461c440d0861304d6067c211841f0c6610c41b4404b8096406c00e895a80971abc02582230a3a148c194858115c603f40bf863303d23a3a111c04b04460ee41d285011dfa0dcc52a8c9505ed088e02586af06c21abc2c383a50096140477e837314aa0bdc35782230d0a3a3c6d38ecf0bb50ee6357804b06c32d142c3404b80963d04252422384460d8218ac3b9062e0c5461f43b99bfe0c8460b40fd8d06178c07e43b5a0223d021d7cbd701fd0c1e6f48dd3060e30621cdc0a31df50a866f681df121d0a4663a82910ff609c4454429184ee1fe2000c00103310a2e0038500821f0dfc82040598cb619540bf404f809e0a4c08787d71721013e08784e50736194c32c848f009e0a4c14881031faa30a400a81c115b2016415085cf0a663d0c0e9828b0815016632c84c900b22a4c0ae42a185423b221cdc10f09ca040c6148f14871f3edc7dd4383869200a2175c9970e89019e033813986120cc4738411787be2e2a087c293009e0b14148810f10c6035c0688d67052610bc08b80e51ddd043e0b882930cd2043c56c889f027104361f883f505d6043468143738d5e170c21a4371843a2a3a1b4c2c3092d0d9626e81d308c10d7e0ba8f5086af0c9473b42b980960074018812f026e0ae21a9c07b00510d361b6802885af0c9416b425784ae151c6fb43478c4e270a19ec00312850c2e1f2896f12be09bc4cc4191832200a203fc17112b601fc0408007025e3cba184c79b0c120cf4185830918290cf66058dce865f3d147a0430f865e0c3c49343399c7e0cc2197c2a716f50c3e01c893b03c621e217ec0bf00510bce1b58028853f05fc317829e8303200445f867311e5016e02d81808177016c05d42ef80b60f4a091c05b02450b8e02d83b485b7016c59d40fd80b603f216ac05b0ced0b4602d84668273016c09c412b80b604aa098c05b02610b2602d8b608587016c720406780b6019a15cc05b17e50ade02d87b48557016c21d42a980b620fa152c05b143506f602d81bc8547016c29e42a180b638e2111c05b04450a7e02d8c2084ff016c597426b80b6412212fc05b0839094602d865c849f016c7ff422180b61bb210fc05b0c21082602d82f2800f016c003420180b629b20f4c05b1d09079e02d834683c3016c2d041d380b616620e7c05b1cb5071e02d849e8353016c35b419f80b63a520c7c05b0b1d02c602d80b082ff016c34a416f80b605ba0b5c05b0d5618bc24f41198b121abc2948e7502320e6c4f1838f13c104662c486af1cea14a45b8816b029a245c0bf811882d705ac2c486af1cea075445e8529031e0bbc46082df0882381a0c7c52902ff28746de904282d716242948b711ce105361248664823304644908929085a249208cc11903aa22f421688b882333d5c460410d87fe0532079c05b167606da070c0cf0936083c65f8bab06323312067c203040a0b3a059c11903c222e2016c015005901be79a806e805b007c4a94029805a00a40598b630eca3d645df80cf19c236b2067c0b300522d8c0ba8b190cf600b45df8f59019e275408680f302a20384795875b0bbd02ce0148b63016600a4067802d048a3d645a680e101e604340a889d4821b078c52340f383c62632070c1e3136d02ce01480cf005a2d8c5a682451eb2238c45088ad02a22232014c039019e17cc014824d01c100a60798029005a073c0168f970ace3ed406780b301e600a480f851301c208bc0ef83230742017416e8a5913e5038607080b381e600a406785f3119611241d083cb01e600a401685670f862c94059826a81e700b406785f30cf603cc08689b902d6110c46d8f7d114e0934805410d805a159c7da80f30d56238c45d80cf0be605fc08686e1002a1ffc07f848301b613ac24c8dab1ca105fe35588e3117617cc117816b111a3fdc223844320ba236446d8f8f11b903ce0ef80cf0be60384126867b0d5627ec06785f302fe112458f8b4f203e3e3c0798f9313ea25ac4f783cf142e1d4c41e417f8d5627ec0bf80cf031e20f4531896a831f00b42b38fb501ce05c45ad417f845e03820b5c6ab11c622ec33c8e5d165222b4137838d0e36294435188d908d228cc1d085150e4e0f4422688cb1f161d9c1d888db05ba10aa086c02d019e3c6c6e8905081c3033c0ef816b13522d9c80f80290cf6033c2f9802d01c22c7c7be8ca9114e39ca070c0cf0be626e404d8bef021a028c070416b83be05ac01685671f6a1b8465480ff12ca3c9c02381b904d62bb20b5c0cf0be600b422389f1163e374478d80db01fd03860bf80290d5619ec06788a702d617cc0ef89a91efa27cc58f80e10e2a292a0b5c8e31efa236c221821914a219146cb410d805a1bc4739402980b600b42b380cf0be6161c28d85250a3e) (q (ReplayFast.packedGroup 6 0x3b447668ec317d6004c00b802303820bbc0008581074a09d41b2817f005239841ed84890a6a07e40478e2f07b22b7c34388d318ca187c101819d0115017e3738d430d563b342708f7f17d6005400b8d91038e3c7427b81c10c623db40f381e900bd05ce3068a6680bf3ebc12640019d9a005400986ab09ba184c7d4861b185e226402f81a9000226b42cf8a950bd1037e0c580131875010e06f804f159611fc0214149804e0cba021c0df08d20a2c06b804281df05cc08a80270291010e1cf81851206232467e8c1b04d20764441856701de1c0411780630102010a077c0d911f233f42218441008a23543578007053a14a416940df9e5a11a44028481111e18bc0fb80df20821fd42d6839f01de01140d983c510063b7414787fa83ef11a44028481111e0e7c07780450c5e089c3fe81b3078a0f3427f880303ee175c2d68f110c020d6c12b85070e85089e2408469100a223c1cf80ef008a0be422488690a622c5a0d9c62f036607de33080df0d5a079640381e50ff506ce317846302ae0584080822f01de01142d6821910063a3c1f5828f1ef503be31780ee831f0874002417d804e3d020a3c027028d05060b880271ea104c601380fe8227009c71a40f395fe0c6a071c4431bb23c5c1ac40d9822a0b4206bc28d00cd03460688d51041e126a068c203069d019e3be802780ce034406c80d702e23b440be80470fae12fc26080270eca03cc07180e713ba03a4056800502ca0446119809a81e700a4033875b004e03cc11387650fae011c7688ec30ef602b411940f3804e035c0be84bf01a205c44ee8e4302de04447784027805205c406b80d100ce011c0be84c101ea038c76180bf1336009c0c740e3828204c40e08d6701e5019e06880d702e2044c14381f7036603d40718ec31da2011c03381c081c7035c08981b3050e05c4262824504c634fc07141f7850e044c06880d702e2359c59487ad1a3a18d40fb431b92ea09bc4b142d58d4e283a166c6a906d1054e1cf815283930b340e442cf8c723eb2047c639011d0ade2708f0e846f007411b415380f6054a0e4c1c9056d09d62c182d4818f0e2c18d405b87422b6a022c0c71012011445a810900b6241413a869b059d0116022888103ba240401c82a0808b031c7ac804480b7016c1dc8ea716a50ee645a88e100b6031c40481090f3225dc138808480b7031c4048039118e1a9c1dc805b0072231c35380c7101218c41449041010a122413b88fd11c209b6085897680b700e446386ab018e2024478847d077609b445a8ddf010a09dc516838b072e016c474426d818e2024353826c877700e41dd8165045e08cc5a3874d04561c4c1448d868777031c40488f108fa00e44638f250eea37540428a91116a0a842b38b24877322d4136c26d02120b3e4bb88e081b710bc2e08846818f031c5a98947010a031c48080db009e24147ac88b50c4e09cc47081bd88fe20a2063c0db009e24140638c99118e23841508567037a1e841198fb50dc106f646381bd1209036e1cf88e0818f326402789050d3623841cf847f09521dfc395822f118e3f3c042404596a6159c5928905118e202413d81ad0e3a2594022891311d2353c1cb8a2d010a3d8411782330eea1e7406d88f114ca17342c680c9059e188401b80c681b7059c0ad80db01f10ed65f58588875f14fc2a1819e870f22a40f288b2870b1bcc18443818de604e21b9ca430f810da62e185e086c7067c294856506e90d860d68e7084c3147c819408f836a0982036c6af07550086047802100da0e121aec5670ac615946888abc85a716142b183f3151211346c882d30ef10d6e1ad867e80db01b40b7435786c600a21a8c50d1e8d06f613c808481b7036c75280d303790ce61ec833d0642324a189c3d9034a0cf2183c4c90986066480342f789ba14ba16dc4e105af13e429741798b9a16bc167409b97de00a404d8d8102f2365a04dc09b1b2a26bc3888ae482f326bc1a883671b160ebc6c9409b95d2026c6cb82d7064a36041c3813f150d026e04d82f7019a259a04dc09b02f20c6416d8d8082f305e417bcdfb070e365a0bccd9705ee36045438351037e06ec0198d8b00ca326c0bc8e7085ef026c16dce77135d0b5e6cb85070662027416b8c708097012c19842d79b2a026c73b835705f236240dd8d3b0a7213440df8d770af615e43c78e97176a153c6cc86491fe6364a0e7c1cf16090b460748f6a85730b4431d81e6838f071c29742a580020012145c3e711ba11fc47f42298c5e0d1417e41bd85b6280208bc03701fd01f62b386af0d721474291811700fa3e740de85e51716299c50a854312ca1c745ab822880fb1ae42b3819f16e214a403e854302f3244c1d4407d8d7214742918567033e18cc8088b710a521abc164807c822f1ae429185290a3a1abc2b38117045e4044135860d0c26067c5338633051621142a18b8905920784178803902f23b441da4179852a02bc7618ed1076e05e43d1428b8492045e35c85230d5e159c0de85e5022e2e2c50a859b0ba106f635c85230a3a159c42281bd1d5206c47ed426586ba00a2111c02d1b990826084820192ee00a20fdc94f0051016630580590b7a170c7294197832e00120f4c1cd03722c2a0e7c3070626288a09bc46f118504be329865902fd032e1d285650e5901fe3d884f90bcd0186194853080bf) (ReplayFast.packedGroup 6 0x46c5128481149e3f0208dc2ed108104567688edf0c26041426e8f0f1c4a0572082ced11dbe3b0c309835f0072177c0ba812311ae38947a984590be22ac412f40bb881202ea078c0f1020a0be444c86f3022a3c7426f830281e3041417c81151a8604cc34585650ac6364417b84df066e046c18180f11bbe0a3c0984133820a30ba08ac1050d56162c59f851d0a46041435582f90ac20454433817b1d9208bc2348269057604641d08a2c826302642d3411b820a1aac17c858b1f5215842b181150c32186c17c81c709be068208acd8f05ed041617c80ed0d860be407686eb0d56000476684e1051e005c78e81c704b217a2076c58104d6031e31681a0817b351c4ca80c710be03b452e81051eb202f423989d8820b022c0ea830e81db2d346a340c7818e035c4ff40c7854e351a05ec39f0051023e063808e815718fc0bc409f89be0c9c16b408f97fa36dc190831e8097012c199408b817a240c05588c5013e23ec0458807011e23bc098822f112e16d482e40bd811602f2055c08b01ae201a04fc08b100e027c06b88c4813f022c403802702e2013c4818115013e33840a2808f11de11ec0ec887f08ee3c1c04088b3099a09bc0b78a2d012208bc2a8409f811e23bc0458807004e05c4027890304d2027c4628863091a22cc44b8627071a163402287bd0e563a7c67188a4813f09a404788ef0116201c14188b30c4e1e9c35880448117023c477808b008a027c459847d0f661dd46ea8ee7112d027e0458045011e23bc44b85b30192027c47a843f023e1e6423e87b313be038c3bb88c5046a1d8c45284051d160ec41d98c8311f5022e44b808b011e23bc04f88f5087a047c055890308a6046c47d83b1190502ae045808f11de027c47a843d08fa31bc4628f2504ee1dd46ea88631d720414055408b811e23bc04f88f5087a11f445988970192022c15d88c4813f023c477847d013e240c44b80ed026601143cc87b30b66277c3bb8775118a1eac6ea86ad02ea2a4445982851d160ac4452822f0e8d04ce04788ef08fa027c48180ed112e30440f8808f11de032423e88c5011622cc431828907c103b6074808f11de111422388d1008a31dc0f880ed0d52178c50e88e7072a23140bf82dd01121a9c2ac8450813f225c34d808f11de11f4074827d013e01146088a1d07620b7408d844511a231dc4738395011211447b086750eea1e742c6411b9d561d843dc409f811e23bc2da80c904fa11f467b87b3046a1ddc452870b0bde06aa047c1a90366027c022818b0892234422188f501d2061404789030266047c12288a5112e05442d888b3023623ec67087528237046c79a863b20aa176c1738e608367027c0228185011e240c0d48245114a225c0a88281116506a60c2809f008a062c0ba8443199223d20c5c185011e240c099809f008a05d40c5822f112e16c42e38fa51165062e04789030266027c0228a63112d06160c2809f008a1124468844311ea2314099808f1206218c0c58db30ce5062e1c58b6907290616099808f12062314241809f008a277c44b4133900e027c022808f1206035c46288970b6208fc129905d11ea0d4447d409f91be023c4818ce1094e1dd46ea809f100e297c4598133118a0a0435a413380f609ec33986290fe1027e047890311be3384253877f0e561ac4462802702e2092c74f88b3114a09bc6718896811f04cc46286a7011e09a41498289030a201a047c133118a1a9c04f808f05ca18bc318804f11f62cc446f826d100d04ce14786b5011d027e04785c5091e201c24488fb0216027c14786b4813f201c46f88c50d4e25dc13483c71661023e02788070f32225c047809f0266237c670804300f612a43ba8dd512ee07b40968105021223ec0618e6f1166177c0a78a94826709c414c88b2813f023c02788070f32122446f88fb021625dc1348f5c811f013c40388c504ee027c047846919c228b2047c8c5009e201c13b809f0a321ca436587270f56062c099804f100e01143348f7b0b5a05b447a80e91e8e3adc47d8395011d062e027880704ee1e641448185916604244bb88de826704cc46f415584ee39aa099c897026608bc04f8bbf118904ce44b8b3d009e201c5128b4d118902f60278806813f08bc11f8231008a3824452408f88e240a2045cf231bc63c9202fc037004e027a018c6f30265000602f80011d9a3b0c6f58beb0026005400b80310a52070404582e3074a01ac7308a3105f9022e0e085291f5200e412685a7011609840da87588117132c0f981b680633b3400a801317d6017c761803103820ebc0db81730b0215941ba8303038206dc01c836080633b3400b8beb00be37ac2708ec31da200043758d431efe172c27b84f90062022c12685e90eb2070405e89a1011e21342ff8360811f24241b081cf0bfe083c1cd8bb28117017c01884e11a86364439640319efe13dc3758ecd002a2fac6f584e10b0607040e381b704ba00c202fc0010ace01f4045858300be1bac76684e11efe2fac00b8f1d038e13dc0e08b0b057217a202fc08b074a017c195834b0b06159c000800b1da22fac0e081b1035a398413081e1076e00e418586870051022e03e80010f06146c7ad8ed1076a0cbc1ee405f8002055409a8567202201f412786b30b062fac2e683cf07b9000602f810f16923f64292851f05f21aac31f85730016)))) (q (q (ReplayFast.packedGroup 6 0x5cc14b863310de1ca443e8721066a00a2068c0cb11061abc30e8587045e156414b87290eaa0de416e82df143a21ea065c0f103fd02ee153890904ee09e43f9804f110502d61c583930a3639d443b40b1811606ec0dc80030af60efa04fc00f034a000a04ac043117500c631e85890062068404a810500d502562c480310196008414e8ecd006604ca018c021053a3b7c2ba809f0b1100860108e290b11008673a829d0aca08dc07a80f7006e008405880b5012a0f240188588816302c401040a9802a3b3200fc0371dde007c1c7408f8612045a041c3090011019e0358498809307743f9403b9c3e119201ac6a10401003e603802900922fdc01a8b9700ea000c01d836d019a113c60183251802104c203800e809300d4033400f97fe2fe40078c08806b00d40dd8bd4806b00d45e0803b0092301c03a80030af613440b4814b038a1e2c5fb813d15e6145c5fc8bfb05f22c8a01acc0700ea000c2bd8ec303762fdc01a8bd4809301d4024800480eb3b0c5f58bf700cf2e5c1798c06807700ec0478ec302f500ee033803b1d99019e5fb8bfd04ca301a024c0031d86301c5fb857b006a2f540dd82f3172d00d660381a70a72070401e804709ca00d46368c0903ae100c6018597009206345fd402f97d600ba032ca3f0045015e5a582a4805f06fc0dd8f37085e139401e4011847a08fc02240039b8a00bc041802f1b8a000c014836d1f5636fa001cdc50006019401a8c05005e019c03a8daf00ae36e46dd80110051019601780a91b8900be63f80bb00ca00bc63f40bb9b8a000e001802881530d346df40a395ae0022041c2f31b4900be6d2802f00cf36dc0518c0480cb019c615402f805237141b3800309b236fc0328e7f006a01cc0178dc7017636e40198083023e0b1c05482f90bd902a659184b9001100be63f80291b8a06ec69e8047006a100c01985ad00060d9c0328dbf010604ec39e8fbd005e08340688d7901be088c68d81c5061e122c1a283c109960aa2017c0650106047c01a840309b60b1c017837b06fa0b0c07584b9083217ac6a880a903fa36e2017c11f006a00bc70a844b08ae0ea46dc82f90241008e2c483b50045028629480088047056433281670ae600fc0058ec31da23b34091801300460dac30d8009000206e4050836305b5028609181cf05d202844a24159807e0be4332800b1d9a008c76181230ae60dac12d8539000206e40ac4167820a38a201fc167058e00fc51c817a807f00fc0bf81671d9a005416383831b9a009201fc03f02fe316c0b38e291da2312c0828ca508062e747668017045e0b1c107820718f6319c0dc8ab5029e07d47758281050e067420f8180807f38a45ce817f18b600fc0828ca51da2312c0b382170306083c63d81b918c606740e281890dee1cdc1bb8c9c830705fc62d81671c523b446258105194a100c5ce82c70bbe04140ce8d7b004a2244035801c82ff059c7148ed11896041465284031d9a004c06f8b7918ce085c2ca82070e0d05ee199800882cf3b0c642412187da02a469185ea822f0cc400440938b3e16f455f4019860a0cb4004c0090072002473885670032007479b807d049a039c0be80091ce2006400e858907161da45a58f4b00fa09341178895000a045c10e80931eb6273c22382ff0242069c1888f4703be279a090c5671f6a1fac4b284a1011a2072049c1b90241007603e8d4300023dfc27081b9012500660048e71003a39cc38e81670122069c0d6817b1c52001400c863682f739c400485671c523cda08bc98503be2b144f5401d9ce2002403e8117003e007407f8ea5016e090c219817a822f39c4004807d1c52060c08b89b5013605fc0ef88ce82ff229c0bf41178012045c78d41839c5216241c585671e6e01f42b988b90fb21f6c4f589ed0306269c78d8fb5006e1b8407c883b1e4e15744de41839c52085c11d88a70136279c0bfc7691ef900260048b3480e306b46738b288013002403881dd10e605fc0c180450d3e07744398f5901ae222c45587fd021209c410041839eb21ac4123888b177e2cf46b4417f857601c400481dd10e63d645a6838880e3078c004c17f0fba1f7c4f488d1057600247ac89cd030601c451481850eca284c2ae8848830b289c4c08151048a26ca038c28f1d6607040ad8e6900663f54038418382fe27a40c18b4d1451060e0bf89e911a200247ac89cd034e035c4248255005105fe1538b3482f7295c04d4179852a02bc01a410d821a351a0b7c33f0682130461c416b85f22c8c184415f862600a20aec6150c1a0ebc13f4159813a2f6a0a5c57b09a205a43c58c1d0a2d05160138f4e82670cbc24c8356826300dc7db4123981e04c46f28589024504c65f58e20824715fc0d2808a822b06b43df40cf8d8e033c08a411b80463b3208ac49b041e32fa082c613022a046c0828ec10cbe0002082c11509ba184c082824d01ce3f5400b811b05de3b4476f801309960c1c00085670295046e08a8613020a09340738fd500263b4476184dd03061aac08d84cb0b3e074c2b3830682373b0c26e8ed10c26060c08a8105049a173c08d815900fd046e30984dd0b9e0f6c08a8d911d863b440c186ab01e218fc2b98ecf020a09341978fd50046005c0098c29001608bc283815f02d618bc19d8ec70a5e17240bf8eff0f0e14d4112871d0716234c48480290cde) (q (ReplayFast.packedGroup 6 0xa8448d8109006900ce00881d503be00640198039101d00ce00881d503be00640058033007224ba019c019007200ca01ec5b10f5e1eec0a18ee88067004412081df05f6298c0058269002200640ef82fb0cca003412081d508863d5c1f58703094203045518cf7000a00241878105064e01aa010c0f11e6d00660088863051a0a3c14089490027002c4a385b10482078c0ea8813123a054448c81d503c6002c4a386970f8a24fc24180e28023004c008886301160a3402440118072004c00a804f00560a1c00c8627001601142d882690f4e2dec010801104a61c940ec905d1bce11a406c887c804300e4005804504d2013c01582870032189c3d38b7b0d4221ac72587c5045e06fc6f38cfd026e038a00ac7f303b21fea009c013007200540098269001601140108009006616c401586ab01e22cca010c03100ca002c02280210886379c11582330d42047c1c58923090228944e384a901fe1dd40618a2e80630e9401840218016026c00880ff018600f445e83a5004100f600580450d42047c54e89230eea12044e38a2e8067002c02284490082379c2eb803d0066002c02285d708921a8443887c70bfa086c1c885070eee1dd445e87671baa15940148f370902274c4bb802b020e01dc028830d0216188c062842a808308ac08840338016011422485d7006600f600890268067002c02284490d42047c10d87751baa00a424089c702590056009800b008a08bc0068015006600ac2d88697007a2dec06484850156017c38180e31bcd00f600a80330056004c00580450d2e16c4006822f09062a8c07180091bce2c542f78f47007a28fc339403d918622f41cb87528067002c00a8013001a08bc022826905120064084885d16f61f146f384430252005c16584690912277c461402b9192076444140199152076443740179e6e30bc283838b00b9005601c801390c60a3c1408949012e35fc045400b80b63e640058019002a06e40098ed116a239b40be4013802a06e4489801900263b0c5a086e9039a39a40b1815b011e07243f5806d0665005602d82bb0016013c0c3802b002e004c76180150dd200cc73480271dbd00ce02d8ec30576002c009804f030e00ac00b80a9002b3b445f58ecd1ae6070400a8d47036234dc0c8402b8026002c02d8b2900e22d04802830080270064082805b0576002c02781871d861f5c0bb84e5011e004c00b802b037232543f6402b8152070200bcd7b01e609cc0f18386802706b4143803c80170aec761801900b600ac0058105002613940478017007a1fb43f58295042600cc10f856b1ca60b040b080928067166c6434017835a041404140138c1604142b480590b86394c0e0821f025e06bc0d882288017002c0098b410dd2005c3548fdf0372396200bc0130dd22d0400582bb00320a540dc8f27039a058c06f8abe802702b4761805b00320aec00580130066005c1db82950372138405082491d9e40140a78abe80670a8c2b582cf0529005e02d8ec3057602b46a3841f0026002c00b829509c20284290852714fa3b3c13340178576004c772800a80270064306800b00b63b0c15d80ad016200ac128856b0ade3b3400a83ab03f5002e01580ad05763b0c00c805b038206c401986151d9a138400b800b085e3f44315901105920d540958d46801700640158ec300b600cc766801309c2002c056811b057635ec0e081ad03622b3c0bc8d7300ea351c20f80991986033c26c831709da002439c824900fe14840ae86d1033629240208055033a027462a4033805607040d6805b05762d047e8808280570aec00c803304d22fac0bb81bb18522d043748fd1039a0af4015403382ee0aec02d80ad1d8606fc6b98d4717d606ec019901b158102c6211810c815b006401b80ad016e092406e8d671da23b0c047856d1ae902b676887d71d86023c15d805b0dd202d405883e30d5202b40e640b58dd22d04761808f0576016c7cb8913114e06b47ef80828163185c5a086e90bc60baa056c1ad01072b3c14a80a8803338a476d8019122606c47cb80ad059a020c0d88193130616fc4eb40839c5200647cb88a70162007e7618082803332a402d8019075a38a43ae81d1003e02c67618330803f265c453804d01fe178c00f40199c521d7400c8ca91d863f140e840199c523b0c00c40ad9c5202b2054c09f01610286296837280fb077c0f18a0280b701f415d805b000e02ec2c080ed0a4602d482280a105f6031c117819f02e6092431980a91152009444e88c3052a05143288c951181031e02d80c701771abc2c386e90d5e161c2b090450b7e02ec693805b0d721abc2c38561208a16fc6c780b5014215941c582bb05f604e416e902d14f605f43a78773109e3d7a05dd0450d5e161c2b08d8f0b7e1ae40098ec316ea0aec53c8139057e0bd205ac0bb029a02d205dc66500b6001c2c080ed0a460aec82286af00fa04140cf860d02e602a414a8ec31da218cc0b881470de23254110876c815307040548f6c816b411435c819680b7016c15d81df0231016e01185890a52016a050c6af03b202ec0118589016a028205dc07d0716076435782a701a221dc06580090a52248c2c38769090e0c3c5b680bb045e337a068c1d9074a03f4076888300520e2c05d87a1045e38a2065c1d90196220c05d80890716034433285810a460764822822f033e) (ReplayFast.packedGroup 6 0x1fc01d88a90056004c03f8039007701cc0d68b5e802701cc019803b050e0a243fd8017119216c4009403b915201cc01c802b809e2324313802b005100e645480730d4a08243fd4035862a3f8200bc011002e019c2348035051a013c077898a806b11a408e88250c5e2c0200bc0171c1a00d45a6803b002d00d606b8017006a078c3fa40359eb2005c0e1803500d200e40f1888680733abc3ba879d1baa1dcc38b86a50df213a476a84cf0ab601e405385090dc61bfa01ac067007200d41ed801701ae20347ac881905762d34042882b0e12189c34c8269055a08bc12288168073077400b4035807200d2021c1ad00fd00e60338b4d07b6047c24c8017007200ee0f1889a807317cc1ed85cd12a9005e0348081002e020c021803b007200447ac80590aba035c02d408381022d3400b4081854e019a03fc01b038100b600587d500210056008802d035e0652000c001002901f600080a880ef000403e4075800202f2039c00101150186000806080e3000415b406f800208e2036c001016501ae0008b0680d3000437e4033800200ca033c0011af50196000883480c700043f1405f800214c202dc001104d0166000896280af00044fe40558002210a029c0011415014600089c4809700044fb40498002281a021c001134500ee00087d0807300043e940318002280a012c0011419007e0e88010803b011c184401b9d8600040dd801112262fac7cd8014801b00041d54007800e00040f181df1085001e0f280018cca007c0038029003a006c08285250a523b0c1a480bf0b061604008800d000200e40a480670cae07e40ed401b9d8600745a58029003e001c1ec833d0022002c0d28a41000e007c05f8665001a039c00d8141079e0594649401b8cca007c24c849700ce006c767803a803b00a4332801f000e3b0c0088009003a0ce200fc025003e38a2012c0430b1205ac01280310011010e01280310199007e021858900860094018837b003d010e0128031003a0042012c66502de398401280df0f7e0d7400381c10072010c00782d9052a0894355829e8087199401c80071cc2070401280df06ba05bc79b858700861abc0a44025844600940348ab720ca0d0a012ce6112ca0042003c1bf004a0004003402f8fd60042003c177005e001c81f402f8fde3b3c0128039005e09340a48049037e012c1b780af031e1552025c1bf1d86012c051404980921fbc0bb8ec30845012601c814902ee00bc0df884f093201241b78821063a111c4aa81df155638da024cdc3196e28d2023c2f100210096008856700c600940d0856700c60842012c0810049010e0dc8f1e80472fd407f802317da139c0238ecb172a0d345f8404192260042011c13f058e216c01440218baa216200cc2e701d201ba00bcd7b001e206c00c89790d36005c4b483a10f9615cc3e4855d12b2008c4b58049004209a44e98053111100860e081ad0021006601089690082005e007881b006225ac4b68089125a006400580168033010c007881b12d6120425487751baa1dcc3b5803112da25e423a8a5f12b200442b38f27022a06b4048808d00321c7200bc0430046005c0088971148238a4194903a802f021444480110346159c00b40498022049408f901b094a2a9a021c397074625b40188974804300842b3801080831a8401ac00b010900ce0058b5280570e740de4025804e3eca007c00b0291000e07080cf00060c64007401b8932105c20a806a803304c406f80f8802b0044489800b001214c43f583a6802710a40144011804a00e400d8ec300220e04002401180160054012800d01ce006c3b48ec300260024008838504590046009800900360094005890900323b0c0088033005616c4295800b0022006c0128abb00673cdc16280db09ca14ca009c0130036009404381d9002a242400c858907161da411780110062248c45e80430abe1a8425484510eee0b743d58f7d1bce2a6c10c82fb0b5a0b12012c013004a218c00a824500363cec002401b8026075400d8013004b0774045401980160a8200ac01303aa0774332808a8027005400c80050026006e00880010cc9006600986650022004c0008013002a00445a580190d6632647b982af0e1e015c0ab83710ac2006c2528ac88033004c2c4838b0ed21bcc00a81df001600640d181a51efa3f0200cc01503be004c00c8031124a0224014800b05421a842c4838b002224b4407804f05f611fc052807303823984761815e8033002c15080150012014c28984491869004e43180111e6619ec4888b4d12920ab4122822f02ea035c0058947002a078c409801312322a8c5318e450f3e002422180bd127e03a406a803701f50056008800b008a005401c808b0746244415680d7169a08bc3f989491ec209f40f584830d9615ec01e401590c600541d08018802b005401588710016011449184a70efe1cac76b886c802b21c40058045009e00540128009074205544364025809e00544318011005e07043558871001601143508031021e0dfc43b84691e0a0e5c2d684e50952248c3ba807b1baa3d9c43781b5055621ec76e886c80330e5c004803110ed0046012801103aa00cc143804f00323264008826900160b540ef82a105f6246c12085b119ee054418789170f8a3d5c0df80e319fa24aa019c019002209a400581df03aa00cc01c8289101e))) (q (q (ReplayFast.packedGroup 4 0x3b0c03740199eb20042009c00b0032078c009401980d6004c02980190292015400b8241004200942418f6104fa1b2c0d2803c8043014c0098017048200cc0a480550d4201ac00d802101fe030c025807b0902049c639810b09120122010c14900aa0d4c0a4805500a61a840108269051208240284021849a01ac009801b007e008c01081491d860cc40028505009a08740cc813500ca027a011c0530026005c120806b0a0e018402e84a100610066019805300d60064018844314961dd43ce802300aa009c0b880b9005600944ad8171004e044c0a38e6719fa09a423483471dd2005a015c01b1349008e029806b003200c42218a4b0eee1eac3508023045e05b400b802913a6083c0a94023802600ac0114019804200cc02986a10022006402b808914d201544968028806700cc02a81410066015402780530062175c019805500ea0094249802702e208bc7698062806701d402986a100d6004c00b847d088e292c3bb87ab0ec6090406485b30432101430280310762175474740219e12005c0098033048201b402e800900ee1b5401083228057090400b4013812a00ac3fd804f0052232400988c30c4a01cc1d180330a96192c2d88016802701cc009826903ba21c423b84ba805700ac009811f052100ae0098269007601fa009c01300e6) (ReplayFast.packedGroup 3 0x2c0028edf00e213840164005803e009c00682bb000a007c006817519521aec08080e5006e00546984005803e08bc00b80c3001a09145a68025004200140398a65008a0064014869f106e1fdc10a870d0eaa3b0c19882dd05c22394475864f115d0086010801e804b003400f8175006e034c01980310056009433e81b9056500ce00f800d048a008200fc0ff1d860034122817501723b7c1af801e801b002c006402182063b0c25f8748801b052401080170026001c13b800d00fa01fa006c1b90082003200fc2bf056a007a008c043002100c66b3801080573c3400840299f2e0042012c1cb0021008e14d80288043)) (q (ReplayFast.packedGroup 2 0x9dc03e4003800a0024002800300363b0c005805f006a2a8400b801515ae14ac10280110eb6008a001c00d1d86005400b800b000a017c00181ef01be00a400880470fce0e6200ac00b000a017c7618014801b002c002805f002e3b0c0068015861206e4017400d95ae14ac105860e800b00347688004801b) (ReplayFast.packedGroup 1 0x50016017c0018009000205d43eb8ec31ea20072000c005002e002c02f80131d86003c00080070372))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23192 : (runProg 6 (evenMask 217) (s23192,get4 s23192 0) p23192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h8 h24 h48 h68 h72 h76 h82 h84 h86 h88 h90 h102 h108 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u16 := (R u48 (R u15 (R u8 Z767 8) 15) 48)
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s23192 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5066 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1292,Z5737,Z1292,Z1292⟩,⟨Z2155,(R (R Z6834 u68 68) u108 108),Z2155,Z2155⟩,⟨Z3092,Z7767,Z3092,Z3092⟩⟩,⟨⟨(R u86 Z290 86),(R Z5220 u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1528 86),(R Z6018 u68 68),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u48 Z2363 48),(R Z6990 u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z5310 u84 84),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1822,Z6348,Z1822,Z1822⟩,⟨(R u113 Z2634 113),Z7162,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3525⟩,⟨⟨Z922,(R Z5548 u90 90),Z922,Z922⟩,⟨Z2010,(R Z6696 u118 118),Z2010,Z2010⟩,⟨Z2891,(R Z7647 u108 108),Z2891,Z2891⟩,Z3765⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5108 u90 90),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1371,Z5773,Z1371,Z1371⟩,⟨Z2187,(R (R Z6854 u68 68) u118 118),Z2187,Z2187⟩,⟨Z3124,(R Z7815 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z5238 u84 84) u102 102),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2465 48),Z7019,(R u48 Z2465 48),(R u48 Z2465 48)⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z688,Z5454,Z688,Z688⟩,⟨Z1838,Z6518,Z1838,Z1838⟩,⟨Z2681,(R Z7357 u108 108),Z2681,Z2681⟩,Z3613⟩,⟨⟨Z980,(R Z5584 u90 90),Z980,Z980⟩,⟨(R u48 (R u8 Z2048 8) 48),(R Z6728 u68 68),(R u48 (R u8 Z2048 8) 48),(R u48 (R u8 Z2048 8) 48)⟩,⟨(R u113 Z2952 113),Z7690,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5142,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1409,(R Z5809 u102 102),Z1409,Z1409⟩,⟨(R u48 Z2247 48),(R Z6882 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3182⟩,⟨⟨(R u65 Z452 65),(R Z5262 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z7101,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3325⟩,⟨⟨Z716,Z5498,Z716,Z716⟩,⟨(R Z1919 u102 102),(R Z6584 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),Z7446,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5656,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2107,(R Z6768 u68 68),Z2107,Z2107⟩,⟨Z2997,(R Z7728 u118 118),Z2997,Z2997⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5176,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1495,Z5855,Z1495,Z1495⟩,⟨Z2342,Z6931,Z2342,Z2342⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z531 15),(R (R Z5283 u84 84) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1783,(R Z6288 u118 118),Z1783,Z1783⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7129,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3417⟩,⟨⟨(R u79 Z747 79),(R Z5526 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1938,Z6644,Z1938,Z1938⟩,⟨(R u127 Z2834 127),Z7611,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3708⟩,⟨⟨(R u24 Z1200 24),(R Z5708 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2139,(R Z6792 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3049 127),(R Z7749 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4593 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5071 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1300,Z5746,Z1300,Z1300⟩,⟨Z2168,(R Z6838 u68 68),Z2168,Z2168⟩,⟨Z3099,Z7779,Z3099,Z3099⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),(R (R Z5224 u84 84) u90 90),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u86 Z1535 86),Z6032,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2380,Z6997,Z2380,Z2380⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z621 15),(R Z5420 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1826,Z6428,Z1826,Z1826⟩,⟨Z2652,Z7171,Z2652,Z2652⟩,Z3563⟩,⟨⟨Z938,(R (R Z5553 u90 90) u102 102),Z938,Z938⟩,⟨Z2029,Z6708,Z2029,Z2029⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7655 u108 108),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5113 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1390,Z5787,Z1390,Z1390⟩,⟨Z2198,(R (R Z6864 u68 68) u108 108),Z2198,Z2198⟩,⟨(R u63 Z3140 63),(R Z7824 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5247 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1629 u16 16),(R Z6094 u118 118),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u48 (R (R Z2478 u16 16) u47 47) 48),(R Z7028 u108 108),(R u48 (R (R Z2478 u16 16) u47 47) 48),(R u48 (R (R Z2478 u16 16) u47 47) 48)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z694 u16 16),Z5458,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1850,(R Z6528 u118 118),Z1850,Z1850⟩,⟨Z2690,(R Z7372 u108 108),Z2690,Z2690⟩,Z3618⟩,⟨⟨(R Z1046 u22 22),(R Z5599 u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R Z6733 u68 68),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R u113 Z2958 113),Z7696,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5154,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z1430 76),(R Z5816 u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2259 48),Z6893,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3197⟩,⟨⟨Z478,(R Z5267 u84 84),Z478,Z478⟩,⟨Z1733,Z6160,Z1733,Z1733⟩,⟨(R u113 Z2531 113),(R Z7113 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3351⟩,⟨⟨Z720,Z5507,Z720,Z720⟩,⟨Z1925,Z6600,Z1925,Z1925⟩,⟨Z2755,Z7458,Z2755,Z2755⟩,Z3665⟩,⟨⟨Z1174,(R Z5663 u102 102),Z1174,Z1174⟩,⟨Z2113,(R (R Z6774 u68 68) u108 108),Z2113,Z2113⟩,⟨Z3008,(R Z7732 u118 118),Z3008,Z3008⟩,(R Z4377 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5190,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1500,Z5942,Z1500,Z1500⟩,⟨Z2348,(R Z6969 u118 118),Z2348,Z2348⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5290 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1798,Z6308,Z1798,Z1798⟩,⟨Z2594,Z7134,Z2594,Z2594⟩,Z3452⟩,⟨⟨(R u79 Z752 79),(R Z5532 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1942,Z6664,Z1942,Z1942⟩,⟨(R u127 Z2846 127),(R Z7626 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3721⟩,⟨⟨Z1236,Z5714,Z1236,Z1236⟩,⟨Z2143,(R Z6817 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3057 127),Z7753,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4619 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5095,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1310 u18 18),(R Z5754 u102 102),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2172,(R Z6842 u68 68),Z2172,Z2172⟩,⟨Z3110,Z7795,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5228 u84 84) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1542,Z6060,Z1542,Z1542⟩,⟨(R (R Z2395 u102 102) u112 112),Z7009,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z646 79),(R Z5428 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1830,Z6440,Z1830,Z1830⟩,⟨Z2666,(R Z7330 u118 118),Z2666,Z2666⟩,Z3575⟩,⟨⟨Z960,(R Z5565 u90 90),Z960,Z960⟩,⟨(R u48 Z2035 48),(R Z6716 u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2912,(R Z7673 u108 108),Z2912,Z2912⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5128,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1395,(R Z5796 u102 102),Z1395,Z1395⟩,⟨Z2230,(R (R Z6872 u68 68) u118 118),Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z7836 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5251 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1655,Z6108,Z1655,Z1655⟩,⟨(R u49 Z2511 49),(R Z7036 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z704,Z5463,Z704,Z704⟩,⟨(R (R Z1868 u68 68) u108 108),Z6540,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2698 u84 84),(R (R Z7390 u108 108) u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3633⟩,⟨⟨(R u86 Z1053 86),Z5610,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2083,(R Z6739 u68 68),Z2083,Z2083⟩,⟨Z2978,Z7709,Z2978,Z2978⟩,Z3864⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z5159 u102 102),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1452,Z5837,Z1452,Z1452⟩,⟨Z2304,Z6917,Z2304,Z2304⟩,Z3203⟩,⟨⟨(R u76 Z486 76),(R Z5274 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1737,Z6242,Z1737,Z1737⟩,⟨(R u49 Z2542 49),Z7121,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3359⟩,⟨⟨(R u15 Z731 15),(R (R Z5512 u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1930,(R Z6612 u108 108),Z1930,Z1930⟩,⟨(R Z2776 u22 22),Z7585,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3682⟩,⟨⟨(R Z1180 u88 88),Z5671,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2130,(R Z6778 u68 68),Z2130,Z2130⟩,⟨(R Z3016 u90 90),(R Z7739 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4409 u90 90)⟩⟩,⟨⟨⟨Z244,(R Z5211 u84 84),Z244,Z244⟩,⟨Z1506,(R Z5970 u68 68),Z1506,Z1506⟩,⟨(R u48 Z2352 48),(R Z6977 u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z556 79),(R Z5296 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1813,Z6328,Z1813,Z1813⟩,⟨(R u49 Z2598 49),Z7142,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3465⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5536 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1978,(R Z6676 u108 108),Z1978,Z1978⟩,⟨Z2855,(R Z7632 u118 118),Z2855,Z2855⟩,Z3756⟩,⟨⟨Z1273,(R Z5718 u102 102),Z1273,Z1273⟩,⟨Z2147,(R Z6825 u68 68),Z2147,Z2147⟩,⟨Z3068,Z7758,Z3068,Z3068⟩,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5103 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1364,Z5766,Z1364,Z1364⟩,⟨Z2182,(R Z6847 u68 68),Z2182,Z2182⟩,⟨(R Z3120 u108 108),(R Z7809 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z5233 u84 84) u90 90),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6070,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7014 u118 118),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z658 79),Z5440,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1834,(R Z6473 u108 108),Z1834,Z1834⟩,⟨Z2671,Z7346,Z2671,Z2671⟩,Z3593⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5571 u90 90),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u8 Z2040 8),(R Z6721 u68 68),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2940 113),(R Z7681 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5137,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1401,(R Z5802 u102 102),Z1401,Z1401⟩,⟨(R Z2240 u108 108),(R (R Z6877 u68 68) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7846 u108 108) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5258 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6132,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2519 49),Z7067,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3320⟩,⟨⟨Z710,(R Z5478 u102 102),Z710,Z710⟩,⟨Z1896,Z6560,Z1896,Z1896⟩,⟨(R u49 Z2707 49),(R Z7421 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),(R Z5623 u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2095,(R (R Z6746 u68 68) u118 118),Z2095,Z2095⟩,⟨Z2989,Z7720,Z2989,Z2989⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5166,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1480,Z5845,Z1480,Z1480⟩,⟨Z2327,Z6924,Z2327,Z2327⟩,Z3215⟩,⟨⟨(R u76 Z498 76),(R (R Z5278 u84 84) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1761 u102 102),(R Z6276 u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2547 49),Z7125,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3395⟩,⟨⟨(R u79 Z743 79),(R Z5521 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R Z6622 u118 118),Z1934,Z1934⟩,⟨Z2806,(R Z7595 u118 118),Z2806,Z2806⟩,Z3699⟩,⟨⟨(R u24 (R u8 Z1190 8) 24),Z5690,(R u24 (R u8 Z1190 8) 24),(R u24 (R u8 Z1190 8) 24)⟩,⟨Z2135,(R Z6784 u68 68),Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z7744,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4513⟩⟩,⟨⟨⟨(R u8 Z258 8),(R Z5215 u84 84),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1513,(R Z6000 u68 68),Z1513,Z1513⟩,⟨(R u48 Z2359 48),Z6984,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z5302 u84 84),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1818,Z6338,Z1818,Z1818⟩,⟨(R u113 Z2623 113),Z7151,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5541 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2002 u47 47),(R (R Z6684 u108 108) u118 118),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2871,Z7640,Z2871,Z2871⟩,Z3761⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z5723 u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2151,(R Z6830 u68 68),Z2151,Z2151⟩,⟨Z3085,(R Z7762 u108 108),Z3085,Z3085⟩,(R Z5061 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5067 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1294,Z5740,Z1294,Z1294⟩,⟨Z2156,(R Z6835 u68 68),Z2156,Z2156⟩,⟨Z3093,(R Z7768 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z5221 u84 84),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1529,(R Z6020 u68 68),Z1529,Z1529⟩,⟨(R u48 Z2364 48),Z6993,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z5311 u84 84),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1823,Z6410,Z1823,Z1823⟩,⟨(R u113 Z2635 113),(R Z7163 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨Z935,(R Z5549 u90 90),Z935,Z935⟩,⟨Z2022,Z6698,Z2022,Z2022⟩,⟨Z2902,Z7648,Z2902,Z2902⟩,Z3767⟩⟩,⟨⟨⟨Z35,(R Z5109 u90 90),Z35,Z35⟩,⟨Z1375,Z5777,Z1375,Z1375⟩,⟨(R Z2188 u108 108),(R Z6855 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3125 63),Z7816,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z5240 u84 84),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6088,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 Z2466 48),(R Z7020 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,(R u63 Z3271 63)⟩,⟨⟨Z689,(R Z5455 u102 102),Z689,Z689⟩,⟨Z1843,Z6520,Z1843,Z1843⟩,⟨Z2684,Z7358,Z2684,Z2684⟩,Z3614⟩,⟨⟨(R u24 Z987 24),(R Z5585 u90 90),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u48 (R u8 Z2050 8) 48),(R (R Z6729 u68 68) u118 118),(R u48 (R u8 Z2050 8) 48),(R u48 (R u8 Z2050 8) 48)⟩,⟨(R u113 Z2953 113),(R Z7692 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5145,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1412,(R Z5810 u102 102),Z1412,Z1412⟩,⟨(R u48 Z2248 48),(R (R Z6883 u68 68) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3194⟩,⟨⟨Z459,(R Z5263 u84 84),Z459,Z459⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6150 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z7102 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3326⟩,⟨⟨Z717,Z5500,Z717,Z717⟩,⟨(R Z1920 u102 102),Z6588,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2744 113),Z7449,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩,⟨⟨Z1129,Z5658,Z1129,Z1129⟩,⟨Z2108,(R Z6769 u68 68),Z2108,Z2108⟩,⟨Z3002,Z7729,Z3002,Z3002⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5177,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1496,Z5867,Z1496,Z1496⟩,⟨Z2344,Z6939,Z2344,Z2344⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5284 u84 84) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1788,Z6290,Z1788,Z1788⟩,⟨(R u113 Z2575 113),Z7131,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3418⟩,⟨⟨(R u79 Z748 79),(R Z5529 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1939,(R Z6654 u108 108),Z1939,Z1939⟩,⟨(R u127 Z2837 127),(R Z7616 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3710⟩,⟨⟨(R u24 (R u8 Z1201 8) 24),Z5709,(R u24 (R u8 Z1201 8) 24),(R u24 (R u8 Z1201 8) 24)⟩,⟨Z2140,(R Z6808 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3050 127),Z7750,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4597 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5072 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1301,Z5750,Z1301,Z1301⟩,⟨Z2169,(R Z6839 u68 68),Z2169,Z2169⟩,⟨Z3101,Z7781,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5225 u84 84) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1536,Z6040,Z1536,Z1536⟩,⟨Z2381,Z6998,Z2381,Z2381⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z622 15),(R Z5421 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1827,(R Z6430 u108 108),Z1827,Z1827⟩,⟨Z2656,(R Z7172 u118 118),Z2656,Z2656⟩,Z3566⟩,⟨⟨Z940,(R (R Z5554 u90 90) u102 102),Z940,Z940⟩,⟨Z2030,(R Z6712 u118 118),Z2030,Z2030⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7662 u108 108),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5114 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,Z5788,Z1392,Z1392⟩,⟨(R Z2210 u47 47),(R Z6866 u68 68),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3151 127),(R (R Z7825 u108 108) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z5248 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1644,(R Z6096 u118 118),Z1644,Z1644⟩,⟨(R u48 (R (R Z2479 u16 16) u47 47) 48),(R (R Z7029 u108 108) u118 118),(R u48 (R (R Z2479 u16 16) u47 47) 48),(R u48 (R (R Z2479 u16 16) u47 47) 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z695 u16 16),Z5459,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1856,Z6530,Z1856,Z1856⟩,⟨(R Z2695 u84 84),Z7374,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3619⟩,⟨⟨(R Z1048 u22 22),Z5605,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z6735 u68 68),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2961,Z7698,Z2961,Z2961⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5155,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1439 76),Z5817,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,Z3198⟩,⟨⟨(R Z481 u12 12),(R (R Z5268 u84 84) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1734,(R Z6164 u118 118),Z1734,Z1734⟩,⟨(R u113 Z2534 113),Z7118,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3352⟩,⟨⟨Z721,Z5508,Z721,Z721⟩,⟨Z1927,Z6604,Z1927,Z1927⟩,⟨Z2767,Z7465,Z2767,Z2767⟩,Z3666⟩,⟨⟨(R Z1176 u88 88),Z5665,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2115,(R Z6775 u68 68),Z2115,Z2115⟩,⟨(R Z3013 u90 90),Z7734,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4379 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5192,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1501,(R Z5954 u68 68),Z1501,Z1501⟩,⟨(R u48 Z2349 48),Z6970,(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z550 79),(R Z5291 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1799,Z6310,Z1799,Z1799⟩,⟨(R u49 Z2595 49),(R Z7135 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3456⟩,⟨⟨(R u79 Z753 79),(R (R Z5533 u90 90) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1943,(R Z6668 u118 118),Z1943,Z1943⟩,⟨(R u127 Z2847 127),(R Z7628 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩,⟨⟨Z1248,Z5715,Z1248,Z1248⟩,⟨Z2144,(R Z6818 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3061 127),(R Z7754 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5099,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1313 u18 18),(R Z5758 u102 102),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2179,(R (R Z6843 u68 68) u108 108),Z2179,Z2179⟩,⟨Z3112,Z7800,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5229 u84 84) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u86 Z1546 86),Z6062,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7011 u108 108),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z647 79),(R Z5429 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1831,(R Z6442 u118 118),Z1831,Z1831⟩,⟨Z2667,(R Z7338 u108 108),Z2667,Z2667⟩,Z3578⟩,⟨⟨Z961,(R Z5566 u90 90),Z961,Z961⟩,⟨(R u8 Z2037 8),(R Z6718 u68 68),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u49 Z2920 49),(R Z7678 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5129 u102 102),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1396,(R Z5797 u102 102),Z1396,Z1396⟩,⟨(R Z2236 u108 108),(R Z6873 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),Z7839,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5255 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1656 u88 88),Z6112,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2514 49),Z7057,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z706,Z5470,Z706,Z706⟩,⟨(R (R Z1870 u68 68) u108 108),Z6548,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2699 u84 84),Z7392,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3635⟩,⟨⟨(R u86 Z1057 86),Z5614,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2084,(R Z6741 u68 68),Z2084,Z2084⟩,⟨Z2981,(R Z7710 u118 118),Z2981,Z2981⟩,Z3866⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5160 u102 102),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1470,Z5838,Z1470,Z1470⟩,⟨(R Z2318 u47 47),Z6919,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3209⟩,⟨⟨(R u76 Z489 76),(R Z5275 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1752,Z6246,Z1752,Z1752⟩,⟨(R u49 Z2543 49),Z7122,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3372⟩,⟨⟨(R u15 Z732 15),(R Z5515 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1931,Z6616,Z1931,Z1931⟩,⟨(R Z2777 u22 22),(R Z7586 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3684⟩,⟨⟨(R u24 Z1187 24),(R Z5674 u102 102),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2131,(R Z6780 u68 68),Z2131,Z2131⟩,⟨(R Z3017 u90 90),Z7740,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4411 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5212 u84 84),Z247,Z247⟩,⟨Z1507,(R Z5978 u68 68),Z1507,Z1507⟩,⟨Z2355,Z6978,Z2355,Z2355⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z557 79),(R Z5297 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1814,(R Z6330 u108 108),Z1814,Z1814⟩,⟨(R u49 Z2610 49),Z7144,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩,⟨⟨(R u79 Z787 79),(R Z5537 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1989,(R Z6678 u108 108),Z1989,Z1989⟩,⟨Z2859,Z7633,Z2859,Z2859⟩,Z3758⟩,⟨⟨Z1274,(R Z5719 u102 102),Z1274,Z1274⟩,⟨Z2148,(R Z6826 u68 68),Z2148,Z2148⟩,⟨Z3071,(R Z7759 u108 108),Z3071,Z3071⟩,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5104 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1366,Z5768,Z1366,Z1366⟩,⟨(R Z2183 u108 108),(R Z6849 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7810 u108 108) u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z5234 u84 84) u90 90),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6072,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7015,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z660 79),Z5443,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1835,Z6494,Z1835,Z1835⟩,⟨Z2673,Z7350,Z2673,Z2673⟩,Z3595⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5575 u90 90),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u8 Z2043 8),(R Z6723 u68 68),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2943 113),(R Z7683 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5138,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1403,(R Z5805 u102 102),Z1403,Z1403⟩,⟨Z2241,(R Z6878 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R Z7847 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5259 u84 84) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6136,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2522 49),Z7071,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3322⟩,⟨⟨Z712,Z5491,Z712,Z712⟩,⟨Z1911,(R Z6564 u118 118),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z7429 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3642⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),Z5641,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2096,(R Z6747 u68 68),Z2096,Z2096⟩,⟨Z2990,(R Z7724 u108 108),Z2990,Z2990⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5170,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1490,Z5846,Z1490,Z1490⟩,⟨Z2329,Z6925,Z2329,Z2329⟩,Z3216⟩,⟨⟨(R u76 Z500 76),(R (R Z5279 u84 84) u102 102),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1763 u102 102),Z6280,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2549 49),(R Z7126 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3412⟩,⟨⟨(R u79 Z744 79),(R Z5522 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1935,(R Z6624 u118 118),Z1935,Z1935⟩,⟨(R u63 Z2814 63),Z7596,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩,⟨⟨(R u24 Z1191 24),Z5692,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2136,(R Z6786 u68 68),Z2136,Z2136⟩,⟨(R u63 Z3036 63),Z7745,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4515⟩⟩,⟨⟨⟨(R u8 Z262 8),(R Z5216 u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1516,(R (R Z6010 u68 68) u108 108),Z1516,Z1516⟩,⟨(R u48 Z2360 48),Z6985,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z5304 u84 84),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1819,Z6340,Z1819,Z1819⟩,⟨(R u113 Z2624 113),Z7157,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5542 u90 90) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2004,(R Z6686 u108 108),Z2004,Z2004⟩,⟨(R u24 Z2872 24),(R Z7641 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3762⟩,⟨⟨(R (R Z1286 u81 81) u90 90),(R Z5724 u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2152,(R Z6831 u68 68),Z2152,Z2152⟩,⟨Z3086,(R Z7764 u118 118),Z3086,Z3086⟩,(R Z5062 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5068 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1295,Z5741,Z1295,Z1295⟩,⟨Z2159,(R Z6836 u68 68),Z2159,Z2159⟩,⟨Z3094,Z7773,Z3094,Z3094⟩⟩,⟨⟨Z300,(R (R Z5222 u84 84) u90 90),Z300,Z300⟩,⟨Z1530,(R (R Z6022 u68 68) u118 118),Z1530,Z1530⟩,⟨Z2367,Z6994,Z2367,Z2367⟩,(R u127 Z3254 127)⟩,⟨⟨Z618,(R Z5312 u84 84),Z618,Z618⟩,⟨Z1824,Z6412,Z1824,Z1824⟩,⟨(R u113 Z2636 113),(R Z7166 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3557⟩,⟨⟨Z936,(R Z5550 u90 90),Z936,Z936⟩,⟨Z2027,Z6700,Z2027,Z2027⟩,⟨(R Z2906 u118 118),Z7649,(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5110 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1376,Z5781,Z1376,Z1376⟩,⟨Z2191,(R Z6860 u68 68),Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z7817 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5244 u84 84),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6090,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z7021,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z690,Z5456,Z690,Z690⟩,⟨Z1845,Z6524,Z1845,Z1845⟩,⟨Z2685,Z7359,Z2685,Z2685⟩,Z3615⟩,⟨⟨(R u24 Z989 24),(R Z5586 u90 90),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2062,(R Z6730 u68 68),Z2062,Z2062⟩,⟨(R u113 Z2955 113),Z7694,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1426 76),(R Z5814 u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2253 48),Z6890,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3195⟩,⟨⟨Z465,(R Z5265 u84 84),Z465,Z465⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6152 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z7104,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3327⟩,⟨⟨Z718,Z5502,Z718,Z718⟩,⟨(R Z1922 u102 102),Z6592,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),Z7450,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3656⟩,⟨⟨(R u24 Z1130 24),Z5660,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2110,(R Z6771 u68 68),Z2110,Z2110⟩,⟨Z3003,(R Z7730 u118 118),Z3003,Z3003⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5178,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1497,Z5868,Z1497,Z1497⟩,⟨Z2345,Z6961,Z2345,Z2345⟩,Z3226⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5285 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1789,Z6292,Z1789,Z1789⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7132 u108 108),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3420⟩,⟨⟨(R u79 Z750 79),(R Z5530 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1940,(R Z6656 u108 108),Z1940,Z1940⟩,⟨(R u127 Z2840 127),(R Z7621 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3716⟩,⟨⟨(R u24 (R u8 Z1202 8) 24),Z5710,(R u24 (R u8 Z1202 8) 24),(R u24 (R u8 Z1202 8) 24)⟩,⟨Z2141,(R Z6815 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3051 127),Z7751,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4599 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5088 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1304,Z5751,Z1304,Z1304⟩,⟨Z2170,(R Z6840 u68 68),Z2170,Z2170⟩,⟨Z3106,(R Z7788 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5226 u84 84) u90 90) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u86 Z1540 86),Z6042,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2384,(R Z6999 u118 118),Z2384,Z2384⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z634 15),(R Z5424 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1828,Z6434,Z1828,Z1828⟩,⟨Z2664,Z7304,Z2664,Z2664⟩,Z3569⟩,⟨⟨Z941,(R (R Z5556 u90 90) u102 102),Z941,Z941⟩,⟨(R u48 Z2032 48),(R Z6713 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2910 u88 88),(R Z7665 u118 118),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5117,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1393,(R Z5789 u102 102),Z1393,Z1393⟩,⟨(R Z2214 u47 47),(R (R Z6867 u68 68) u118 118),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3152 127),(R Z7828 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5249 u84 84) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1653 u88 88),Z6100,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2509 49),(R Z7032 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z697 u16 16),Z5461,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1865 u108 108),Z6532,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2696 u84 84),Z7380,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3620⟩,⟨⟨(R u86 Z1051 86),Z5606,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z6737 u68 68),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨Z2965,(R Z7700 u108 108),Z2965,Z2965⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5823,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2300,(R Z6899 u118 118),Z2300,Z2300⟩,Z3200⟩,⟨⟨(R Z483 u12 12),(R Z5270 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1735,Z6166,Z1735,Z1735⟩,⟨(R u113 (R Z2540 u81 81) 113),Z7119,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3355⟩,⟨⟨Z722,(R Z5509 u90 90),Z722,Z722⟩,⟨Z1928,Z6608,Z1928,Z1928⟩,⟨Z2774,Z7578,Z2774,Z2774⟩,Z3668⟩,⟨⟨(R Z1177 u88 88),Z5669,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2116,(R Z6776 u68 68),Z2116,Z2116⟩,⟨(R Z3014 u90 90),(R Z7736 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R Z4397 u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5208 u84 84) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1503,(R Z5956 u68 68),Z1503,Z1503⟩,⟨(R u48 Z2350 48),Z6972,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z551 79),(R Z5292 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1800,Z6312,Z1800,Z1800⟩,⟨(R u49 Z2596 49),Z7136,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3458⟩,⟨⟨(R u79 Z755 79),(R Z5534 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1944,Z6672,Z1944,Z1944⟩,⟨(R u127 Z2850 127),Z7629,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩,⟨⟨Z1259,Z5716,Z1259,Z1259⟩,⟨Z2145,(R Z6819 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3062 127),Z7755,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1314 u18 18),(R Z5759 u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2180,(R Z6845 u68 68),Z2180,Z2180⟩,⟨Z3115,(R Z7801 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5230 u84 84) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1549 u90 90),Z6064,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2397 u112 112),Z7012,(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z648 79),(R Z5430 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1832,(R Z6444 u118 118),Z1832,Z1832⟩,⟨Z2668,Z7340,Z2668,Z2668⟩,Z3579⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5569 u90 90),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u48 Z2038 48),(R Z6719 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2921 49),(R Z7679 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5135,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1398,(R Z5800 u102 102),Z1398,Z1398⟩,⟨(R Z2237 u108 108),(R (R Z6875 u68 68) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7844 u108 108) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5256 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1657 u88 88),Z6120,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2515 49),Z7065,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3317⟩,⟨⟨Z707,Z5471,Z707,Z707⟩,⟨Z1873,(R Z6552 u108 108),Z1873,Z1873⟩,⟨Z2700,(R Z7395 u118 118),Z2700,Z2700⟩,Z3637⟩,⟨⟨(R u86 Z1058 86),Z5615,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2086,(R Z6742 u68 68),Z2086,Z2086⟩,⟨Z2984,(R Z7713 u108 108),Z2984,Z2984⟩,Z3868⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5163 u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1471,Z5840,Z1471,Z1471⟩,⟨(R Z2319 u47 47),Z6921,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3210⟩,⟨⟨Z492,(R Z5276 u84 84),Z492,Z492⟩,⟨(R Z1759 u102 102),Z6256,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2544 49),(R Z7123 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3375⟩,⟨⟨(R (R (R u15 Z741 15) u16 16) u47 47),(R Z5519 u90 90),(R (R (R u15 Z741 15) u16 16) u47 47),(R (R (R u15 Z741 15) u16 16) u47 47)⟩,⟨Z1932,Z6618,Z1932,Z1932⟩,⟨(R Z2778 u22 22),Z7587,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3686⟩,⟨⟨(R u24 (R u8 Z1188 8) 24),(R Z5677 u102 102),(R u24 (R u8 Z1188 8) 24),(R u24 (R u8 Z1188 8) 24)⟩,⟨Z2133,(R Z6782 u68 68),Z2133,Z2133⟩,⟨Z3018,Z7741,Z3018,Z3018⟩,(R Z4415 u90 90)⟩⟩,⟨⟨⟨(R u8 Z249 8),(R (R Z5213 u84 84) u102 102),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1510,(R Z5990 u68 68),Z1510,Z1510⟩,⟨Z2356,(R Z6980 u118 118),Z2356,Z2356⟩,(R u63 Z3238 63)⟩,⟨⟨(R u76 Z594 76),(R Z5300 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1815,(R Z6332 u108 108),Z1815,Z1815⟩,⟨(R u113 Z2621 113),Z7149,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3500⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5539 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1990,(R Z6680 u108 108),Z1990,Z1990⟩,⟨Z2860,Z7635,Z2860,Z2860⟩,Z3759⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R Z5720 u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2149,(R (R Z6827 u68 68) u118 118),Z2149,Z2149⟩,⟨Z3082,(R Z7760 u108 108),Z3082,Z3082⟩,(R (R Z5059 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5105 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1369,Z5769,Z1369,Z1369⟩,⟨(R Z2184 u108 108),(R (R Z6851 u68 68) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3122 u108 108),Z7812,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5236 u84 84),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6080,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7017 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨Z669,Z5451,Z669,Z669⟩,⟨Z1836,Z6504,Z1836,Z1836⟩,⟨Z2678,Z7353,Z2678,Z2678⟩,Z3596⟩,⟨⟨(R u24 Z976 24),(R Z5576 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u48 Z2044 48),(R Z6724 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2946 113),Z7688,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩,⟨⟨⟨Z88,(R Z5139 u102 102),Z88,Z88⟩,⟨Z1405,(R Z5806 u102 102),Z1405,Z1405⟩,⟨(R u48 Z2243 48),(R (R Z6879 u68 68) u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3175⟩,⟨⟨(R u65 Z449 65),(R Z5260 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6140,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z7081,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3323⟩,⟨⟨Z713,Z5493,Z713,Z713⟩,⟨Z1913,Z6568,Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z7441,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩,⟨⟨(R u86 Z1110 86),Z5653,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2104,(R Z6764 u68 68),Z2104,Z2104⟩,⟨Z2992,(R Z7726 u108 108),Z2992,Z2992⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5173,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1491,Z5851,Z1491,Z1491⟩,⟨Z2330,Z6929,Z2330,Z2330⟩,Z3219⟩,⟨⟨(R Z510 u90 90),(R (R Z5280 u84 84) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1765,Z6282,Z1765,Z1765⟩,⟨(R u113 Z2569 113),Z7127,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3413⟩,⟨⟨(R u79 Z745 79),(R (R Z5523 u90 90) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1936,Z6628,Z1936,Z1936⟩,⟨(R u63 Z2824 63),(R Z7603 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3703⟩,⟨⟨(R u24 (R u8 Z1192 8) 24),Z5700,(R u24 (R u8 Z1192 8) 24),(R u24 (R u8 Z1192 8) 24)⟩,⟨Z2137,(R Z6790 u68 68),Z2137,Z2137⟩,⟨(R u63 Z3037 63),(R Z7746 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4577⟩⟩,⟨⟨⟨(R Z272 u22 22),(R Z5217 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1519,(R (R Z6012 u68 68) u108 108),Z1519,Z1519⟩,⟨(R u48 Z2361 48),(R Z6987 u108 108),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5305 u84 84),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1820,(R Z6342 u118 118),Z1820,Z1820⟩,⟨(R u113 Z2632 113),(R Z7158 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3521⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R Z5544 u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨Z2007,(R Z6688 u108 108),Z2007,Z2007⟩,⟨(R u24 Z2875 24),Z7642,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3763⟩,⟨⟨(R Z1287 u81 81),Z5729,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2153,(R Z6832 u68 68),Z2153,Z2153⟩,⟨Z3087,Z7765,Z3087,Z3087⟩,(R Z5063 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5070 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1298,Z5744,Z1298,Z1298⟩,⟨Z2167,(R (R Z6837 u68 68) u118 118),Z2167,Z2167⟩,⟨Z3096,(R Z7777 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R (R Z5223 u84 84) u90 90),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u86 Z1534 86),(R (R Z6024 u68 68) u118 118),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2368,(R Z6996 u108 108),Z2368,Z2368⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z620 15),(R Z5419 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1825,Z6420,Z1825,Z1825⟩,⟨Z2647,Z7169,Z2647,Z2647⟩,Z3560⟩,⟨⟨Z937,(R (R Z5552 u90 90) u102 102),Z937,Z937⟩,⟨Z2028,(R Z6704 u118 118),Z2028,Z2028⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7650 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5112 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1388,Z5786,Z1388,Z1388⟩,⟨Z2197,(R (R Z6861 u68 68) u118 118),Z2197,Z2197⟩,⟨(R u63 Z3128 63),(R Z7823 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5245 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨(R u48 (R (R Z2477 u16 16) u47 47) 48),(R Z7027 u108 108),(R u48 (R (R Z2477 u16 16) u47 47) 48),(R u48 (R (R Z2477 u16 16) u47 47) 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R Z693 u16 16),Z5457,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1847,(R Z6526 u118 118),Z1847,Z1847⟩,⟨Z2687,Z7367,Z2687,Z2687⟩,Z3616⟩,⟨⟨Z1023,Z5598,Z1023,Z1023⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z6732 u68 68),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u113 Z2956 113),(R Z7695 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5147,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1427,(R Z5815 u102 102),Z1427,Z1427⟩,⟨(R u48 Z2254 48),Z6891,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3196⟩,⟨⟨Z476,(R Z5266 u84 84),Z476,Z476⟩,⟨Z1712,Z6156,Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z7106,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3341⟩,⟨⟨Z719,Z5506,Z719,Z719⟩,⟨Z1923,(R Z6596 u118 118),Z1923,Z1923⟩,⟨(R Z2750 u118 118),Z7454,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3661⟩,⟨⟨Z1168,Z5662,Z1168,Z1168⟩,⟨Z2112,(R Z6773 u68 68),Z2112,Z2112⟩,⟨Z3005,Z7731,Z3005,Z3005⟩,(R Z4209 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5186,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1499,Z5914,Z1499,Z1499⟩,⟨Z2347,Z6964,Z2347,Z2347⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5289 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1796,Z6298,Z1796,Z1796⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7133,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3451⟩,⟨⟨(R u79 Z751 79),(R Z5531 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1941,Z6660,Z1941,Z1941⟩,⟨(R u127 Z2841 127),Z7622,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3719⟩,⟨⟨Z1235,Z5711,Z1235,Z1235⟩,⟨Z2142,(R (R Z6816 u68 68) u118 118),Z2142,Z2142⟩,⟨(R u127 Z3056 127),(R Z7752 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4611 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5091,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1307,Z5752,Z1307,Z1307⟩,⟨Z2171,(R Z6841 u68 68),Z2171,Z2171⟩,⟨Z3108,(R (R Z7789 u108 108) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5227 u84 84) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u86 Z1541 86),Z6044,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2393,Z7000,Z2393,Z2393⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z645 79),(R Z5425 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1829,Z6438,Z1829,Z1829⟩,⟨Z2665,Z7329,Z2665,Z2665⟩,Z3572⟩,⟨⟨Z943,(R (R Z5558 u90 90) u102 102),Z943,Z943⟩,⟨(R u8 Z2034 8),(R Z6715 u68 68),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z7668 u108 108),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5127,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1394,(R Z5790 u102 102),Z1394,Z1394⟩,⟨Z2229,(R Z6868 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R Z7833 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5250 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1654 u88 88),Z6106,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2510 49),(R Z7034 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z702,Z5462,Z702,Z702⟩,⟨(R (R Z1866 u68 68) u108 108),Z6536,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z2697 u84 84),(R Z7389 u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3632⟩,⟨⟨(R u86 Z1052 86),(R Z5608 u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z6738 u68 68),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨Z2977,Z7702,Z2977,Z2977⟩,Z3863⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z5158 u102 102),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1447,Z5826,Z1447,Z1447⟩,⟨Z2303,Z6900,Z2303,Z2303⟩,Z3201⟩,⟨⟨Z484,(R Z5271 u84 84),Z484,Z484⟩,⟨Z1736,Z6168,Z1736,Z1736⟩,⟨Z2541,Z7120,Z2541,Z2541⟩,Z3357⟩,⟨⟨Z723,(R Z5510 u90 90),Z723,Z723⟩,⟨Z1929,(R Z6610 u108 108),Z1929,Z1929⟩,⟨(R Z2775 u22 22),(R Z7583 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3680⟩,⟨⟨(R Z1179 u88 88),Z5670,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2125,(R (R Z6777 u68 68) u118 118),Z2125,Z2125⟩,⟨(R Z3015 u90 90),Z7738,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R Z4399 u90 90)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5210 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1504,(R Z5960 u68 68),Z1504,Z1504⟩,⟨(R u48 Z2351 48),Z6974,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z555 79),(R Z5295 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1812,Z6320,Z1812,Z1812⟩,⟨(R u49 Z2597 49),Z7138,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3460⟩,⟨⟨(R u79 Z757 79),(R Z5535 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,(R Z6674 u108 108),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z7631,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩,⟨⟨Z1260,(R Z5717 u102 102),Z1260,Z1260⟩,⟨Z2146,(R (R Z6824 u68 68) u108 108),Z2146,Z2146⟩,⟨(R u127 Z3063 127),Z7756,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5102 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,(R Z5760 u102 102),Z1341,Z1341⟩,⟨Z2181,(R (R Z6846 u68 68) u118 118),Z2181,Z2181⟩,⟨(R Z3118 u108 108),Z7805,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z5232 u84 84) u90 90),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6068,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2398 u102 102) u112 112),Z7013,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z656 79),Z5432,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1833,Z6448,Z1833,Z1833⟩,⟨Z2670,Z7344,Z2670,Z2670⟩,Z3589⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5570 u90 90),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u48 (R u8 Z2039 8) 48),(R Z6720 u68 68),(R u48 (R u8 Z2039 8) 48),(R u48 (R u8 Z2039 8) 48)⟩,⟨(R u49 Z2932 49),(R (R Z7680 u108 108) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3814⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5136,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1399,(R Z5801 u102 102),Z1399,Z1399⟩,⟨(R Z2238 u108 108),(R (R (R Z6876 u68 68) u108 108) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7845 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5257 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6128,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z7066 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3318⟩,⟨⟨Z708,(R Z5474 u102 102),Z708,Z708⟩,⟨Z1885,Z6556,Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z7396,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩,⟨⟨(R Z1075 u81 81),(R Z5622 u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2089,(R Z6745 u68 68),Z2089,Z2089⟩,⟨Z2986,Z7715,Z2986,Z2986⟩,Z3874⟩⟩,⟨⟨⟨Z194,(R Z5164 u102 102),Z194,Z194⟩,⟨Z1479,Z5841,Z1479,Z1479⟩,⟨Z2326,Z6922,Z2326,Z2326⟩,Z3213⟩,⟨⟨(R u76 Z496 76),(R (R Z5277 u84 84) u102 102),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1760 u102 102),Z6264,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2546 49),Z7124,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3380⟩,⟨⟨(R u79 Z742 79),(R Z5520 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,Z6620,Z1933,Z1933⟩,⟨(R Z2779 u22 22),Z7594,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3697⟩,⟨⟨(R u24 Z1189 24),(R Z5678 u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2134,(R Z6783 u68 68),Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R Z7743 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4416 u90 90)⟩⟩,⟨⟨⟨Z256,(R Z5214 u84 84),Z256,Z256⟩,⟨Z1512,(R Z5992 u68 68),Z1512,Z1512⟩,⟨Z2358,Z6982,Z2358,Z2358⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u76 Z603 76),(R Z5301 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1817,Z6336,Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R Z7150 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5540 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2001 u47 47),(R (R Z6682 u108 108) u118 118),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2870,(R Z7638 u108 108),Z2870,Z2870⟩,Z3760⟩,⟨⟨(R (R Z1283 u81 81) u90 90),(R Z5722 u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2150,(R Z6829 u68 68),Z2150,Z2150⟩,⟨Z3083,(R (R Z7761 u108 108) u118 118),Z3083,Z3083⟩,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5106 u90 90) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1370,Z5772,Z1370,Z1370⟩,⟨(R Z2186 u108 108),(R Z6853 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3123 u108 108),(R Z7813 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u8 Z366 8),(R Z5237 u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6082 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7018,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨Z671,Z5452,Z671,Z671⟩,⟨Z1837,(R Z6514 u108 108),Z1837,Z1837⟩,⟨Z2679,Z7354,Z2679,Z2679⟩,Z3601⟩,⟨⟨(R u24 Z977 24),(R Z5580 u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u48 (R u8 Z2045 8) 48),(R (R Z6726 u68 68) u108 108),(R u48 (R u8 Z2045 8) 48),(R u48 (R u8 Z2045 8) 48)⟩,⟨(R u113 Z2947 113),Z7689,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5141,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,(R Z5808 u102 102),Z1407,Z1407⟩,⟨Z2245,(R (R Z6881 u68 68) u118 118),Z2245,Z2245⟩,Z3177⟩,⟨⟨(R u65 Z450 65),(R Z5261 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6144,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z7097,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3324⟩,⟨⟨Z715,Z5496,Z715,Z715⟩,⟨(R Z1918 u102 102),Z6572,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),Z7444,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),(R Z5654 u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2105,(R Z6767 u68 68),Z2105,Z2105⟩,⟨Z2994,Z7727,Z2994,Z2994⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5175,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1494,Z5852,Z1494,Z1494⟩,⟨Z2338,(R Z6930 u118 118),Z2338,Z2338⟩,Z3222⟩,⟨⟨(R u15 Z525 15),(R (R Z5282 u84 84) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1770,Z6284,Z1770,Z1770⟩,⟨(R u113 Z2570 113),Z7128,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3415⟩,⟨⟨(R u79 Z746 79),(R Z5525 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1937,(R Z6636 u108 108),Z1937,Z1937⟩,⟨(R u63 Z2826 63),Z7609,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3706⟩,⟨⟨(R u24 (R u8 Z1199 8) 24),Z5706,(R u24 (R u8 Z1199 8) 24),(R u24 (R u8 Z1199 8) 24)⟩,⟨Z2138,(R (R Z6791 u68 68) u118 118),Z2138,Z2138⟩,⟨(R u127 Z3045 127),Z7747,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4579⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z5219 u84 84),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1526 u22 22),(R Z6016 u68 68),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u48 Z2362 48),Z6989,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5306 u84 84),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1821,(R Z6344 u118 118),Z1821,Z1821⟩,⟨(R u113 Z2633 113),Z7159,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3524⟩,⟨⟨Z917,(R Z5545 u90 90),Z917,Z917⟩,⟨Z2009,Z6692,Z2009,Z2009⟩,⟨(R u24 Z2878 24),Z7644,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3764⟩,⟨⟨Z1291,Z5735,Z1291,Z1291⟩,⟨Z2154,(R Z6833 u68 68),Z2154,Z2154⟩,⟨Z3091,(R Z7766 u118 118),Z3091,Z3091⟩,(R (R Z5064 u84 84) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23192 ok23192)
