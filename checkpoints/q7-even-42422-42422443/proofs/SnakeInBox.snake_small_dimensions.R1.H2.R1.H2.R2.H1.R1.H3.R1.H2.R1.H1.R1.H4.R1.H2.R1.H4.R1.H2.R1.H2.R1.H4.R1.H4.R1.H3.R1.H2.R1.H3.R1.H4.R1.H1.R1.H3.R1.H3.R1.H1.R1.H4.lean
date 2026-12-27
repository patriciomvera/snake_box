import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s18592 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981863890047156240) (lf 90117) (lf 90117)) (node (lf 1466419) (lf 122610311200804) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 1098997066267262996) (lf 778319) (lf 778319)) (lf 3473729)) (node (node (lf 42333143932939) (lf 5100798006) (lf 42333143932939) (lf 42333143932939)) (node (lf 581699) (lf 990907373118521426) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 909835981346619430) (lf 15772246187) (lf 15772246187)) (lf 3211631)) (node (node (lf 85771907383428) (lf 117654187327564) (lf 85771907383428) (lf 85771907383428)) (node (lf 6241755205) (lf 103361072824328) (lf 6241755205) (lf 6241755205)) (node (lf 2056315) (lf 1098997069488488516) (lf 2056315) (lf 2056315)) (lf 107212853379100)) (node (node (lf 221207) (lf 860285394758287372) (lf 221207) (lf 221207)) (node (lf 135804250415255) (lf 972885281047347212) (lf 135804250415255) (lf 135804250415255)) (lf 3260675) (lf 113262784528460))) (node (node (node (lf 1335435) (lf 6443073560) (lf 1335435) (lf 1335435)) (node (lf 30239992635415) (lf 134155384815654) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925349) (lf 118758664650788) (lf 1925349) (lf 1925349)) (lf 3162443)) (node (node (lf 3154255887) (lf 109957605818432) (lf 3154255887) (lf 3154255887)) (node (lf 1026930679425286276) (lf 76968229961736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194319) (lf 990910676686569514) (lf 16175194319) (lf 16175194319)) (lf 3187075)) (node (node (lf 6107144219) (lf 131948912312404) (lf 6107144219) (lf 6107144219)) (node (lf 13893181585) (lf 1098999263142838280) (lf 13893181585) (lf 13893181585)) (node (lf 8658067573) (lf 1098997070428012626) (lf 8658067573) (lf 8658067573)) (lf 95668451147822)) (node (node (lf 4362346525) (lf 105013292859412) (lf 4362346525) (lf 4362346525)) (node (lf 67626206978123) (lf 1098997065730392076) (lf 67626206978123) (lf 67626206978123)) (lf 3490065) (lf 113262784872526))) (node (node (node (lf 10000375941) (lf 85768350040092) (lf 10000375941) (lf 10000375941)) (node (lf 9224227824150620029082) (lf 1004413780731969604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 891820483057057828) (lf 7047258149) (lf 7047258149)) (lf 3342675)) (node (node (lf 1224996691971784716) (lf 6443139136) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8486430125394151096454) (lf 891794094777597960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679219) (lf 118759202029618) (lf 7852679219) (lf 7852679219)) (lf 878304191582781456)) (node (node (lf 33537050976269) (lf 105012755791880) (lf 33537050976269) (lf 33537050976269)) (node (lf 102158438020456222074355730) (lf 882782497342259212) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 1056879) (lf 102265520652346)) (node (node (lf 1466531) (lf 945837291984273428) (lf 1466531) (lf 1466531)) (node (lf 53332555817045) (lf 882786895388786708) (lf 53332555817045) (lf 53332555817045)) (lf 3522847) (lf 131954482544752))) (node (node (node (lf 40133852274697) (lf 95662612414510) (lf 40133852274697) (lf 40133852274697)) (node (lf 16980091037) (lf 118760544133190) (lf 16980091037) (lf 16980091037)) (node (lf 66527500755017) (lf 990907372917112868) (lf 66527500755017) (lf 66527500755017)) (lf 3375457)) (node (node (lf 10403094675) (lf 8043708267617806041160) (lf 10403094675) (lf 10403094675)) (node (lf 58829979639883) (lf 846770192460890120) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554908754148) (lf 1098981670956892220) (lf 138554908754148) (lf 138554908754148)) (lf 13086752792)) (node (node (lf 121506840682637) (lf 115455096930312) (lf 121506840682637) (lf 121506840682637)) (node (lf 64327135043605) (lf 972870987395973132) (lf 64327135043605) (lf 64327135043605)) (lf 9445859000902036996286) (lf 10939433024)) (node (node (lf 4093943821) (lf 122608163455012) (lf 4093943821) (lf 4093943821)) (node (lf 68725718556749) (lf 7305793440084505690132) (lf 68725718556749) (lf 68725718556749)) (lf 3195187) (lf 900799095143661584)))) (node (node (node (node (lf 286739) (lf 1134986279256850448) (lf 286739) (lf 286739)) (node (lf 1089973376418857106) (lf 134148203995172) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1585337444088922204) (lf 93461307244580) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3178821)) (node (node (lf 5167620109) (lf 927843783054721082) (lf 5167620109) (lf 5167620109)) (node (lf 1630403) (lf 1098993770618060882) (lf 1630403) (lf 1630403)) (node (lf 925773) (lf 990902974870536230) (lf 925773) (lf 925773)) (lf 3482023)) (node (node (lf 5838675991) (lf 8053850188) (lf 5838675991) (lf 5838675991)) (node (lf 1695823) (lf 118760409694216) (lf 1695823) (lf 1695823)) (node (lf 8255266875) (lf 945864780378947654) (lf 8255266875) (lf 8255266875)) (lf 1134996726765027356)) (node (node (lf 1319067) (lf 882810539720867852) (lf 1319067) (lf 1319067)) (node (lf 135804116066455) (lf 972886380558991372) (lf 135804116066455) (lf 135804116066455)) (lf 3326211) (lf 10939531340))) (node (node (node (lf 7158066364012550996100) (lf 8855274910680699322396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1531963) (lf 118760074985514) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 891810587452260388) (lf 1925351) (lf 1925351)) (lf 3293515)) (node (node (lf 3154239495) (lf 113254932774976) (lf 3154239495) (lf 3154239495)) (node (lf 47834058006599) (lf 846753699786227720) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911055) (lf 882803390479368242) (lf 16040911055) (lf 16040911055)) (lf 3506557)) (node (node (lf 10537361547) (lf 119854821277786) (lf 10537361547) (lf 10537361547)) (node (lf 13826064528) (lf 6272559594774731063308) (lf 13826064528) (lf 13826064528)) (node (lf 139105067245789) (lf 120960775422044) (lf 139105067245789) (lf 139105067245789)) (lf 1135002774548742190)) (node (node (lf 6509830169) (lf 860280997248581652) (lf 6509830169) (lf 6509830169)) (node (lf 104576584825608357357961242) (lf 81366410887188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326229) (lf 13087014996))) (node (node (node (lf 1006706695) (lf 927827291588378652) (lf 1006706695) (lf 1006706695)) (node (lf 4362575931) (lf 118760409915460) (lf 4362575931) (lf 4362575931)) (node (lf 7852564549) (lf 990899676335603748) (lf 7852564549) (lf 7852564549)) (lf 3473751)) (node (node (lf 10805715085) (lf 1080983764853276736) (lf 10805715085) (lf 10805715085)) (node (lf 57729259987013) (lf 1098959680723648520) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662547) (lf 7453367414664683094076) (lf 16443662547) (lf 16443662547)) (lf 107212048007184)) (node (node (lf 85837127663781805736280084) (lf 122605478772744) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1089988771729391762) (lf 118756651335692) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 974943) (lf 107214866579514)) (node (node (lf 1400875) (lf 990896931314827284) (lf 1400875) (lf 1400875)) (node (lf 51133398294605) (lf 1098959680723795988) (lf 51133398294605) (lf 51133398294605)) (lf 3309861) (lf 1080943082922508304))) (node (node (node (lf 2885804043) (lf 1080959575597252654) (lf 2885804043) (lf 2885804043)) (node (lf 516155) (lf 108858631249990) (lf 516155) (lf 516155)) (node (lf 13282196226605860044872) (lf 134154915053604) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3490145)) (node (node (lf 14161207443) (lf 981894676372734024) (lf 14161207443) (lf 14161207443)) (node (lf 99740291179273090748661770) (lf 882803388063301640) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 9002902928456405270596) (lf 8121147479) (lf 8121147479)) (lf 119859854393368)) (node (node (lf 121508719730837) (lf 120952655151112) (lf 121508719730837) (lf 121508719730837)) (node (lf 12544308438262509764628) (lf 7748434228663000907788) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8658034801) (lf 13087014976)) (node (node (lf 1433647) (lf 108858027065380) (lf 1433647) (lf 1433647)) (node (lf 105181121531399715726983244) (lf 8117450179329202356244) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3408183) (lf 981863889644290064)))) (node (node (node (node (lf 1204357) (lf 102258876825624) (lf 1204357) (lf 1204357)) (node (lf 12685041813) (lf 122608163455014) (lf 12685041813) (lf 12685041813)) (node (lf 1585337444088922144) (lf 108856349081636) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293509)) (node (node (lf 702640716170477700) (lf 1135009369000771642) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 46734412161093) (lf 14496366687) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584211051) (lf 7231970447087142141994) (lf 7584211051) (lf 7584211051)) (lf 3309941)) (node (node (lf 14429642887) (lf 113256140800078) (lf 14429642887) (lf 14429642887)) (node (lf 12322920488879339913230) (lf 1098987168514752520) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980599003) (lf 8117513259410799607882) (lf 16980599003) (lf 16980599003)) (lf 878304193596047406)) (node (node (lf 1269911) (lf 945860934504169484) (lf 1269911) (lf 1269911)) (node (lf 14564376776) (lf 8117477196528920117260) (lf 14564376776) (lf 14564376776)) (lf 3227913) (lf 13087211596))) (node (node (node (lf 2483101701) (lf 85767544635420) (lf 2483101701) (lf 2483101701)) (node (lf 94905178124558541550600218) (lf 1098971775352168490) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 97863514603556) (lf 1925315) (lf 1925315)) (lf 3457359)) (node (node (lf 11745222795) (lf 131948912148544) (lf 11745222795) (lf 11745222795)) (node (lf 98531217785703672605851654) (lf 945832893064773640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 8117459203021131530290) (lf 1974385) (lf 1974385)) (lf 3506559)) (node (node (lf 14698111123) (lf 138546787582048) (lf 14698111123) (lf 14698111123)) (node (lf 1728595) (lf 7748299120674179547148) (lf 1728595) (lf 1728595)) (lf 139104664395965) (lf 13086752822)) (node (node (lf 10805813393) (lf 882810540257738772) (lf 10805813393) (lf 10805813393)) (node (lf 138003407855819) (lf 891794094777729044) (lf 138003407855819) (lf 138003407855819)) (lf 3375389) (lf 138551552344148))) (node (node (node (lf 4764917767) (lf 981870487116922908) (lf 4764917767) (lf 4764917767)) (node (lf 68723570860061) (lf 107764958167108) (lf 68723570860061) (lf 68723570860061)) (node (lf 16376438980) (lf 990900775847247908) (lf 16376438980) (lf 16376438980)) (lf 3473755)) (node (node (lf 1204243) (lf 138546787385408) (lf 1204243) (lf 1204243)) (node (lf 13490512069) (lf 107756703219720) (lf 13490512069) (lf 13490512069)) (node (lf 16309182643) (lf 7748524327043827548220) (lf 16309182643) (lf 16309182643)) (lf 107212048171024)) (node (node (lf 86322065875085) (lf 14965587976) (lf 86322065875085) (lf 86322065875085)) (node (lf 64327672045651) (lf 846753699786440716) (lf 64327672045651) (lf 64327672045651)) (lf 2105591) (lf 107214866743354)) (node (node (lf 1053944579064422562) (lf 1098983322371915796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133398229021) (lf 7305712375291212873748) (lf 51133398229021) (lf 51133398229021)) (lf 3260711) (lf 9297861653864642740240))) (node (node (node (lf 11476770955) (lf 95663954690094) (lf 11476770955) (lf 11476770955)) (node (lf 1564847) (lf 118760812568650) (lf 1564847) (lf 1564847)) (node (lf 876619) (lf 846770192460890150) (lf 876619) (lf 876619)) (lf 3195235)) (node (node (lf 7748434236364146507923) (lf 981897974504865868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1053962173196812426) (lf 118759201587208) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781975) (lf 909834883848290372) (lf 16577781975) (lf 16577781975)) (lf 107212853133340)) (node (node (lf 8117414157133615939732) (lf 860268902083624972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12618104422856248672326) (lf 7453331359479384997900) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8657969217) (lf 109964249694280)) (node (node (lf 11142328850567594819598) (lf 115461539381284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832844956) (lf 7748542319452104507412) (lf 14832844956) (lf 14832844956)) (lf 3391803) (lf 1134986279256588304)))) (node (node (node (node (lf 1204359) (lf 6442975256) (lf 1204359) (lf 1204359)) (node (lf 2007229) (lf 122609103093798) (lf 2007229) (lf 2007229)) (node (lf 942183) (lf 846770192460890148) (lf 942183) (lf 942183)) (lf 3227975)) (node (node (lf 85771370446980) (lf 981886979791339578) (lf 85771370446980) (lf 85771370446980)) (node (lf 97926681115943859833552900) (lf 1099000919389798492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449960527) (lf 972885283060613162) (lf 7449960527) (lf 7449960527)) (lf 3424633)) (node (node (lf 1261025489527685140) (lf 113257751511118) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16040714439) (lf 1098993765584617480) (lf 16040714439) (lf 16040714439)) (node (lf 16846250171) (lf 1098997069891141706) (lf 16846250171) (lf 16846250171)) (lf 107214061273134)) (node (node (lf 1237135) (lf 990868890211549196) (lf 1237135) (lf 1237135)) (node (lf 1777864) (lf 945832894541742092) (lf 1777864) (lf 1777864)) (lf 3326221) (lf 981897981551394894))) (node (node (node (lf 4630618117) (lf 900805692481929244) (lf 4630618117) (lf 4630618117)) (node (lf 102816351084699) (lf 882808887433527356) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 118759872757796) (lf 1876069) (lf 1876069)) (lf 3195219)) (node (node (lf 1187857) (lf 113256140750912) (lf 1187857) (lf 1187857)) (node (lf 127007486189767) (lf 1098955282677071880) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974511) (lf 909824988243640370) (lf 1974511) (lf 1974511)) (lf 734172510832263184)) (node (node (lf 8043618171440365453450) (lf 12818571300) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102158438020456222141603906) (lf 9002677717688710758412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1139548161054572732) (lf 119859854393398)) (node (node (lf 319523) (lf 1004411578487455764) (lf 319523) (lf 319523)) (node (lf 9224371956933029675162) (lf 990873288056274964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359007) (lf 1135026965952036954))) (node (node (node (lf 108861718642823) (lf 1134992876326617116) (lf 108861718642823) (lf 108861718642823)) (node (lf 8389107741) (lf 1099000917779185732) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 118760812396580) (lf 6912794663) (lf 6912794663)) (lf 3244381)) (node (node (lf 5570224147) (lf 109956800544840) (lf 5570224147) (lf 5570224147)) (node (lf 118760746303684) (lf 120952453365768) (lf 118760746303684) (lf 118760746303684)) (node (lf 13724918087124272316500) (lf 945859282820808764) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1135014318145765392)) (node (node (lf 121508719730843) (lf 108858027065352) (lf 121508719730843) (lf 121508719730843)) (node (lf 64327135158293) (lf 6567806579146423091212) (lf 64327135158293) (lf 64327135158293)) (lf 2056431) (lf 109964249595968)) (node (node (lf 4093992997) (lf 105014769303588) (lf 4093992997) (lf 4093992997)) (node (lf 53332555767837) (lf 7453331363877431509012) (lf 53332555767837) (lf 53332555767837)) (lf 3408175) (lf 79171280093200))) (node (node (node (lf 11476885643) (lf 1080959575597514798) (lf 11476885643) (lf 11476885643)) (node (lf 11806492703664705601568) (lf 1098989367538212938) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 945863679390810150) (lf 16040943819) (lf 16040943819)) (lf 3211625)) (node (node (lf 10182981044251920580612) (lf 119852807913548) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 42336231399437) (lf 891816085010481160) (lf 42336231399437) (lf 42336231399437)) (node (lf 1693423836756623476) (lf 945863680867319876) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 89620667269148)) (node (node (lf 270363) (lf 76972189581324) (lf 270363) (lf 270363)) (node (lf 135804250415315) (lf 9002857861673805905932) (lf 135804250415315) (lf 135804250415315)) (lf 3162371) (lf 109964249792584)) (node (node (lf 1433745) (lf 14496292900) (lf 1433745) (lf 1433745)) (node (lf 1826911) (lf 8117513229723985657876) (lf 1826911) (lf 1826911)) (lf 3350935) (lf 79172890886160))))) (node (node (node (node (node (lf 155653) (lf 9298140877041540218896) (lf 155653) (lf 155653)) (node (lf 11289920813158002606098) (lf 12818645028) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827035) (lf 990873288862040084) (lf 1827035) (lf 1827035)) (lf 3506497)) (node (node (lf 1946296333) (lf 6443073590) (lf 1946296333) (lf 1946296333)) (node (lf 614467) (lf 1004423677276291154) (lf 614467) (lf 614467)) (node (lf 925803) (lf 945864778902454310) (lf 925803) (lf 925803)) (lf 3285391)) (node (node (lf 1237015) (lf 119853210615884) (lf 1237015) (lf 1237015)) (node (lf 51132458639373) (lf 1098981670956531720) (lf 51132458639373) (lf 51132458639373)) (node (lf 8389615707) (lf 990899677141106756) (lf 8389615707) (lf 8389615707)) (lf 89620667432988)) (node (node (lf 221199) (lf 801717705861644300) (lf 221199) (lf 221199)) (node (lf 135804116164807) (lf 8117450174931155845132) (lf 135804116164807) (lf 135804116164807)) (lf 3285391) (lf 5637767203))) (node (node (node (lf 1597579) (lf 131948912312344) (lf 1597579) (lf 1597579)) (node (lf 65424633258023) (lf 860290894329774122) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990885) (lf 93465468026916) (lf 1990885) (lf 1990885)) (lf 3195211)) (node (node (lf 5301739535) (lf 1080973869248479296) (lf 5301739535) (lf 5301739535)) (node (lf 1026930679425286276) (lf 76968364179464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194287) (lf 990885383489945642) (lf 16175194287) (lf 16175194287)) (lf 3219847)) (node (node (lf 6107127827) (lf 138546787385428) (lf 6107127827) (lf 6107127827)) (node (lf 16174932113) (lf 134148204068872) (lf 16174932113) (lf 16174932113)) (node (lf 8389566557) (lf 990907373722501202) (lf 8389566557) (lf 8389566557)) (lf 107214061436974)) (node (node (lf 6509830173) (lf 81370236092436) (lf 6509830173) (lf 6509830173)) (node (lf 51133398212635) (lf 990868890815528972) (lf 51133398212635) (lf 51133398212635)) (lf 3178773) (lf 1135020368882270286))) (node (node (node (lf 13221601413) (lf 1080949679992700956) (lf 13221601413) (lf 13221601413)) (node (lf 9224227824150619963546) (lf 945863686705791044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 958565) (lf 909834881834975268) (lf 958565) (lf 958565)) (lf 3424597)) (node (node (lf 1224996691971784712) (lf 131948912214080) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8486466154191170060422) (lf 945837291111350280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7718199347) (lf 1098997068280528946) (lf 7718199347) (lf 7718199347)) (lf 89619861864464)) (node (node (lf 51129237020685) (lf 76972189384712) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410953375891) (lf 891789696731217932) (lf 120410953375891) (lf 120410953375891)) (lf 1056863) (lf 107214866481210)) (node (node (lf 1315106069256880132) (lf 1004418175557320724) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53332555817037) (lf 891794094777745428) (lf 53332555817037) (lf 53332555817037)) (lf 3178789) (lf 702640708586242064))) (node (node (node (lf 9740205138888510980100) (lf 927837185984954414) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 138551150198940) (lf 122610043633734) (lf 138551150198940) (lf 138551150198940)) (node (lf 66528037642313) (lf 1098993765584617508) (lf 66528037642313) (lf 66528037642313)) (lf 3408225)) (node (node (lf 12013707411) (lf 981894675970031688) (lf 12013707411) (lf 12013707411)) (node (lf 50033081278475) (lf 882798990016725000) (lf 50033081278475) (lf 50033081278475)) (node (lf 2023543) (lf 7748524331441874059332) (lf 2023543) (lf 2023543)) (lf 10939367448)) (node (node (lf 121508719763613) (lf 122609640030216) (lf 121508719763613) (lf 121508719763613)) (node (lf 12544308438262509879364) (lf 765688909446594572) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8658067577) (lf 13086916672)) (node (node (lf 499749) (lf 107764957872164) (lf 499749) (lf 499749)) (node (lf 51132995575837) (lf 7453367392674450538516) (lf 51132995575837) (lf 51132995575837)) (lf 3277107) (lf 79169937997840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85766202163224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1548467) (lf 134155384815652) (lf 1548467) (lf 1548467)) (node (lf 1585320401457348640) (lf 97859890626596) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3195205)) (node (node (lf 81000833945388945089052676) (lf 102261024358458) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1663171) (lf 1099000918718709842) (lf 1663171) (lf 1663171)) (node (lf 1024077) (lf 115455700910118) (lf 1024077) (lf 1024077)) (lf 3506545)) (node (node (lf 5838659603) (lf 138546787385420) (lf 5838659603) (lf 5838659603)) (node (lf 61028197556295) (lf 990899676335603720) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255135803) (lf 118760544206918) (lf 8255135803) (lf 8255135803)) (lf 1135014318951071772)) (node (node (lf 1319063) (lf 882782499154460684) (lf 1319063) (lf 1319063)) (node (lf 9076798002144061571270) (lf 891789699013197836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3350935) (lf 13087014988))) (node (node (node (lf 1089541) (lf 837755300651417628) (lf 1089541) (lf 1089541)) (node (lf 33539064487979) (lf 990896932791222314) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 909824986230177828) (lf 1990887) (lf 1990887)) (lf 3342667)) (node (node (lf 5301723143) (lf 5637767232) (lf 5301723143) (lf 5301723143)) (node (lf 47833655336967) (lf 882782497342062600) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911023) (lf 7453376416366379712562) (lf 16040911023) (lf 16040911023)) (lf 3359103)) (node (node (lf 12550643867) (lf 1135026961187078234) (lf 12550643867) (lf 12550643867)) (node (lf 16107815056) (lf 6936642381429482881036) (lf 16107815056) (lf 16107815056)) (node (lf 139105067049149) (lf 1098999269853921372) (lf 139105067049149) (lf 139105067049149)) (lf 1135014320159031342)) (node (node (lf 4362346513) (lf 1004396185324437524) (lf 4362346513) (lf 4362346513)) (node (lf 104576584825608357357895706) (lf 801722100888141844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3424537) (lf 131954482479188))) (node (node (node (lf 2617319431) (lf 981870486714220572) (lf 2617319431) (lf 2617319431)) (node (lf 35738222026781) (lf 122610043617348) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 107759119400996) (lf 7852564517) (lf 7852564517)) (lf 3490135)) (node (node (lf 10805715085) (lf 1135026961187029056) (lf 10805715085) (lf 10805715085)) (node (lf 40136939708425) (lf 2550431752) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443662515) (lf 972885284268572732) (lf 16443662515) (lf 16443662515)) (lf 107212048072720)) (node (node (lf 85837127663781805736280076) (lf 12818087944) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1089990970752647314) (lf 76972793561100) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 909407) (lf 927848738104918074)) (node (node (lf 3959808043) (lf 990873288258060308) (lf 3959808043) (lf 3959808043)) (node (lf 68725718605909) (lf 6936741465019331723284) (lf 68725718605909) (lf 68725718605909)) (lf 3326245) (lf 702640711002193936))) (node (node (node (lf 5033287691) (lf 95665565204526) (lf 5033287691) (lf 5033287691)) (node (lf 516151) (lf 1098987168514957382) (lf 516151) (lf 516151)) (node (lf 13282196226605860028488) (lf 120953259130916) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3514795)) (node (node (lf 12013756563) (lf 1080973869248675912) (lf 12013756563) (lf 12013756563)) (node (lf 99740291233316286277107722) (lf 891810587452260360) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121147447) (lf 7748542345840383574084) (lf 8121147447) (lf 8121147447)) (lf 13087014936)) (node (node (lf 121508719730829) (lf 122610311200776) (lf 121508719730829) (lf 121508719730829)) (node (lf 1761367) (lf 972875385442549772) (lf 1761367) (lf 1761367)) (lf 8658034785) (lf 131954482479168)) (node (node (lf 61026049810471) (lf 111063492804644) (lf 61026049810471) (lf 61026049810471)) (node (lf 105181121531399715726983196) (lf 882786897804951572) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3424567) (lf 79171280175120)))) (node (node (node (node (lf 1335429) (lf 102261024309272) (lf 1335429) (lf 1335429)) (node (lf 16443220147) (lf 107758515421222) (lf 16443220147) (lf 16443220147)) (node (lf 843877) (lf 14495825956) (lf 843877) (lf 843877)) (lf 3342661)) (node (node (lf 702640716170477700) (lf 900822186498523194) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97926090784102505085681668) (lf 14967046248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584211047) (lf 972880885014036522) (lf 7584211047) (lf 7584211047)) (lf 3342709)) (node (node (lf 117657878806662) (lf 963883576398102606) (lf 117657878806662) (lf 117657878806662)) (node (lf 13893198023) (lf 118760812396552) (lf 13893198023) (lf 13893198023)) (node (lf 16980598971) (lf 9002956974950468698186) (lf 16980598971) (lf 16980598971)) (lf 95668450885678)) (node (node (lf 1269903) (lf 945832893937762316) (lf 1269903) (lf 1269903)) (node (lf 1777878) (lf 909804097522712588) (lf 1777878) (lf 1777878)) (lf 3293449) (lf 138549404860492))) (node (node (node (lf 4630585349) (lf 85768349941788) (lf 4630585349) (lf 4630585349)) (node (lf 103916399648939) (lf 882803389875388466) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 1098976173398310948) (lf 1990851) (lf 1990851)) (lf 3490127)) (node (node (lf 11745222791) (lf 8053686336) (lf 11745222791) (lf 11745222791)) (node (lf 98531217821732469624815622) (lf 118756651139080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211049) (lf 891810589734125618) (lf 7584211049) (lf 7584211049)) (lf 3539327)) (node (node (lf 12550627467) (lf 105012756471820) (lf 12550627467) (lf 12550627467)) (node (lf 50033618231379) (lf 972858892767887372) (lf 50033618231379) (lf 50033618231379)) (lf 1153060609606975708) (lf 13086851126)) (node (node (lf 10805805200) (lf 882786897200971796) (lf 10805805200) (lf 10805805200)) (node (lf 138003407855771) (lf 909808493555646484) (lf 138003407855771) (lf 138003407855771)) (lf 3391773) (lf 119859854442586))) (node (node (node (lf 4765048839) (lf 9298140883638609985564) (lf 4765048839) (lf 4765048839)) (node (lf 4362575901) (lf 107759119622212) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 108858631045156) (lf 7449944167) (lf 7449944167)) (lf 3490139)) (node (node (lf 1812111379) (lf 131949449314368) (lf 1812111379) (lf 1812111379)) (node (lf 119310502125765) (lf 108856349065224) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007157) (lf 891816087292264508) (lf 2007157) (lf 2007157)) (lf 1080971122617221136)) (node (node (lf 121506572230805) (lf 105014769303560) (lf 121506572230805) (lf 121506572230805)) (node (lf 51132995624981) (lf 882782497342275596) (lf 51132995624981) (lf 51132995624981)) (lf 2105583) (lf 1080971125435793466)) (node (node (lf 1053937981793255562) (lf 1099000914557960212) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725718605853) (lf 7453286327881157722132) (lf 68725718605853) (lf 68725718605853)) (lf 3309863) (lf 783705504295010320))) (node (node (node (lf 13624254603) (lf 1080959575597350958) (lf 13624254603) (lf 13624254603)) (node (lf 1441187619047702560) (lf 122610043666506) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 876587) (lf 882808885621522470) (lf 876587) (lf 876587)) (lf 3260771)) (node (node (lf 1220629) (lf 113256140750924) (lf 1220629) (lf 1220629)) (node (lf 8634058124478159274122) (lf 990889780730806280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 135805928259798) (lf 9002920942854914785348) (lf 135805928259798) (lf 135805928259798)) (lf 878304192388087836)) (node (node (lf 8117414157133615939724) (lf 666609717040283660) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12618104422856248672278) (lf 7748479264659274694668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8657838145) (lf 963880284506996808)) (node (node (lf 11745452175) (lf 115455096930340) (lf 11745452175) (lf 11745452175)) (node (lf 138553297944732) (lf 8117477200926966628372) (lf 138553297944732) (lf 138553297944732)) (lf 3440955) (lf 900799096754339856)))) (node (node (node (node (lf 1335431) (lf 131948912050200) (lf 1335431) (lf 1335431)) (node (lf 2007189) (lf 122609640030246) (lf 2007189) (lf 2007189)) (node (lf 942187) (lf 882798990016725028) (lf 942187) (lf 942187)) (lf 3260743)) (node (node (lf 85771571798148) (lf 1080966172667281466) (lf 85771571798148) (lf 85771571798148)) (node (lf 125907571875973) (lf 134153237332072) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449731119) (lf 8117450191423830261802) (lf 7449731119) (lf 7449731119)) (lf 3449251)) (node (node (lf 1261025489527685128) (lf 117654187327572) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 13893165199) (lf 120960775323656) (lf 13893165199) (lf 13893165199)) (node (lf 16846119099) (lf 990902975675990090) (lf 16846119099) (lf 16846119099)) (lf 927848737299611694)) (node (node (lf 8191210140627507527822) (lf 76972794044428) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1794139) (lf 9002956940865608237068) (lf 1794139) (lf 1794139)) (lf 3375377) (lf 113256140750915))) (node (node (node (lf 2483200005) (lf 900805693824106524) (lf 2483200005) (lf 2483200005)) (node (lf 138001260109995) (lf 891820484734795844) (lf 138001260109995) (lf 138001260109995)) (node (lf 860261) (lf 990895278289027108) (lf 860261) (lf 860261)) (lf 3227987)) (node (node (lf 9346855575561) (lf 1080977167783411776) (lf 9346855575561) (lf 9346855575561)) (node (lf 127008023060679) (lf 81366276538376) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105585) (lf 972892980178993202) (lf 2105585) (lf 2105585)) (lf 878287698908119056)) (node (node (lf 1286173) (lf 122609103093823) (lf 1286173) (lf 1286173)) (node (lf 102157552558725185994768402) (lf 76968364376076) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1153060609204125884) (lf 13087014966)) (node (node (lf 352291) (lf 909808494965243924) (lf 352291) (lf 352291)) (node (lf 9224371956933029609626) (lf 81370840072212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408159) (lf 131954482479200))) (node (node (node (lf 13745036271623) (lf 1080949680529866780) (lf 13745036271623) (lf 13745036271623)) (node (lf 12685107357) (lf 909835982755938374) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 990902974870536228) (lf 16040911047) (lf 16040911047)) (lf 3277149)) (node (node (lf 5570256915) (lf 981894675969966152) (lf 5570256915) (lf 5570256915)) (node (lf 1663051) (lf 6979616776) (lf 1663051) (lf 1663051)) (node (lf 13724936101522781798484) (lf 990910677894529084) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107212852920344)) (node (node (lf 88521223348365) (lf 111057050353672) (lf 88521223348365) (lf 88521223348365)) (node (lf 64327672045637) (lf 6936741460621285212172) (lf 64327672045637) (lf 64327672045637)) (lf 2056415) (lf 10939367488)) (node (node (lf 352293) (lf 122606955348004) (lf 352293) (lf 352293)) (node (lf 68725987057741) (lf 972880883537641492) (lf 68725987057741) (lf 68725987057741)) (lf 3457327) (lf 837748699823554576))) (node (node (node (lf 13624500363) (lf 95665565466670) (lf 13624500363) (lf 13624500363)) (node (lf 1441222253865320480) (lf 1099000918181838922) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040943787) (lf 118760409694246) (lf 16040943787) (lf 16040943787)) (lf 3309929)) (node (node (lf 10182981046450943836164) (lf 6443139148) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6241755211) (lf 945859281344233480) (lf 6241755211) (lf 6241755211)) (node (lf 1693419988264583272) (lf 9002956971651933814852) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 107212853313564)) (node (node (lf 270359) (lf 105012756004876) (lf 270359) (lf 270359)) (node (lf 119311441748119) (lf 7305793435686459179020) (lf 119311441748119) (lf 119311441748119)) (lf 3187075) (lf 1080973874818842696)) (node (node (lf 1974447) (lf 14967046180) (lf 1974447) (lf 1974447)) (node (lf 794719) (lf 945837292588253204) (lf 794719) (lf 794719)) (lf 3375425) (lf 1134986279256686608))))) (node (node (node (node (node (lf 155655) (lf 1080943082923098128) (lf 155655) (lf 155655)) (node (lf 11289920815357025861650) (lf 6980100132) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827031) (lf 9003001981259928535060) (lf 1827031) (lf 1827031)) (lf 3522881)) (node (node (lf 42333143965709) (lf 113256140750902) (lf 42333143965709) (lf 42333143965709)) (node (lf 680003) (lf 115461539561554) (lf 680003) (lf 680003)) (node (lf 8389484621) (lf 990900775847247910) (lf 8389484621) (lf 8389484621)) (lf 3441009)) (node (node (lf 1677910035) (lf 1135026961187029068) (lf 1677910035) (lf 1677910035)) (node (lf 5167947789) (lf 909834881834975240) (lf 5167947789) (lf 5167947789)) (node (lf 8389615675) (lf 9003002007648207601732) (lf 8389615675) (lf 8389615675)) (lf 107212853477404)) (node (node (lf 188431) (lf 860290892316508172) (lf 188431) (lf 188431)) (node (lf 118211661586583) (lf 882782499758440460) (lf 118211661586583) (lf 118211661586583)) (lf 3293443) (lf 13086916684))) (node (node (node (lf 1335443) (lf 85768349859868) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578646) (lf 882810541734133802) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1876163) (lf 1098971775351734308) (lf 1876163) (lf 1876163)) (lf 3244363)) (node (node (lf 3154239499) (lf 109959216431168) (lf 3154239499) (lf 3154239499)) (node (lf 125357547602052) (lf 765688905285599240) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943823) (lf 7305793456577180106802) (lf 16040943823) (lf 16040943823)) (lf 3391869)) (node (node (lf 6107389979) (lf 1080981565830070358) (lf 6107389979) (lf 6107389979)) (node (lf 16174882961) (lf 666609713080860684) (lf 16174882961) (lf 16174882961)) (node (lf 8389566525) (lf 9003002015344788996178) (lf 8389566525) (lf 8389566525)) (lf 1080971124630487086)) (node (node (lf 2214797329) (lf 122605478903828) (lf 2214797329) (lf 2214797329)) (node (lf 67626072694859) (lf 9003001976861882023948) (lf 67626072694859) (lf 67626072694859)) (lf 3277077) (lf 119857706909780))) (node (node (node (lf 13221666949) (lf 1134992876326453276) (lf 13221666949) (lf 13221666949)) (node (lf 9224227823600260169882) (lf 945863680263340100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 827461) (lf 945863679390810148) (lf 827461) (lf 827461)) (lf 3408215)) (node (node (lf 9731956877) (lf 138546787287104) (lf 9731956877) (lf 9731956877)) (node (lf 8486466157489704943750) (lf 118757188075528) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577896691) (lf 990889781536456754) (lf 16577896691) (lf 16577896691)) (lf 107212047908880)) (node (node (lf 85835946946058649289785356) (lf 105013292728328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1089990970954113218) (lf 909804095509135372) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1007727) (lf 900822190994817082)) (node (node (lf 10847144907794593103878) (lf 118757188689940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 68725987057755) (lf 945837291111497748) (lf 68725987057755) (lf 68725987057755)) (lf 3195173) (lf 79169132363792))) (node (node (node (lf 9740205143286557491204) (lf 95663149285422) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1564735) (lf 990900776048754758) (lf 1564735) (lf 1564735)) (node (lf 13282160193960349040712) (lf 120960775323684) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440993)) (node (node (lf 14161191059) (lf 109957605916744) (lf 14161191059) (lf 14161191059)) (node (lf 99740291233317385855918146) (lf 891806189405683720) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8121147507) (lf 972886384317087812) (lf 8121147507) (lf 8121147507)) (lf 13086851096)) (node (node (lf 103914386137229) (lf 14496292872) (lf 103914386137229) (lf 103914386137229)) (node (lf 12544200348022960848916) (lf 9002776796880513089548) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8658067553) (lf 117660831105088)) (node (node (lf 303117) (lf 107758515421220) (lf 303117) (lf 303117)) (node (lf 68725718556701) (lf 7748515297854340235284) (lf 68725718556701) (lf 68725718556701)) (lf 3309875) (lf 927820693310537744)))) (node (node (node (node (lf 1106053) (lf 85768349646872) (lf 1106053) (lf 1106053)) (node (lf 1466517) (lf 105014769303590) (lf 1466517) (lf 1466517)) (node (lf 12987084341976450695200) (lf 103358119854116) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227973)) (node (node (lf 86321394720907) (lf 1080966172667019322) (lf 86321394720907) (lf 86321394720907)) (node (lf 1728707) (lf 120960775348316) (lf 1728707) (lf 1728707)) (node (lf 13429788193594113032268) (lf 1098993765584617510) (lf 13429788193594113032268) (lf 13429788193594113032268)) (lf 3178869)) (node (node (lf 5838921751) (lf 131949449314380) (lf 5838921751) (lf 5838921751)) (node (lf 43435743043599) (lf 1098986069003108360) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980599027) (lf 990900776652734534) (lf 16980599027) (lf 16980599027)) (lf 107214061092910)) (node (node (lf 1319055) (lf 891789698409218060) (lf 1319055) (lf 1319055)) (node (lf 8191327264458147414166) (lf 7748542315054057996300) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178761) (lf 131952334995532))) (node (node (node (lf 872488965) (lf 85767007764508) (lf 872488965) (lf 872488965)) (node (lf 32439015923739) (lf 105014769811498) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 118759201587236) (lf 1892547) (lf 1892547)) (lf 3359055)) (node (node (lf 5301985295) (lf 119852807848000) (lf 5301985295) (lf 5301985295)) (node (lf 98531217821735768226848834) (lf 891789696731021320) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040714415) (lf 7748524321546269409330) (lf 16040714415) (lf 16040714415)) (lf 3383707)) (node (node (lf 14698127515) (lf 131949449314400) (lf 14698127515) (lf 14698127515)) (node (lf 131955221397648) (lf 7231790286609372577804) (lf 131955221397648) (lf 131955221397648)) (node (lf 141304224719069) (lf 1098999263142936668) (lf 141304224719069) (lf 141304224719069)) (lf 107214866432054)) (node (node (lf 6509830161) (lf 1004400583371014164) (lf 6509830161) (lf 6509830161)) (node (lf 121510733439179) (lf 846758097832935444) (lf 121510733439179) (lf 121510733439179)) (lf 3490073) (lf 13087211604))) (node (node (node (lf 4764803079) (lf 85768350105628) (lf 4764803079) (lf 4764803079)) (node (lf 68723839311931) (lf 990899676537126980) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 1098986069003108388) (lf 6778560549) (lf 6778560549)) (lf 3359067)) (node (node (lf 1187981) (lf 131948912312384) (lf 1187981) (lf 1187981)) (node (lf 57729259986953) (lf 93461307228168) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880275) (lf 8117450201319434911804) (lf 16577880275) (lf 16577880275)) (lf 79171279937552)) (node (node (lf 85837127663780156267462668) (lf 6375637000) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8929206034056095482002) (lf 1098955282677268492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 115457138689183988937637950) (lf 107214866645050)) (node (node (lf 129205167055019) (lf 1004423673115541524) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133398294557) (lf 8117333085738890510356) (lf 51133398294557) (lf 51133398294557)) (lf 3162407) (lf 702640711807500304))) (node (node (node (lf 9597722763) (lf 1135002771931004974) (lf 9597722763) (lf 9597722763)) (node (lf 516143) (lf 945866978798223434) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 1098999263142838308) (lf 1925227) (lf 1925227)) (lf 3539297)) (node (node (lf 14161240211) (lf 109959216627784) (lf 14161240211) (lf 14161240211)) (node (lf 981897982089117834) (lf 909824986230177800) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986667575) (lf 972888583340376132) (lf 7986667575) (lf 7986667575)) (lf 131954482479128)) (node (node (lf 6936696433977169445004) (lf 6980100104) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 65426781003847) (lf 9002812825677532119052) (lf 65426781003847) (lf 65426781003847)) (lf 8658034753) (lf 138549404860480)) (node (node (lf 61026049777679) (lf 111057050353700) (lf 61026049777679) (lf 61026049777679)) (node (lf 139103053766813) (lf 9002893894868871446548) (lf 139103053766813) (lf 139103053766813)) (lf 3506487) (lf 1080943082922835984)))) (node (node (node (node (lf 1597573) (lf 5100797976) (lf 1597573) (lf 1597573)) (node (lf 16443138197) (lf 122608700391462) (lf 16443138197) (lf 16443138197)) (node (lf 942181) (lf 6979633188) (lf 942181) (lf 942181)) (lf 3162439)) (node (node (lf 79174300680324) (lf 102260219150394) (lf 79174300680324) (lf 79174300680324)) (node (lf 97926681079912863791333380) (lf 134155385634932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584211023) (lf 846770195413827626) (lf 7584211023) (lf 7584211023)) (lf 3252619)) (node (node (lf 13745439023113) (lf 981897974907617358) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040714443) (lf 118761349333000) (lf 16040714443) (lf 16040714443)) (node (lf 16846315739) (lf 990910678834053194) (lf 16846315739) (lf 16846315739)) (lf 107214061174830)) (node (node (lf 1564827) (lf 118760074739724) (lf 1564827) (lf 1564827)) (node (lf 14564376776) (lf 9002920912068589207564) (lf 14564376776) (lf 14564376776)) (lf 3326217) (lf 138551552344140))) (node (node (node (lf 1409392645) (lf 1080949679992602652) (lf 1409392645) (lf 1409392645)) (node (lf 103916399583387) (lf 990889780932476978) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990819) (lf 882808885621522468) (lf 1990819) (lf 1990819)) (lf 3539279)) (node (node (lf 13892968591) (lf 138546787221568) (lf 13892968591) (lf 13892968591)) (node (lf 98531217821735768159698950) (lf 990868890009567240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8657969257) (lf 7748542335944778924082) (lf 8657969257) (lf 8657969257)) (lf 89619861889040)) (node (node (lf 14698111115) (lf 122605479125012) (lf 14698111115) (lf 14698111115)) (node (lf 50033618214931) (lf 8117234002149041668108) (lf 50033618214931) (lf 50033618214931)) (lf 1153060609606975676) (lf 113262784528438)) (node (node (lf 1335331) (lf 1004410478975811604) (lf 1335331) (lf 1335331)) (node (lf 9224371956933029675210) (lf 945837291111481364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490077) (lf 1080983770423492698))) (node (node (node (lf 13355835527) (lf 1080949679992864796) (lf 13355835527) (lf 13355835527)) (node (lf 8389140541) (lf 1098986074036666436) (lf 8389140541) (lf 8389140541)) (node (lf 7047274567) (lf 1098987168514752548) (lf 7047274567) (lf 7047274567)) (lf 3539291)) (node (node (lf 3422724115) (lf 1135039055815114816) (lf 3422724115) (lf 3422724115)) (node (lf 14564270279) (lf 111055640756232) (lf 14564270279) (lf 14564270279)) (node (lf 68727597867093) (lf 8117477222917199183932) (lf 68727597867093) (lf 68727597867093)) (lf 107212048367632)) (node (node (lf 103914386186381) (lf 97862910623752) (lf 103914386186381) (lf 103914386186381)) (node (lf 64327135158341) (lf 891789696731234316) (lf 64327135158341) (lf 64327135158341)) (lf 2105535) (lf 1135009371618508858)) (node (node (lf 1053944578863022218) (lf 12818104356) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53332555767885) (lf 972875385979420692) (lf 53332555767885) (lf 53332555767885)) (lf 3326247) (lf 783705506442493968))) (node (node (node (lf 11476787339) (lf 927837187193028654) (lf 11476787339) (lf 11476787339)) (node (lf 1441222253865320508) (lf 990902975072010314) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7449960523) (lf 909830483788398630) (lf 7449960523) (lf 7449960523)) (lf 3309923)) (node (node (lf 46730922074131) (lf 1080977167783411788) (lf 46730922074131) (lf 46730922074131)) (node (lf 51132458688581) (lf 97863514603528) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528440393833) (lf 972892981386952772) (lf 66528440393833) (lf 66528440393833)) (lf 89620667170844)) (node (node (lf 8117414155484147122316) (lf 1004384090159480844) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12618104422856248573974) (lf 972880883000770572) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249050865) (lf 981894683016511560)) (node (node (lf 16040452267) (lf 122609640030244) (lf 16040452267) (lf 16040452267)) (node (lf 138553297944732) (lf 9002920916466635718676) (lf 138553297944732) (lf 138553297944732)) (lf 3473723) (lf 981863889644388368)))) (node (node (node (node (lf 1597575) (lf 138546787123224) (lf 1597575) (lf 1597575)) (node (lf 16443220117) (lf 14967046182) (lf 16443220117) (lf 16443220117)) (node (lf 106994141370981130044981282) (lf 891806189405683748) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293511)) (node (node (lf 1171471) (lf 102262635233338) (lf 1171471) (lf 1171471)) (node (lf 125357748953282) (lf 134148204068959) (lf 125357748953282) (lf 125357748953282)) (node (lf 110620845065368920025317422) (lf 882798992432857130) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506553)) (node (node (lf 1269787) (lf 119853210615892) (lf 1269787) (lf 1269787)) (node (lf 8781650092016033906830) (lf 14496366600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2072701) (lf 9003002010946742485066) (lf 2072701) (lf 2072701)) (lf 95668451049518)) (node (node (lf 2214830105) (lf 1098983321835044876) (lf 2214830105) (lf 2214830105)) (node (lf 51133398278219) (lf 990910674673303564) (lf 51133398278219) (lf 51133398278219)) (lf 3440913) (lf 113262784675918))) (node (node (node (lf 4630683653) (lf 8855337961075482624028) (lf 4630683653) (lf 4630683653)) (node (lf 7010609527555859234970) (lf 1004411581708681284) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 103361072824356) (lf 7852597349) (lf 7852597349)) (lf 3277139)) (node (node (lf 18143082815497) (lf 113257751363648) (lf 18143082815497) (lf 18143082815497)) (node (lf 8486466157489772093634) (lf 846758097832804360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990771) (lf 945853785262669874) (lf 1990771) (lf 1990771)) (lf 89619861782544)) (node (node (lf 15944730714125) (lf 122609640030271) (lf 15944730714125) (lf 15944730714125)) (node (lf 102158438002440724053245970) (lf 765688905285795852) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1056891) (lf 131954482479158)) (node (node (lf 417827) (lf 1004413777510744084) (lf 417827) (lf 417827)) (node (lf 9224371956382669815962) (lf 1098959680723779604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3473695) (lf 13087211616))) (node (node (node (lf 40133852209159) (lf 9298239962830412316700) (lf 40133852209159) (lf 40133852209159)) (node (lf 16980091067) (lf 1004413780866187334) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 111057654333476) (lf 16577781959) (lf 16577781959)) (lf 3293533)) (node (node (lf 5570453523) (lf 109957605851208) (lf 5570453523) (lf 5570453523)) (node (lf 50033081294923) (lf 134148203511816) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980549875) (lf 118759873118268) (lf 16980549875) (lf 16980549875)) (lf 13086670872)) (node (node (lf 121506840682645) (lf 122609103093768) (lf 121506840682645) (lf 121506840682645)) (node (lf 51132995510293) (lf 7231889365801174908940) (lf 51132995510293) (lf 51132995510293)) (lf 2056383) (lf 13086851136)) (node (node (lf 499755) (lf 105015306240036) (lf 499755) (lf 499755)) (node (lf 53332555702301) (lf 846758100785922068) (lf 53332555702301) (lf 53332555702301)) (lf 3506479) (lf 837748701165731856))) (node (node (node (lf 1155085) (lf 1135002771931267118) (lf 1155085) (lf 1155085)) (node (lf 1597507) (lf 118761349439570) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 107759119400998) (lf 16846250187) (lf 16846250187)) (lf 3342697)) (node (node (lf 10537312403) (lf 138546787287116) (lf 10537312403) (lf 10537312403)) (node (lf 51132458688525) (lf 118759872757768) (lf 51132458688525) (lf 51132458688525)) (node (lf 1693423836756623464) (lf 990910678431400004) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 927848736091652124)) (node (node (lf 270351) (lf 122604942049292) (lf 270351) (lf 270351)) (node (lf 135804250415303) (lf 7453367388276404027404) (lf 135804250415303) (lf 135804250415303)) (lf 3195139) (lf 109964249989192)) (node (node (lf 1974417) (lf 120959097602084) (lf 1974417) (lf 1974417)) (node (lf 778331) (lf 9002956945263654748180) (lf 778331) (lf 778331)) (lf 3408193) (lf 927820694518611984))))) (node (node (node (node (node (lf 155659) (lf 79172891050000) (lf 155659) (lf 155659)) (node (lf 16308986035) (lf 134153237332004) (lf 16308986035) (lf 16308986035)) (node (lf 1827023) (lf 1098959680724336660) (lf 1827023) (lf 1827023)) (lf 3547567)) (node (node (lf 5167521805) (lf 102259682181178) (lf 5167521805) (lf 5167521805)) (node (lf 1614019) (lf 115455701016658) (lf 1614019) (lf 1614019)) (node (lf 1024113) (lf 118760812396582) (lf 1024113) (lf 1024113)) (lf 3457393)) (node (node (lf 3691192343) (lf 131948912312396) (lf 3691192343) (lf 3691192343)) (node (lf 6241755149) (lf 945863679390810120) (lf 6241755149) (lf 6241755149)) (node (lf 8255266907) (lf 1098986069003403332) (lf 8255266907) (lf 8255266907)) (lf 1080971123422527516)) (node (node (lf 86441664369572614215221262) (lf 846753702135431180) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 135804116164759) (lf 9002893890470824935436) (lf 135804116164759) (lf 135804116164759)) (lf 3318163) (lf 119859854393420))) (node (node (node (lf 1597587) (lf 837755297698627612) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503480342) (lf 945860936517435434) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1876131) (lf 882803388063301668) (lf 1876131) (lf 1876131)) (lf 3260747)) (node (node (lf 5301723147) (lf 1135017065582231616) (lf 5301723147) (lf 5301723147)) (node (lf 1630279) (lf 801717702841434120) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 7748515314347014651954) (lf 16040943791) (lf 16040943791)) (lf 3416479)) (node (node (lf 10537361555) (lf 1080983764853325914) (lf 10537361555) (lf 10537361555)) (node (lf 16107815112) (lf 666609713215078412) (lf 16107815112) (lf 16107815112)) (node (lf 114852675792889672658288700) (lf 1098993765584797778) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107214061633582)) (node (node (lf 4362346521) (lf 122605478920212) (lf 4362346521) (lf 4362346521)) (node (lf 50033349713947) (lf 1098955282677825548) (lf 50033349713947) (lf 50033349713947)) (lf 3293461) (lf 119859854393428))) (node (node (node (lf 107762072780933) (lf 7896134290838605381660) (lf 107762072780933) (lf 107762072780933)) (node (lf 1548349) (lf 1004418178778546244) (lf 1548349) (lf 1548349)) (node (lf 827429) (lf 118760409694244) (lf 827429) (lf 827429)) (lf 3424599)) (node (node (lf 1187983) (lf 119853210615872) (lf 1187983) (lf 1187983)) (node (lf 1646665) (lf 81370839941128) (lf 1646665) (lf 1646665)) (node (lf 16846332147) (lf 7305793462074738245692) (lf 16846332147) (lf 16846332147)) (lf 89619861962768)) (node (node (lf 85837127537679366701088780) (lf 81370235961352) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 981902380672499858) (lf 945832893064970252) (lf 981902380672499858) (lf 981902380672499858)) (lf 974959) (lf 900827140340645946)) (node (node (lf 10847144912192639614982) (lf 122610043224084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 53332555816989) (lf 81370840088596) (lf 53332555816989) (lf 53332555816989)) (lf 3260709) (lf 79171279847440))) (node (node (node (lf 5033271307) (lf 95663954591790) (lf 5033271307) (lf 5033271307)) (node (lf 532543) (lf 1004423676470984774) (lf 532543) (lf 532543)) (node (lf 13282196222757368004680) (lf 14496366628) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473761)) (node (node (lf 12013723795) (lf 963880277863219272) (lf 12013723795) (lf 12013723795)) (node (lf 99739700883462732043010058) (lf 93465468026888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 8117459212916736180292) (lf 8121147495) (lf 8121147495)) (lf 113262784528408)) (node (node (lf 121506572181645) (lf 14967046152) (lf 121506572181645) (lf 121506572181645)) (node (lf 12544308438262509879316) (lf 7231925394598193938444) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8658067521) (lf 119859854393408)) (node (node (lf 499725) (lf 122608700391460) (lf 499725) (lf 499725)) (node (lf 68725718491165) (lf 972885281584218132) (lf 68725718491165) (lf 68725718491165)) (lf 3359031) (lf 79170474868752)))) (node (node (node (node (lf 1138821) (lf 95663954444312) (lf 1138821) (lf 1138821)) (node (lf 2007219) (lf 122606955348006) (lf 2007219) (lf 2007219)) (node (lf 12987084341976450695200) (lf 107756703236132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260741)) (node (node (lf 86321394720901) (lf 102262634971194) (lf 86321394720901) (lf 86321394720901)) (node (lf 1613893) (lf 122610312216668) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 972875387455815722) (lf 1957999) (lf 1957999)) (lf 3277173)) (node (node (lf 14429642899) (lf 1135039055815114828) (lf 14429642899) (lf 14429642899)) (node (lf 12322920488879339945998) (lf 118760543928328) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599019) (lf 1098987168515031110) (lf 16980599019) (lf 16980599019)) (lf 837765199141748782)) (node (node (lf 1826977) (lf 909804096918732812) (lf 1826977) (lf 1826977)) (node (lf 9076798001593970114710) (lf 972888579582279692) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529) (lf 131954482479180))) (node (node (node (lf 1409359877) (lf 927827290380304412) (lf 1409359877) (lf 1409359877)) (node (lf 67623924949035) (lf 1098983323848310826) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 990889780730806308) (lf 1990891) (lf 1990891)) (lf 3408207)) (node (node (lf 13892722831) (lf 6443073600) (lf 13892722831) (lf 13892722831)) (node (lf 98530627489893313900199942) (lf 909804095508938760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8855513644349823500462) (lf 972886383109128242) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408255)) (node (node (lf 12550627475) (lf 1135039055815114848) (lf 12550627475) (lf 12550627475)) (node (lf 16107765904) (lf 7453151215494289850380) (lf 16107765904) (lf 16107765904)) (lf 141304224522429) (lf 10939269174)) (node (node (lf 6510092321) (lf 860290892853379092) (lf 6510092321) (lf 6510092321)) (node (lf 121510733439131) (lf 882786895388770324) (lf 121510733439131) (lf 121510733439131)) (lf 3522841) (lf 138549404860500))) (node (node (node (lf 2617368583) (lf 1134992876326518812) (lf 2617368583) (lf 2617368583)) (node (lf 4094124061) (lf 1004423676336767044) (lf 4094124061) (lf 4094124061)) (node (lf 16443547845) (lf 118760543928356) (lf 16443547845) (lf 16443547845)) (lf 3391835)) (node (node (lf 1319057) (lf 8053850176) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 103358119837704) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846315731) (lf 882808888037507132) (lf 16846315731) (lf 16846315731)) (lf 79171280199696)) (node (node (lf 85837127663781805736230924) (lf 14965571592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 51132995625029) (lf 765688905285812236) (lf 51132995625029) (lf 51132995625029)) (lf 2105595) (lf 102265520914490)) (node (node (lf 837765199679471754) (lf 81370840555540) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725718605901) (lf 9002776801278559600660) (lf 68725718605901) (lf 68725718605901)) (lf 3211559) (lf 702640713149677584))) (node (node (node (lf 10403029131) (lf 900815589428756526) (lf 10403029131) (lf 10403029131)) (node (lf 1564859) (lf 1004418179181199434) (lf 1564859) (lf 1564859)) (node (lf 909419) (lf 134148204068900) (lf 909419) (lf 909419)) (lf 3162467)) (node (node (lf 14161436819) (lf 1135017065582428232) (lf 14161436819) (lf 14161436819)) (node (lf 1053955576127045770) (lf 945853783786012680) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880279) (lf 8117477227315245695044) (lf 16577880279) (lf 16577880279)) (lf 878297595318222876)) (node (node (lf 8117288054694580748428) (lf 134148203995144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834326425623) (lf 7231970430594467725324) (lf 47834326425623) (lf 47834326425623)) (lf 8657969249) (lf 138551552344128)) (node (node (lf 11142328850567594852366) (lf 122609103093796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16913244378) (lf 891794097059708948) (lf 16913244378) (lf 16913244378)) (lf 3359035) (lf 79172890787856)))) (node (node (node (node (lf 1138823) (lf 5637668888) (lf 1138823) (lf 1138823)) (node (lf 1548437) (lf 122608834625574) (lf 1548437) (lf 1548437)) (node (lf 876647) (lf 134148203528228) (lf 876647) (lf 876647)) (lf 3211591)) (node (node (lf 85771571798154) (lf 102261024456762) (lf 85771571798154) (lf 85771571798154)) (node (lf 97926681115941660810297348) (lf 1098999263142862940) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584210991) (lf 7305793452179133595690) (lf 7584210991) (lf 7584210991)) (lf 3375481)) (node (node (lf 18143619751945) (lf 1080977167783559246) (lf 18143619751945) (lf 18143619751945)) (node (lf 13893197967) (lf 990907372917112840) (lf 13893197967) (lf 13893197967)) (node (lf 16846250203) (lf 118760812642378) (lf 16846250203) (lf 16846250203)) (lf 95668450983982)) (node (node (lf 1826971) (lf 118756651819020) (lf 1826971) (lf 1826971)) (node (lf 14564376776) (lf 8117513225325939146764) (lf 14564376776) (lf 14564376776)) (lf 3244301) (lf 113262784577614))) (node (node (node (lf 2483134469) (lf 85769960554524) (lf 2483134469) (lf 2483134469)) (node (lf 138001394393259) (lf 882810542942093372) (lf 138001394393259) (lf 138001394393259)) (node (lf 8929278100447367282850) (lf 945859281344233508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162451)) (node (node (lf 7600842263877932630150) (lf 113255335444544) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 118211393167559) (lf 76972793364488) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657395039200723048) (lf 972888582132416562) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 89619861536784)) (node (node (lf 14698373275) (lf 14965792804) (lf 14698373275) (lf 14698373275)) (node (lf 63227757748243) (lf 666609717644263436) (lf 63227757748243) (lf 63227757748243)) (lf 1153060609606779068) (lf 117660831105078)) (node (node (lf 303139) (lf 891794096455729172) (lf 303139) (lf 303139)) (node (lf 8191345281055680184474) (lf 118757188206612) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3522845) (lf 1135026963804553306))) (node (node (node (lf 13355901063) (lf 85769960816668) (lf 13355901063) (lf 13355901063)) (node (lf 68723839311901) (lf 1098986069003329604) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 945866977925742628) (lf 7047274535) (lf 7047274535)) (lf 3178845)) (node (node (lf 5570207763) (lf 138546787582016) (lf 5570207763) (lf 5570207763)) (node (lf 14564270277) (lf 14495809544) (lf 14564270277) (lf 14564270277)) (node (lf 112434676557187077582389332) (lf 909830485801779260) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1134996725959720976)) (node (node (lf 121506572230797) (lf 107758515421192) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734814781461) (lf 118756651352076) (lf 46734814781461) (lf 46734814781461)) (lf 2056439) (lf 1135014320964337722)) (node (node (lf 8633913991695749628042) (lf 14965588004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057749) (lf 7231970434992514236436) (lf 68725987057749) (lf 68725987057749)) (lf 3359023) (lf 79169132609552))) (node (node (node (lf 13624270987) (lf 95663954755630) (lf 13624270987) (lf 13624270987)) (node (lf 11806492703664705601568) (lf 1004423676739420234) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266891) (lf 1098981670956531750) (lf 8255266891) (lf 8255266891)) (lf 3178857)) (node (node (lf 46731190542357) (lf 117653516222540) (lf 46731190542357) (lf 46731190542357)) (node (lf 5167996997) (lf 882808885621522440) (lf 5167996997) (lf 5167996997)) (node (lf 70926621122665) (lf 8117513256112264724548) (lf 70926621122665) (lf 70926621122665)) (lf 107212853215260)) (node (node (lf 8117414157133615890572) (lf 105012755988492) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 119311441748167) (lf 846753702739410956) (lf 119311441748167) (lf 119311441748167)) (lf 17249042672) (lf 109962102308936)) (node (node (lf 1071961176664260750) (lf 14497079332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16913244316) (lf 972892978165727252) (lf 16913244316) (lf 16913244316)) (lf 3506491) (lf 79171280273424)))) (node (node (node (node (lf 1204363) (lf 109957605818392) (lf 1204363) (lf 1204363)) (node (lf 134153036513428) (lf 122610311200806) (lf 134153036513428) (lf 134153036513428)) (node (lf 1892581) (lf 945849385739436068) (lf 1892581) (lf 1892581)) (lf 3342663)) (node (node (lf 1140973579) (lf 109956263641152) (lf 1140973579) (lf 1140973579)) (node (lf 109964384813188) (lf 666609712007053320) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175194347) (lf 891806191687614506) (lf 16175194347) (lf 16175194347)) (lf 3539321)) (node (node (lf 3959660571) (lf 1135026961187029076) (lf 3959660571) (lf 3959660571)) (node (lf 16174932169) (lf 134154915053576) (lf 16174932169) (lf 16174932169)) (node (lf 8389615733) (lf 990910679370924114) (lf 8389615733) (lf 8389615733)) (lf 107214061338670)) (node (node (lf 2214830097) (lf 1098955282677751820) (lf 2214830097) (lf 2214830097)) (node (lf 51133398278171) (lf 118756651892748) (lf 51133398278171) (lf 51133398278171)) (lf 3457297) (lf 1080977173353726030))) (node (node (node (lf 4630814725) (lf 85767544733724) (lf 4630814725) (lf 4630814725)) (node (lf 9224227824150620029098) (lf 909834883244310596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 1098981670956531748) (lf 7047258181) (lf 7047258181)) (lf 3293523)) (node (node (lf 10035172900632860393480) (lf 1135020364117164096) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7896134315035445444742) (lf 882786895388639240) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679251) (lf 990910677223440434) (lf 7852679251) (lf 7852679251)) (lf 837759150552727568)) (node (node (lf 51129505521677) (lf 12818645087) (lf 51129505521677) (lf 51129505521677)) (node (lf 102158438020455122562727954) (lf 846753699786424332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1056887) (lf 138551552344118)) (node (node (lf 1400995) (lf 945860935041040404) (lf 1400995) (lf 1400995)) (node (lf 1810525) (lf 846758097832951828) (lf 1810525) (lf 1810525)) (lf 3490079) (lf 138551552344160))) (node (node (node (lf 13745036271621) (lf 900815587818078254) (lf 13745036271621) (lf 13745036271621)) (node (lf 139100906021021) (lf 945864779774967878) (lf 139100906021021) (lf 139100906021021)) (node (lf 135255904018630) (lf 1098989367538040868) (lf 135255904018630) (lf 135255904018630)) (lf 3318163)) (node (node (lf 10134659219) (lf 927851480038883400) (lf 10134659219) (lf 10134659219)) (node (lf 58829979623499) (lf 14495825928) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980549861) (lf 990895279094595644) (lf 16980549861) (lf 16980549861)) (lf 107214866432024)) (node (node (lf 103914654638221) (lf 115461539381256) (lf 103914654638221) (lf 103914654638221)) (node (lf 64327672045589) (lf 7305676342096147333132) (lf 64327672045589) (lf 64327672045589)) (lf 2023663) (lf 113262784528448)) (node (node (lf 352269) (lf 105015977410596) (lf 352269) (lf 352269)) (node (lf 68725987057693) (lf 9002857866071852417044) (lf 68725987057693) (lf 68725987057693)) (lf 3162419) (lf 837748701971038224))) (node (node (node (lf 1140957195) (lf 102261024309302) (lf 1140957195) (lf 1140957195)) (node (lf 565315) (lf 122610043732050) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 1098986069003108390) (lf 16846250155) (lf 16846250155)) (lf 3244397)) (node (node (lf 10537312389) (lf 981902372551442508) (lf 10537312389) (lf 10537312389)) (node (lf 5167996941) (lf 990895278289027080) (lf 5167996941) (lf 5167996941)) (node (lf 1693423836756607080) (lf 118760409989188) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 89620667334684)) (node (node (lf 778273) (lf 765688908842614796) (lf 778273) (lf 778273)) (node (lf 119311441649815) (lf 7748515293456293724172) (lf 119311441649815) (lf 119311441649815)) (lf 3219847) (lf 1135017070347386952)) (node (node (lf 16107552912) (lf 120952655151140) (lf 16107552912) (lf 16107552912)) (node (lf 778327) (lf 990910675210174484) (lf 778327) (lf 778327)) (lf 3440961) (lf 79171280338960))))))
set_option maxRecDepth 524288 in
private def p18592 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1419c4341850a0d0219dc28506750eae1fe83aa861f100418745b98c0e16e2302c6070c0916be30385ae830f19ac0c345b58cd616d2319c66b0c6517e633586528b4319ac2d045ad8cd616b2005c5f90015172e2fc85ca8b3317e42cc45958bf216522c2c65f0b09197632f865c8c7f197c31f46878d121a1a318c6890c61176e34485da8c871a6c32146478d36191a341c6a70d49193e353864e8be31a9c2f846718d5a19c22c4c6ad0b111936356864c8c5b1ab431645ef8d5a17ba2f3c6ad0bcd1a06341868e8cb71a0c32d46598d2a1962312c6950c49165e34a8596893b1a8c24e45c18d4217022bcc6a10af118de35086368a9b1acc2a646758d5e1532339c6b10a9919c6355854c893b1a0424e441d8ce61072337c67108391706337841c8b7f19d420e41878b7e061a2dec5bd030d16e62e081868b1316e40c3400b8b12002a2c2c585001516062c0800a8afb15f400545798af2002a6ddc0451a7908c6134823086e30ffc1b8437387fe0dca1bac3ff06e90c46200831085cf0a0c17342eb85060baa172c28305c90cfe142833e9b730fec206440987f61022205c3fb081502ce0df80b297ef06bc5fb4dab84de36aa697c2871a5d36661378d989b430a346d0440f835a103a6b5c5731ad535fe1458d7e9b030a2c6c04d8589a236126b7c28b1add355613f8d549aef0a2c6bb4d678502359a152c04305490a8614382a09b6f010c0704d3787da34da6dac045053d07de13881f6863b101c18e41cf837e073a0e9c1bf03a507460df81d0876b100c1da429d850e0a72179c28b05e50bb614582ec868b0a341a2424584de091211fc26f047d08f6137823c83ab06fc0ea434d851a0d321a3c28d068d0b0e14482c2871f10141c74209838208220ebc1bf03ad0b1614482c485830a2416042bd85120af215fc289057d0bbe14582ee85e30a2c178434b851a0d2a1c5c40507150e36202838c877b100c1de43b988060ee21dbc403076d0eee20183ba9b3b0a346ce44ab837e12aa314c0450c5136ce08c86650b571a6c2d545bb8b76061a6d8c03d052d36be07d8b21052d192e335864a8bd71a6c2f54c7989b20a5c30886909793035441b4bc197822f22059c1f300ea074a058c0b3016200a214bc27f052d2fde1fd857308192f165e2835906aa2f9a5e2cbf706c233d21a4c28d06912f065e08bc506c231e25e0c35906aa2f026d6c1a10496047c0a4464586b233da1d4c36106b233e20bdc56b07fe0ea4199864d0c9e1ab435386610c8a10340bd83728b6f15ac1ec8c7f034619b40a486070b6d36960d78da4875304942858333075136ae289823e88230fec2084da9880a0e426d3c6650d331a6c34c4c7f87f6068c1ec840c972b0bdc1828b94911f301468283571a4920de13f803d01f22c8414b434989a20d22415c88f106e09244154bc9979232341ab8c7e869303bc1a44da587f615cc2068d6d1a69368e0208d48848309bc1204da181ca0d2a6cfc4050725367620184050689080e0de8202911f093c129888e9b370a3407283489b33144c120449f8aea127a6cbc28d0691365633d85938cbe164a6c8c1dd03ce30940388b4c848709bc1214d0b84de144c1214173825605ca255c48100f60752253c4ab094e10da149c27f052533966858cff059a3392685c2cf0596342a6c7cd8f1b220bdc5c14d93859e10fc14b4d9185f6363e5c8830116f9363622282988c23197c30845a78cbe169a590c6130b5317e42d44b17962e2c841aa8b0a9b17125c13680a103dd09e62b28267035e095413c42778ace09da207c3fb0ade103a6c4c289080e101416245df8d42177a6c3c4870912242a6c2c0ef0699089613582248b1f163c3054d6b84ce35aa6c1c0330529360603982ec9aff04b409482ec9afb10140878029024e066a6bdc5fb0baf1ab42eb4d7987f6103c0a385b38cc6143635385b28137143c2868436812f025c007809a9aef01cc1774d75830603026b9c51107da14da6b8c121075535be03982f09adb180c334c66b0cd135ae0d7827a8a3309bc28c849f893e15820bbc40304de146c2b0417582ea06240bb4d6986c2035407d41c38882070a6b3c45900a60aca6b2c0631ac717142c7c6a30b1d358609d83f49abf033404a4d5d836e070a6adc57b0c113566291835f09b519fe34a867e9aaf149426d45838b061a3c26d46218c421a8430442a38046003c1514d55889200f41b08298854b10cc21182a49aa70d6406b80fa9aa3068c0c3840d0b721ab43304d4f8b8e169634185a48543010c1504d4d821213a408d84fd1a9716b4335869c9a9301c40484d438516120403d82ee81c30a1c16b82a081bf038406f819a8b9b350c2e64d47880e12b418e454f98120774606453b987a077461145398a72153c29d45d5986a077460d458b8b1617526a2c5d30c3b197c30e429f850e0a7a30ac6a10c4115ee2bd86149a871a8433b429f85ae0a7a31ec5830c7919e622a82b08aff15fc33c45e38b06178a30bc57f0c2d3506143829e9a7f0a1c1514d3d850e0a922e7c6a30b9d18a6143844f0549161e2c386289a771a842e64d398cce167e344859e821f043c08880289a6f144409683b89a6b099c13c4d33831606440b94d31860a3322587c2c9059e2c3a697c043054900d601a8d2f005a00c45924d2f806a2aec01b8a9e806b00bc01a803b1541) (ReplayFast.packedGroup 6 0x11144f1406b888e0b7c10685f9128a084c34e85f9041a0b7c4a2821312e239844c8893300d5084e7308213150a26fc49f806b807e01aa4dfc20f153526c601f8d5c935f005c04a46898276025a109ce61137e00fc10989af1aba171c34089b113a20d5425f8688936309bc265820912bf007c00880948427398410989bf007e27441aa8d5d0b92184414c8097060205ac4e449458bf200fc10682df1cc20334499899112e201ac34ec20f133917e616f8a5080d7357425f835901ae0a144bd81b904ca170c2e485c70c6e169c340833d067e354c07c84d909b613a4084850307a604840ce856309fa353434e804b0bf2061c2bc806b075516be1ac84bf1aad09c613782711cf50b7e10689b11cc20b7c4df85af06aa083c4e845af807e09fc4a28e770a1d0b7e4d8803f04fe25ec22b8e610372070c2e185c90b8e169c3088681144e0d846aa850f12be18dc06b84bf1aa603e42e0833d067e136c0ce810905be140c1e8865f0b5e046a513c03f03861724308827f1cc2289c4c883570a1e2502513c03f038617243088a371cb609fc7308a2706ae254e2878952946f00fc0e18e61146e083c5444a378b92169c4bd845704de035c1ab80fb027628dc1048011003e03340494a37897a09fc4bd81b91ce2170a4d8c989146e070c01d89b11cb608447414a378b8e1a0451b4a43819a394a51bca37041e295251bce61148612fc105820d146e26c41ac86889d270e741754e9180c636542324e8f88aa11926f3cd5d1bce0a52746c42f03ad3a2e06a80d713ba39844f84e8982ce024a743c033052e163c0314e859d0a110421f89e29d0b29442268a0283b3076451646498c621922741ca2503b228da740c26f01c608226a5cd4b023139fe2588464868b0eb41a24bc986c22f2273ec04d00c904a60948d5c9cf701c40eb4e1580660b342e486110cd60c1417b8455059a01342e185c90b8a15ec2c9857f0ca601940318465034a028c2598e149cf3120403d81d69cef184c73ac5cb038539ce01881c29bf737ec2324e7188e61702737c00d1a7d39b621482ee9bfb11046fe81c29bd300fc2268de9053139ae2e58d5c855b11541564a0d875a35ba4eac2d7053925ee4ea897b03b62832734c16b04c5399e29882629cbb04ec72e4e65889e34ba4bdc9d51cb625ea731c4c909c139861378e5f81de13441044e5d8a3a098a72dc26f04e2396603881ce9caf0b3422a8e55809a0aca6a7cd4f1ab9394e13881fe92f707944bd4e5189821362727c5711bab06ac6ea4e4d835e06b43f24e01815a38026b1c0651ac63572149c04b006601942c782929c9706a408c85ab0cca1042724c1370a360ee2358c5650d61391e6e2827a9c8b06b46be4e4387be052a720c20109a6087a71fc44d052d38f60d18121078e35e26c3c10709d6089a497cd87125e122c4834e3b895606fc1de807902620754218802881db363c17f830519dd03a607680e9033538e61ed83dd07aa213a71bc12b04b605b271ac26f0256066a719c12b048538c61248e2f839637422fec2311a6a17c42fe4d0b84be342a6dec1af1b7938b60958d989c57175c2fd827a9aeb067c2d085b51ae934e669c80c08b7b16f40604e298096071a713c0610235389623f81d49c4718c433346b19b721ac42934e21851a0a2c1db4135826a0eea31ac5b90c69387e2f885d89c3b08c41d585f90bed386e2bf860a9c3316ac2ff827a9c2f11741614dd383a6073c2408dd29c2b31e4187414781ee051a709cd391be9384632786629c1f34d40a585b50c0535f605180c08253379c14b408f811e35f2093c127025200a2706c107023516f62cf85bc9c17193c3174d0b8256342a704c1ad0821362e20880a10cc2199c2eb859f1b16077c0604e078aa2155c29b4e058ace09546f844ef89de1582701c2dd1c03126c1874dff893607ba6fec4671bf715fc2e24df9823e092c0a54df784ae09da63ccc79018137d605080c09be7113c69f4df18356021c6ea4def839608c26f6c061018537ae0218d409bd335746f3c5cb0c25379669c84109bc7175c2cd4de18a160b741d54ddf815a0c426eec51b0779376e1fb83ba9b2312546c84dd9814237526ebc0410125375669a8dc50181374e09b83ba8b7714342dd4dd1824a142c1184b6183ca2d826bacd750295373e1be80170585373609683ba9b97175c0f74655826e146c1dd45af8b5e19526e4c1a11b8f15c469a4dc58b42180a6e1c1af0ae634d46e0c6031b7f19a42084dbd8ae634d26c9c6690bb93646051830e9b1b1a1c25b4d83823e052a6bcc14b1ae316cc6dc4d698a220eea6acc53d1a6935462d686028d1719a43454c798c5a166a0f8c49b03e11ace31e860e8d631a0c33146af8022365a356c6710cc11aae2c285be8d4f061c33946a5889231e2351cabb06b22b72350c3fb1aa105ee274817a8d37068c6bc469583c63642206c56b08191a3e2218d588d13112c6ab450f8066364a24fc50f093d09de13382768cf309fc6c6466b84fe360a32fc3fd1ae1194e1408678838706dc0e14607807a35a213dc26704f507be13681ee855b0a0415642b385020aca113c26b044d071e0dc81c6838b06e40e241f184da07c2174c28305d108160de820484eb099c13a427384ce09ca14ac27f05290a6613f8298867b0a1419e42af85020aba158c28105610ad614082b48673)) (q (ReplayFast.packedGroup 6 0xb345258a630b630afc15e800d083e34fa2d7c405080616922d4c4c91b39169e0b683f08b4b03941a345a38982035414b86090c26183c2ef85a9128916161468d848b0313a4084856d04f617fc2d586470d32046c1ba82cd09f9155642783c51095090e28d8137048513661fd83d709aa10346d384f889af09746cc44859c361192230c0530389107603382fd1d250a6e19883bf05350cf628883b485370ed41ce82fd11f1020624082f08057010c022802b001e113c14d800b01020d6408a86a303ca2ae208ac00f0056020419e835908722d3421080d703b6078c5b28b7903aa08a4119811516d90cf6007802b01020d644ee80d7084207940ef81e7184a30fc0ea81d3045208cc0f48c33182e130c22b804b038a17442f18204822b130c2d8820481032674040833d02290e460f28bbc867b07941cc8bb685d30fbc09683f685570fbc1fb8227825a0ef208ac421044d002e210802b001e00344df800b01020454113cb250386170c69d81db1652074c0f48b27027b115c02581c4822b108421c841f050a07945de84bf022a2ec416082c3130a0c241b58bb308e20bfc07c88d90f06189c2c386810c7a16fc19c846107360e7426b8bb90a3a0fba08ac4bf059a236417f8bb305e20bbc1cd83090282186c31e833906d60e445db40f980ce11c44f540819576079454f400b884210e420f802b001e003406b800b097e020407c8aa1022a190431b85a90d1a12fc6a984db0d1e04ec28e83f715b10456142833d067e0dac1cd82c305e22b4c56a845500ce11c417f88d90f060aac35540f9897e035c14281b703ca03e419e833f06d60e6c16182f1155a2abc22a8471073a107455a86810b4a136c6a9851d1ac103e673a8640810310e42aa8a2703ca12fc06b84210872107c1428115037a03e42d3863f1aa604ec0a18a2b059a013446c80810b090456210841f022a18e431d86170c4a04f417f8c2b05de0c4c1848c2902831154166804d056104f620f88d9059a30a41608985061230ac033847105d1045619e833f06d60e6c16182f1185226a461540f981f2168c31b8a2481f31a4425f84d909ea136c28f851d0d1e050406b82851aa603e409d813d022a121431e822707ee30ba113c5e5037a080c1138204890b0cf419f8a2b06d60e6c15389f0844f09ac2b185d3044e115c02581c5083a160405284850d4223ea113c2270bd217c40ef8230828316bc0a086910b4e354a515c33d067e0dac1cd82c307e23142513c41f03ca108451286410b52354c0a0820b073230e2512c4bf01ae0cf419f836b07360b0c4f8c2f10722316462789a985fe0b3446c4555897e035c2aa89a91aba170c2e485c70c6e169c340833d067e354c26d836b073604ec28e83d307ea0e545ce49a9897e035c5a4820b167e16bc4d4868c93a3115c7144555897e0e645a48b6b13a235742aa85c90b8e0e6c2d386811aa6136c347813b0a3a0fd45ce400b801627c24fec455059a119a4f8c399174127262e7857c935318dc4e4400b801601760f28adc8017002c0f28c688017035c210841f0056003c00681e500160bfc62f82f105de26141cd830918aa1154166804d0562186c31e89a90675002e06b828511b21e0c1668c5505820c4c1848c5f00ce11c4174862b0b52002c02e80f893d70bfc17449bf933a26fc4eecc6f03ca2e9a4dfc9bf13b3319c0f28b9e937f00ac25f80d7087226fc5a589c913a339ac32049c993520cf24dfc1e5097e035c4d4833d0c8218dc2d4868d1aa6136c347813b0a3a0fdc63549a986d60e524cecbbb03ca2cda4c8c3050529262626f8534930b108420f83130582260600b82ee92ef00dc0188aaa8b6316c46ae49718b9e17124a9c3ad1b41251634082050c0e094426d4933889a26c22c5c56d1a6a084c27c406b80d6162a2d8c5df0b85162e02780fb9312396c0ed8a2480d7132c027858b12e224cc2d8806b13020354226803f098203ec6ae493f9bee24e62c485fa92670d842d8c2191339162e2c581db0b611a760b585f88d27068470745f9819a025a2d8ce5b04de26a41ae8361145628bc0b58e668b17396c226803f04fe076c2c58d5d0b9218444a9458b9cb628b207dc26f0b92171c2d3868101f6397426d455d9a9e03ea2aac0dd09860cfa265c04f099626140ed8e5b1445132e0f1804e8427181434f404f92ee013c109426589f21a7c302827a809f01ac4f189dd12ee132c13782170432268450380d5007a130413286910b4e03ec09d804f04c50996224826f09b61474131816b0d1e27f2027ca070982112401e80d5048e09fc4bb893912f615742aa82650a3a136c72d868d0d221a4c4ec85df0b4e080c10280fb01f2041c116819d009e16242d8814b077e14ca027c1b900d2013c00544cb842e08644d08361140d09c6210842f09c1084e4ef8e5b03ba2762108c58b0c2501ae137806b12ee084450384cb0412004400f8d5e842301ac73089f1097e084c4bb89e306aa084474089a104de082400880d1003e09c426d851d0b5e1a3c34e4271807a0d5434885a701f604ec04c4211885e09c44ec85f91d1608422fcc42f04e227642fc8211934208440ee89de8bf310bc73089f106aa12fc2fc869109b6147449945f9897e17e2499c26f0a4a148c34ec9df1cd227f22fcc3570c7e184419f8d5507360bdc6b789ea85bf34ec0e2421380d6) (ReplayFast.packedGroup 6 0x35da2aec4c101aa0812242c4850529156e10882948407035410144d98ac613622aac4451c29143e0d18e428a0f06ac6ec432983460ca2045c43f011513d60568e02893304946f04477835637d2206c3fb08190fe622683f888eb094c6e4441d807e25da20dc1a11bed105e13f850e8807100c69b43f9807e0a5201bc43f006d0e8e1d682f0874310fc4d8422589d60892065c01f0022032c0b08092873f04b41dc439d8322062c0b7405580aa066a1bac35b06c2300a1b8c0d500a10dbe106820b02e10cd60d3811886530f1c6dc431186220c0417b8cd48623333417d8cc8861b120403d83ed05e10c2e25284368607028c24a831085fb01c40ea42f38346052a158c1a11bf1080e260820281170b246d840518076157200cc5551099001e2b58e3c800b275c00c8007000a25f402081db03c6283c50880cd02ca352200cc405080e2874158801914360d641ab83531442022c50a82d3089e0142045ca3d0116299a00cc405080616a41a38d9d1442006421583611b1228f415281e512f90ac650e8a1712a200c42208d5d0b92184420282b1058e0e5a158c405052e28541698396855337ec6ae429b80763572149c03d052e18242ef80d50406361c41b428388ae367c50e41c38c1a19fc24641bb9a761632094c03f025106de02584670b9a07120c7c07103a504fe2ca861e801300c40258d62800f00144ba818f0bd200144ba8009000e070c4da4009934a06dc14d81bb13a604fc2f4800908820a0c2df8611137e26d401f82f70529070e19489c68377269400289750bd20aa40dd82930882100c203803f03861724308829505ee36044de42a985261104210844f055226d44de803f05ee379a149c0070526113c4da42a98806101c03982f2853711c423989bd061a26aa149c2c7000e0a844da41bb9a5e26d20c7c6a3137904fe2028403097e13044e18585135903860dd843b1ce100160f28005061a077c4ed4037859e19aa002c1e703ca00dc002840301c1042e275867081c305a44f040db88ae119206cc1af017b15cc13d8d6d17ed022e20186a10a620fba028ce6f057d00de0f289a4800f0b3c4a440058bd2212c00289cd137a001c4e989cd136a01f40c7819702de00dc4e989cd136a0d6c17e840311f100de004835b087a00e431d860f0d0218242bd8283126a10141fc8403073a0e844e1828d1b0a26b40de84c11ca213d427b85c108ea0b84339864b006e0dc41b982c900a20ac201bc405080e244c1e388468013115c4d34007938e0bf42028403080e001c4e1839d05ae00244dc88ff11e20aa446d4009880a101c2d84007880a100c6ce8347084600440704005806e212c00280070b5e0dbc54a855b14fe0d4414d400786de29ca002c037109617a42d7800904fe10fc01c8303000a001c5378a7b069e12fc14c8609011617040db89ee8117115c50c4007860617a421f827f0b5e0fe403380d9127a2a2c05e835b059e143c00386090c26182c69d86150b3215fc175808b1436115c02589d1038a0a4c233846509d6125c08384f7074503661818039069e10743108298817b16bc4b140058b5e00142388a6e800f0b3c21f8049027d001620d803710960cd40048303007217a421f83f9069e0a6430486130af618dc2cc810b127629ec4ae82cf06ea0cfc003800501b2036c1858499011602f409fc0bb1d0d02f631a830e81170c0c01c813f017a022a185c403080e050418588e086eb0b3c49d8303007210fc1a782990c1615fc3048d3b082e0fe4283839f1432012c4e881c50526119c743846509d6125c08384f7017602f4353430b85aa2972085c0371096002418180390bd210fc1a782990216282c30985cb0072070a085c84b006e00241a78303007217a4085843f1cee0a62085c84b006e00241a785e9073a100c085894f059e238a085c84b006e00241a78303007217a421f82990c1218dc305857f082e0b1c23385e909ee13d420d89370216253a004c5af0bd2290452c8a47087a12fc1a8830b08e20e74141841d0c4e161c31e85bf00120cfa185c4571429042e23a83f908ee19cc3258669058e0e7417e80670806101c19c833f000a042c06d83750b22104418589148b2304fc05e859101150cd619a8a4a87470e8c1d086a6866b212c01b85e9087e00e419a863b0c26172c0e189fa866b0d6c54a403790960cd401b8a00866b29dc0338283153217a417f8a8f0b5e2a0c21e8405080636d4527896b06aa0b3c33588f711f21e0c19a8608909717a44258629128a267219ac3350af2287c025896a933b07945004945933a156c4d489dd0b5200e421f82fd12c60b3c14a89450c1927761a7829a935307944f349458c4a2512425c5a900fa063c0cb8403139a26f40b789c3073a26a4425834f136a26fe1b789c6935326f44e685a913860e7417e855b0536100c1ec8902933b07944f7494588e210740f289f48d47100c2038d808b23164403146a19cca063c0cb84030c52169a345c05308b20ac2194c40705ae0334194463f865207f419345839b4e13f21b7c2d71b510db62c1860e82d305a41f8430d8806101c03d848105e50c2e1b7836d061a0c2c35340ab84c214d2053c0a7015615e231dc3030531186e29b82190a6517a620283931525165e0568dfe8b23165c2c845e38ae212540d585e304f5179634584b68bc7363430045d1859e))) (q (q (ReplayFast.packedGroup 6 0x23da05ec0bd0ef10ac62ac855304ba090c1f8853684cb22cc41688af110e093c13241498ab20e6414e88f7095202f41df83bb01da238c41c413382660864130825d048e07f40a48a2710ae09961798697091222ac4168887023e16da0a4c5530ab214cc0fe83bf1026180c5108745056212246d284a5104223ec07b8148826704cc0fe81f90ab2154c29a8537077e09940d88d730bce0c842ed8857104e15a441484090cc2175c24488611152202c4434829891222ba413c869116222ec46488cd141628544f084f48beb122448445db904e03642448903112e23cc4388e31039617d42ed8596904f0364493889b10f2258c70f8e308bcf274c10a8e2c84cb15642a985350a6e07f41f885e704ca215c34b8489115620b44578815110e03dc48a48259422280234bc8cd1416285434b481f96ee1dde0f28c3c84cb28840fe85590aa614d429b83f10bce0efc26987450eee036413288828eef12241584745905636944df45e7826e083c26b44a59082186c41342138ada084c13d42b18ada0ac46d289071242208c2f38854868f03a41a342b184a60924414413383fa07e42ac85530562129440f8133077e14dc1238261102620942544133894a04cc19340bd903e02f2254c8e511d9129644f8489114504ce09982471b4a23ac24488dc826712a425285590aa614d449a84dd026610dc3bb87450c3709246d242b18ab2154c30d81fd05620c9a4b1c8791136245c405c1cb0b2d0ac606681fd03f22734158848f10ae27344b1825d1016289e45784891199258e4e684a5126a0a740998811891e215c18c8811101728442b5880b0bcb258c23185e4939b098449a839906320a7447b42b183f207f41cc8a21077e273414e8d41126a003c123825d13d60ac44094a2588c612da158c6030b6a19a42ff86990562077c0f28c20939b0e6418c88f6937f2424244892c903f06bc0d3881e91cb239441d88dd139a207a42bc8b30912234a409ca21102615b469a42b19b4a0ac442b49ad97f20d545f449718ae209ea446c393135a0fc2408c8cf119a22bc41988a10112118c55b8b85040f0b2c5c5413384ba04cc10381c10615081e12e820702651a5e4588835137e1a5c446480b916220d44df888d011225c2179c80b102a206440881a301120bca4dfc8b107ba20d242dc19d028d209630185731b7d20366e08d6a84cb15b42758264826736ac0998d98829315b40a4880c90272884139827b0ae2216a406c6690b6a36e44098dad10190ac62b68db9104a0ac443f8893137e226a412c56d104a20ec4df885490b7094c42d4a219422069c0d0880c90af215c158889c9293116c4a44331823a0cc227dc1ad09f5287e1f387f68d6313541eb86b081db363c18380ec89f702141ee8d788427084c27d41c780a6071a43ac0a3014221d213bc3c904ed286e0d7841085e70f741794a1981de0d2a4a2c053128905362da814c935b15642af89ac942f0b2474742f3823e0bca072c0e5020128562b5856d119928460d781a30352202a507ccdd19960b3c57e48e3878e0f644714a0b919a06a440d4a019032067441949f58ace24c2257c3e707a6240a216c42d095d27c668682cb1a0527be037806d033527ae23d81d293cf01e40cd49e19c4636e24b8c5b312e127761678ab293b7010404c89d7803e04024e6c56d0bcd26a600b82c093130f644c4463b87f618ec1944697935236e2287c3df1ae2143a2d8c5b109f517b623d81d08bcf094c07b83e3029116de07b85b6844b08942f685e70cd216b434b840d02320d7c27c42778802126428589cc829306740a48d3484af03dc0d3825707ca09dc0a4c5ff0c0616ac2da8148934b041c27589a493a704ac4e941338266074a257c431095d274e2ac825b1c66274c0b644d9835213624e9c47b031d05260a48118815715642a980aa939b193c33a430b89520c2a4e3c56309aa13e24e1c015004602624dfc4630c6914fe1468289071513fe62982cb189513ee27f853f09f526f604482b0937302dc0cd42f385e6102a198c331077926d60d483d506c226224d8c4991c1613d24d6c3bd03220e3a4d5c1a9020e26224d4c663011214344b849a787da37324d2cd4b09f126762b584108b6716cc20549899b66102a4bec10d06e50bce2d982f2827f013472b813f00c51a8e351814e92ef0f7c12b8da492eb041c1124971834625ae1278d8292c715bc208495d820e04624a8c56f08112456127891491ef339447b494f859e0b34620463d809a18f47474949856e12ba4a2c459056924f617b8678825f04dc097834a927719dc69d814e926f25c46ae446184be14da0a7c45908c105360a68179029d24d62ac85531311245608f85b6829306040a44007906a001c46445838ad6160a489c487116923fe09b824491f3012c2df45cd88ae04f42e6846491ef2c745878b0891c32c4459182c91619236e02b837f0585212e5f58375180d211e27581070d4d20de2b5878383521042356c2f70cd51a8e2e9861d1acd1a860178ad08d0b08d40ea464b82d6025a31ecd9500c518ee28586ac8b07160c208463589d613f2313c62718920bec621462785ee0c0462d45bf8066018c2c7c58f0cd516c634c86848b5f184401b45a996e20bdc5b745998b32310c17f8b408b330c1417b8b448b2301c404a458580660b3c0ddc04b027a06ec0314315862a) (ReplayFast.packedGroup 6 0x33f41aa8d2a954b2a7c55287b307921e2a552ca9f07aa0f043c34a9f825a388254dc3e107921ee254cc2cd19cd2a265168a37850e0a2c0768784945f39146f18596945b03344dcc023002a02524cec3c30f09265605a8d46930b07ec0e949539bd620340b7424d849a1ac21d8c56107620c5a127c11f07ba093c0448a888d0f27bc4dc464989920d2a242c447088a10ec6254205898208121b9c43f08ae1212094c44d025100ae6a0802b05390c3e0d6899c821313a4084849501460c3c3248372853f0eb4158400b80160c1414f448180f612040e94317899a0d2a03bc077062e0bb214fc1e5184d002e005829f101a07945d5429f85fe0b5c65b82d700162f5416b8307197e18a416b8dbb08721084211895319820b5c163829f05020bfc22a8cbb19862bc44ca84bf00f628b40708c8e853f002c17f829f05a20b5c657429f853e04544068bd0853f20345e94115930a0c4c69f800d001e39b4160400b8016004469e84211a82007c34382ff022a2a6466041158016004414f400b95361a1c07982ff060e01f408a8a9f145e2a9414e8a831a82002c51b8cb4954b0b5c54f411595361a1c17f8307145e045454fc1e51859045634380f305fe01f408a89d5146f108416b8a371a82003c01582ef197a32b418482cd153d045665a82d7053a2a0c08a8d40945f365c5528377145e33144fb8cb8954b32dc4fb8cbe945f28bc1668cb113ee32aa517c43b1b2e0dac51789f7154928be21d8a2f19552a966588a2f945e395a54dc687085e108c69e829d001e2a6a54fc43b195a28bc0a04a9b85fe26564ca8a9988760b1c16882d7195e32dc1778a2f061205024cac2d719811a1e17f83070d0e2652514c4c913ef0eb41a54995853a35042108af315da003c01583a315dd1a1e16b8af08ca3113c163829c8c6327dc3188a291cb607944ca463183b627da277c40509dd0eae044869282fb0b74285812509320eac328817d0c620c3a27ec389058912de2b485ff0c021a6434384b709f92a5613581070b710f4e2b3812107a61a4a1d5cdb91c220eaa549c2d50639279e0e7807513cd1d6e2b78d8a8dcb1d743ad80288dc71b94371802893c7069c70c49c9837e07da0e2c9c9038903ee4f180fb03ca278a547c1a703561f1a41fc83f11fa0f7c47d46ab83721aaa19fc2f710d104c606b8359097e0cfa078c13101e12a2e5008d6d12e116f605085bc9513068c6bc4a8585a62a0a21ac1370a360902213c427086a1382541c44f053929fe28883bc94f704dc6ee45158a2a145c21b4a7786ee26da359c4490d65275e00789d694e707f404b400188020ff40004a6f86b62a32528c03914a2188414a4a4185ca29041f44a6786ee29b252ec07300820252173c0730129000630c857b0c4a182417380010529294620083fd14a129661ad83e987fa0fec1f446b386aa0a5c3598a5587fa0ffc25f83388cf30ff41ff8355097e295433c43e98a460fa252ac6b306710b9620083fd08e20b92156c40107fe0ab2528c06705cd293e3598a4787fa0ffc06b833a9483185432b4a3d809a0aba175c47105d528de1688984945f15ec516c67709123a3a040c07b010128ae00980210129253e64b8c9d059a2b8a05fc185017d13fe515894f09fd28ae56d8ad105922b4a513c2371c49133626784cd0ac128961a88c44898f0d5463044c5898e13142b04a218356286612a8d34942b06ac1248d3483e302b40f845fd8ae617f2508c27b030a17fc2d58a0a818706ac72380c2941706947134a018ade382225bc547096d278622e856082f3142c0bc49d3869e0d6c69345b188c616c42b48a24939b072c49a49bf9c8e03024d3c12b04b605c24c4cd0306a633e2415c82b1a0d258e0518e4e901b01146a045e58ad217922fec1af101905e612481cb0ae2125c0bc81ef02fa060c2fe41798bb2175c2f885fb046205e46e349358b2e380431985dc922b035c06a8ca68bcf059c2f348e58ad22852471c49b1bbd232628889a6862b11e418a489784be38b2446c88d03ca077c60d488d96ba076c5a04825904a079c0ee81e3167920964128b3f03b62d6a412c1e5104903966d083ed01c9221e08d8d5104e5196632c860c90d3113401f8de690af0d645bf48399156094c41f482b9a4e0d5c603482988820b34026842c904f068c07b8988904b077c0f38c188b6f20942db45338a6630840ef8b48904b077c0f28acc90272ab41648ab690230b3c1658d0e8b03069c2c0477d86b60d3c58c46ab80a61aaa3b9cc6117720d64636477180960134608474581aa035c57746a58d4a2afc561835515911a96352836106ae2c62352cb0d06b22c1a34bc4c109b5179e02080e48bb712fc26d45b7954a076c550453f809610b2299c1db16c1129602584a48953111c21d8c66894b111c216c0311aca3572179c03d06c21a92158c4d11431099601d8abe82f7111c6ae4149806639dc01b413389be114205eca21104902ae2a98559017a098429b83bf015607e40d885e71ae607f42af8133029210b429f8321139a1dd43b8877d0ef21dcc0bd8746829307f40fc813307320c84216413983962d7205ec1fd03f202f42168132817b07f40fc855902660a341458289050e008c2128027138627ac19082b1017a03b41da82650272052205ec32113860a1c05e88110eb102f61df8289050e0a2c14680bd111a)) (q (ReplayFast.packedGroup 6 0x93609083d104a60eaa0a6c10b0e9a1474146828b14f60fbc544410b829a122c085424b972a33cc17f8b86844f2b541fb86c502ce18ba0a6c6d502161e143c580990a0a06bc1264147877e2a7c54d410b82161efc08581470e16053436a873f0f6209a41fd856b044e1ee41e08b110cc219c4247824b0f461bf43ca83ef04ee2a9418f877e844f1b542b583fb0216051c385814d0e7e09a454f8227077e1e8c20486610ce2092e24d86eb0e55089e08581470e161e5436a87bf05160a34113855915c61bf439581d70db10536145828d0a02142c11387b8828f042c127850504a2125412782510a0a042c09d824b07ea0ba4219842509c21b540a6824f04a21b542b18505023e1ea40d1850f00fa051a0a6c563050e0a2c14684d51a3a3494682852705f20d5c0a686a8849f042c09d824b05d209a436a8023002a1cfc3ca87b90a161efc2b583290c761984247864d09321e8c37e824e85d30ba41f383e30f610ba63ca83e50f09092e08582e90a02092a24ac6d50f161e543c281a30d61093e0498147821604ec1fb86d5050e0a2c0a3424b821604ec1fb86d5050e0a2c4e181478eca28dc07681a30f2a0944358410b849e051c0858af3077e0d9408e81fd161e026412586931b4a02243c5424f828e042c146840303fa1bec2448706828f042c57983bf06ca047414684030daa051c38286bb0ad606b46dc866d0dde1b6c1fd8a950de1051e011810b002a0d9408e86d5004e007424a81470f161b242b581a318fe163c33686e307f62c620a3c10b15e60efc1b2819304521b54127856b161e12840a3424f849e02620a3c6d1010a051a127c24b02162bcc1df8365023a1d6412786d0892b042c1b2811d0daa1ea43c286cb0ad613ec1258098872b0e54327440f834e25c209cc28705160a346778d1106ae2fca085c10b0f4e1ecc3c383d50c360262085c10b027202620ebc1ad061e021c70941398c360f044ce410b82161ea43758723004608a421881d70f160f24143801513621e74191831f0da21de41488095010e04e20becca103b63192085cb0f04d21b540be82770f0a1e2c3c7865f0f0e1b241fd83c10a16042c20742778daa09dc38d8ae309121eec3da87250da60fec09280a1035a0c3c336873d152a1bb213bc309065505f6393871b04ee1bac0be849509361c920becb0f02fa12243da427788022c3c13486d50f0a1e2c3c7865f0f0e0f04285895102171984085873282fb09dc1e1817c84ef09a436a873b04ee1ea238dcb0f04d21b543cb879d0f3e1e641fd83c10a161cd420484eb0cd219cc24b86eb0e351c9e19087268dab1e4436a84890f8114f6571853c8dab1b5419287278732193a36ac6d50f7a1e443d683d5035a102c333859f010e37d43938ae31c8a1e82174c28b051a0ef417483b48ecb0a1c14580ed0f151bf6144828b015d0ca62b583288ddf028c05086fd15c61bba3adc1ad0eb509e60d785651b8209e239dc4eb0e751b7e145828d0dbd1d8e2758975040a13e23afc56b09f21cfe275873e815f02bc18e458f814602842c7475d860a2e323acc0830d25065e0cb85608e87079461c412b825608f21a0c3ff07fa0d02362c28705161b1468046f78dee33b417f8b808e2b008c00a8e888def0bdc1828b8e8dd3170c0bd46e18b4211da356c4450d591b165d082f91a31197e24b84950b1f1c64571878080cb163c03241c788b2071a327c023086228b429986eb03a518be143828d06d32f146808c0106ae3482199c26b04da1c3204cc62f0dee0da43758715004610c4143801505160a340e983330ece29ec3a187630eba02640e5829101122d72199c6eb0e2a0ccc3af87690c5e1bdc0d18027003a008c00a83c7081619843168aee8667193c199462f866618bc3af864f86461dac244875c8c5f1dd43b786eb0c5e14f43a1462f8dd61c5414587750ede23243b38769004e007401180150dca0f0c4d8453d804610c40e98d0a86d30ccc013801d004600543ac83210dca1da41fd87750ede1bac38a826d051a1d7c05683690ece100c57983650dee0efc08e81a308161984370858886d31d7c3b487750ede1bac38a83c305ba13d44d8862f0c5a1d0c327866106d21bdc68581c912690da632f853d06510cce37581ff004e007401180150dca1dd43b786c513721ba4517875f09420c7c0c9818d03321d641b283330ec50d96145828d14fd0cce3ba876f0ed20efc0d6840b0cca190c148836905120a343b383f1164a05b457680f30aae0d941c783330ec92c961f8877504c21dba576c7750ede169e2ba853486d30efc145828d09a614a42988369077a03cc2d34a2f8ed21b140d686eb0e2a0a2c14680871bea28bc2cd81cb0c5a1d0c27a8aec8dd326e43744b23835a0302577c4f50dc91dd6245875c8e8f06b4398cd391b711b8639881070dc11bae0fc8aee8dd30a1c14580ed0eb91b7e3748a7b0dbd16ee145828d0e8e29ec3ba4147833e1e743a886eb0f5210040518269023e2c8c2dd81469647041c39d4b19952a1cca588c56b08112c3e58787bd0ade1f02587c5690ad61eea579c28b051a0cf2577c1fb15c60caa500c59f0cce2802571c4ad15c52bb653d876695c70a2414580b506392b760c8818b02e12b56143828d15692b0e691835718051286144828b09420c72552caa5058e10cc2128287051a13841cc8ab59a3e) (ReplayFast.packedGroup 6 0x102613b8df5010e1e4a012c27703960a3412385dd0bee07bc2a28dee80370a34123802500360084009848b0dca370c3c4440387b6369202ac05700a9049e093816e87eb061408d43e584a636921e9c5110a690ede235841308d10eae22d89e0874f35140a74015802a1452047c015011d049e00a81268617005418543a5802a129a04dc0150135043e00a810e805300540144395802a10da1c7c1db03ca2d3a1c6cb3b03be30221b3c1a7110d065e0ca819686cb06ac13d42f985f229420d7c1af15150c8e0d4832286c715cc50d433388ba13f2194c1af151d04561688114816300540f4827701610c96135884686470f54205413f859a04fa174c56d0c690b8e0058b6685c3092c33242dd8e82047c37a429181121b1a146c1bf104a0334515428b83fa1e3213ec2c505b109de13b81f904ee09f4117c1fb0655088e117822104461a9a144c56714410a1e3d286ff0ec21ebc04183d284fb02d425689c884ef1c5c13b87130e4236941ea871c84ef1c4c12482550e1e093c394425186fa0b0a08ec1370239093e0e081bf04ba36aa125c4eb020e16ac2f58699023225d427c824581e63902120c241047a089e23f818e844b059c100c0731bad078622b844108cd053622c86aa828f0f341f283d9125504e60d181a1033e1faa08ec1c1037e146c122410b877a0edc28883f68133026457b82cd199d026616582c916010216224829680cb03344124027859e327a00ec267024224fa00ac015010a1bec0428785004e026444b8201003a047436a8065010a1cca032c1a90ad613ac0838224804f02140858748802b02140858749004e007400a813b020204740d486d50ad60214143828b051a29ec3c283f101ee0f645fc8be906aa269439940238066019200ec085004e007401180150dc5026604c811d810a1e2a04cc6d5013205341eb8b110cca1a640858139023a1cb209cc6d5013205341eb8b110cca1a6408e828d051629ec39c86eb0866109427081470daa15ac0a6809907ae2c4428186610c5a199432186690cda04e4200827d05120a34199870d093602b470088e30ce60b8c17084e309d213942738737071e1b7408181a90b720e9c091836306ce3234222803d0d5505360a386d501320a34145810b0eae29ec3dc83c11622199434c875e828f1b540a380988273026436a8139028f13540a34139810a1e2c09c8147810a1e5209cc139010a042c145828d0e9229ec3c341398daa02641eb8b110cc61a0c2b5813915c610cc21284e1010a140c293814707320c7c19087190f1e1d6c364414783c631a209cc0990daa1e8c3ce83d71622199434c8735023b13ac4e34099810a1e12049c4eb09b1021604c8093010a026408586d508661094143828b051a0474270813907de0fdc53d875709aa344c6798b9506ae059c5fa411d810a0264085811d02720a1c145828d028e33ac679835917c609445be808903ce332412e82610de5051e145828d028e344c1b08bf104a21d720a3c28705160d541ab8bf504a2092a09cc28705160a346778d1106aa347208ec0850132008c00a828b023a04e410e8c5b19aa07846af8b90823b0214143828b0a62047466482870516079c5168b7c823b0214145828d023a0c145168b8c823b0264042828b06ae04741828a2d165d0476298808505160c141288b4503c62dc2042c099010a024e1df814d15e6051a042c0850132042c36a828b051a024c1cd8a7b0ea215ac20486670b3e089c127874b023a0a4417c85bb064a09da08ec28d051629ec08584030de6068c1b2811d0a221b542b584090cc61434146828b14f61bcc00e8287002a38ec4e1808916ba07740a542278daa042c146828b012629ec3a8856b0812199c2cf8085013210cc21284e10eae1354113839905fe0c7c192874b04ef3914360424f810a0c8c571810b0daa1b040eb871081eb13ac27c409d810e3912049c0850216027404986e705ba1b7a049c085013a03d4049873905ba1cd207ac7b305ba1e7204ec4a103320c7c144828d07320e341ca40938daa13ac04284b10132042c1438289051a15ac20489ab0cca03d42f586990c9e1d8c31a84f90732178421e835906c20b1c2bf8e8f19c5021604c810b0daa0a24145828d09121d4c53d87b507fa0f2458787bb049e1cf413584eb081219843368085074a0e9c16e86710f3e123c37e831d0da6027437681ad1529021636a809909122c3c3dd828d0516042c3a98a7b0f6a0f2420486650d32024c2f5873d010a0a1c67783ef112e08044ba86ec849f122414687bb161e021404c828b02161d4c53d87b507921b5414384090cca1a640498cf719d60fbc16e853d0f3d024e39e84eb0dda041c4da84f8810b12243dd8489051a0a2c085875314f61ed4383812101320f2436a8023050e00542b58c7f07e2198431686eb0e4a13d43cf827701261b4c127808517060d5c34d427781321224146828b02161d4c53d87b507920a1c190877b05220e6467e4251819a1c520a3c2e907c2051c385424f850e0a2c1468d1119ee0be45cb414d87aa0f243d940998daa02643d58569029a1ec4085874d049e0944375871e84a32a243d483bf08121984316828d051629ec3d384f50a7a1e5a127c28d0516042c3a68a7b07e2270c51b40998daa02642b6814d0f620a34145810b0e9a29ec3d380230862093438089851a15)))) (q (q (q (ReplayFast.packedGroup 6 0x3a34104423b88fe289c11d81d48d4f020421a8e78899b1334110469b869e348234bcd0706be340a349c8431162241c4bb890e838b03540e24687831605b224cc2c9093106860188d5c828b10040a2401d834200722f4c2cd0bd10ec601e83b081530f7405440f58ada03d2342c03f1c7d0cce02b83328d070eb421082f1003e108c1a541c58372071200ec3fd0039052e22b814a87cf0f9c1f088588ce719341f3884c8ce333f4680835f17cd197e46888af07c2230228ac3530a2a33ea075c0eb03350f9e1f183e71245095e485884104ae23ea11dc23b043d193e1eb88b48c8b0c1417b8aae8a1f223c287864505d9193671c864c862f03a418b464d907e0f5c1ec88448b770f6c1ea88c489df13bc11045a78aea097428985a70a6e083c2dd84d68c8715d429b408d8222023231ec5130b4d18ee2ac853681fb03f407f80288c5f055406245198756146230dc43d0861140e4348c3e86cf041c1b344e19156370c47d4287850e1382278c4f10a0514ee29d81e30a76076c64a43c18782214a2a7c54f03b6078c638460783b607945b145e9888217a2300c601159a0774567460183b6078c57045e9806218f22f0cb490bbb078c5ba45d1883e10ac27045bb826e0fc2131c263041614d22d4c47f03a10536140814c8ad315a42d445b99696077c611458f839e131416e456985fe34c21e9c3f107a60fda2b1c3990a650a8e0f28ab284df07440e78421054508d646e8da5113d029611b856104de0eac2b08235014915860e881cf085226a22a5c8fb01b222aa2a2c89f0bfa237229ec0790d0912861af8b0a811f128416e408d811a023a11bc47f046d14d628d88fe89ab057c26a44c5802e1312295c15505220d1c0068094846f08dc0e842898512365a293c261012d146600282c289cb14ac27242078a32204c1678206800f001c469451d8112001a28ccb7b170a0b34555451586ba0bb2287c2ed06c2223a277c4ef09e20e52282c3611741140e15d845e8a030b345c444fd83521f12266c429099913ee1ab8361173513b614484e981d2365a273cb2d16720d5459844e58a5e0882271c36106be33f226cc4d917d62b1c1658bee89b3136416782c91581136655f82cd17c113564af809502260a4223ec47d0441133621784f2898b007c08944a7988e2edc1ae8c64894308d40cd445996ee11645b7440580ae101224fccdb06ba2f6a24cc033087e18f2013c94f0932009c572449985920b2c573445d813211746634495973e27745c0448f86660e0416c424180e209040e7410b86f6042c1f84171832606340b8446b82c2055c0cd425984b20954129884e85bf00cc02582de84b3231412c883088d30c246a14413907a094c45142df80c616fc2c6841305bd119e021859088bb334c1678af888b70d840944459859e2aa221bc31d065510ce2e58e728863012c22b8e9081c70a4404a40c981c600a2062c0c9018a066a212c44708762d2a204c0e70225101e225829a8767101c0ed81e516bd065e1d98196877700541dd44079686077c60e44058712385a1e6c2491b850f1e12182b0816302c40fb43c5859e04a21dcc4491b610ec61b0860716420212176c2ed07622ff41ad8be487630d3c1a88bec85db26b4602405585de0bb423e83b8800b001402a43ab800a0eaa1a3c0050d0d0cb600283b0862f001418b42dd800a279a160c005068d0a4600289ee851300142664287800a1312141c0051c6903a600280e884cf001424f424f800a146206fc00501bd08860028560833700140cd40a5800a015416040059b3e0014110896713f6093c05285e9089a101c1418e730b8a15fc73f832a814b101c05285e9065639cc22084b10b8a15fc747424f800a259c4fd80b9049e029441485e8849f02e4110896713f6113429f8a1c800b08844b389fb0bd2101c14180051ce6110421685c5017215fc23284b1065908864b38405080e0b1c2e885e8837f11245e440e1897e03820dac44b0d2d052e01d8dfc828b099c0518289035624e2090c7fb078a1fd208ec8ad078a22d2054c3c707be2412002c04b009a0012052ca6305a2292a048c00d135d00966a0829d001a107c1604021814637fa00dc4ed12f9004e146824704ee006c08e86d7049e098436186bf0d72068408f80130bee180c6ac8dee802709dc01280a501520474146801b0dae098435c824f0d7e047c0e586c30342008400980910d6a091c0e081b5037e16d40908b3d16b2051401d80d50af21ba2090c11d00361b5c146826105221ae2012c11d051a006c36b82610d72093c35f811f04ee072c36181a1048e09b401282730d6e1af42fd81070bae061c2a581ee823b09dc050828d048e0084009811d049e09840488121029608846f886f884430a3413085730e05067e0e580a10bba180c212414b851a047412782610042004c0488121029608840cf860284430a341238dbd0e9d067e04186e104ed052e041828d023a093c13080210026024409082770142047c37080248243048413b80a104da07040df82dd0dea1d0404181cb004a25fc5ac8b4f030e088439741218356067c37a411d803604740d5876c823b006c14684090eaa047412d87b70e120484041876d051a091c14386030b6a052a143c28d048e09ca0a5c14b079a0a1a204c01b04ee02840e5876d0812166c2cf85d70c0210960f785411429) (ReplayFast.packedGroup 6 0x6612381fd092614cc1cb837d06ee139419e801902b212bc1ef88350a3a22c200cc5fd07be15c400c846309fa15120b1c5610ac5029600380cf019a07e406381fd0aee029418c8563046e023c202822082b304fc231814d8912151209fc489116502960fe8577014a158a085c16305ba058c1414007800e07e4066821f019e031c412807902c61204287811105ae04fc1bd810b0ba214e412c413f8726143a088c3990a1d016616b8532800f033406781f9018e082c00380350172053419082d900b2044405584e507260dac1e5808f027d044616c8047006a02e41fb8e3702b20e4c1f7836b06f6044409f82371c7501660a682d9006a02e40bc805904c20e4c373836b05da04fc1bd808e82f303b46a1888d0766124c2db8489093101660fe86cb090e1a4c1348058829b02e41cc814d13b21adc0f28500800f03341058179006a02e400382c702990c9e479859710e1053601a85330952120419381e5182630b46348bb7189e316426080d500ce11c40a6432796ae2acc29f8b48800f033c06680c703fa0c9c1238533046e1204047826f015e064412d825d0aa6376c26283f306d6001a0bcc2d7073100662fe887b125205e444e400783fa02e400c83bb0d9212240f28006827f0ecc249813f0b6d131611b808f098a1a5c26681d28c3700bc30d44e986f613a2003c00707bd1b264978da50d6109f6190827c8017002c5534645912e1b221dec645077914be297857685d7019c17546f3978e322c1ab8c7c8de30b5c6f546ef9892076c64d46ed99a22bec61b882919b11bae63581db19451ba62978d688dcf20e427046739146370c475465f9542079c567464f83c62d02303c5b7111a0b3c24945d185da03b427040079b4a001a2ddc4810156097418e81d10852236a1b6c44906d916e62dc8b8506022e8a2dcc307060a340a293c4930b6e0b341d945178876110c63743b59c9212ac0ea8517076912de23184b689fb20ec450824d11d10f7e1ef8906899f079c5a544938c0e16e203cc19b01ce01e21efc92d119a249c42a88e504990ca619483de891f0ca424781a50fd5123e19483df1031112e3f180d90fed10360ed8c9087cf0c0417b8bf2877b2c1417f8aaa85c3197c2dd82e11155047608e83db07790b86327865e8353036445a8815116615940d482e087bf06b427e42e181b2103444082e110290f3e49183cf12390e76256832a82df01b405b41278fce17f43ff4059808e0e740b78059024d0f461ef83dd0ff50f0e3e787cd07b61f421dec11d0786232a054c5d11cc60ef200cc0a900310486090880107ce1fda090c3d102410f9e1e7880884af19cc326865f07ce095a00ac22108be00521e8c3db0786200a158c4cf05610f261e183db123d08e61ea83c907c224aa054c0a907a101e603c82388343112c0d0428b8ace28620e0c3bf01d903260e080c884d30a2c009422384d2088a085c19102150f2e088848e828f07f429340198032051c1e544918922124c2e046c18bfa2442096c12d0846366a208c6c108211b9659a8ba506b22e5a371c1f703fd1b7e34b822087130e240cd46c183521b022d2c3550bb512be49685fd11a508fe11f8b16871725241c543d1895e0f420c6c15d063904b62d2812d031915662ac8445189a10f4625419786f60de40cb44ef85922baa1e8c90b07a224aa1d1c3a309dd1b6e2b584f88d37083421a442b806600f455d43bb95b2314409f8c6a831b366c2d2842b077505b6549832a82bb064c0c6816c82a705740a9819a8b7b12dc2074559888a112c2208d06874715641d144c7898e16f434d44cf93a6133a11ec23d15691a6e5128c4c899f33e41a88d06898f31b42638c48856334b468183551a4508fe3be8b0706a22c3211ec23d06b61b6a11ec69b1a0104be12182b1047e08f4267812e8c9f0f5432743cb90b20f2c42846dd83ee0caa339c673107d16f61ad834f18c509b613685bc8db70d4467a43c7878e397a36ccc3b175a050c59f46d7812e03fc0ad80e2868f05840ab8346875320ac1d48bfb06aa2faa36ac8e1102233a41668d06877b00541de44fb8bfa23ea273c4e709f6215c5c346d383d21732368c7f70106210212cc2ed04b1136e0508e04857f122c26d42bd857a0afc2148980865b0de419644d582b20fda04ac097012a005c26a46cb916a17f448546c9886a0fba282c50516650e9e1d3868a86cb0d946e284768d8f37d440746c5810e02243e78dc30f951b0e2cb8d93106d1b060d681a30f8501660c98058870f0e1c27446bf880a0c7235ecc6503ca2e7235dc53107ed009e0ed80268b5f307c0ef8b46832f065c0cd4585827a16142e980870b5d07de25681f68d730bdc68a46878d0e078c0ed8c928d6f2b5c1668c4e8a03140455941f7816a07da279c221075613ca35ac0cd08cd1ac648988b08d5703342c846a98606028c63c469783ea27aa343cc2103ba30e21e0c97104f623944964147828e0f5c1e0449f893e332a2f0cb8503ca312a287c50f0bc1095e12b88208a2b15b471585968553110422b82a88a1f079c3a143cd915623ec1e6889482c70644343415982c605640cd447d82be05540cd40eb807a36ba073c0e701d50e8e278809a85db143c176835f0a290c5e1d1842f13ed065e0cb831685e311e4178437590960dd434b447988f211f21bac84b06ea0d7469642398472)) (q (ReplayFast.packedGroup 6 0x10be0d589be885b34bc16c442387ba0f9220cc8770bfa2192206c2c116750ece703845f076510260268bc2880b2ccc0f28bb682c731840a18bb4809f013c0b14077809e01da0ecc04f03b10c4602783108557013c15543f7809e14aa134c04f04d104060278100811b013c046410b809e042a04ac04f012900560278014832f013c0cb43f3809e1352196c04f06590e8e02783a287e3013c23540e3809e038a1e5c04f09e50a26027828885e3013c17840e7809e039a1d8c04f08f90e760278478850f013c143436d809e18ba1a1c04f09c9031602780c4800b013c0024291809e0a42133c04f04cd037e02780de8443013c110419b809e066a192c04f09d906a602781a881fb013c0a880fd02b60012065c0a30195092e1ae824a85e706946f642bd834e38320cec19d12b905662f2846302b103c61a180f085270c4c15e4149975a05240f28b2a829305245eb86f117b5052655e8bad17ba05240ed8bcb17ba0b3c22282f709122f6424086d3177d092e1ad833e846324ec1d54007809e001a05fc0610b5a168405f8a0a83db128c1ce41bf93c60cd20dec24b0b3a0302027c631009e0e6207dc4470011013e02782d70c6101ae27586da809f013c07d81e51295013e07d806b009e250207dc1bd01f6085c03540fb9d0a25ec02580fb006606f40df82cf03da02e403185950c26085c10c842d13420a6450341ed81f63a140df8e5312f60b3c01984b107ce021c21841bf83ca280a0dec4cb03ce07944ef418785aa0e6208fc3610892168a024c443098200bc1b6829905e6148428f86090092182a053c3131aed01a61d6808080930ec40df819d0bbe157408f8203098203540de8361007a09fc053823108e6170402483cb08a60c92024c04900d215e2053c4eb04d6041c06a81bd007a09fc2f985f70be217ac34c81870cea0a4c31a80a708a612cc23781ed09390f9e167837287bf149468043cb952a1a7c31a43c98ce2138c1ae8d2a86db0db404243c1810210d4255410b82ba042a16ec5d503c610320c0c1810cc6143442d416389020b742d485ed02c608820cfc0870dc2067a1ddc16b0d750ece04d8536862f1a0c69e800f00220c5a15fc4470c6e1a341e042b5856a1064347423b857e0bdc17f83b307722e140f1849316ee0eec10c820b079200ac6a0829d1732003c008842108460d2c11d81d50a7a135c12d8dda87930b5c5cf43bb9b6a2e7a1dcc3b3057e0bdc1dc83bb03c61a7466743c18916176a1ddc3b307721bc40f1869d19b90ee615f82ff05ee0bec6818ba30de234a21d9c2bf05ee312c15f82ff16961bc463342bf98ba0afc0f28b9286b312e419742bf819a025c15f8cf10602346c0b58cd703c6317215fc6f11a2d064e22184bf06b204c431b868d057d04962858124811f064c04743ab887e285a1cbc04f0dad0ca61ea83c8808b01146e941638abe058a116c329091d088e1168222872335ac1e0432d865a0a221a8c6e506a20cfc1a98b9a86a30d441af8b30868f1dcc1a38bbd06a6318a1a3c35106be2ed2074c0e90ad615b445040e991da15cc45240cb835a37941414077941a0eb421780770696032c074433f868e2fb419f830506022ce460280cd0c962ef40f18bde87170b541c4c3130c7d0cfe19f8bbc84230b2c0a782110cd50cfe1a38bed067e0b1c434433f867e07940668b38867f0cfc1974387859221a21a3c389177a033423381db179d0cfe1c38c0715922ef45f682cf03f60d1c5e78481067e2fd21c3c38707130e4459c4387868e2f3c0fe8466868f076c5de433d972e0ddc5ce41d9899213a20cac1670bf1013e5218e5b096201f43188217032a36d407d804f1266076421d897b08ae17142bf8465059e18020cac9df03b6288a092c1251c3906463ff8da50fcd023e0c88195011d0c461c48220858307940f18b50855702441a3809685330d841dc410993fa3a3c0a08e57021239f2142c31305b105b60b6832e81d70d5c075428381822c8c247425784ae0c4213ec51308c109a61be851884b30f9c5f482fb17c5095e0f18626835313a40cd41798cb20a620b9c4630b790236146808d1a65058e0cc86be81c30a140704153834a01842b68a110185040651386de81ff154c31d40ed86ba0c046f440e5842e1a6a067c8750181031e09e8b0880331ac4245801880f30dfc1cb4057892e16c2022c47f03a5001e003820d042e03340fe80c703f2033c02280ff104a1a9c07681530c8a073c0e885ed0b5210842178d3d0202039408882c700f2015c2b481e30b31015e05c83cd00ae079c0f18695168e0d545a040578ab21bb402b83550a0504062bb82ab070e0882076cd3302e60b72022c1f9000e085c066820d008a14e44eb8162808b001c06380cf01be07e410b80cd041a07f408083f7008a209435380ed04ae06a44974163904a073c21a83f082b3151c2c140a585f633b202bcc3518e614fc57b401989122352003c0c703f2033406780070032015a03cc2d50a1d015e412821f00f2015c204837f0a1d00660038019019e03340fc80c702b20b4416a824703fa14cc240808f014a064429786e90ba20e14160415985aa07f42bb8533014b0b4416a832103fa08dc04783ab00ae0ccc13e8221070a11ec1c54019800e033c06681f9018e0294123826104ba02ac0b183130032023c137858f0b760e141b486f709c1) (ReplayFast.packedGroup 6 0x4bc523808b06760ce40018415052e0b2c4a3821512a904be32086390b96185c079c2af12662532042c40107f6064c47983fb032623ec1fd8085025e1b441908821108203cc07b8399138904be079800109a615240bf83fb025e05d412381930886162c484412f810a04bc100808503ca27a2097c1a1025e0fec0c988dd02f20876165896c834304bc04283fd07f611ec1f681a1063e0fec4974201830e0eba079c0f303260004269817f0a860fec4108883134a24220d0c12f010a10041fd830511e5064e0978305010905e6042812f00720b2414d412f82f20004328812f02f311e4042412f825e05e416b89f905ae0b440c9861f009a29820c9c2d708662a420bcc2d712c904be541800081bb0ab4026896c8117130c06e8340810b02144b98001043a25e40f18986810b266c4cb8085133204bc4c6817913160d740454179800205a616b8a82825f265c042899900020b54097835306ba264c4c584c906ee1abc6f9412f9286265c16a8085133200040978a83131504be167840111b2237c17a8313131d0216000812f010a262a097c12f06ae264c4cb899b000213240c3898d05920ab430c8625067e263c51483ad068a007c1f783790a5a0bc2097c12f1285022e1648463011504be097898d030e265a097c12f13160abc2bd86090116266a097c001010b05a4541400188020ff411282f900020214097897312f2266c4a18e730b8615ec31b8141131a0b446a0829d001a107c161813113260ddc4cb416985ae265a097c2f9010a00046da8996810b00043788001008635041688401152225944fc845f14c1013620083ff1479000617c8225000202140c9804d025e262c526835f136627940b485c3034105a630a8a5d147e0bec172412f809a064c000822506b60d545378a8113fe06842e1857b0c2a0abc19f829314c901360c98225009a00cc0978001009a064c0198179010a0804020816905ce29d2100c001009a064c0198225040208ac14c8637056a2954112812f151a2a040b48293852629d2115c001009a064c01982250b86101c11542b5844a04bc532422b844a04bc4ff4201844a04bc4e5404d810a000417c822507fa0fec4c58a4d0a46013432b8200809b0be44c5822500022934291808507fa0fec02682018d120faa026c2250002293415f8a3f05f2262c042865d0d220134100816504550136112857b0002293415f8a3f032610041fd89b3009a28ec1898910809b10041ff804d0569064e0c98956857f0bec5204193800208940c9835b12d1064e0008969129a089401f812e810b021406682f91285021600082f9057e0be4112808506b603344cc4085832600cc1128169025e29d41c58a6505960abc6ad8084825f11240974193806608945378192857f03344c5429985960abc6ad8298832703340bcc22508920be44cc812f860205e41f44001800204bc0c9816b045728e40f189e4832717e40974001825e065415f812f000211ac1c58193128e0b2c4db419388fe08941fe8361045611bc165819312c111be1c5822507fa064c243446b825e0afc23f8001044a0ff4235895b13760b2c1b08a5b08de064c536446f87fe0fec1bb891a88d711fc1ff83fb05ee0cfc0b486791202188c1b08617128e27041578a76800308941fd847f0d66000424382d50716237417b846e8003089423f86b3000211ac03b89c088d70d8414c822b091e1822000c22508fe1124000836108d5123e2bd82af12c100064a389bb055e0bdc000446b844a0fec23583b911f5121e11289b714be0d84115816914b50afe097822512ca00cc24389c5057e123c359829914fa18241d6857b1b020abc1898a60891f0b1c165838914c1121e4b28033090e0b3c5484487844a1acc2f38a7c88ff00cc01e8946857f08944e28a71007a0d840b4429f80ee29c2097c2f9131604bc4b982f9007a08941b08169131e0ff411589930327064c33c422b87fa0fec1d6891c82d30cfc310893c825f0be44bc822b132604bc4c7833f0c56172c23f412f875a05a4097422b807e08941aa8679057e2952097c2f9130e0ff41fd83ad00d20a7c4bf812f130608ac44c447f85f208940d0894285f30be41d7447d88020ffc4a242f985f20e6222fc45f02810be617c83af05ae11e60f289e4875f07944fc42f985f211f214dc46305350be623c83af058e089422482f900720c1414d86090c1e15ec32d82ad14b611fc52c8a6488ff0ff41fd83ad120511f623c8039058e29a44b6829b1ab60aba23dc305120511e61d782c7044a112417c82d508f2089420083fd14de29c41d68305062623c223cc22508920be401c840107fa02143078a710cb60c141f48313151a0eb447843af858e089401c86b3053618242bd83af14be0b5453e43af858e0ab454341a9875e06a2239ca53059a255a237c3ff07f61acc53388e685270b541bb829288d70b2404284639ab60ab2230c2c90559117e219861e844b0894504436980720a6e2228990844b11842318a5712de08941678a9c844b25bc2318a570536170c2bd82af14d6033430a833f14f2172430883f90d0a0c0454b8077044a0e2c1b442af88020ffc02682cb055d0cfe17b82e485370334223845f00820a6c19f446383ca267c02180cd08bd11860f2899e88bf076c2c88a30814b0c0405244538d7233f2221c3fb115d10c64978dc30031))) (q (q (ReplayFast.packedGroup 6 0x1a11fc007048208fc130824a847f08fc16b80cd049e091c287424f819a18a411f82d7049e0964202826580da03dc03d42598482033411f82d70642143c29886bd0a660c1c17d8d43171d093e0ea824f03fa370c244881a84830904125424f83fa1224411424b819a08fc16b850e8483091c0fe8430847f2a0c00341a983520d2a11ec8b110e623d448681a70a2908be1c7838c845707f442e825311a9089e25d8576844b1a1c72c850e8447078c5684221812e02c20cac03b175d0596703826682b7122403d41518aca0f6c398412b918617f4490410186ea1b5426c836106be2a6436a84a109b101ee27d88aa80eb01d403d831c81eb03d42778af481eb0b2c1678cb2818b23bc2fe88a680e3041c17480f5057a361c30d8334803f01c40804005803e05940a8800503f61a1c1068240800b03340b2815102b607fc36e804105ce01c401481f30d2e001421b401f872605941468041018a043c039837f025626540b3801f045d04ae020816702ca031400f820d051a043c038812b06f601cc378821b07320b1c0ff84b1032a131c11f82b100620aa42a740c582a203141cb41db88aa115c642419987360baa0c4c03307cd02362ab8198803f062c046400f801e007a090c25f03b500fe01f8120811f0624047421d82be0fda054c427015106662a88268811b06640464197832e0c920ecc19903b1085610a8c0317d60d3c5fd421593120d74561420987ae23620c0c3d9104e0604205420184a6370a0edc897041e18f20eac8150bfa20820bfc8b3102a22a43618860816305fc0f2865e803f007c03880b08227028423b8dd5005b166c2a08dca802300e420e8ad1005a2d02006c011001a044a06fc2cf006611142e98d3b0c2219dc14a848901b500061b0800081930c1c0364029851a368c038815102b60324014824103e6037a0d0c81f023f078c267403d807a047a0b1c02105b1045601f842a807700f401d86a081cf087c073820881c70db40af80e2804b076c54282d31bd600ac012829d083e350400682c306ee08041be88db001e108440681a1168e045418d831918ae085417f834702c63184036852311fa16bc12f81d483432a141698deb0056009414e841f1a820034161837706fa236c406831b063208540f28b99067a0d440d0421586860fca100cc6303ca2e6a0edc2d31bd600ac14e841f1a820034161837703b608040f28b7284030b4c6f5802b053a107c6a0800d05860ddc0f181db968e079c61b41b580f60ed404041a1968e2e6c55885231ce6078c2e38b730d0206d41058b6883270f8c20c412d979a076c5dc410d80e603f60218d5e807300e4019803f154102de294852d044101be0fd886080db20b42fe884080ab15b4217402183fa025c25d802103fa024418f80a700e635fc0c9842906660b141c1805503f60aaa010c1fb05a207f4242809101fa0c7c16a82c700da02dc010864b0762055410083850341008616882d5063e03f425c84bb00da07f404880b700de00840b08157025a0c42010c1fd00fa1a1c0e48e59031e089c13e8421049e0e0c143804d0832008412b854a80430b8408686c108ee378c010406f83fa02441628429130a1a1a036c2d500de0aec036820183fa257c048811280df01bc03882d103fa121404880fd063e0b5416382c500da0e140d0864b0d0d06860c5813b06de2b744d38219047a0f3412c862700a204a448a406d80e201b41d88686825b089c34340fd85aa0b444ed821b03fa056c0b28167002603f4106807100e60a44095812d047a065612b83cc825b0e140964193873a029a0bfcaa103c62aa2097c86f06ca1fca090c03104c90436090839f07860f4450f880881e7028417940dd89720882024c1e904ee0e92000c00100910296000826c81170004111408580021532026c6710792092c5ff401b8002043413586650cc2191c2c483310035000e05284528003000c042800101ba2984026808b1475013600180dd0002013410d89b6809b000c06e89e914d2064c0bf8a5f009a29941ae83c4809b000c06e8a6903260b3c4f4808500ee013452d40dd81ba061c07940dd832600040c38a9113f2037453e817f025d037600080dd025f086c4e240dd859e0f141ae812f01b9064e4b28003030e25620bfc357149e105a0bcc2d1054104be3568621067d03ce0798a4881bb021414f8a8c8007000c06e82c9043903760798472809b0bdc19f862107f1000e001804d12c2000c079804d148a27cc01f844d055e39ac30f404d81e603744ab804d0c3e172c4f28e7314a5037609780dd0c3e172c4998a04825f118430f85cb025e0e844a6412f88c215ec30486190c4a187c2e58085082e39cc09789a306ba27fc03b833f13d904be230861f0b9639cc0978085032a0c044ff412f82f210fc097846082f303742bd860907f22812097c57b0c120fe4335894c81e700042278d2f0109000e04280011cca000a045c44f1b6d000e00180f3011626ca079c0f3000605e452340f38006022c0798353149a279400080850776078c51c408b800604bc04581798c72185c23e8a12825f000410a8a3281e702140008e651365000e001834f06ae03cc097808a81e703cc157857b0c1219dc0bc803709120eaa0bcc085139e06540008215146903ce0428947032a25a2001c0030c12184c2bd85cb01e5000e00083fd07fe) (ReplayFast.packedGroup 6 0x177c24885c1040a142404240038006004c1c940038026399426e84df043602bc00680b301ea0a1416c822b0572026c001807b0042129c0f1849e80431374010400389ba000c010c52d0795004e05780f5015e02cc26e84df0bf208ac1078897056e10b400980af016e0e041f880b503fd007e08a803f0329004e00680ff0bf200140b880af00260c7415b80b2802702bc255823c801b17e4130800d002615dc00f801303fe17e40b5815f05aa03d40f6823d016a0c740cb81b4801b007c00981ff0bf2008416c80f5047a02d415b86ab001a0ec2010c01300861aac11e80f4803f02cc009c04d00a212ec0fd85f902d600140af813b0432004c062863f003e0c6c03c83b0803f121427f84d902020dc401380e90466013a009c0510432114402684b9097607ec05784b1012217e40b5800502be0b1c010831f043a05bc0cb82ed072601ec1c0801f0026025c24286eb025a076c232803b0cf6184414b86ee809b01442fc816b000a058c062863f11ee0c4c10c804d000601ea028c5f902aa05ac0af8953008602541b585f902d61bc4116825b063e008416380e302061ad40fd80af0962001409d824700fa34bc21c805102fa0b8413985fd0c061684067816107c2039a028c22d0832014417082730d82180c2fd80ad0b42175c11f880b02e50146375812d0322076c052846501a619dc028857b15b2395c6284007800e042a110c0070441032e00380ca824f001c093416f800e05ba0f6c00703d9064600381908483001c225421d800e087211fc007050505b6003816c847b001c371422d800e08b204ac0070129005600384108027004c00a4239800e1b4211ac0070d89024600380908273001c09c422b80260c2a112c0071c99026e009809a821f004c08741ff800e07fa0d9c0070365082600387c883fb001c36741f9800e1b320d8c0070fbd06a600387da833f004c1ca4199800e1f4a0c6c0070fa9062600387fc82ff001c3f24179800e201a0bac0070fcd05ce00387dc82cf001c4024165800e1fb20b0c0070fed057600387f882b3001c3ec4157800e1f1a0a6c0070fad051e00387ca827f001c3e74135800e1f12099c0070fd504be00387ee81eb001c19540eb800e1f8a073c0071011035e00387f08193001c4004099800e1fa2009c00700250076083801c812f08e419483ce805302c404b80290165025e25880290192180404c800708ce061c507402980822b3c2208007058e00a4258802115f21154232867d0b9624cc57b84670c0100a60038091012e00a43004097858e2bf43788af7159e052406b809708b62c0a06bc14915fa1bc406b8af6812f052457e86f115ee001c04b813b12be0104567844101ce0fb4107864915f61d1407540e7800e0cac13883ef041e10d417e86e281af2bfc18080d681930314064409995f202643788afc815f29cc07a857503fa004c0fd812f063e0aac05786f107260e0413384b902660e8a057c0f502ce07f404881fb02d604bc18f80af02c204840b18e65054a039a097c0f503f605ac0908399044903d60a386430a2205946b785130a7215d407f81fd002607ec73d80f5089e05e41d940f589620b74300854f04ae062429d40e981ea32a465282cd15d103160628135027d031609f81fd03f603a406281210bfa224c3f9886f033e2372074c1fb027e03a40fe814d10761fcc041812e829b17f409fc1fb10be07f43f088a1113e075c452413584aa07f40fd813508061fcc26d886e826b095446e82090469032647585fd114502a644b825f041e14e2015c02b1871015e17f8198805700ac3788b3e805701f4012800705ae36d454180570c7e0cbc1ac802b097630dc1e983170319015e03e8c3b02ea1b6406440458caa01142d4813480831ddc66e8b77027e001c0208a5d02921bc466784450602337c03b838b19b22c0422e835700ae183c34080a919c2122c2d240a98de2333c09f830119be30f4054853a827f001c0208a5d029204fc66e86f100ee333c66c835700f504fe66e8cdf0082001c52e81490de2333c06bc35d00f501060208ccf0de23372020c23b051e010466e818708b902ce003832e808321a461e4029808200a2054c0070b2201040a480970276119c667844d030e11740548cd901ae03aa054c007012e05840ab895f099201dc0d4864901660fb421080a8821700146d140cd81be04f205cc9f1059e2a62057c16f02b902ae1bc828880cb0b1c1c488f680af00cc14b4007817201940fe800700ae104c3394057800e02e40a6400780ca02f405581f9000e17f40ac813e800f05cc05788cf00ae134c00340af83fa0e4425b85f4815708ac0e48065017a042c05581fd047a233442a892d10460e4447285810c0624942da81f9090205fc0578907036226f4066824d11360ddc53d8926847b07e40fe85fd045602e424088b1073203320b9c87b10ce05cc40740cd847e033437b422b819a001c10c8824836308fc06681c082ff21e448b88cd0b2e35ec1c840b983f2033411f8485000e08644128321058e019411f80b90392350c0bf83bd0b3214fc160417f864207f403681d5047a06c42fe817e836322bc1938d7b08e9042e03281fd021606c41158279003108ae0fe822b1b8623520d8c10b00ca07f4244801900da19341f2410b83fa24ba032c1f9048206c4003821b019a042c03242418432)) (q (ReplayFast.packedGroup 6 0xa1202ec05d09120752047cd8712ea16f422b81c4811b01ac464408998820da45a1406b811201ac00d4089861a02a4255408582b6005a041c1e9003901ee03f809f085d01e60d3827b0bfe16ac1fa80c2802f005c095406f802e05b2035c0170479006600b801880cf005c472405d802e082202cc0171175014e00b8916809b005c4114045802e059a01ec01702c900ee00b8834805f005c469402d802e2332013c0171259009600b881a8047005c059401d802e07fa00dc0f5002f008c01782c7003a006c00b81fb004e00b429982d700220092016c0230c0200342db4023803a006c00b81fb0046009e2fe8875004d008e0e4802f058e006c00e81ab002e07ec2fe802d04e6091c05881e7004500b643a86030bf616842eb80c1010e0c9a011c425003a006c01184b1081a17340508477005a10ba017c0170c7d009e03e80af00aa27d42174025904a091c242801b003a06ac01184b104e6180c012822f0b42021c23b85cc804b008c258888d06e608ba00ec027004a006c00b81fb0312063409f80ad005e165c0e4803d01ce106c30186330076098c0ab8159003a032201ec025002e06240fd818d0036009c01785970392202c0d880af04ba2092017c13f04a602f42eb85fb04e5009e012801b002e07ec0138121036206240c68249139a202c16d85d9119217c40174027808a009c01e86030c6600ec2fd85d7004a07ec0c6880b04b606c2022c025002e062201dc027004a005c01184b1005200ec02288e30311011601281fb031900f601280e70036159c13a403b893217a40154027804a006c12a80e6804b006c012866d0c0a35aa012c3630037006c00b8025117e07ec431817f0142005404388b91646166c2eb8027024222240e581ef0a821d1c1ea88b6804f005400b801b02fe021c0fd8863014222e441783dd0e8e15ac45e4025802e07ec00d886302fe028400a8087117208940a8401b83f6006c433801b004a167c33381fb03320c3c435401b804a166c31685d7002a005c24d80ad101607bc0f884f511c638040e482db0c7e009c00d8132804f005c31f82c70b3e199c00a8087004e06b40a8803b015e2244465800d048500ee02c81c10815009e029802308ae12e425d84b11116231c32a824314f614d434e80ef084a3a3c33b857b05660dac1444025802a009409980871afa069440c4025802a005c31f809d003708b409a81fb033202b424d84b90976006c41b86610bae18b440581ef09ea38040d481c901320b6c32a824302ee29ec29a869d007614ca00dc1fb033202b4163802309620edc33b857b1a76009433085d70c5a202c0f884f511c638040d480991ace071c16d851b003500961918174802f009403c806f063e03140fd84b9004600f403380270266035c00b8121017a051c04483dd00ba088431e82cf15062d040f18044802f120418f826f03a2073c37b842904ce005c1288074804f0c7c06281fb00de01e4012803d00ce021c013804d04de07440e78495040e10a46e78266809b07ec012831f018a01bc03c803d00d6009e043886d11a202840d68b230b3e199c20583bf023a009c2db8061103900f605780d710da23440eb88d6804b01bc2fe803d1262009403785fd007a01e404381fb10fa028402a403d804a0c7c06281ab0bfa01e40fd8087007a091c13986030b420134363403d815e0442012c5fd004a01bc18f80e7027e02bc1308110804b01e4211813b0bf201e401e808904a60094022c31f0bf203140fd860708b21254103808f046e01140d9808c804b0c7c03780e7018a07ec25c807b004a149c03a81d30842275203dc5330a1e0974137403d827600f42fc831f018a07ec03d856d10f6094c08981c900cf181c033852680f7094c09d803d027201e40fd8d350a0e180c0c98d7480f30c7c062801503aa17f400a816102a62422037c31f018a07ec24580150ace08b40ea828b0c0619a42d0878302c203cc4384067804a14ca02ec5b3048e36944b5825d0351010e02e8ab8807300e400381148047008c006806700861aac29d406780460034020806703c6312a033c023090a17e4002800d003e01e40fd831f058e0104258853b1a86063c1dc846d002a0a5412a81c2804701e403d806f058e121400885e1004621a45a5402380f20b1c14a860d0cfe182430a827f002a0c7c2498d430962079456d8c1518ba06e447c804b00ce11c403680f9004615e42468123020a051203dc07b00f101be03c831f00dd01ee16b89d880f30e6463389d903c60034020406f8476350c249406d85fe0baa01fc1e3005100560758085002a0c7c45488af007e199c2cf8e450cc2175c03681df0b2d01b60378014807f03ac457830f1165005600a8019116607544578881004309840104015915e03ac036808303aa22c42b78015007e198c0c1850d00f203ac036808310b601ea042c0eb115e227c459830f0cce167c0ea82f3014221840fd80b280f30f6403d4071810601b201ec0870471000601e800080d704842d3406383160762028c2cd0211013e0d18180809b069405f40458976037201fca01164500ee07780aa805f06340648e2f036100ae0158c34804f12040224021906e199434c85eb0ad6041c4ba806b048a392a009c5eb12ea16ac08381a70ada1a7c275826b0232046c31a84f900e20354025802f08ae10f426080630b1a) (q (ReplayFast.packedGroup 6 0x89c00c823b062a0094094821504e2018c1968d6f01e20e4a012c2c7071202e200cc3f9058e0e6200bc013002203b4005801f02f6172430880070012003410f807d0b8a15fc2e18d3b059e0f142aa86ad002e0d5c0018271003200940c380a7190d009664080771905006664480a719090046004800d0021005e22389d1027a03ec25280db0296028408b84b50379004e005801303c600046654013801a002600480248023078c0a44009801200044ec40098012000415140098016007c0bd85c90c22170c69d8001004e086400880010016007c0bd85c50afe170c2ef8d3b088e001c37b80650032004c63d82e30052340400b84f713a2002429f855d03d2045c05d82291cf200ac64c4027806e009a008c0010809002e008800b000b00144ed400b800e002c10f8e650023002c00881e50bb900466da800b0a1e001c0058169043d002e0068219042e091c01a817b0b860044000802d163a001c0058ab3060e0bfc58f86370bbe2b142ae8adf16362c4c22b8317162a04c40708124805b00040088219163e085c01a817b002200042e185df048e2b14017802d040500be0038af0805b00541b381d48023000410b803502f6170c69d801d03ca07a400889d8805300a45ab402b83d6022a014c0830279009e0418016800f001c10580270de202a2013c20b041a009601a801d02f607a42e18d3b034202c409e82c0802f31ec0638cfe800f121400e81e90416083c1068451003e35742e18d3b000e005c2688349078e397c02481cd033e13c4011401797820ea409e86a4800f000401182d9054e082c1068485003e35740108129004a01f42e38681045a005c01382b7000e1b043548126804f083c1a48d01199633d41ef85da804b025404c4021858e008a00cc12903ca1412009ccff03c231ea008c13d16ad00060008398800f005c0ba86a9116d0006000802f0bf2000402780250042001c03388cf0076009a003c2d7009e0b54000802f036600741638393000e00f40fb80b5095a02ac03a8081026e066c08780e5008d001e012839306d600bc0218013045a00740f48021000e00b44198045117203dc35486a316a2085c5934007804200bc021803b085e028c02940018032001c008800d0001004610c8516800300040038029037200740f482c705ae2b4400885e11682012c09e85cd0376115c2e98d3b0b9e120c03f861d0b2618442c3867705aa022414086a30cde15f41b584bd01a20cdc622805100ae0d32014c2d7181d001e00081e50052001c16b8b52800f007400081e5088e00a40f482d71556004400385e08053003400cc001003200ac0f2802916a21bc46394029803200a4000802b0062010421d801d03d2001e49b813c8003006400e81e90072001c0008041019a3032000c007007200740f482c70066033410c8217041631bc5dd8001186100ce10b8ba90416302c0008219182d001e01c8445003200740f482c703ca001c02a8059003a07a406681e5006635742aa82d516a90166147801d03d2124c4348129014a086411d85b900d2139a02ac041019a027a003c039003200740f482c7001a0104066854f000e052422d8c7710d2083c17b83c118e900e600c8029007200340f2801d03d22adc55182d5155a0e1c2448230807300740f482c71596003455083690c120b5469d80b280330b5402786f1090a091c00e81e9058e006430082230072078c5698acb15b608c40a784890ab5006602786f1090a079c123801d03d20b1c0f181dd0ee2016400c8c0f1822115402686530af6182433b866b0912119200cc485003a07a41638097027a174c06f861d183631040a08007003e06ec0518055003101662428c530a76312c60a8211074e11a41dc404f83ce091c00e81e90162103408f813d05ae037c04a4045902e0084460401380260172017c02300d600bc00e403b803a00ec022806b1a1607cc0fa806e808b004c2b880431baa06140df848904c900ee00e803d0026008420785fb0bde180c3198571004607a403c807b00be016c01d808d008a258c2f18d910606077c22a8393009e22746e88928809f17ec2f785ff0bd60b1c1b586a31caa361c30c862500da374443f4045881e17fc2f58571003a07a43cd8919110a041c04781be8077004c010804312c600ec424403d804607dc25580aa8077004c2b880431baa06140df80f7010900860098021035e00842448014805f02ac00d40218bfa00bc00b856b002600740118015010e032c0278059007602ac03580188027004c02285fd0079004e010813303f207f401182c702f2103c2ff86050bd605640098d86804317f40388147025e05d40a680930042035a038c56f040205d407b8c7f0cca16ac0ce814c8087010c04380708087008c16b802305aa010c04d8235013a050c120409d890a007403e81e9046a0274052c217014a068204ec01d00460b1c0f4809d05be10242df4043803a008c16a807d0022121416381e9005202b411a82950c1234ec10c8217008602bc22d8acb0167053c56940af83ca2aea056c1e515a102ae25680b5152502a635a8686814b027c09e8d3b0b8639cc0158585167d027e1608c0c813b2cb40f28bae8137051c6e1813e812b079c04a4099805607945b74097803a07a422b81b6812b193c5b7404d8612006a012c1d50912013400b83d5009a03640124091821a) (ReplayFast.packedGroup 3 0x801d000a008c0018ad700060b1c0f48c67182604f42e9861103da006c007809101fa31643568c46800b000c6098b490046000c00e81e915ae319c09e85d30c220b1c1b48c4705a2313c02683a68007000c0028003042e000428740038012000c0038219007d001e003800d043d000e00980090016007c0bd85c90c22170c2bd8007001a087c2698011002e000c00c8015047601cc03b802102520d5c379827105de029c184868b1a1100561fc81d5002a045c030821302b90066003800b003e05ec2e486110012004c006821f002203b400b80031a52))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18592 : (runProg 6 (evenMask 217) (s18592,get4 s18592 0) p18592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h44 h54 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18592 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4894 u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1235,(R Z6220 u82 82),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7166 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3617⟩,⟨⟨Z256,(R (R (R Z5599 u91 91) u96 96) u102 102),Z256,Z256⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6659,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z7362 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3820⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5803 u102 102) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u54 Z1941 54),(R (R Z6836 u68 68) u116 116),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z3124,(R Z7762 u44 44),Z3124,Z3124⟩,(R Z4164 u106 106)⟩,⟨⟨(R u15 Z731 15),Z6050,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2225,(R Z6996 u44 44),Z2225,Z2225⟩,Z3323,(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1355,(R Z6292 u83 83),Z1355,Z1355⟩,⟨(R u113 Z2526 113),(R (R Z7197 u44 44) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3661⟩,⟨⟨(R u15 Z308 15),(R (R Z5713 u96 96) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1761 u102 102),(R (R Z6714 u68 68) u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2840 127),(R Z7479 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3866⟩,⟨⟨(R u15 Z622 15),(R (R Z5847 u106 106) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z2063 104),(R Z6880 u68 68),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u54 Z3188 54),(R Z7836 u44 44),(R u54 Z3188 54),(R u54 Z3188 54)⟩,(R Z4354 u112 112)⟩,⟨⟨(R u15 Z761 15),(R Z6102 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2303,(R Z7030 u44 44),Z2303,Z2303⟩,Z3397,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5161 u102 102) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1496,Z6540,Z1496,Z1496⟩,⟨(R u49 Z2545 49),(R Z7248 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3706⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5734 u96 96) u106 106) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1814,(R Z6739 u68 68),Z1814,Z1814⟩,⟨(R u49 Z2921 49),(R (R Z7624 u44 44) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4004⟩,⟨⟨Z688,(R Z5954 u68 68),Z688,Z688⟩,⟨Z2109,(R Z6907 u82 82),Z2109,Z2109⟩,(R u63 Z3234 63),(R Z4470 u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6147,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2349,(R Z7058 u83 83),Z2349,Z2349⟩,Z3467,(R Z4724 u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z5455 u96 96) u102 102),Z159,Z159⟩,⟨(R u90 Z1545 90),(R Z6583 u44 44),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2655,(R Z7279 u82 82),Z2655,Z2655⟩,Z3758⟩,⟨⟨(R u65 Z437 65),Z5763,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1885,(R Z6782 u68 68),Z1885,Z1885⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7731 u116 116),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨Z712,(R Z6007 u68 68),Z712,Z712⟩,⟨Z2156,(R Z6941 u44 44),Z2156,Z2156⟩,(R u127 Z3263 127),(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R u22 Z1093 22),(R Z6192 u82 82),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2365,Z7128,Z2365,Z2365⟩,Z3555,(R Z4849 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4900 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1287 u91 91),(R Z6231 u82 82),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7173 u82 82) u83 83),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3632⟩,⟨⟨(R u22 Z267 22),(R Z5655 u96 96),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6670,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u54 (R u22 Z2769 22) 54),(R Z7373 u83 83),(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩,Z3830⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5812 u102 102) u112 112) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1977,(R (R Z6843 u44 44) u68 68),Z1977,Z1977⟩,⟨(R u63 Z3139 63),(R Z7784 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4186⟩,⟨⟨(R u79 Z742 79),Z6062,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2235,(R Z7004 u44 44),Z2235,Z2235⟩,Z3327,(R (R Z4606 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5135,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1447,(R Z6330 u44 44),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z7218 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3668⟩,⟨⟨(R u15 Z317 15),(R (R Z5717 u96 96) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1770,(R Z6720 u68 68),Z1770,Z1770⟩,⟨(R u127 Z2849 127),(R Z7594 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3878⟩,⟨⟨(R u79 Z646 79),(R (R Z5864 u112 112) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z6886,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z3209,(R (R Z7843 u44 44) u116 116),Z3209,Z3209⟩,Z4366⟩,⟨⟨(R u15 Z765 15),Z6110,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2318,(R (R Z7037 u82 82) u83 83),Z2318,Z2318⟩,Z3420,(R (R Z4660 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5168 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1502 22),(R Z6551 u44 44),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2549 49),(R Z7253 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3721⟩,⟨⟨(R u88 Z393 88),(R Z5744 u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1821,(R Z6747 u68 68),Z1821,Z1821⟩,⟨(R u113 Z2946 113),Z7689,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4016 u102 102)⟩,⟨⟨Z694,(R Z5960 u68 68),Z694,Z694⟩,⟨(R Z2133 u106 106),(R (R Z6912 u44 44) u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3242 63),(R Z4480 u102 102)⟩,⟨⟨Z1023,Z6154,Z1023,Z1023⟩,⟨Z2353,(R Z7067 u83 83),Z2353,Z2353⟩,Z3495,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5461 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6591 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2672 u20 20),(R (R Z7286 u44 44) u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3762⟩,⟨⟨(R u65 Z447 65),(R Z5779 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1894,(R Z6808 u68 68),Z1894,Z1894⟩,⟨(R u63 Z3024 63),Z7740,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4104 u76 76)⟩,⟨⟨Z716,(R Z6015 u68 68),Z716,Z716⟩,⟨(R Z2162 u44 44),Z6965,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u63 Z3269 63),(R (R Z4540 u96 96) u112 112)⟩,⟨⟨Z1129,(R Z6199 u82 82),Z1129,Z1129⟩,⟨Z2369,Z7133,Z2369,Z2369⟩,Z3574,(R Z4854 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4991 u76 76) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1320 90),(R Z6252 u83 83),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7179 u82 82) u83 83),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3639⟩,⟨⟨(R Z294 u86 86),(R Z5662 u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1723,(R (R Z6679 u44 44) u116 116),Z1723,Z1723⟩,⟨(R u63 Z2808 63),Z7434,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3848⟩,⟨⟨(R u79 Z556 79),(R (R Z5819 u106 106) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2002 u40 40),(R Z6855 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3153 127),Z7804,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4324⟩,⟨⟨(R u79 Z747 79),Z6078,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z7012,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3353,(R (R Z4616 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5141 u96 96) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1471,Z6347,Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3684⟩,⟨⟨(R u79 Z340 79),(R (R Z5722 u96 96) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1788,(R Z6725 u68 68),Z1788,Z1788⟩,⟨Z2859,Z7601,Z2859,Z2859⟩,Z3885⟩,⟨⟨(R u79 Z657 79),(R (R Z5871 u112 112) u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2083,Z6895,Z2083,Z2083⟩,Z3222,(R (R Z4428 u91 91) u96 96)⟩,⟨⟨(R u79 Z786 79),Z6130,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2338,(R Z7044 u82 82),Z2338,Z2338⟩,Z3451,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5183 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1510,(R Z6558 u116 116),Z1510,Z1510⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7261 u82 82),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3738⟩,⟨⟨Z406,(R (R Z5749 u96 96) u112 112),Z406,Z406⟩,⟨(R u104 Z1845 104),(R (R Z6754 u68 68) u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2958 113),Z7699,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4036 u112 112)⟩,⟨⟨Z702,(R (R Z5968 u68 68) u83 83),Z702,Z702⟩,⟨Z2142,(R Z6921 u83 83),Z2142,Z2142⟩,(R u127 Z3249 127),(R Z4500 u112 112)⟩,⟨⟨(R Z1071 u86 86),Z6166,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2357,Z7098,Z2357,Z2357⟩,Z3503,Z4767⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5477 u102 102) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6611 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z7296 u83 83),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3767⟩,⟨⟨Z455,(R Z5791 u102 102),Z455,Z455⟩,⟨(R Z1922 u102 102),(R (R Z6813 u44 44) u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3061 127),(R Z7745 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4140 u91 91)⟩,⟨⟨Z720,Z6030,Z720,Z720⟩,⟨(R Z2210 u44 44),Z6984,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3273 63),(R Z4564 u106 106)⟩,⟨⟨(R Z1154 u24 24),(R Z6210 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z7146,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3591,(R Z4858 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z6264 u83 83),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u49 Z2515 49),(R Z7191 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3645⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5698 u112 112),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1737,Z6700,Z1737,Z1737⟩,⟨(R u63 Z2820 63),(R Z7448 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3860⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5833 u112 112) u124 124),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u104 Z2009 104),(R Z6873 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3165 127),(R Z7811 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4336 u102 102)⟩,⟨⟨(R u79 Z751 79),Z6087,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R Z7024 u116 116),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,Z3380,Z4632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5148 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1490,Z6495,Z1490,Z1490⟩,⟨Z2541,(R (R Z7243 u44 44) u82 82),Z2541,Z2541⟩,Z3699⟩,⟨⟨Z353,(R (R Z5728 u96 96) u112 112),Z353,Z353⟩,⟨Z1797,(R Z6730 u68 68),Z1797,Z1797⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7609 u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3978⟩,⟨⟨Z669,(R Z5887 u82 82),Z669,Z669⟩,⟨Z2104,Z6900,Z2104,Z2104⟩,(R Z3228 u118 118),(R Z4452 u91 91)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6136,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2344,(R Z7049 u82 82),Z2344,Z2344⟩,Z3460,Z4708⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z5189 u112 112),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u22 Z1520 22),Z6568,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2610 49),(R (R Z7267 u44 44) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3745⟩,⟨⟨(R u1 Z421 1),(R (R Z5754 u102 102) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1868 u68 68) u116 116),(R (R Z6760 u68 68) u82 82),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R Z2989 u26 26),(R Z7720 u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4048⟩,⟨⟨Z707,(R Z5995 u68 68),Z707,Z707⟩,⟨Z2146,Z6933,Z2146,Z2146⟩,(R u127 Z3254 127),(R Z4516 u96 96)⟩,⟨⟨(R u22 Z1081 22),(R Z6174 u82 82),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2361,Z7120,Z2361,Z2361⟩,Z3538,(R (R Z4834 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5503 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1630 u24 24),Z6627,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),(R Z7356 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3794⟩,⟨⟨(R Z483 u26 26),(R (R Z5797 u102 102) u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1931,(R Z6830 u68 68),Z1931,Z1931⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7756 u116 116),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4154 u102 102)⟩,⟨⟨(R u15 Z726 15),(R Z6035 u82 82),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2218,Z6991,Z2218,Z2218⟩,Z3317,(R Z4576 u112 112)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R Z6215 u44 44) u82 82),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2401,Z7159,Z2401,Z2401⟩,Z3613,(R (R Z4874 u102 102) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4897,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1259 u26 26),(R (R Z6222 u82 82) u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7167 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3618⟩,⟨⟨(R u22 Z261 22),(R (R (R Z5621 u91 91) u102 102) u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6660,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u54 (R u22 Z2757 22) 54),(R Z7364 u83 83),(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩,Z3823⟩,⟨⟨Z512,(R (R Z5807 u102 102) u112 112),Z512,Z512⟩,⟨Z1942,(R Z6838 u68 68),Z1942,Z1942⟩,⟨(R u63 Z3127 63),(R Z7763 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4174 u112 112)⟩,⟨⟨(R u15 Z732 15),Z6051,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2229,Z6997,Z2229,Z2229⟩,Z3324,(R (R Z4593 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5051 u76 76) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1356,Z6306,Z1356,Z1356⟩,⟨(R u113 Z2527 113),(R (R Z7199 u82 82) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3663⟩,⟨⟨(R u15 Z309 15),(R Z5714 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1762 u106 106),(R (R Z6715 u68 68) u83 83),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2841 127),(R Z7483 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3868⟩,⟨⟨(R u15 Z631 15),(R (R Z5849 u106 106) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u104 Z2066 104),(R (R Z6882 u68 68) u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u54 Z3194 54),(R Z7837 u116 116),(R u54 Z3194 54),(R u54 Z3194 54)⟩,(R Z4356 u112 112)⟩,⟨⟨(R u15 Z762 15),(R Z6103 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2304,(R Z7031 u116 116),Z2304,Z2304⟩,Z3412,Z4648⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5162 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1497,Z6546,Z1497,Z1497⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z7249 u82 82),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3710⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5735 u96 96) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1815,(R Z6742 u68 68),Z1815,Z1815⟩,⟨(R u49 Z2932 49),(R Z7626 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4006 u96 96)⟩,⟨⟨Z689,(R Z5955 u68 68),Z689,Z689⟩,⟨Z2122,(R Z6908 u82 82),Z2122,Z2122⟩,(R u63 Z3235 63),(R Z4472 u96 96)⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6148,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2350,(R Z7059 u83 83),Z2350,Z2350⟩,Z3488,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5456 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6584 u44 44),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2664,(R Z7282 u82 82),Z2664,Z2664⟩,Z3759⟩,⟨⟨(R u65 Z440 65),(R Z5769 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1886,(R Z6783 u68 68),Z1886,Z1886⟩,⟨Z3018,Z7735,Z3018,Z3018⟩,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨Z713,(R Z6008 u68 68),Z713,Z713⟩,⟨(R Z2157 u44 44),(R Z6943 u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u63 Z3265 63),(R (R Z4528 u96 96) u106 106)⟩,⟨⟨(R u54 (R u22 Z1094 22) 54),(R Z6194 u82 82),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨Z2366,Z7129,Z2366,Z2366⟩,Z3559,(R (R Z4850 u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4910 u76 76) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z6232 u82 82),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7175 u82 82) u83 83),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3633⟩,⟨⟨Z269,(R (R Z5659 u96 96) u112 112),Z269,Z269⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6672,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u54 (R u22 Z2773 22) 54),(R (R Z7385 u83 83) u116 116),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩,Z3831⟩,⟨⟨(R u15 Z525 15),(R (R Z5813 u102 102) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1989,(R Z6844 u68 68),Z1989,Z1989⟩,⟨(R u63 Z3140 63),(R (R Z7788 u44 44) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4188⟩,⟨⟨(R u79 Z743 79),Z6063,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2236,(R Z7006 u116 116),Z2236,Z2236⟩,Z3328,(R (R Z4608 u102 102) u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5136 u124 124),Z35,Z35⟩,⟨Z1452,Z6334,Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z7219 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3670⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5718 u96 96) u102 102) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1774,(R Z6721 u68 68),Z1774,Z1774⟩,⟨(R u127 Z2850 127),Z7597,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3880⟩,⟨⟨(R u79 Z647 79),(R Z5865 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6890,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z3213,(R Z7845 u44 44),Z3213,Z3213⟩,Z4368⟩,⟨⟨(R u15 Z766 15),Z6112,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2319,(R Z7040 u82 82),Z2319,Z2319⟩,Z3434,(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5173 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1503,(R Z6552 u44 44),Z1503,Z1503⟩,⟨(R u49 Z2550 49),(R (R Z7254 u82 82) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3722⟩,⟨⟨(R u104 Z394 104),(R Z5746 u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1822,(R (R (R Z6748 u68 68) u82 82) u83 83),Z1822,Z1822⟩,⟨(R u113 Z2947 113),(R Z7692 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4024 u106 106)⟩,⟨⟨Z695,(R (R Z5962 u68 68) u82 82),Z695,Z695⟩,⟨(R Z2134 u106 106),(R (R Z6914 u82 82) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3244 63),Z4484⟩,⟨⟨(R u22 Z1025 22),Z6155,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2354,Z7071,Z2354,Z2354⟩,Z3496,(R Z4757 u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5462 u96 96) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6599,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2673 u20 20),(R (R Z7287 u82 82) u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3763⟩,⟨⟨(R u65 Z449 65),(R Z5783 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1896,(R Z6809 u68 68),Z1896,Z1896⟩,⟨(R u63 Z3025 63),Z7742,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z717,(R Z6016 u68 68),Z717,Z717⟩,⟨Z2189,(R Z6966 u44 44),Z2189,Z2189⟩,(R u63 Z3270 63),(R Z4544 u96 96)⟩,⟨⟨Z1142,(R Z6202 u82 82),Z1142,Z1142⟩,⟨Z2371,(R Z7134 u116 116),Z2371,Z2371⟩,Z3575,(R (R Z4855 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4998 u76 76) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1321 90),(R Z6255 u83 83),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2509 49),(R (R (R Z7183 u44 44) u82 82) u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3641⟩,⟨⟨(R Z295 u102 102),(R Z5668 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1734,(R (R Z6680 u44 44) u116 116),Z1734,Z1734⟩,⟨(R u63 Z2811 63),(R Z7439 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3849⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z5824 u112 112),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u104 Z2004 104),(R (R Z6858 u44 44) u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3154 127),Z7807,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4326 u96 96)⟩,⟨⟨(R u79 Z748 79),Z6079,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z7013 u116 116),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,Z3357,(R Z4618 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5144 u96 96) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1478,Z6411,Z1478,Z1478⟩,⟨(R u113 Z2537 113),(R Z7226 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3686⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5723 u96 96) u102 102) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1789,(R (R Z6726 u44 44) u68 68),Z1789,Z1789⟩,⟨(R u54 Z2860 54),(R Z7602 u116 116),(R u54 Z2860 54),(R u54 Z2860 54)⟩,Z3886⟩,⟨⟨(R u79 Z658 79),Z5879,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2084,(R Z6896 u44 44),Z2084,Z2084⟩,(R Z3224 u118 118),(R (R Z4436 u91 91) u102 102)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6131,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2340,(R Z7045 u82 82),Z2340,Z2340⟩,Z3452,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5186,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1514 22),(R Z6559 u116 116),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2595 49),(R (R Z7262 u82 82) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3739⟩,⟨⟨(R u1 Z411 1),(R (R Z5750 u96 96) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1846,(R (R Z6755 u68 68) u82 82),Z1846,Z1846⟩,⟨Z2965,(R Z7702 u116 116),Z2965,Z2965⟩,Z4040⟩,⟨⟨Z704,(R Z5970 u68 68),Z704,Z704⟩,⟨Z2143,(R Z6922 u83 83),Z2143,Z2143⟩,(R u127 Z3250 127),Z4504⟩,⟨⟨(R Z1072 u86 86),Z6168,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2358,Z7099,Z2358,Z2358⟩,Z3505,(R Z4802 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5478 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6612 u44 44),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z7343 u83 83),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3771⟩,⟨⟨Z459,(R (R Z5792 u102 102) u112 112),Z459,Z459⟩,⟨Z1923,(R Z6814 u68 68),Z1923,Z1923⟩,⟨(R (R Z3068 u91 91) u124 124),Z7747,(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,Z4144⟩,⟨⟨Z721,Z6031,Z721,Z721⟩,⟨(R Z2212 u44 44),Z6986,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3274 63),Z4568⟩,⟨⟨(R u88 Z1158 88),(R Z6211 u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2398 u102 102) u112 112),Z7148,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3593,(R Z4864 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5009 u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z6272 u83 83),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u49 Z2518 49),(R Z7192 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3647⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5702 u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1754,(R Z6706 u116 116),Z1754,Z1754⟩,⟨(R u63 Z2826 63),Z7449,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3861⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5839 u106 106) u112 112),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u104 Z2010 104),(R (R Z6874 u44 44) u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3166 127),(R Z7812 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4340⟩,⟨⟨(R u79 Z757 79),(R Z6091 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2295,Z7026,Z2295,Z2295⟩,Z3392,(R Z4635 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5153 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1491,Z6535,Z1491,Z1491⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z7244 u82 82),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3701⟩,⟨⟨Z354,(R Z5729 u96 96),Z354,Z354⟩,⟨Z1799,(R (R Z6731 u68 68) u82 82),Z1799,Z1799⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7618 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3980⟩,⟨⟨Z671,Z5922,Z671,Z671⟩,⟨Z2105,(R (R Z6901 u82 82) u83 83),Z2105,Z2105⟩,(R Z3229 u118 118),(R (R Z4456 u91 91) u112 112)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6139,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2345,(R (R Z7050 u82 82) u116 116),Z2345,Z2345⟩,Z3462,(R Z4712 u112 112)⟩⟩,⟨⟨⟨Z146,(R Z5190 u124 124),Z146,Z146⟩,⟨(R u90 Z1532 90),Z6571,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2632 113),(R Z7268 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3746⟩,⟨⟨(R u1 Z424 1),(R Z5756 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1871,(R (R (R Z6761 u68 68) u82 82) u116 116),Z1871,Z1871⟩,⟨(R Z2990 u26 26),(R Z7723 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4052 u76 76)⟩,⟨⟨Z708,(R Z5999 u68 68),Z708,Z708⟩,⟨Z2153,Z6935,Z2153,Z2153⟩,(R u127 Z3255 127),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨(R u54 (R u22 Z1083 22) 54),(R Z6176 u82 82),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨Z2362,(R Z7123 u44 44),Z2362,Z2362⟩,Z3540,(R Z4838 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5504 u112 112) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6628,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2739 113),(R (R Z7357 u44 44) u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3799⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u54 Z1932 54),(R Z6833 u68 68),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R Z3095 u28 28) u44 44),Z7758,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4156 u102 102)⟩,⟨⟨(R u15 Z727 15),(R Z6038 u83 83),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2219,Z6992,Z2219,Z2219⟩,Z3318,Z4580⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z6216 u44 44) u82 82),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7160 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3614,(R Z4875 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4898 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1260 u26 26),(R (R Z6223 u82 82) u116 116),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7169,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3619⟩,⟨⟨Z262,(R (R Z5628 u91 91) u112 112),Z262,Z262⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6662 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u54 Z2761 54),(R Z7366 u83 83),(R u54 Z2761 54),(R u54 Z2761 54)⟩,Z3828⟩,⟨⟨(R u15 Z513 15),(R Z5810 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u54 Z1943 54),(R Z6840 u68 68),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u63 Z3128 63),Z7765,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z735 15),Z6058,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2230,(R Z6998 u116 116),Z2230,Z2230⟩,Z3325,(R (R Z4596 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5123 u91 91) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1364 u28 28),Z6310,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2528 113),(R Z7201 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3665⟩,⟨⟨(R u15 Z314 15),(R (R Z5715 u96 96) u124 124),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6716 u68 68),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2846 127),Z7588,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3874⟩,⟨⟨(R u15 Z634 15),(R Z5857 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2075 104),(R Z6884 u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u54 Z3195 54),Z7839,(R u54 Z3195 54),(R u54 Z3195 54)⟩,Z4360⟩,⟨⟨(R u15 Z763 15),(R Z6104 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2312,Z7033,Z2312,Z2312⟩,Z3417,(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5164 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1499,Z6547,Z1499,Z1499⟩,⟨(R u54 (R u49 Z2547 49) 54),(R Z7251 u82 82),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3718⟩,⟨⟨(R u88 Z382 88),(R (R Z5737 u96 96) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1817,(R (R Z6743 u44 44) u68 68),Z1817,Z1817⟩,⟨(R u113 Z2940 113),(R Z7627 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4008 u96 96)⟩,⟨⟨Z692,(R Z5958 u68 68),Z692,Z692⟩,⟨(R Z2130 u106 106),(R Z6909 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3238 63),Z4474⟩,⟨⟨(R Z940 u20 20),(R Z6151 u44 44),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2351,(R Z7062 u83 83),Z2351,Z2351⟩,Z3489,(R (R Z4740 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5457 u96 96) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1553,Z6587,Z1553,Z1553⟩,⟨(R Z2670 u20 20),(R (R Z7283 u44 44) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3760⟩,⟨⟨(R u65 Z441 65),(R (R Z5770 u106 106) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1892,(R Z6784 u68 68),Z1892,Z1892⟩,⟨(R u63 Z3019 63),(R Z7736 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨Z714,(R (R Z6011 u44 44) u68 68),Z714,Z714⟩,⟨(R Z2158 u44 44),Z6945,(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u63 Z3267 63),(R Z4532 u96 96)⟩,⟨⟨(R u54 (R u22 Z1095 22) 54),(R Z6195 u82 82),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨Z2367,Z7131,Z2367,Z2367⟩,Z3560,(R Z4851 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4917 u76 76) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z6234 u83 83),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2477 u44 44),(R (R Z7177 u82 82) u83 83),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3635⟩,⟨⟨Z275,(R Z5660 u96 96),Z275,Z275⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6675 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u54 Z2774 54),(R Z7387 u83 83),(R u54 Z2774 54),(R u54 Z2774 54)⟩,Z3842⟩,⟨⟨(R u15 Z531 15),(R (R Z5814 u102 102) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1990,(R Z6847 u68 68),Z1990,Z1990⟩,⟨(R u127 Z3151 127),(R Z7791 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4320 u91 91)⟩,⟨⟨(R u79 Z744 79),Z6067,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2237,Z7010,Z2237,Z2237⟩,Z3351,(R Z4610 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5139 u96 96) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1464,(R Z6338 u116 116),Z1464,Z1464⟩,⟨(R u113 Z2532 113),(R (R Z7222 u44 44) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3680⟩,⟨⟨(R u15 Z320 15),(R (R Z5720 u96 96) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1786,(R Z6722 u68 68),Z1786,Z1786⟩,⟨(R u127 Z2852 127),Z7599,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3881⟩,⟨⟨(R u79 Z648 79),(R (R Z5869 u112 112) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6891,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3215,(R Z7850 u116 116),Z3215,Z3215⟩,(R Z4424 u91 91)⟩,⟨⟨(R u15 Z767 15),Z6120,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2326,(R Z7042 u82 82),Z2326,Z2326⟩,Z3437,(R (R Z4668 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5174 u106 106) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1504,Z6555,Z1504,Z1504⟩,⟨(R u49 Z2551 49),(R Z7256 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3733⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5747 u96 96) u112 112),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1828,(R (R Z6749 u68 68) u82 82),Z1828,Z1828⟩,⟨(R u113 Z2952 113),Z7693,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4033 u112 112)⟩,⟨⟨Z696,(R (R Z5963 u68 68) u82 82),Z696,Z696⟩,⟨Z2135,(R Z6916 u82 82),Z2135,Z2135⟩,(R u63 Z3247 63),(R Z4488 u106 106)⟩,⟨⟨Z1064,Z6156,Z1064,Z1064⟩,⟨Z2355,Z7078,Z2355,Z2355⟩,Z3498,(R Z4759 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5463 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6607,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z7289 u82 82),Z2700,Z2700⟩,Z3764⟩,⟨⟨(R u65 Z450 65),(R (R Z5784 u112 112) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1919 u102 102),(R Z6810 u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3037 63),(R Z7743 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4112 u76 76)⟩,⟨⟨Z718,(R (R Z6019 u68 68) u116 116),Z718,Z718⟩,⟨Z2203,Z6970,Z2203,Z2203⟩,(R u63 Z3271 63),(R Z4550 u96 96)⟩,⟨⟨Z1148,(R Z6203 u82 82),Z1148,Z1148⟩,⟨Z2384,Z7136,Z2384,Z2384⟩,Z3578,(R Z4856 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1324 90),(R Z6256 u83 83),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2511 49),(R (R (R Z7185 u82 82) u83 83) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3642⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5673 u102 102) u106 106),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1735,(R Z6688 u44 44),Z1735,Z1735⟩,⟨(R u63 Z2814 63),(R Z7441 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3854⟩,⟨⟨Z567,(R Z5828 u112 112),Z567,Z567⟩,⟨(R u104 Z2006 104),(R (R Z6869 u44 44) u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3162 127),(R Z7808 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4328 u96 96)⟩,⟨⟨(R u79 Z749 79),(R Z6082 u44 44),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z7015,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3359,(R Z4620 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5145 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1481,Z6435,Z1481,Z1481⟩,⟨(R u113 Z2538 113),(R Z7238 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3688⟩,⟨⟨(R u79 Z346 79),(R (R Z5724 u96 96) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1791,(R Z6727 u68 68),Z1791,Z1791⟩,⟨(R u54 Z2870 54),Z7606,(R u54 Z2870 54),(R u54 Z2870 54)⟩,Z3895⟩,⟨⟨(R u79 Z659 79),Z5882,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2096,Z6897,Z2096,Z2096⟩,(R Z3225 u118 118),(R Z4440 u91 91)⟩,⟨⟨Z811,Z6132,Z811,Z811⟩,⟨Z2342,(R Z7047 u82 82),Z2342,Z2342⟩,Z3456,Z4700⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5187 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1515 22),Z6566,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2597 49),(R Z7264 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3741⟩,⟨⟨(R u1 Z414 1),(R Z5751 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u104 Z1849 104),(R (R Z6756 u68 68) u82 82),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2977,Z7708,Z2977,Z2977⟩,(R Z4044 u124 124)⟩,⟨⟨Z705,(R Z5979 u68 68),Z705,Z705⟩,⟨Z2144,(R Z6923 u83 83),Z2144,Z2144⟩,(R u127 Z3252 127),Z4510⟩,⟨⟨(R Z1074 u86 86),(R (R Z6170 u82 82) u83 83),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2359,(R Z7102 u44 44),Z2359,Z2359⟩,Z3506,(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5484 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1628 u24 24) u28 28),Z6615,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2712 49),(R Z7345 u83 83),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3773⟩,⟨⟨Z463,(R Z5793 u102 102),Z463,Z463⟩,⟨Z1929,(R (R Z6815 u68 68) u116 116),Z1929,Z1929⟩,⟨Z3073,(R Z7754 u44 44),Z3073,Z3073⟩,(R Z4146 u96 96)⟩,⟨⟨Z722,Z6032,Z722,Z722⟩,⟨(R Z2214 u44 44),(R Z6987 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3292 127),Z4572⟩,⟨⟨(R u88 Z1159 88),(R Z6212 u82 82),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7151,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3594,(R Z4871 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5011 u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1333 90),(R (R Z6276 u44 44) u83 83),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2524 49),(R Z7193 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩,⟨⟨Z300,(R (R Z5703 u112 112) u124 124),Z300,Z300⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6707 u116 116),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2829,(R Z7450 u116 116),Z2829,Z2829⟩,Z3863⟩,⟨⟨Z618,(R (R Z5843 u106 106) u112 112),Z618,Z618⟩,⟨Z2029,(R (R (R Z6875 u44 44) u68 68) u116 116),Z2029,Z2029⟩,⟨Z3177,Z7814,Z3177,Z3177⟩,(R Z4342 u106 106)⟩,⟨⟨(R u15 Z759 15),Z6098,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2300,(R Z7027 u44 44),Z2300,Z2300⟩,Z3394,(R Z4636 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5154,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1494,Z6536,Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R (R Z7245 u82 82) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3703⟩,⟨⟨Z364,(R (R Z5730 u96 96) u124 124),Z364,Z364⟩,⟨Z1812,(R Z6737 u68 68),Z1812,Z1812⟩,⟨Z2912,(R Z7620 u116 116),Z2912,Z2912⟩,(R Z3998 u91 91)⟩,⟨⟨Z676,Z5930,Z676,Z676⟩,⟨Z2107,(R Z6902 u82 82),Z2107,Z2107⟩,(R u63 Z3232 63),(R Z4460 u91 91)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6140,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2347,(R Z7052 u82 82),Z2347,Z2347⟩,Z3464,(R (R Z4716 u112 112) u124 124)⟩⟩,⟨⟨⟨Z150,Z5191,Z150,Z150⟩,⟨(R u90 Z1533 90),Z6572,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2634 113),(R (R Z7269 u82 82) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3747⟩,⟨⟨(R u1 Z426 1),(R (R Z5757 u102 102) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1873,(R (R Z6763 u68 68) u82 82),Z1873,Z1873⟩,⟨(R u90 Z2998 90),(R (R Z7724 u44 44) u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R (R Z4072 u76 76) u91 91)⟩,⟨⟨Z710,(R Z6000 u68 68),Z710,Z710⟩,⟨Z2154,Z6936,Z2154,Z2154⟩,(R u127 Z3256 127),(R (R Z4520 u96 96) u102 102)⟩,⟨⟨(R u54 (R u22 Z1085 22) 54),(R Z6182 u82 82),(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z2363,(R Z7125 u116 116),Z2363,Z2363⟩,Z3542,(R Z4842 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z5505 u112 112),Z247,Z247⟩,⟨Z1659,(R Z6655 u44 44),Z1659,Z1659⟩,⟨(R u113 Z2743 113),(R (R Z7359 u83 83) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3800⟩,⟨⟨(R u90 Z491 90),(R (R Z5801 u102 102) u106 106),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1933,(R (R Z6834 u44 44) u68 68),Z1933,Z1933⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7759 u44 44),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z4160⟩,⟨⟨(R u15 Z728 15),(R Z6040 u83 83),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2223,Z6993,Z2223,Z2223⟩,Z3319,(R Z4584 u124 124)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R Z6218 u82 82),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7162,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3615,(R Z4879 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4899 u112 112) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z1268 90),(R Z6230 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7171 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3620⟩,⟨⟨(R u22 Z263 22),(R (R Z5654 u96 96) u102 102),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6663 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u54 (R u22 Z2768 22) 54),(R (R Z7372 u44 44) u83 83),(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩,Z3829⟩,⟨⟨(R u15 Z518 15),(R (R Z5811 u102 102) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u54 Z1944 54),(R Z6842 u68 68),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u63 Z3138 63),(R Z7767 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4180⟩,⟨⟨(R u15 Z741 15),Z6059,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2231,Z7000,Z2231,Z2231⟩,Z3326,(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5129 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1366 u28 28),Z6326,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2529 113),(R Z7217 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3666⟩,⟨⟨(R u15 Z315 15),(R Z5716 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1765,(R Z6718 u68 68),Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z7591,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3875⟩,⟨⟨(R u79 Z645 79),(R Z5863 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6885 u83 83),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z3200,(R Z7841 u116 116),Z3200,Z3200⟩,(R Z4364 u124 124)⟩,⟨⟨(R u15 Z764 15),(R Z6108 u83 83),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2313,(R Z7035 u116 116),Z2313,Z2313⟩,Z3418,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z5166,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1500,Z6548,Z1500,Z1500⟩,⟨(R u54 (R u49 Z2548 49) 54),(R (R Z7252 u44 44) u82 82),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3719⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z5743 u96 96) u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1818,(R (R Z6745 u68 68) u116 116),Z1818,Z1818⟩,⟨(R u113 Z2943 113),Z7688,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4014 u102 102)⟩,⟨⟨Z693,(R Z5959 u68 68),Z693,Z693⟩,⟨(R Z2131 u106 106),(R Z6911 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3241 63),Z4476⟩,⟨⟨(R Z941 u20 20),(R Z6152 u44 44),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2352,(R (R Z7065 u83 83) u116 116),Z2352,Z2352⟩,Z3493,(R (R Z4747 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5460 u96 96) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6588,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2671 u20 20),(R (R (R Z7284 u44 44) u82 82) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3761⟩,⟨⟨(R u65 Z446 65),(R Z5775 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1893,(R (R Z6790 u68 68) u116 116),Z1893,Z1893⟩,⟨(R u63 Z3023 63),Z7737,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4092 u76 76)⟩,⟨⟨Z715,(R (R Z6012 u44 44) u68 68),Z715,Z715⟩,⟨(R Z2159 u44 44),Z6961,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u63 Z3268 63),(R Z4536 u96 96)⟩,⟨⟨(R u54 (R u22 Z1096 22) 54),(R Z6196 u82 82),(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨Z2368,(R Z7132 u44 44),Z2368,Z2368⟩,Z3572,(R (R Z4852 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4962 u76 76) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z6236 u83 83),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2478 u40 40),(R (R Z7178 u82 82) u83 83),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3637⟩,⟨⟨Z284,(R (R Z5661 u96 96) u124 124),Z284,Z284⟩,⟨Z1712,(R Z6676 u44 44),Z1712,Z1712⟩,⟨Z2806,(R Z7418 u44 44),Z2806,Z2806⟩,Z3847⟩,⟨⟨(R u79 Z551 79),(R Z5815 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z2001 u40 40),(R (R Z6851 u44 44) u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3152 127),(R Z7795 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4322⟩,⟨⟨(R u79 Z746 79),Z6071,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2241,(R Z7011 u44 44),Z2241,Z2241⟩,Z3352,(R Z4612 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5140 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1465,Z6346,Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R Z7223 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3682⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5721 u96 96) u102 102) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1787,(R Z6723 u68 68),Z1787,Z1787⟩,⟨Z2855,(R Z7600 u44 44),Z2855,Z2855⟩,Z3882⟩,⟨⟨(R u79 Z656 79),(R Z5870 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z6893,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,Z3219,(R (R Z4426 u91 91) u96 96)⟩,⟨⟨(R u15 Z768 15),Z6126,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2328,(R Z7043 u82 82),Z2328,Z2328⟩,Z3439,(R Z4670 u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5177 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1508 22),Z6556,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2575 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3735⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1834,(R (R Z6753 u68 68) u82 82),Z1834,Z1834⟩,⟨(R u113 Z2955 113),(R Z7694 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4035 u112 112)⟩,⟨⟨Z697,(R (R Z5964 u68 68) u82 82),Z697,Z697⟩,⟨Z2141,(R Z6917 u83 83),Z2141,Z2141⟩,(R u127 Z3248 127),(R Z4498 u112 112)⟩,⟨⟨(R Z1070 u86 86),(R Z6159 u116 116),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2356,Z7081,Z2356,Z2356⟩,Z3500,(R Z4764 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5469 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6608,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u54 (R u49 Z2701 49) 54),(R (R Z7291 u82 82) u116 116),(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,Z3765⟩,⟨⟨(R u65 Z452 65),(R Z5785 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1920 u102 102),(R Z6812 u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3056 127),Z7744,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4132⟩,⟨⟨Z719,(R Z6027 u68 68),Z719,Z719⟩,⟨Z2204,Z6982,Z2204,Z2204⟩,(R u63 Z3272 63),(R Z4552 u96 96)⟩,⟨⟨(R Z1153 u24 24),(R Z6204 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z7142 u116 116),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3589,(R (R Z4857 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z6260 u83 83),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u49 Z2514 49),(R (R Z7187 u82 82) u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3644⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5676 u102 102) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1736,Z6699,Z1736,Z1736⟩,⟨(R u63 Z2815 63),Z7444,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3858⟩,⟨⟨Z576,(R Z5832 u112 112),Z576,Z576⟩,⟨(R u104 Z2007 104),(R Z6870 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3164 127),(R (R Z7809 u44 44) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4334 u102 102)⟩,⟨⟨(R u79 Z750 79),(R Z6083 u44 44),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),Z7023,(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3375,(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5146 u96 96) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1482,Z6494,Z1482,Z1482⟩,⟨(R u113 Z2540 113),(R Z7242 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3697⟩,⟨⟨Z349,(R (R Z5725 u96 96) u106 106),Z349,Z349⟩,⟨Z1796,(R (R Z6728 u68 68) u116 116),Z1796,Z1796⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7607 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z5886 u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2099,(R Z6898 u116 116),Z2099,Z2099⟩,(R Z3227 u118 118),(R Z4448 u91 91)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6135,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2343,(R (R Z7048 u44 44) u82 82),Z2343,Z2343⟩,Z3458,Z4706⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5188 u112 112) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1516,Z6567,Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z7266 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3742⟩,⟨⟨(R u1 Z415 1),(R (R Z5752 u96 96) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u104 Z1855 104),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2986,(R Z7709 u116 116),Z2986,Z2986⟩,Z4046⟩,⟨⟨Z706,(R Z5991 u68 68),Z706,Z706⟩,⟨Z2145,(R (R Z6927 u44 44) u83 83),Z2145,Z2145⟩,(R u127 Z3253 127),Z4512⟩,⟨⟨Z1075,(R (R Z6172 u82 82) u83 83),Z1075,Z1075⟩,⟨Z2360,Z7118,Z2360,Z2360⟩,Z3536,(R (R Z4827 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5490 u106 106) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1629 u28 28),Z6616,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2717 49),(R Z7352 u83 83),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3793⟩,⟨⟨Z472,(R (R Z5796 u102 102) u106 106),Z472,Z472⟩,⟨(R u54 Z1930 54),(R Z6829 u68 68),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z3082,Z7755,Z3082,Z3082⟩,(R Z4148 u96 96)⟩,⟨⟨Z723,(R Z6034 u82 82),Z723,Z723⟩,⟨Z2217,(R Z6989 u116 116),Z2217,Z2217⟩,(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z4574 u112 112)⟩,⟨⟨(R Z1181 u83 83),(R (R Z6214 u44 44) u82 82),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z7158 u44 44),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3595,(R (R Z4872 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5017 u76 76) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z6280 u83 83),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u113 Z2525 113),(R Z7196 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3651⟩,⟨⟨(R u15 Z302 15),(R (R Z5708 u96 96) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6713 u68 68),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u127 Z2834 127),(R Z7458 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3864⟩,⟨⟨(R u15 Z621 15),(R Z5846 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z2062 104),(R (R Z6877 u44 44) u68 68),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u54 Z3182 54),(R Z7833 u44 44),(R u54 Z3182 54),(R u54 Z3182 54)⟩,(R Z4344 u106 106)⟩,⟨⟨(R u15 Z760 15),Z6099,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2302,(R (R Z7028 u44 44) u116 116),Z2302,Z2302⟩,Z3395,Z4640⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5158 u102 102) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1495,Z6539,Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z7247 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3704⟩,⟨⟨(R Z375 u40 40),(R Z5731 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1813,(R Z6738 u68 68),Z1813,Z1813⟩,⟨(R u49 Z2920 49),(R Z7623 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4002⟩,⟨⟨Z686,(R Z5943 u116 116),Z686,Z686⟩,⟨Z2108,(R Z6906 u82 82),Z2108,Z2108⟩,(R u63 Z3233 63),(R Z4468 u91 91)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6146,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2348,(R Z7057 u83 83),Z2348,Z2348⟩,Z3465,(R Z4720 u112 112)⟩⟩,⟨⟨⟨Z152,(R Z5454 u96 96),Z152,Z152⟩,⟨Z1536,Z6579,Z1536,Z1536⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7271 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3756⟩,⟨⟨(R u65 Z434 65),(R Z5761 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1879,(R (R (R Z6774 u44 44) u68 68) u83 83),Z1879,Z1879⟩,⟨(R u90 Z3009 90),(R Z7727 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z4076 u76 76)⟩,⟨⟨Z711,(R Z6006 u68 68),Z711,Z711⟩,⟨Z2155,Z6937,Z2155,Z2155⟩,(R u127 Z3257 127),(R Z4524 u96 96)⟩,⟨⟨(R u54 (R u22 Z1086 22) 54),(R Z6190 u82 82),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z2364,Z7127,Z2364,Z2364⟩,Z3553,(R Z4845 u112 112)⟩⟩,⟨⟨⟨(R u22 Z250 22),(R (R Z5594 u91 91) u112 112),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6656 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R Z7361 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3813⟩,⟨⟨(R u90 Z502 90),(R Z5802 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u54 Z1934 54),(R Z6835 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7760 u44 44) u116 116),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4162 u106 106)⟩,⟨⟨(R u15 Z730 15),Z6043,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2224,Z6995,Z2224,Z2224⟩,Z3320,Z4588⟩,⟨⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z6219 u82 82),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7163 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3616,(R (R Z4885 u106 106) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18592 ok18592)
