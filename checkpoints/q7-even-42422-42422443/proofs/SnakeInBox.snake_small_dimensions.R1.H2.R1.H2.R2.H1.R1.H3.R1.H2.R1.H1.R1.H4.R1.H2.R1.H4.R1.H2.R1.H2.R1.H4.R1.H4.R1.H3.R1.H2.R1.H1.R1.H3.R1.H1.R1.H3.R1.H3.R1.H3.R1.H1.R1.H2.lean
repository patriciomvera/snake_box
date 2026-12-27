import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s17593 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150341751067296202780) (lf 155653) (lf 155653)) (node (lf 135252682399910) (lf 1004418179583852624) (lf 135252682399910) (lf 135252682399910)) (lf 7047258149) (lf 3522881)) (node (node (lf 7600842263877932630150) (lf 92365419773992) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 614467) (lf 11408850964) (lf 614467) (lf 614467)) (lf 7584210991) (lf 878301992559493136)) (node (node (lf 270353) (lf 138546787188788) (lf 270353) (lf 270353)) (node (lf 8781650092566125297806) (lf 134151559610406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2039929) (lf 1116999921515298860)) (node (node (lf 59926403915789) (lf 1004400584444756004) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733373595) (lf 14764834908) (lf 121510733373595) (lf 121510733373595)) (lf 2105473) (lf 1080977173353726030))) (node (node (node (lf 1409392645) (lf 85767544537116) (lf 1409392645) (lf 1409392645)) (node (lf 32439015923739) (lf 90167201529868) (lf 32439015923739) (lf 32439015923739)) (lf 7047274535) (lf 3424599)) (node (node (lf 10182836931262867980292) (lf 783720897994670124) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 963883583311200390) (lf 115454224302100) (lf 963883583311200390) (lf 963883583311200390)) (lf 141303419314385) (lf 756694358065217564)) (node (node (lf 774711505958748292) (lf 1116992771199664182) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416017) (lf 936842188229836842) (lf 5436416017) (lf 5436416017)) (lf 8389615675) (lf 113262784528436)) (node (node (lf 855780147877691534) (lf 1004417077253636134) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510321749) (lf 909834881834975288) (lf 6510321749) (lf 6510321749)) (lf 3260675) (lf 119857706958938))) (node (node (node (lf 1187975) (lf 7600833269868454576168) (lf 1187975) (lf 1187975)) (node (lf 1548349) (lf 107756703383564) (lf 1548349) (lf 1548349)) (lf 62129453998121) (lf 3178857)) (node (node (lf 14698111123) (lf 837764094328520748) (lf 14698111123) (lf 14698111123)) (node (lf 1053962173398212802) (lf 103365099356196) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846315731) (lf 1134996726765027356)) (node (node (lf 8486322024707295297670) (lf 1117024657037197408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1089990970954113218) (lf 107764756545596) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 139105067245757) (lf 1080963977066709046)) (node (node (lf 33538930286643) (lf 1564780) (lf 33538930286643) (lf 33538930286643)) (node (lf 794719) (lf 8560172059089269456956) (lf 794719) (lf 794719)) (lf 3490077) (lf 702640711539064848))) (node (node (node (lf 1946296333) (lf 981877083783725096) (lf 1946296333) (lf 1946296333)) (node (lf 139100905906333) (lf 1098989367538040844) (lf 139100905906333) (lf 139100905906333)) (lf 1117024664621465768) (lf 3219847)) (node (node (lf 14765490333) (lf 95662343880750) (lf 14765490333) (lf 14765490333)) (node (lf 7315529741) (lf 7453367401470543560740) (lf 7315529741) (lf 7315529741)) (lf 136355885498596) (lf 783720904101576748)) (node (node (lf 129204361732267) (lf 14966161420) (lf 129204361732267) (lf 129204361732267)) (node (lf 47834326425623) (lf 134153572876356) (lf 47834326425623) (lf 47834326425623)) (lf 14093889000144529899614) (lf 1135009371618508858)) (node (node (lf 33538661720085) (lf 1004413780731969604) (lf 33538661720085) (lf 33538661720085)) (node (lf 1925349) (lf 990899677409542212) (lf 1925349) (lf 1925349)) (lf 3162419) (lf 1080943082922737680)))) (node (node (node (node (lf 1204357) (lf 6715389547731715719196) (lf 1204357) (lf 1204357)) (node (lf 66524279136309) (lf 127556167499880) (lf 66524279136309) (lf 66524279136309)) (lf 7852564517) (lf 3293509)) (node (node (lf 1225023081257508878) (lf 927833887852838952) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 1663171) (lf 13153894420) (lf 1663171) (lf 1663171)) (lf 16175194319) (lf 107212047974416)) (node (node (lf 319523) (lf 1117005965339246644) (lf 319523) (lf 319523)) (node (lf 5436465225) (lf 9002893904764476096550) (lf 5436465225) (lf 5436465225)) (lf 13872528070710259417144) (lf 927848737299611694)) (node (node (lf 11611226276) (lf 1004410480049553444) (lf 11611226276) (lf 11611226276)) (node (lf 9224371956933029675162) (lf 16375513196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056893) (lf 119857706909780))) (node (node (node (lf 4630683653) (lf 837755297430192156) (lf 4630683653) (lf 4630683653)) (node (lf 103916399648939) (lf 936842186350477324) (lf 103916399648939) (lf 103916399648939)) (lf 15638257863) (lf 3490139)) (node (node (lf 83418980840616371454885892) (lf 94562832252972) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 44535120453701) (lf 990899676335603732) (lf 44535120453701) (lf 44535120453701)) (lf 1153054011731804368) (lf 878301993364799516)) (node (node (lf 1026915284114751620) (lf 1135009369000935482) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192777) (lf 114361155321906) (lf 62128917192777) (lf 62128917192777)) (lf 16980599003) (lf 13087014964)) (node (node (lf 8781505959233624260750) (lf 122606955888682) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510321693) (lf 1044942872669356088) (lf 6510321693) (lf 6510321693)) (lf 3350935) (lf 1135026963804553306))) (node (node (node (lf 1384593) (lf 774711501327269928) (lf 1384593) (lf 1384593)) (node (lf 8389107771) (lf 1044938474622779404) (lf 8389107771) (lf 8389107771)) (lf 108807751456828358694338600) (lf 3408241)) (node (node (lf 8043618171440365453450) (lf 1080958476085690412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634058124478159274122) (lf 127554355527716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 66528306159701) (lf 92369915904040)) (node (node (lf 57728185999399) (lf 122606686879756) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 115461338054716) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 141304224522429) (lf 1135014320695902262)) (node (node (lf 33538661834789) (lf 1004410480989077554) (lf 33538661834789) (lf 33538661834789)) (node (lf 1827035) (lf 1044938474891575356) (lf 1827035) (lf 1827035)) (lf 3178789) (lf 7600815242275805528080))) (node (node (node (lf 3154255887) (lf 1134999473396023336) (lf 3154255887) (lf 3154255887)) (node (lf 1135011022429847708) (lf 120953527566348) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 7181262891) (lf 3383707)) (node (node (lf 221199) (lf 1116988373153153070) (lf 221199) (lf 221199)) (node (lf 7315628045) (lf 909817291930681380) (lf 7315628045) (lf 7315628045)) (lf 8121147479) (lf 837764099630121004)) (node (node (lf 8633859947400709554314) (lf 1564692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16577650899) (lf 120959835799626) (lf 16577650899) (lf 16577650899)) (lf 2105567) (lf 13086916680)) (node (node (lf 93091568025198314593337380) (lf 1044957722250641476) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1925351) (lf 936859780415881290) (lf 1925351) (lf 1925351)) (lf 3359031) (lf 79171280240656)))) (node (node (node (node (lf 1204359) (lf 774704903452196892) (lf 1204359) (lf 1204359)) (node (lf 3825639465) (lf 163852) (lf 3825639465) (lf 3825639465)) (lf 15638241445) (lf 3391821)) (node (node (lf 1204243) (lf 92365419872296) (lf 1204243) (lf 1204243)) (node (lf 97926681115941660810297348) (lf 14093533204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911055) (lf 107212048072720)) (node (node (lf 1368227) (lf 136347495596084) (lf 1368227) (lf 1368227)) (node (lf 53331750412361) (lf 107763548586026) (lf 53331750412361) (lf 53331750412361)) (lf 16712130793) (lf 107214061436974)) (node (node (lf 25841409253391) (lf 105014367191076) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555817045) (lf 9002893911361545863218) (lf 53332555817045) (lf 53332555817045)) (lf 8657969249) (lf 131952334995540))) (node (node (node (lf 13221798021) (lf 85768350105628) (lf 13221798021) (lf 13221798021)) (node (lf 138001394393259) (lf 13288128524) (lf 138001394393259) (lf 138001394393259)) (lf 16577781959) (lf 3440993)) (node (node (lf 3959660571) (lf 94564442865708) (lf 3959660571) (lf 3959660571)) (node (lf 1477237857751474246) (lf 1098993765584617492) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 7852679219) (lf 89620667334684)) (node (node (lf 100617059377319) (lf 131948912214088) (lf 100617059377319) (lf 100617059377319)) (node (lf 132505178595473) (lf 12616958008) (lf 132505178595473) (lf 132505178595473)) (lf 16846250203) (lf 138549404860468)) (node (node (lf 92487031319405306755432466) (lf 12617244732) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718556701) (lf 1044943972181000248) (lf 68725718556701) (lf 68725718556701)) (lf 3457297) (lf 136350381572192))) (node (node (node (lf 5033271307) (lf 783718697629237288) (lf 5033271307) (lf 5033271307)) (node (lf 4094074909) (lf 990899676335603724) (lf 4094074909) (lf 4094074909)) (lf 136905372803301) (lf 3539313)) (node (node (lf 51131384569877) (lf 981879282807242796) (lf 51131384569877) (lf 51131384569877)) (node (lf 6241738821) (lf 6936777502612443775012) (lf 6241738821) (lf 6241738821)) (lf 68727329169461) (lf 107213658587176)) (node (node (lf 15637749927) (lf 122607492284428) (lf 15637749927) (lf 15637749927)) (node (lf 64327135158341) (lf 134153036005436) (lf 64327135158341) (lf 64327135158341)) (lf 1153060609606779068) (lf 102265520816186)) (node (node (lf 64324987412517) (lf 122608163455032) (lf 64324987412517) (lf 64324987412517)) (node (lf 12986944728738600452128) (lf 909834884116725828) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3326245) (lf 774698304234946576))) (node (node (node (lf 9731956871) (lf 819747497601056808) (lf 9731956871) (lf 9731956871)) (node (lf 1564847) (lf 882795691481792532) (lf 1564847) (lf 1564847)) (lf 16846250155) (lf 734172510832263184)) (node (node (lf 1564827) (lf 102260219002932) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 6936741474914936373286) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 927836092177694764)) (node (node (lf 33538124898341) (lf 122608700391444) (lf 33538124898341) (lf 33538124898341)) (node (lf 2031830) (lf 120960238452816) (lf 2031830) (lf 2031830)) (lf 2056415) (lf 136352529055816)) (node (node (lf 30239992635415) (lf 1004418178912763974) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990891) (lf 1098989367538319434) (lf 1990891) (lf 1990891)) (lf 3359035) (lf 927820694518611984)))) (node (node (node (node (lf 1335435) (lf 8855211860285916020764) (lf 1335435) (lf 1335435)) (node (lf 1531963) (lf 11006148620) (lf 1531963) (lf 1531963)) (lf 1099005867796758692) (lf 3457359)) (node (node (lf 14161240211) (lf 1116985074618466344) (lf 14161240211) (lf 14161240211)) (node (lf 125357547602052) (lf 16375513108) (lf 125357547602052) (lf 125357547602052)) (lf 1974385) (lf 89619862126608)) (node (node (lf 88255274378863047984037892) (lf 136347495694388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750412305) (lf 11409391658) (lf 53331750412305) (lf 53331750412305)) (lf 17249018089) (lf 107214597963828)) (node (node (lf 1360147563759845390) (lf 14966636582) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 6241869909) (lf 936852081955274808) (lf 6241869909) (lf 6241869909)) (lf 17249050865) (lf 981902379597906006))) (node (node (node (lf 1630343) (lf 774711498374479912) (lf 1630343) (lf 1630343)) (node (lf 9224227824150620029098) (lf 15570108428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1908841) (lf 3539297)) (node (node (lf 10537361547) (lf 819749695013699628) (lf 10537361547) (lf 10537361547)) (node (lf 7181393995) (lf 93469494558756) (lf 7181393995) (lf 7181393995)) (lf 16443662547) (lf 89620667432988)) (node (node (lf 6715398561535624495238) (lf 138546787385416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131955422773392) (lf 14764703800) (lf 131955422773392) (lf 131955422773392)) (lf 2072701) (lf 927848737836482614)) (node (node (lf 837769598262853778) (lf 14966898758) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832844956) (lf 1098992666072973368) (lf 14832844956) (lf 14832844956)) (lf 3277077) (lf 1117024662070427760))) (node (node (node (lf 11476885643) (lf 92363808997416) (lf 11476885643) (lf 11476885643)) (node (lf 8389107741) (lf 936859778536783884) (lf 8389107741) (lf 8389107741)) (lf 1117024664621465828) (lf 3424633)) (node (node (lf 121508719730843) (lf 1135001672419541036) (lf 121508719730843) (lf 121508719730843)) (node (lf 6241738765) (lf 936838887815708708) (lf 6241738765) (lf 6241738765)) (lf 139104933028069) (lf 107213658783784)) (node (node (lf 32438747504683) (lf 122609103093772) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995510293) (lf 115461874925636) (lf 51132995510293) (lf 51132995510293)) (lf 1056879) (lf 107214866743354)) (node (node (lf 64325524332597) (lf 122609640030264) (lf 64325524332597) (lf 64325524332597)) (node (lf 843877) (lf 936856481880997956) (lf 843877) (lf 843877)) (lf 3309867) (lf 8855211853688846254096))) (node (node (node (lf 13892706443) (lf 9150422822457658785832) (lf 13892706443) (lf 13892706443)) (node (lf 175930450870304) (lf 11140382740) (lf 175930450870304) (lf 175930450870304)) (lf 8389533805) (lf 878296495001272336)) (node (node (lf 122058542629006) (lf 5637734452) (lf 122058542629006) (lf 122058542629006)) (node (lf 114912858300559) (lf 107763280150566) (lf 114912858300559) (lf 114912858300559)) (lf 16577880247) (lf 981879287706239020)) (node (node (lf 59927477723179) (lf 14966161428) (lf 59927477723179) (lf 59927477723179)) (node (lf 104576584825608357357895706) (lf 120960372670546) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023615) (lf 981897981551394894)) (node (node (lf 11437512780695877238806) (lf 1044957722653294666) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1990819) (lf 9003002015344788996178) (lf 1990819) (lf 1990819)) (lf 3408193) (lf 756690502795198492))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297915703657241051164) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107989974220161190) (lf 1099000918584492112) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7315693637) (lf 3547567)) (node (node (lf 1187857) (lf 1080956277062434856) (lf 1187857) (lf 1187857)) (node (lf 680003) (lf 11945787412) (lf 680003) (lf 680003)) (lf 7449731119) (lf 837759150552727568)) (node (node (lf 6509830161) (lf 981897974504865844) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125265038) (lf 6936777503711955402790) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528306077753) (lf 1135001675037114412)) (node (node (lf 59927477723149) (lf 122606552809508) (lf 59927477723149) (lf 59927477723149)) (node (lf 138003407790235) (lf 134155183489116) (lf 138003407790235) (lf 138003407790235)) (lf 8658067577) (lf 1117005970372755534))) (node (node (node (lf 2483134469) (lf 1116978477548339228) (lf 2483134469) (lf 2483134469)) (node (lf 67623924949035) (lf 11140382732) (lf 67623924949035) (lf 67623924949035)) (lf 6912794663) (lf 3359067)) (node (node (lf 10182981046450943836164) (lf 783720898799976492) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1035941177349128326) (lf 134148203675668) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140753663541480) (lf 774708756574732316)) (node (node (lf 1026915284316102818) (lf 1116992771199762486) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7584096337) (lf 11945836594) (lf 7584096337) (lf 7584096337)) (lf 8255135803) (lf 13086916660)) (node (node (lf 1071961176664260774) (lf 122606687453222) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057749) (lf 936856480001851448) (lf 68725987057749) (lf 68725987057749)) (lf 3285391) (lf 119859854442586))) (node (node (node (lf 1384583) (lf 774711500521963560) (lf 1384583) (lf 1384583)) (node (lf 4094124085) (lf 111055640920076) (lf 4094124085) (lf 4094124085)) (lf 66527500509225) (lf 3211625)) (node (node (lf 12550627467) (lf 9297996777246626889772) (lf 12550627467) (lf 12550627467)) (node (lf 981897982089117834) (lf 107763145932836) (lf 981897982089117834) (lf 981897982089117834)) (lf 16846315699) (lf 1135014318951071772)) (node (node (lf 1384489) (lf 14965440524) (lf 1384489) (lf 1384489)) (node (lf 981902380672499858) (lf 108864268189756) (lf 981902380672499858) (lf 981902380672499858)) (lf 139105067049149) (lf 1080971125167358006)) (node (node (lf 31339638579237) (lf 16376127604) (lf 31339638579237) (lf 31339638579237)) (node (lf 778331) (lf 9002893916859104002108) (lf 778331) (lf 778331)) (lf 3522845) (lf 702640713149677584))) (node (node (node (lf 3020038157) (lf 92365419610152) (lf 3020038157) (lf 3020038157)) (node (lf 103916332482716) (lf 990906273405468684) (lf 103916332482716) (lf 103916332482716)) (lf 1117024664621449384) (lf 3391869)) (node (node (lf 270359) (lf 95663149187118) (lf 270359) (lf 270359)) (node (lf 7315628101) (lf 7748515306650433257508) (lf 7315628101) (lf 7315628101)) (lf 138554908754148) (lf 94568939159596)) (node (node (lf 129205167038635) (lf 134155384815628) (lf 129205167038635) (lf 129205167038635)) (node (lf 12618104422856248672278) (lf 114362497499206) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105595) (lf 1135014320964337722)) (node (node (lf 64325524299813) (lf 1004417079266902084) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990885) (lf 9003002007648207601732) (lf 1990885) (lf 1990885)) (lf 3277107) (lf 1116971880478572560)))) (node (node (node (node (lf 1335429) (lf 6862963500321660567580) (lf 1335429) (lf 1335429)) (node (lf 3825655849) (lf 127558314983528) (lf 3825655849) (lf 3825655849)) (lf 6778560549) (lf 3342661)) (node (node (lf 1225023081257508876) (lf 927833888658145320) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 1728707) (lf 13288128532) (lf 1728707) (lf 1728707)) (lf 16175194287) (lf 927831143100301328)) (node (node (lf 352291) (lf 119852807913524) (lf 352291) (lf 352291)) (node (lf 6510223439) (lf 9002956955159259398182) (lf 6510223439) (lf 6510223439)) (lf 13872528070710125199416) (lf 107214061338670)) (node (node (lf 12617883818) (lf 1004411579561197604) (lf 12617883818) (lf 12617883818)) (node (lf 9224371956933029609626) (lf 846774590507515954) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034801) (lf 119859854393428))) (node (node (node (lf 4630814725) (lf 85768350007324) (lf 4630814725) (lf 4630814725)) (node (lf 103916399648923) (lf 458764) (lf 103916399648923) (lf 103916399648923)) (lf 15638257831) (lf 3318163)) (node (node (lf 10182981059645553156100) (lf 927836086473228332) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 57729259987013) (lf 1098986069003108372) (lf 57729259987013) (lf 57729259987013)) (lf 140753663492304) (lf 837759151358033948)) (node (node (lf 1368103) (lf 113256140750920) (lf 1368103) (lf 1368103)) (node (lf 53331750363153) (lf 120958225186866) (lf 53331750363153) (lf 53331750363153)) (lf 16980598971) (lf 131954482479156)) (node (node (lf 1466419) (lf 12819251250) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 107759387836472) (lf 68725987057693) (lf 68725987057693)) (lf 3482023) (lf 1135026965952036954))) (node (node (node (lf 92368641507460) (lf 8855211866882985787432) (lf 92368641507460) (lf 92368641507460)) (node (lf 33539064504349) (lf 909834881834975244) (lf 33539064504349) (lf 33539064504349)) (lf 136905372803303) (lf 3457393)) (node (node (lf 1286173) (lf 1116987273641525292) (lf 1286173) (lf 1286173)) (node (lf 5436432453) (lf 11006738468) (lf 5436432453) (lf 5436432453)) (lf 68727597867093) (lf 107213658423336)) (node (node (lf 57728185999397) (lf 122606955347980) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995625029) (lf 120958896275516) (lf 51132995625029) (lf 51132995625029)) (lf 139104664395965) (lf 107214866546746)) (node (node (lf 33538661834773) (lf 1004411580500721714) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827031) (lf 7674755369545411149892) (lf 1827031) (lf 1827031)) (lf 3195173) (lf 756683908678221840))) (node (node (node (lf 5301739535) (lf 6863008542915004121128) (lf 5301739535) (lf 5301739535)) (node (lf 138551150084252) (lf 127550597431308) (lf 138551150084252) (lf 138551150084252)) (lf 16040943819) (lf 3408255)) (node (node (lf 188431) (lf 100060390408244) (lf 188431) (lf 188431)) (node (lf 12249124504285802479684) (lf 936838889694953508) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 8121147447) (lf 878304193461829676)) (node (node (lf 8633913990596238000266) (lf 122607492284436) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16577650887) (lf 127556905664586) (lf 16577650887) (lf 16577650887)) (lf 2105535) (lf 119859854393416)) (node (node (lf 93091568025198314593222676) (lf 122608700719172) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1990887) (lf 945866979670638666) (lf 1990887) (lf 1990887)) (lf 3424567) (lf 1080943082922901520)))) (node (node (node (node (lf 1335431) (lf 7895981168451274506268) (lf 1335431) (lf 1335431)) (node (lf 8120639541) (lf 107756703088652) (lf 8120639541) (lf 8120639541)) (lf 16443547845) (lf 3359055)) (node (node (lf 3422724115) (lf 1080956277062533160) (lf 3422724115) (lf 3422724115)) (node (lf 15302435010) (lf 14764703764) (lf 15302435010) (lf 15302435010)) (lf 16040911023) (lf 963877532305375248)) (node (node (lf 1400995) (lf 138546787287092) (lf 1400995) (lf 1400995)) (node (lf 62127843434569) (lf 114360618450986) (lf 62127843434569) (lf 62127843434569)) (lf 141303956283625) (lf 1080971124630487086)) (node (node (lf 61026049810471) (lf 122606553235492) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510321755) (lf 1098976173398786098) (lf 6510321755) (lf 6510321755)) (lf 1056881) (lf 131954482479188))) (node (node (node (lf 4765048839) (lf 1134992876326518812) (lf 4765048839) (lf 4765048839)) (node (lf 102816351084699) (lf 13556596748) (lf 102816351084699) (lf 102816351084699)) (lf 16577781927) (lf 3473761)) (node (node (lf 6107144219) (lf 1080958476085526572) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 1098999263142838292) (lf 1663051) (lf 1663051)) (lf 7718199347) (lf 107212853379100)) (node (node (lf 127005338443943) (lf 136347495596104) (lf 127005338443943) (lf 127005338443943)) (node (lf 16107839694) (lf 13153894456) (lf 16107839694) (lf 16107839694)) (lf 16846250171) (lf 138551552344116)) (node (node (lf 102816619585683) (lf 13154902084) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369885) (lf 111057922768952) (lf 8389369885) (lf 8389369885)) (lf 3490065) (lf 136352529055840))) (node (node (node (lf 5033385995) (lf 783718699776720936) (lf 5033385995) (lf 5033385995)) (node (lf 8389107765) (lf 1044942872669356044) (lf 8389107765) (lf 8389107765)) (lf 132506789388457) (lf 3309941)) (node (node (lf 51131384569869) (lf 94564443127852) (lf 51131384569869) (lf 51131384569869)) (node (lf 7315480645) (lf 7231925407792333471780) (lf 7315480645) (lf 7315480645)) (lf 112434528969722038816768052) (lf 92369916166184)) (node (node (lf 15637749925) (lf 12818251788) (lf 15637749925) (lf 15637749925)) (node (lf 46734814781461) (lf 108864805060676) (lf 46734814781461) (lf 46734814781461)) (lf 1139548161054572732) (lf 107214866645050)) (node (node (lf 64324987412501) (lf 122608700391480) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695200) (lf 9002920942854914785348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3309863) (lf 774698305577123856))) (node (node (node (lf 11745239183) (lf 9150404808059149271080) (lf 11745239183) (lf 11745239183)) (node (lf 175925887434784) (lf 936838887815544852) (lf 175925887434784) (lf 175925887434784)) (lf 15772246187) (lf 878287698908119056)) (node (node (lf 1826971) (lf 1116994970222805044) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929465358) (lf 97867675353126) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712130775) (lf 94568939421740)) (node (node (lf 24741897609229) (lf 122608834625556) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 127557308317776) (lf 1794139) (lf 1794139)) (lf 2056383) (lf 138551552344136)) (node (node (lf 65424633258023) (lf 108864469827654) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925315) (lf 9002956978249003581520) (lf 1925315) (lf 1925315)) (lf 3391803) (lf 79171280338960)))) (node (node (node (node (lf 1597579) (lf 9150359765465805717532) (lf 1597579) (lf 1597579)) (node (lf 33539064487979) (lf 882795691481792524) (lf 33539064487979) (lf 33539064487979)) (lf 1892455) (lf 3490127)) (node (node (lf 14161436819) (lf 1134999473396383784) (lf 14161436819) (lf 14161436819)) (node (lf 47834058006599) (lf 882803388063301652) (lf 47834058006599) (lf 47834058006599)) (lf 13577380161132323242064) (lf 107212048171024)) (node (node (lf 88255274414891845003001860) (lf 1117024657037197364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843434513) (lf 134151828045866) (lf 62127843434513) (lf 62127843434513)) (lf 1153058410315284712) (lf 102265520603188)) (node (node (lf 96218744414351) (lf 122606687027238) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 1044938474622779448) (lf 51133398294557) (lf 51133398294557)) (lf 17249018097) (lf 117660831187030))) (node (node (node (lf 11208351879) (lf 6715389554328785485864) (lf 11208351879) (lf 11208351879)) (node (lf 9224227824150620029082) (lf 884748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 57731273269289) (lf 3162467)) (node (node (lf 12550643867) (lf 819749695819005996) (lf 12550643867) (lf 12550643867)) (node (lf 99740291233317385788735498) (lf 7674611236765148987428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16443662515) (lf 107212853477404)) (node (node (lf 8486322024707362447522) (lf 1080977167783559246) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16107839632) (lf 15570108472) (lf 16107839632) (lf 16107839632)) (lf 114852675792889672658288700) (lf 981891933365026870)) (node (node (lf 1089973376620322978) (lf 14966997074) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138553297944732) (lf 1098993765584617528) (lf 138553297944732) (lf 138553297944732)) (lf 3293461) (lf 1135043458626453624))) (node (node (node (lf 13624369291) (lf 927833887449972776) (lf 13624369291) (lf 13624369291)) (node (lf 103916399599773) (lf 945866977925742604) (lf 103916399599773) (lf 103916399599773)) (lf 9150666052579048063144) (lf 3449251)) (node (node (lf 12617752730) (lf 1080958476085887020) (lf 12617752730) (lf 12617752730)) (node (lf 7315480589) (lf 1098968476816965668) (lf 7315480589) (lf 7315480589)) (lf 1135043461982863588) (lf 1080956280485314600)) (node (node (lf 90068884532266470469812234) (lf 122609640030220) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045589) (lf 120959433146436) (lf 64327672045589) (lf 64327672045589)) (lf 1007735) (lf 1080966176089964602)) (node (node (lf 31339638464533) (lf 12818677816) (lf 31339638464533) (lf 31339638464533)) (node (lf 942183) (lf 945863681135755332) (lf 942183) (lf 942183)) (lf 3359023) (lf 79169669464080))) (node (node (node (lf 11745222791) (lf 927833887450136616) (lf 11745222791) (lf 11745222791)) (node (lf 175930450837536) (lf 882796790993436692) (lf 175930450837536) (lf 175930450837536)) (lf 7584194605) (lf 89619861766160)) (node (node (lf 2214830097) (lf 6443040820) (lf 2214830097) (lf 2214830097)) (node (lf 113813078204559) (lf 114360350015526) (lf 113813078204559) (lf 113813078204559)) (lf 16577781975) (lf 94568939520044)) (node (node (lf 59926403964941) (lf 134155384815636) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510733439179) (lf 127557442535506) (lf 121510733439179) (lf 121510733439179)) (lf 1958111) (lf 113260637192270)) (node (node (lf 135801968418983) (lf 111063493083210) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 1098999263142969436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961) (lf 6715371533333206204444))))) (node (node (node (node (node (lf 1106053) (lf 6420241642551826022428) (lf 1106053) (lf 1106053)) (node (lf 3825655861) (lf 122609640243282) (lf 3825655861) (lf 3825655861)) (lf 7315693605) (lf 3178821)) (node (node (lf 1225023080250851340) (lf 1116985074618269736) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1614019) (lf 458772) (lf 1614019) (lf 1614019)) (lf 16175194347) (lf 878304191582781456)) (node (node (lf 794657) (lf 113256140750900) (lf 794657) (lf 794657)) (node (lf 8781650092016033906830) (lf 846767993437749286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13872528070710259515448) (lf 878301994572759086)) (node (node (lf 103365704237220) (lf 1004406082002976804) (lf 103365704237220) (lf 103365704237220)) (node (lf 9224371956933029675210) (lf 15570141288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067569) (lf 1135020368882270286))) (node (node (node (lf 4630618117) (lf 1134992876326256668) (lf 4630618117) (lf 4630618117)) (node (lf 11585104750433446281242) (lf 11408850956) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16040927463) (lf 3391835)) (node (node (lf 10182981059645553156114) (lf 819749693805723692) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1035945575395639430) (lf 1098981670956531732) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132507124957392) (lf 89620667072540)) (node (node (lf 8412490009117514285188) (lf 1116992771199860790) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510223377) (lf 103366038880306) (lf 6510223377) (lf 6510223377)) (lf 16980599027) (lf 117660831105076)) (node (node (lf 1071961176664260750) (lf 1099000915765919782) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555767837) (lf 945863679390810168) (lf 53332555767837) (lf 53332555767837)) (lf 3293443) (lf 1080983770423492698))) (node (node (node (lf 1187973) (lf 7895981175048344272936) (lf 1187973) (lf 1187973)) (node (lf 4094124077) (lf 114354578456588) (lf 4094124077) (lf 4094124077)) (lf 108807751488355205487820840) (lf 3285391)) (node (node (lf 14698111115) (lf 927836086473392172) (lf 14698111115) (lf 14698111115)) (node (lf 1053955576127045770) (lf 114360215797796) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16309182643) (lf 774711505823563816)) (node (node (lf 31338833174565) (lf 105014366601228) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089988771729391762) (lf 111063291478076) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141304224719069) (lf 1116992774085738550)) (node (node (lf 31339638579221) (lf 16376389748) (lf 31339638579221) (lf 31339638579221)) (node (lf 778327) (lf 9002947960054632546364) (lf 778327) (lf 778327)) (lf 3359007) (lf 6346436645261274316816))) (node (node (node (lf 3020136461) (lf 1080956277062271016) (lf 3020136461) (lf 3020136461)) (node (lf 138551150198956) (lf 114356457701388) (lf 138551150198956) (lf 138551150198956)) (lf 1925227) (lf 3416479)) (node (node (lf 270351) (lf 1116988373152989230) (lf 270351) (lf 270351)) (node (lf 6241689613) (lf 882795694166409252) (lf 6241689613) (lf 6241689613)) (lf 138555110105316) (lf 107213926858796)) (node (node (lf 6862972516324592599178) (lf 122606552645652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12618104422856248573974) (lf 127556637229126) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2105591) (lf 113260637044808)) (node (node (lf 64325524299797) (lf 1004418178778546244) (lf 64325524299797) (lf 64325524299797)) (node (lf 1876163) (lf 1044942872938086468) (lf 1876163) (lf 1876163)) (lf 3309875) (lf 927820693310603280)))) (node (node (node (node (lf 1597573) (lf 774704902646890524) (lf 1597573) (lf 1597573)) (node (lf 8120639543) (lf 134153237332076) (lf 8120639543) (lf 8120639543)) (lf 16443580645) (lf 3424585)) (node (node (lf 14026940559) (lf 8855364989270316662824) (lf 14026940559) (lf 14026940559)) (node (lf 1613893) (lf 13556596756) (lf 1613893) (lf 1613893)) (lf 16040943823) (lf 927848735286345744)) (node (node (lf 417827) (lf 6443139124) (lf 417827) (lf 417827)) (node (lf 7583965263) (lf 11408965674) (lf 7583965263) (lf 7583965263)) (lf 136905775554793) (lf 963877534318641198)) (node (node (lf 12617883812) (lf 1004423674189283364) (lf 12617883812) (lf 12617883812)) (node (lf 9224371956382669815962) (lf 1098976173398360114) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034785) (lf 10939531348))) (node (node (node (lf 1351813) (lf 1134992876326420508) (lf 1351813) (lf 1351813)) (node (lf 138001394393267) (lf 12616957964) (lf 138001394393267) (lf 138001394393267)) (lf 16040911047) (lf 3375457)) (node (node (lf 5838921751) (lf 94563637559340) (lf 5838921751) (lf 5838921751)) (node (lf 57729796874311) (lf 1098992666072973332) (lf 57729796874311) (lf 57729796874311)) (lf 1990771) (lf 878304192388087836)) (node (node (lf 30239724216359) (lf 1080977167783411784) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843385361) (lf 127555295051826) (lf 62127843385361) (lf 62127843385361)) (lf 16846315739) (lf 136350381572148)) (node (node (lf 32439284441139) (lf 1564728) (lf 32439284441139) (lf 32439284441139)) (node (lf 8389369941) (lf 1098986069003108408) (lf 8389369941) (lf 8389369941)) (lf 3383707) (lf 131952334995552))) (node (node (node (lf 1138699) (lf 9150359772062875484200) (lf 1138699) (lf 1138699)) (node (lf 68723570860085) (lf 936856480001851404) (lf 68723570860085) (lf 68723570860085)) (lf 132506789404841) (lf 3482023)) (node (node (lf 33537050976269) (lf 1135001672419442732) (lf 33537050976269) (lf 33537050976269)) (node (lf 7315529803) (lf 134151425392676) (lf 7315529803) (lf 7315529803)) (lf 68727597867061) (lf 819747502097350696)) (node (node (lf 11342766245) (lf 1564684) (lf 11342766245) (lf 11342766245)) (node (lf 64327672045651) (lf 127555966140476) (lf 64327672045651) (lf 64327672045651)) (lf 1153060609606975708) (lf 927843788759089210)) (node (node (lf 64325524299827) (lf 1004417078058942514) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827023) (lf 7748542345840383574084) (lf 1827023) (lf 1827023)) (lf 3260709) (lf 8855193839290336739344))) (node (node (node (lf 5301985295) (lf 819747495990444072) (lf 5301985295) (lf 5301985295)) (node (lf 1564859) (lf 134148204101644) (lf 1564859) (lf 1564859)) (lf 16040943787) (lf 3473791)) (node (node (lf 10551960966120767406094) (lf 100061195714612) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 12249052440094292082700) (lf 9002947946860493013028) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 7986667575) (lf 94568939323436)) (node (node (lf 8633913991695749628042) (lf 14965735444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553951430) (lf 13556875338) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056439) (lf 13087014984)) (node (node (lf 1499191) (lf 1099000917779185732) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 9002956974950468698186) (lf 1892547) (lf 1892547)) (lf 3211577) (lf 1116971880478736400)))) (node (node (node (node (lf 1597575) (lf 8043555121041219354652) (lf 1597575) (lf 1597575)) (node (lf 8120639529) (lf 115454224007180) (lf 8120639529) (lf 8120639529)) (lf 16443547813) (lf 3408207)) (node (node (lf 5570207763) (lf 1116985074618368040) (lf 5570207763) (lf 5570207763)) (node (lf 13222035588) (lf 15570108436) (lf 13222035588) (lf 13222035588)) (lf 16040714415) (lf 981874338628845584)) (node (node (lf 1466531) (lf 1117012562409111604) (lf 1466531) (lf 1466531)) (node (lf 44535523123217) (lf 120957688315946) (lf 44535523123217) (lf 44535523123217)) (lf 17249018101) (lf 1116999921649516590)) (node (node (lf 1360112928808026126) (lf 1099000915631702052) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 68725987057755) (lf 882808885621522488) (lf 68725987057755) (lf 68725987057755)) (lf 1056865) (lf 136352529055828))) (node (node (node (lf 1171591) (lf 981870487116922908) (lf 1171591) (lf 1171591)) (node (lf 138001260109979) (lf 13959299084) (lf 138001260109979) (lf 138001260109979)) (lf 15503777959) (lf 3490145)) (node (node (lf 6107389979) (lf 1116987273641361452) (lf 6107389979) (lf 6107389979)) (node (lf 6107553867) (lf 91270471270436) (lf 6107553867) (lf 6107553867)) (lf 16577896691) (lf 963877533110681628)) (node (node (lf 127005875314855) (lf 131948912312392) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027440272) (lf 13288128568) (lf 14027440272) (lf 14027440272)) (lf 16846119099) (lf 878304194132918326)) (node (node (lf 133603213631667) (lf 14966882372) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103053766813) (lf 1044949469739221048) (lf 139103053766813) (lf 139103053766813)) (lf 3522833) (lf 138549404860512))) (node (node (node (lf 11476787339) (lf 819747494782468136) (lf 11476787339) (lf 11476787339)) (node (lf 4094009373) (lf 107759387836428) (lf 4094009373) (lf 4094009373)) (lf 136904835899561) (lf 3342709)) (node (node (lf 85837127663781805736280084) (lf 1080958476085788716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033730061) (lf 9002812838871671652388) (lf 5033730061) (lf 5033730061)) (lf 112434676557187076642734132) (lf 963877533915988008)) (node (node (lf 127554691580068) (lf 122608700391436) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327135158293) (lf 111063828348996) (lf 64327135158293) (lf 64327135158293)) (lf 1153060609204125884) (lf 981891933633462330)) (node (node (lf 33538930286629) (lf 108864469516344) (lf 33538930286629) (lf 33538930286629)) (node (lf 106390194929471084095471648) (lf 7748569367438147846212) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326247) (lf 774698306382430224))) (node (node (node (lf 13892722831) (lf 837761895305265192) (lf 13892722831) (lf 13892722831)) (node (lf 175930450870328) (lf 945846087204503572) (lf 175930450870328) (lf 175930450870328)) (lf 1126030764498567338) (lf 756694357259911184)) (node (node (lf 1564815) (lf 1135009369000722484) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929432590) (lf 11140530214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712130743) (lf 107213927120940)) (node (node (lf 59926403964965) (lf 122609103093780) (lf 59926403964965) (lf 59926403964965)) (node (lf 67626072694859) (lf 13959528528) (lf 67626072694859) (lf 67626072694859)) (lf 2023663) (lf 113262784577614)) (node (node (lf 11437512781245968695318) (lf 122608834936902) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1925283) (lf 990906274479308880) (lf 1925283) (lf 1925283)) (lf 3350935) (lf 1080943082923098128)))) (node (node (node (node (lf 1597587) (lf 9297933718055750565916) (lf 1597587) (lf 1597587)) (node (lf 33539064422427) (lf 909817289648668684) (lf 33539064422427) (lf 33539064422427)) (lf 7449944167) (lf 3424597)) (node (node (lf 115460667555987) (lf 9298275998224501112872) (lf 115460667555987) (lf 115460667555987)) (node (lf 118211393151111) (lf 107756703383572) (lf 118211393151111) (lf 118211393151111)) (lf 13577380161132323209296) (lf 1080953530431176720)) (node (node (lf 88255274414894044026257412) (lf 1135043453861691444) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6510223433) (lf 6936777505910978658346) (lf 6510223433) (lf 6510223433)) (lf 2056315) (lf 107214866432052)) (node (node (lf 131403384971431) (lf 1004410480183771174) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241869853) (lf 1098981670956531768) (lf 6241869853) (lf 6241869853)) (lf 3162371) (lf 1080981571400237142))) (node (node (node (lf 13355835527) (lf 6862963506918730334248) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150619963546) (lf 16375513100) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 66528037642313) (lf 3260771)) (node (node (lf 14698127515) (lf 9150404810258172526636) (lf 14698127515) (lf 14698127515)) (node (lf 129207314800843) (lf 97867541135396) (lf 129207314800843) (lf 129207314800843)) (lf 16577880275) (lf 1080971123422527516)) (node (node (lf 8486285992611741450374) (lf 119853210615892) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618231379) (lf 884792) (lf 50033618231379) (lf 50033618231379)) (lf 114852675792889672121417788) (lf 100066497658934)) (node (node (lf 1089971177395601554) (lf 14967079004) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138553297944732) (lf 7453367414664683094076) (lf 138553297944732) (lf 138553297944732)) (lf 3326229) (lf 6198808649475800924176))) (node (node (node (lf 13624500363) (lf 92364614303784) (lf 13624500363) (lf 13624500363)) (node (lf 139100906021037) (lf 990902974870536204) (lf 139100906021037) (lf 139100906021037)) (lf 1080992019110461608) (lf 3539321)) (node (node (lf 14765236378) (lf 1135001672419639340) (lf 14765236378) (lf 14765236378)) (node (lf 7315529797) (lf 7674692301558441803812) (lf 7315529797) (lf 7315529797)) (lf 1135043461982863588) (lf 1134999476013858856)) (node (node (lf 102816082665643) (lf 127556167467020) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327135043605) (lf 127556503011396) (lf 64327135043605) (lf 64327135043605)) (lf 1007727) (lf 1080971125435793466)) (node (node (lf 64325255864357) (lf 134155384815672) (lf 64325255864357) (lf 64325255864357)) (node (lf 106994141370981130044981282) (lf 9002956971651933814852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408175) (lf 79170474770448))) (node (node (node (lf 13892706439) (lf 92364614467624) (lf 13892706439) (lf 13892706439)) (node (lf 565315) (lf 945847186716147732) (lf 565315) (lf 565315)) (lf 1957999) (lf 107212047810576)) (node (node (lf 270365) (lf 131948912115764) (lf 270365) (lf 270365)) (node (lf 8781650092566125297862) (lf 127554489745446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781943) (lf 1080958479508570156)) (node (node (lf 33538124849165) (lf 1004393987374891044) (lf 33538124849165) (lf 33538124849165)) (node (lf 138003542139091) (lf 134154512400466) (lf 138003542139091) (lf 138003542139091)) (lf 1958079) (lf 113262784675918)) (node (node (lf 104465887019174) (lf 122609103372362) (lf 104465887019174) (lf 104465887019174)) (lf 7852597349) (lf 3473729) (lf 756690504137375772))))) (node (node (node (node (node (lf 1138821) (lf 774704901304713244) (lf 1138821) (lf 1138821)) (node (lf 31339772813353) (lf 1099000918718709842) (lf 31339772813353) (lf 31339772813353)) (lf 7852564549) (lf 3260741)) (node (node (lf 10035389081661512728588) (lf 1134999473396187176) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1630403) (lf 12616957972) (lf 1630403) (lf 1630403)) (lf 16175194343) (lf 89619861930000)) (node (node (lf 303139) (lf 1080977167783411764) (lf 303139) (lf 303139)) (node (lf 1712209) (lf 7748515307749944885286) (lf 1712209) (lf 1712209)) (lf 13872496543863466164280) (lf 107214061240366)) (node (node (lf 103365704237220) (lf 882810541331480612) (lf 103365704237220) (lf 103365704237220)) (node (lf 8191345281055680184474) (lf 134155988795496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067553) (lf 117660831105108))) (node (node (node (lf 2483200005) (lf 9150404801462079504412) (lf 2483200005) (lf 2483200005)) (node (lf 11585104750433446215706) (lf 882798990016725004) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16577798375) (lf 3473755)) (node (node (lf 10182981059645083369476) (lf 837764092583641132) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8486466157489704943750) (lf 945863679390810132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140753663541456) (lf 107212853116956)) (node (node (lf 1026913085091496068) (lf 9150666024534118629430) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7583965201) (lf 107764085456946) (lf 7583965201) (lf 7583965201)) (lf 16980599019) (lf 119859854393396)) (node (node (lf 1071961176664227982) (lf 1004410480452206634) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8389402717) (lf 990899676335603768) (lf 8389402717) (lf 8389402717)) (lf 3318163) (lf 1117012567442522202))) (node (node (node (lf 1384581) (lf 8043555127638289121320) (lf 1384581) (lf 1384581)) (node (lf 4094124061) (lf 7248216076) (lf 4094124061) (lf 4094124061)) (lf 108807456308923179341512744) (lf 3375473)) (node (node (lf 14698373275) (lf 94564443029548) (lf 14698373275) (lf 14698373275)) (node (lf 1053962173196812426) (lf 120957285662756) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2007157) (lf 878296496611885096)) (node (node (lf 57727112241189) (lf 122606552645644) (lf 57727112241189) (lf 57727112241189)) (node (lf 1089990970752647314) (lf 114361826410556) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141304224719037) (lf 1135007172595253302)) (node (node (lf 64325255864371) (lf 1004406082942500914) (lf 64325255864371) (lf 64325255864371)) (node (lf 778319) (lf 9002956967253887303740) (lf 778319) (lf 778319)) (lf 3490079) (lf 756683907067609104))) (node (node (node (lf 1171471) (lf 1116985074618105896) (lf 1171471) (lf 1171471)) (node (lf 138551150198940) (lf 1098993765584617484) (lf 138551150198940) (lf 138551150198940)) (lf 7315742763) (lf 3359103)) (node (node (lf 221207) (lf 95663954657326) (lf 221207) (lf 221207)) (node (lf 7315431437) (lf 9002893903664964468772) (lf 7315431437) (lf 7315431437)) (lf 2023543) (lf 819749701120606252)) (node (node (lf 8633913991695816810658) (lf 122606686879764) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14430134471) (lf 114362765934666) (lf 14430134471) (lf 14430134471)) (lf 2105583) (lf 113262784528456)) (node (node (lf 64324987297813) (lf 1044942878508122180) (lf 64324987297813) (lf 64324987297813)) (node (lf 1876131) (lf 1098986069003436100) (lf 1876131) (lf 1876131)) (lf 3424565) (lf 79170474934288)))) (node (node (node (node (lf 1138823) (lf 7600833263271384809500) (lf 1138823) (lf 1138823)) (node (lf 66524279136297) (lf 134155384815724) (lf 66524279136297) (lf 66524279136297)) (lf 15638241477) (lf 3293515)) (node (node (lf 13959831694) (lf 963862685006069800) (lf 13959831694) (lf 13959831694)) (node (lf 5704851525) (lf 13959299092) (lf 5704851525) (lf 5704851525)) (lf 16040943791) (lf 89619862028304)) (node (node (lf 1351843) (lf 131948912214068) (lf 1351843) (lf 1351843)) (node (lf 5436465169) (lf 103365502009386) (lf 5436465169) (lf 5436465169)) (lf 16712130805) (lf 981891932828155950)) (node (node (lf 1433647) (lf 1044940127917113380) (lf 1433647) (lf 1433647)) (node (lf 1810525) (lf 9002857882564526833714) (lf 1810525) (lf 1810525)) (lf 1056889) (lf 13087014996))) (node (node (node (lf 1613957) (lf 981870486714220572) (lf 1613957) (lf 1613957)) (node (lf 103916399583387) (lf 13153894412) (lf 103916399583387) (lf 103916399583387)) (lf 16040911015) (lf 3408225)) (node (node (lf 1269787) (lf 981879282806980652) (lf 1269787) (lf 1269787)) (node (lf 57729796874309) (lf 990907372917112852) (lf 57729796874309) (lf 57729796874309)) (lf 7852679251) (lf 107212853280796)) (node (node (lf 88859811120682653817520134) (lf 6443139144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192721) (lf 134152364916786) (lf 62128917192721) (lf 62128917192721)) (lf 16846315707) (lf 136352529055796)) (node (node (lf 92487031301390908245950482) (lf 1826872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241820701) (lf 936857579513495608) (lf 6241820701) (lf 6241820701)) (lf 3375377) (lf 131954482479200))) (node (node (node (lf 2885787659) (lf 9297933724652820332584) (lf 2885787659) (lf 2885787659)) (node (lf 4094074925) (lf 945863679390810124) (lf 4094074925) (lf 4094074925)) (lf 136904835915945) (lf 3506545)) (node (node (lf 51129237020685) (lf 927836087681400876) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436432397) (lf 801730897383931940) (lf 5436432397) (lf 5436432397)) (lf 66528305913909) (lf 837761900606865448)) (node (node (lf 128104447402149) (lf 1826828) (lf 128104447402149) (lf 128104447402149)) (node (lf 51132995624981) (lf 12617351228) (lf 51132995624981) (lf 51132995624981)) (lf 1153060609606975676) (lf 927848738104918074)) (node (node (lf 29140480991253) (lf 1099000916571226162) (lf 29140480991253) (lf 29140480991253)) (node (lf 12987084341976450695248) (lf 8117477227315245695044) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3309861) (lf 9150341744470226436112))) (node (node (node (lf 9731956875) (lf 819747496795750440) (lf 9731956875) (lf 9731956875)) (node (lf 1564855) (lf 11006148628) (lf 1564855) (lf 1564855)) (lf 16846250187) (lf 3506559)) (node (node (lf 1269903) (lf 1116992771199516724) (lf 1269903) (lf 1269903)) (node (lf 12249124504285802430476) (lf 9002956954059747770404) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 16712130803) (lf 107213927022636)) (node (node (lf 1417261) (lf 122608163454996) (lf 1417261) (lf 1417261)) (node (lf 2040023) (lf 115462680232016) (lf 2040023) (lf 2040023)) (lf 2056431) (lf 131954482479176)) (node (node (lf 31339772796967) (lf 1004417079401119814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892515) (lf 1044946171472969802) (lf 1892515) (lf 1892515)) (lf 3326265) (lf 1134986279256653840)))) (node (node (node (node (lf 1204363) (lf 774704904257503260) (lf 1204363) (lf 1204363)) (node (lf 11511308765289750364200) (lf 134148203380748) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 15369543845) (lf 3440975)) (node (node (lf 12013756563) (lf 1080956277062631464) (lf 12013756563) (lf 12013756563)) (node (lf 125357547602052) (lf 884756) (lf 125357547602052) (lf 125357547602052)) (lf 8855513644349823500462) (lf 981891930814890000)) (node (node (lf 1351717) (lf 131948912312372) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 127554758180906) (lf 62128917192783) (lf 62128917192783)) (lf 16712114409) (lf 1135014320159031342)) (node (node (lf 1360147563759878158) (lf 12819152934) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 53332555816989) (lf 891816085010481208) (lf 53332555816989) (lf 53332555816989)) (lf 17249050873) (lf 138551552344148))) (node (node (node (lf 1368199) (lf 6420241649148895789096) (lf 1368199) (lf 1368199)) (node (lf 7010609527555859234970) (lf 14764703756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 9076870068535266164902) (lf 3514795)) (node (node (lf 10537361555) (lf 1135001672419278892) (lf 10537361555) (lf 10537361555)) (node (lf 7181295691) (lf 6936723459416915230756) (lf 7181295691) (lf 7181295691)) (lf 16846332147) (lf 981874339434151964)) (node (node (lf 127005875364007) (lf 136347495694408) (lf 127005875364007) (lf 127005875364007)) (node (lf 131955422773392) (lf 13959299128) (lf 131955422773392) (lf 131955422773392)) (lf 9298289549712696230074) (lf 100066497462326)) (node (node (lf 133602945163411) (lf 13289119814) (lf 133602945163411) (lf 133602945163411)) (node (lf 16913244378) (lf 114356457701432) (lf 16913244378) (lf 16913244378)) (lf 3178773) (lf 138551552344160))) (node (node (node (lf 13624270987) (lf 837761893560385576) (lf 13624270987) (lf 13624270987)) (node (lf 8389107757) (lf 1098986069003108364) (lf 8389107757) (lf 8389107757)) (lf 136905372803241) (lf 3375481)) (node (node (lf 85837127663781805736280076) (lf 1116987273641623596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7315628107) (lf 846766893926121508) (lf 7315628107) (lf 7315628107)) (lf 139104933028083) (lf 92369916264488)) (node (node (lf 1400875) (lf 122608834625548) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 114362363281476) (lf 64327672045637) (lf 64327672045637)) (lf 1056887) (lf 102265520914490)) (node (node (lf 33538930286613) (lf 122608834625592) (lf 33538930286613) (lf 33538930286613)) (node (lf 12987084341976450596896) (lf 8117504248913009967172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3162411) (lf 774698307187736592))) (node (node (node (lf 11745222795) (lf 837761896110571560) (lf 11745222795) (lf 11745222795)) (node (lf 1441222253529727008) (lf 1098968476816801812) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 7584194667) (lf 774708755769425936)) (node (node (lf 1826959) (lf 113254932742196) (lf 1826959) (lf 1826959)) (node (lf 114912858300615) (lf 103365233573926) (lf 114912858300615) (lf 114912858300615)) (lf 16577880279) (lf 963864889196724268)) (node (node (lf 33538124898317) (lf 122609640030228) (lf 33538124898317) (lf 33538124898317)) (node (lf 104576584825608357357961242) (lf 134154378182736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023647) (lf 963883583041880142)) (node (node (lf 11437512781245968597014) (lf 1099000917913403462) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1990851) (lf 990907373990936658) (lf 1990851) (lf 1990851)) (lf 3375425) (lf 6346436651858344083484)))) (node (node (node (node (lf 7158066364012550996100) (lf 85766739230748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 67624059232299) (lf 936838887815544844) (lf 67624059232299) (lf 67624059232299)) (lf 7047274567) (lf 3408215)) (node (node (lf 46732801187861) (lf 783720896652492844) (lf 46732801187861) (lf 46732801187861)) (node (lf 1035945575865442498) (lf 114354578456596) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 132507192074449) (lf 1116999919636250640)) (node (node (lf 125905692598437) (lf 100062001168438) (lf 125905692598437) (lf 125905692598437)) (node (lf 7583965257) (lf 846770192461004842) (lf 7583965257) (lf 7583965257)) (lf 8389615707) (lf 13086818356)) (node (node (lf 131403384971407) (lf 1004411579695415334) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605853) (lf 891820483057057848) (lf 68725718605853) (lf 68725718605853)) (lf 3219847) (lf 1135024766928781398))) (node (node (node (lf 13356032135) (lf 774711499716657192) (lf 13356032135) (lf 13356032135)) (node (lf 9224227823600260169882) (lf 1098976173398310924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 66528037642281) (lf 3309923)) (node (node (lf 12550627475) (lf 837764093523214380) (lf 12550627475) (lf 12550627475)) (node (lf 120410416439435) (lf 11006312484) (lf 120410416439435) (lf 120410416439435)) (lf 16577880243) (lf 1116999920441557020)) (node (node (lf 8486322021408760414342) (lf 1117024657037197396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605092909203) (lf 16375513144) (lf 133605092909203) (lf 133605092909203)) (lf 139105067245789) (lf 107214598307894)) (node (node (lf 1089973376418857106) (lf 15570821224) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16913244316) (lf 7748515319844572790844) (lf 16913244316) (lf 16913244316)) (lf 3391773) (lf 6346382602065745772560))) (node (node (node (lf 24740957921293) (lf 963862685005807656) (lf 24740957921293) (lf 24740957921293)) (node (lf 139100906021021) (lf 111057922768908) (lf 139100906021021) (lf 139100906021021)) (lf 1117020816129425576) (lf 3187075)) (node (node (lf 120958896808090) (lf 9150666019036560490540) (lf 120958896808090) (lf 120958896808090)) (node (lf 5436383245) (lf 9002857874867945439268) (lf 5436383245) (lf 5436383245)) (lf 138555110105330) (lf 1135014319756378152)) (node (node (lf 96218878664843) (lf 127558314950668) (lf 96218878664843) (lf 96218878664843)) (node (lf 12544308438262509879364) (lf 13154222148) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 974959) (lf 1116999922454822970)) (node (node (lf 64325255864341) (lf 1004411581708681284) (lf 64325255864341) (lf 64325255864341)) (node (lf 1892581) (lf 8560280149878373056580) (lf 1892581) (lf 1892581)) (lf 3506479) (lf 79171280076816))) (node (node (node (lf 13892968591) (lf 963862685005971496) (lf 13892968591) (lf 13892968591)) (node (lf 581699) (lf 1098969576328445972) (lf 581699) (lf 581699)) (lf 7584211023) (lf 819744752043212816)) (node (node (lf 6509830173) (lf 136347495497780) (lf 6509830173) (lf 6509830173)) (node (lf 8191291231262545068174) (lf 11140956198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577650871) (lf 1116987276527599660)) (node (node (lf 59927477723173) (lf 12819136548) (lf 59927477723173) (lf 59927477723173)) (node (lf 138003542139083) (lf 127558113624156) (lf 138003542139083) (lf 138003542139083)) (lf 9445859000902036996286) (lf 1080977171206242382)) (node (node (lf 135252682399922) (lf 1099000918181838922) (lf 135252682399922) (lf 135252682399922)) (lf 7047258181) (lf 3506497) (lf 756690504942682140))))))
set_option maxRecDepth 524288 in
private def p17593 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a22f6c6610bd9171632f85c4878b197c1e245618cda158231ec66b0ac118ee33785608b8f199c2b043dd8c7a0f722e2c63b07b9169631f83dc81db171c07645a18b8a03b2001c5a5000516762d08002878b16740014363878a0d8a1b2c3c506c90bd61e382f487a70f041e943cf87820f3a1e8c3c107a12d2e0828b4a98bb09b462e4c4f8222313a14cc285053131261368c488bc3040c2f04c158b2a305260fc4c5183d190e0878642971f09c45c74ad5876a2b520d1c271034506a613881a8824f043c0934121821e0482091c10f02450c161e6830482cb044c0b24169822605a20b3c11302cd0e161e4838485270a1414942c985120b22161c28905850b0614482c085ff0f3417f42fd879a0bf2181c3cd060508061378200840709bc101434185160d0211fc26d047d08e61368238846f09b411b413f822204fa09dc11102750506088814082d7044c0b541cd80aa07320dcc115037106f608a81bc86930a2c1a4434385160d0a09cc11102710a9614382a486db0f2c1b641ff84de07fa0ddc115037506fe08a81be82db044c0b642a3850e0a8a14fc287053d0a8614382a0858b0a2416242c785120b1a1a3c28b068d0e361e4838c87130f241c4438787920e1a1c5c3c907150a9e14382a6989b0a2c6264a69822629a261cc10f18712e861378ba098eb122c25441a5827204fc21781a498e700a41484c71815230ce61982908bd7196c2f54c6f8916128a636c0bb01b531ae2698c69852218243294a7f81262f1a53dca7b14fd319e2dd8652854f00fc21a82a698cb01ec03b801e852309f41484c6387da005409e4c6184de13d40ff4b4b878216541e94b0795262d2c0668a3694fb091c62f434585160d1253dca7b14fa0d745834a7b86aa0d4453d4c5f874a3142618c27100e62e3a2e1c0c500de03e2071c58d078a0ddc19e86230c4a19a4332862d0c3e0f4c071836281ab16341d28c3101fe18e406a86030b8531460828c5086ef02d4291833d06ed3176295823887af0f041eb4c5b87960dc262cc42b08bd315e243848507f507f613781fc98ab18c432cc65b0cb130c61e080ff074a0f4a530c2d305ce29825fcc41718612f8e5598be306a62fe2629c5650ada15325e3c27d0052029c6198290868b13141a24b0b8172036a584c5990a9d29fe53f8b0b06a62c225e1c97b140e0d4c4f64aa5954a2f1c1a98bc296fb2d8454c835316f90d1604d834498a30f042ca83d3183209e211dc26d04750a660188298989f00dc09f4c4d87920f2c1a04c4b886610bc2bf41af821a06ba50cc18314313126295823a981f16646074c4785160d12622c28708520a8a621c111085604ea620c069033108f6136823c987f09b4295823c987b02ec06f4a6988e601740b54a5d8b06133429d41a784e2069a094c10f082a04a2512ca25145a05e451d4a5187fe1122249c493091e0fea525c10b009e056a168ca4b05a229441698a6885a3292c52e82d114a930ee08781ff0281297616b8a4b94be29741718a4a8c1318ac3044c39882e00c40934c378c8a029a2ddc62b0b7530d62a584de9867182c2dec5f50b7930c601881248b5710d42d54c2f813e0352616c32f1857040c03485b18c6619342d88088985312040348196984f01cc0474c258b0e041412b827884ef162413b45e18782164419783d48baf175c2e445b78bc216da611c5250b2e15fa610c287079a0f2c15345e18cbe178260fc09b06912fa6208812497b317dc2edc6690bb5296631785bf8cca16fa292c5270a4a0fea092c10f024904f6088813c8b5704442d54a4d94b22f645268bca94b3296416a82d314c929665f482e714b103a60748086983b14a41da855097eb02cc1bc4a4d85b60b4c5264301879a01fc1804bd797ae2f641728a6497af0b8c1748a4c94c7298c5fa82e717ad306e1e08105182a0f5460cc5ff0c6b18dc31a4c1784163056082827a9827148c05a8224982309b42998c0f890a15fa606c3c904da14d42bf4c0b8802046a320c48b094d0ef606583bc8c0b041c2e486050c82046c14884cf08913026295857e980f16642a64bb3845e03e25d0c4ff03fd0a5e00d8007052d19162e685b98c8a16e2289c50d0a2615fa5cec489094d2e3e24581a68c871044091460f8a2214642bf44ab8512183a252c4a50ace12aa307c47300ba0b12180c495060117be13881a48aab0f3424a83048aa7154c2b185548bab0f3418045a98b5217522ebc65f0bad178e2d485ee8b3f167c32145a38b46178a14ac285052917661428417052d169e2d385d8834309c40d045a78b4e183a5c6c285052d2b7e087812895b718cc56bc64d0b612b5629480bd071116b603480888b5700fc09f44e589020c8c2c883c300d2040c1ea862d0c6616b42d586230b62192c1bc808705b6126a26fc4e507c6137a439c213040a08444394acf944a060458c4ab994322b2c0bd8ab8839b04440cd8164838f071c5d982e71741071e16d82d51755046608381188383070456781c715be070c5c741c1839a07640e081d515a92b465ce81d903aa2b320e3c1c703ba2b42567cad7039b2b6c0e681e3159d2b6e56d81c917192e7655f81e3167d2b5e56b8b8b03a22e72602c30d0fe21fae49a83250fd51fc618e832106121fc2186c31f06460c344954c03807603e2600c18302f228925ffc17902fe2ae25fec10504ed) (ReplayFast.packedGroup 6 0x2bd2488c07f18d5056e48c8cb102b52426017829490470414644419780de023a0adc1971046056c659808f116b03bc06d4823916a208c0ad8a35019a2a3a479c3e107e21382477c415024523960908123000e0f840b448b582b632cc5a348678a4e05aa3f1c6250c5d19b613c80d70b8217fa0fcc06b010d065e3f1819703f1191e23f806b0cd907e60ad88b500c628d20cbc7e303f224640ad8cb3168e065c4728c6d11e6092448e872d123624440ad8b710bc20ed431689150c46148c05a8cc706f224241598300832f16540ad8a35020232cc03486471236219c2cc84a7031611f42b781570aa2065c1c78c8a90cf056c080859519662d1c48e824911e60e9c1ea863315ae31f2396c5990c8107e63f1815b1046018451a415b9232041448c8cb302b622d40fc88231926091463688f283f30ea412a8c8882b707e43968919196616545318823183a0f54644862d0c72176c309860117b223940398c79171e012447988670492056c48e88ef0b3204dc637818d0822117a5ecc1f90e5a0cc44848cb300da338c66f8bd9122a055c1da80bd123a092466d88f294c707e4396891919661654198890907520f54644862d04b2091c2ed8613123a23cc63c88e500da338c66f891502ae031c61f48ff82ba30fa2cec5a30b391cb648c81050e591cbe05d80f88e5b07e448d8919184a208c397872d14c623fc472827100e601140208333079a03e461ec0b70172007a47fc59107aa18cc32588fe94c732cc5314c258b220ea41ea8c890c66091c12a864b11e622d46598c2511ca05740c54c258b2223fe0fc8481093a23fc220804910cd298e1c7839314c52f666598c3d01be23cc05780bd122a338c66386158c4a18524a7c0bb187d16c62c4824919790a6630982f283f332ec48c833b053216c43f188b519661654080894f129a28b45ec8245123a23cc2cc80bb0a5631240d58cdd071e0f5431886330bd62b5c0438cd900ce03ac4728b8f091604ac2bf84e703f607e44774c1d99660e9c1c9891d122a166460e45b1853224646598cbb067616543f18101145a33741c785b107aa23943198ce915ae2474043859900ce31bc0c68b8f0822053c62c42998fc60a646124ce782b22c3a5ecc59517b10a666598cbb06761f8c0808ce711ca03842458919196616541c783d5191218b43118ce9123a16641da891503160634251815d082223cc14c8523016a0de416d8ceb85aa2d7a674ccb30a72092447980bb02ba08f429a83b699cf32ec65980e10b631f8c03489190b2a04041c785b107a9339627b857e99c70ad4670c48305e512fe25f857e99bf120c0cb4cdd922228da612c06311692f6664c8c2492230e844884b6996d20b9416c8b5496d32d6c16a8b688c8f16442408cdd116a2f6424d86470ca2176c3008c2902ee323a5ecc18302f6323c5ec8c2899bb16446598cdd07ad298e53180de99bb18b42ed8c2902ae062a65dc82312320ea43f1806101f60cec2ca83d50c662b5c66c88e5091632ea66dc535047932ee07d859507aa18cc56b8cd911ca32240438255048e019c45a8cbb11e53366034808699af04142ca83d699ab0f2c07c4cd38b12334613c853d0bf318fc2fc46218202018c65e43658c420d92661c1051985332e02f8cca999f06840d3848f02d5333656d83d6999701a40ac8087185233262ed85ae998f148c15a837888eb058423a4cc580da0bd2661c2411911330629a838c87170efc1c54cbf80d232f613c8c95010d32ee0ae85ee945306045144cb9816a148c1134cb39966246465bc241196b16540828c9a99672464658c31d11fd32be05a8378995b05b40c44cab806e04f2074c0e901ad32a61478b56994f10ac09e4ca5817a0e2a651c47f05e5328621a82a498ff31fc24d4c9f81fe0f5264ec0fd192d326e6478c998bfe18d41eb4c978b2609e264ac5b30bfd324e48c88ff020a32462ca82790bfe18d418e83d6991f165413c4c8d805a049a645c3d50c6a177a63bc07318ed32262ca8279190f30641ea4c8585ba28ba52cc0d714b20f52641c47f05360bd2640c6010ca12fd60168bf498ff31ec1eb42b185360ac250cca19009531f6301808911ca019c035815d0bde12544844c7b8c6a193a63cc07302ba31de24585ee98d712542f74c17881e0a4a607c5b10bc1302e2ff863516952fd6208812697af2cf459982e71455298e05e8914943300d407c45a580061692337c0ed0c7519b6043849b0b6b16d4328466b89120c0a334c40718d518a628f86288ccf01ac0444665805a0482331c3511511198651c8b8502f62c5a32fc48b0345196e04d84c5037d1816203860489cb0e4c27241a582220692071c4e901c519365eb8a628b870f242e1437787860dda31bc527181d18ae0bf8a188c530f0c5fa42bb820e302a0adc595182d042e085815a85030a0415d4603820216b21eac3c107a904be084812e8237041c08d411d820e04720d8c10d03610de61e1837885e70f1c17946018c0618022dac6030b6903b631b80ec8b8318dc2e0461b8c6e186a2fac6370c5116ce31b85b28ba317d42e840038c56000a325c64d0c95186632686188c3b196c30e45e78cb6179a310c65b0c41183632d860c8c7f199433146258cca1892308c6650c2117ce33285f28b8f19a42e345a18cd21682311c6690c45184e33486128be319a42f845e98cd2)) (q (ReplayFast.packedGroup 6 0x2a341a989d8814f041c546841f08020a9c1e580a706a627640a583dc814f107c013840112120a9c1e589d30296046c49585cb0b3e100405383cd08921114156849913c5041e48489b5083e10040838909054e09fc05383cb07920f341ae8bc3134a0a2c60f8343189a273c048801700220fac25683f1039e0b244ff82b7035e07b409f814307bb24ac01542b78b460adc1ee441f9212107c21d847713120d744ca4477879615dc1e484d3133a11dc4f244d3879615dc1e4835d1786269423bc28b183e31340ff83eb139510ee20f8909151a27945468a0505ce2da220fc90906a60d544c4899d07b227b2153c3cb079a266415389b88143028408e441b83be11da1edc2e713e90ae61aa84d2814f106c6108d150842107c053899f07b60ae41ec8d1103be25f21edc1db12f90f660a68cf8814f1fc4621841f13d227c468a899b12060254210897d07b20f3421c80a70b7216ec2e686070ca60f6c68889d71a260a4421d898b02360cd415c804919f10f6e1ec83db0c09275e2b4857719fa34324cdc41f08420d4c1aa8d1319fa3442481c421083e328401089028fe3108420f841b0aee07fc68a899b133e1fc401382b913970534627499b883630823f8cd150aee07fc20f8421083615a421c89e9133e272c6278143029a0ae43f88c5b0a362a3467e89f106a6344a4bec3cb079a275c153899a92070f2c1e68a4a85730f2c1e6897c856f0f241e682b9056e240a4b5c97714fe25aa650c94312e3345c4bc8ca105ce25c24f7c2e71311278e19989e293170aac15789e913dd25f6210841f12fa0a9c4c54c0b820a1654605827a9a2f25d416d89789a2b0f2c1e68421083e259c153897298d70c640358c6a9a270f2c1e68421083e267415389de9a230f2c1e689a5054e27da63dcc7b0935343e20a8cd1805a2b7a62ac54b076d282e2bd8569079a128c19949f998aa14224afc95f13f233445054c2180723082686c51b18b527a61e583cd14190d261e583c9079a0b0c160801707e20d224afc9e912bd342e1e483cd00ba11cc1644d07897606fa4f4ca0b05ce32844f44cdf8a960eea668c2db12bd32861e483cd05860b0400383e11719310e1e583c914fd30260368cde92a317e41ea45e18b220cbc2f085f998f6127229dc5f90a75024e1e583c901220254049895b12a213141a44b6986ba0d4c4b1895b151b12e46264a7f8516307a528c1e70235292e4ab82a71291283601c82a08a3f162428f8cd085a32da41684a0994222a3416a8a8893e70444087815493cf00fc65049b798aa14122dbc599181106c604984b103a6029c2db81b0935732c462349978a520e124c8c16907d204f24c7c473058d261e130818c92bb0edc05e83be928b02f41c6492b8a020dc2491c46702f6292a336c4ff06d9173e07e866c8143173c2dd80a08cbb180432e46098b1e09ea2f2c093005217922d8c1010b6116a62d4860a8c0b140c26941c3932e09bc13881c302a2310a0e1c9970386053467b41c39256070c302840107fe261a302c9e70816263a0e1c92b0386265a2e2c20b124513261ae8a7e805700ac264811a88ef140c0ad41c3838611dc4bf895d03a226aa23bc9b3038626dc4a28477132200ac67b814313b6046c28184c98b96167c5284477928a25fc23b814319ed11de01581070556107c13e811b0c0a173c2e586090b3e0a445288447099211dc2e241c3838626ac4aec26d04de09c40dd81b907d600440a041c38386279c4a2ca0905ce25720e1c9451366341c13782710056342450689f319ee00dc0a189db0282070c1ef83eb0576172c2cf8a510a021382684c2e7129926de68389b6928b261c4c882e7128933fe239805d02d924ae4cb829304e209bc1ef8141000a0a52272c0b50a4613923f8c093039e33fa3f2c7e50fe224ac18787e89a0f09bc1388435007e0502682c3671a0700e415245d980621762107c4b1012617941078c67814e319c2694d01881a138267fc0a70c8a0aea61bc027186d2946155841f14a133f62098292986f30dc08d45e5835e17942dd80a699f7082c42e4cf9805a10540934cf784de09c467ac037027133ce240849a8cd70cc4335427784a609da678c5210b8d33be2c98cbd820232f219fc3eb05460cfa0d1c1130222068a19fc33f06d933b62cd8457094512fe26184be8a7b148429e4a9f953e2ee40f38ad899d31204196849c99c301b46704cdd8aca15d42514c25820601ac61283d68713031c29a838880e301bc038801e817302e405b8cdb808a010400f4c95992a09ea0fcc103063207e20fbc4eb03ed333651c8181159132ee5158181157d32e65348113071a0164060816b07e6007a659c4e90a0932c604c80f88e5f09b43974c938ac6129a647c49500fe0c0a645cac1145a05cc5874c89848a056465c494f84be253a63ec105191d1f961858325063a1f92624c0bb189130a625d84e08b83040461485930bb617dc13d446381660e6c61742278a46089a230c46107be118a074c0fb0b66170407448ff817623fa323c5910206191a635c103199a022248dc49512353166238816a987f0cec5a34c2585e6307630c863297b307f427c81be96e331940d3438785160a241c3491b80fe069a113c1591852246c1134617860229a4488436586ca185a531c0c101f124762b28918923717cc2ee49198262080248ac12d040e) (ReplayFast.packedGroup 6 0x24ea53bc037175924f61ce83a91279293e1aa8a4e94eb29d46638a7694eb0d441ae8a7489ab101c014835d18d21352331cc9b0cc62df25b0cb6115320d5c5444b6186b60d645b04b21943e2c8266fc20d10dd24961058215124904ee217813a98f7164463d4a29910a0834436449b893632fa212c42508221172462c8c51191287e50f81751451287e50f817b1575333e426820d1075333655c8175159d21ee43d8881062e220a64bc83f04aa1ff2640c49b192d2a8e438820d113124fe2218441127d126e640849a9543204412388c08b4b00cc2d24a9d953a2a8c1a88aa0978f02541a98bc6977729f441e4bad885e04f25d2cba506ba0d4c5dd4ba5975a0d545d24cc786a62bba64dcb7d06aa0d745ac4ae395c629c41aa8ae68d9f0db41b846a18da61b5c3508a7d0d9d24b6185892c898b00a41ae86688137131404d47358ebe1d6439a8c01841a107a5ffcac5030228d20b8c17119152c5e5648b1702ea2e125b2c2cd05ba2d5258ccb1919362d741548b6496332d5c5b182ab16e505c65ff8b1902e22b2a5cfcb0f02f62d3a45fc17718022c62414c5910bf10abe1578255048e22fa157c80d048a20a2156cbb5055e0ab45cf447b8b2211ea63fccb1068511ee191847b18fd3316570843d0bf12abe21e849c861b0c3449a4aa9955e0d445544cbf8b2609ea659ca390a0628f224dc5930935198e3318a9099370ab41578b529933326460a4c7b98f60f4252cc595193527e61f181be87170ccc613427781820e2a058c3af016108964fc827683eb0c9452c40e783ea039c1124a5982062962346c30b0d1929660308a588cbb197428349f98cba27e2649c113021e0612097c033025d14f623c853c8c7b0e6431e4583899a160c080821304ee197465946578cae27e2574c10315d1321e08283d69907055402181408137026c1a34c73813619b2638c14d0401313602c8c24985f01d417f4c2588da05b224bc42d053d10661ef8496823f047c20c4c218226043c0c44bb38426248224bc3e1092d27d623582c48f930c9418587c8833b15f42bd819d033e27d2377c57d0af61bbc30a8bb2983f00f41514c1b80b203e25fec0ef047d0f4e266858d07a529661d48a588ddf11b40b341eb898e07aa231c25108c51bb637786ed07f52fc6188829b17e20f5a5fac42508b92fc660e8cc4815b004c151406d80da0c440564bef887214224f1c21313c518f61e387f10a4618f2455c8ab056a22ba5b4c30b0fe9297626e81c0816302c41258c2e8a0b044408a820287a714141e9463d8c4a18f221dc4910875027e267809f00c2285a462c8c7062e231237fc6ff0e020fea2abc43d0886212a285c113022226aa283c50b0aae141a4dbc58d099e0e844db455b89122da2282c6310c5e196431f85050ab629725f4c25f0a9d185602a816885eb1fc430a87f4815b02b417a44d189a2056a17ac29b09da0bd2467cbe9063a0c244674bb5976a2ebc1558ba297d3231c18588c4936f26dc1e74be7876a32925f2c22902cd2f0e244833496d30cd42524ae98b1a0f5a2c3c06110190d8e056836286cb161c1d183d285eb0d9417a4509841a1422572c595190e181a570c59107ad2b562c883ce94ff09444ec49f593ea03e2536c31113b129ae11980f89487025c07c41c7838e291c52082d31485278e12889e294c72fbc53582d517c908ae04b822a81ab027c06a4a4b943600fc24a85ba8f9b1f343e48a21862e1f2a4cdc99b15c92876063823e943700fc09e49f581de27d40d0422b845606fa4fcc583099a14122d4c213040a22f2053c5a9014d27b642089ed107d27d61178059199d27c6117816a93db0a6c42249cb8b1a272a4ecc10513b1278e5a58c190c0d27662ca8c990c0d275e24a8336939727e41eb450989d614224dcc039188926ae03981a09343212c426843d107d229e45388c384a6090c461499f933e2b8416d8a1a933f0b9c1698a1c933b2f9c5f882d514d9229e45b8249114d266e57482d5144126660ce8166931b02dc04e497d951a26aa107c1df041d24ae2b78c9292070c64612402b87fe00aa47fcccd1709191e18d864691db040465f44b1812e12c208dc0270235029e1ff80a68b6f09b42db47f580da338a3f8c0b5198d19ae0808cd88ca70c4c641460b84ba23fa303c59517f916f601685bc8c0b01d433545d187922b522e6c0ef011d170e21284270afd07d627581f48b7b054c5f4433f80220cfa2ddc42d054516e601e80f88b470c74190831f0fe9134e0a98bf4896303cc0788477897e06fa224c3cd00ea03e2222c47300ba0ed4163443b891a0fea20fc59518350e0602d8381058d0a9e2b3856f0a990a462e18cdb020f0f2453140a9896206ba053c2ab18e5028e67e89b5054e0ffc155841f135e028c054814b088a26144a3897100420334053809503ae31c2054c10707b2028c4d7841f19420a9c15583ff014e00a404a82910c1616f42e8811b130a251c0eb80a881473284222843b135e107c15382ab07fe029c01480950522182c2de85d10236028a222c3d9020d10ee08383d9135e052c20f82a705560ffc4a389710042029c04a82910c1616f4051c0a30792032c66f8947019e2632054c0cd0151107e54689ba8237076c08d43dd829a012a15bc14304ff33ec47641078872282c4d0894905c2268a053c909083e041c05381db13a6))) (q (q (ReplayFast.packedGroup 6 0xa2c3404705850e0a2c382866d0e191aa6143828b09d213ac35447998f3219b439d4d3d850e0a24199833b0f3f01d4182478588fe12043a4c77d1a6a1c4238bc2b5194518a615a86288e1303cc2bf4667817608da306c48108fe1e0c69a8714825f108c09743ab8ada153a158c43909450ab61568d3506690ab60818595064a0f5c3198ad70c62196430686031a860ab439686670e110ab66a1828705161c5c3c28773091602ac3dd82ad0872142415887490cda1e7a156c48b01561eec3b98285050e12a42b28919055a08343a44395871e0eac1ca8d3c99c30a241458ce09a870a1c1448d2e9a8306f4526474b85120a2c3a58cc10ed534fe39f866d0f351a06340866d0d2534f63398d2b0d2d1ad635a87b30b221ee235ac58b0b1a1eba354c6a90cda1ad24cbc2890516265a69dc325061e1df269cc127031934de1c982f29a6b1254143828900fe0c12699c2870512122418246cb8d961b1a698c3a107321e8a697c48905f934b62b686ce9a5702f41c347ab875a0e643d54d29850a0a24168455580fe1552365c24f0d95349e1ef83eb0896195a692c32308f231ea4cfc84d042620e24cdc99f13352f1660c85ee97732ee457681d517892eb62d18bac9a47062467f82d084b7096c6364d2186621292417c39307520e844174d1f87760b4248bc331122d27ee4a689b305ce0b544fd4d1d80b60b22573c471046205b248bc075011d225e18889168b7712242dd45878b0e2b9a446c88d0632225a68dc4b9068d346626b84d907f51f8648b83250fc1345e27a820299e70c3c4454c1d80ea122419885d48ca701ac3298c1d186d30ce2cc8c6e95970c9c67940019866000245fc241117e2892315c62b159605f451d44ff89fe080a57acb2f039e2a62573caf515cd28f65c48a3d02f62c6a21ac4350fa50dfe237837f058d3456151891105852c9e48482e7164d04c609881a69a27145c3314c9d89ea0802181c24719390a76244829d060533961f083f109c5319e003802d1959189e1e58ce48c330fac1f1845e8b9f0cc4255437980ca173a179c2b50a4602d43f883790c4e039430c82f2811712bc04a8c66810b0214072808a8fc71624059839f0b9d0f561c982b506f30f543f183789997074c566453d8b0a14f265fc4d30311306e1ef83eb09c5039e12680e682cb059402a8c1a8bf312042c88c37065e17e207dc0fb19952e961be8340953b2e9454e409b813619b25c8c57514ee080257ac1170b0e2e440e78aaa88b70fbc1f3845a8353044c0d44a4384de290c6304999987a036a32bcc570945108621084468bd3166c25344b184de15fc101823509611696105812d15e903464cc8a1101a228b2290c1090b4908261918ae481cf08240d684eb0a42195c2f485f101cd306650d807f007d189661b8c19197d187e312861e853f10a414f40c1818a0302688c2fd19f6175211dc0c70a6a08ea686c4291a050306060801e99f703bc17d838c99d30bf42ba836c99c703bc1c64ce18a520e32660c0c7198114b6296853107f5316602d82c698070d740f380008237052c08d40318062105c56f495188fe0e9418b895095cb16441ea4a9b991a0f7c6554a71820a2b921eec02d006e0f7221dc4d709b210ea4c7c26f09ea15fa151c05d131d00fe01f82a28baf114422583fa89e713cc28d4141980605022c3ca7103ce074454d443580c6161a151c435054504762eb811c95a708c462c4a7194e2074c5694ccd87d20f8422f4cc7897e06ea268c4d10f2e1eec267873289a313443ca84cd0e45134626584d0897b130425e857e80ef01dc2f74cc5885604fa25bc4b7096a15fa64dc41509c532660808315011132562cd864098d313c427783fa8b6b0cb42c986030b6a33a261bc591186d319615f83049893165c2a64c3782060cbc1eb4be786621224514c599094d051e0a38a290296052455a4ba9975221f2218c4310afd125e4f381a7092a125a432c1a3003e319401b81a6887b10f443241a9822206a2009c00b0026012a5e8c1011901160e2c18886976f040413c4aaf8b162aba5dacc95010d2ec65d888ad048623025d8c24f048a23c2056c3ef0159240648088a904a62332480c24f04ae24025b0cb6116b62e0c1ae8a9290ff0d645ac45838b0621623e3c04b006a00e418141479676051c55f458390fe22142c187c6807b0a9401e85d4975700e40254ba9912a10f44494ba396b62de41a98a9296cb15bc2b184a2964315bc2b1840b09452bf62c5832919892bae2c78acf820a326230dc451089614922efcc0919c2186c2ef440b889a114c29240a38146257a055c4570b3612a2052c40b06a6025461b40018156000405249518b2203fc4a84999819e034c54342ad976a0ab45d482a91761038e1c880e289ef11b44cc433f89ee0cfa564c52917cd2ae627f8200943710d450d4a4d84be3122525cb3b16660aac59a482990522b82514cafd028a2b22490ca29042a2482217c42f149524861058920948f05144f64147828e2bd2522ca4d059f2d941674a41948e291416e82e11481291652282e71745291e5db8bab05be291a532cab9199a2b3c0b98a3a943f287c5908a6502e62baa451c8bb025a228a52fc79d0f4a0cf43c94a5588d60b02167ca55059e0b7c5e84a5594aa0b2c52f4bad91060c8c4404b7d812e03222ddc0390b7524ee18f831d0612) (ReplayFast.packedGroup 6 0xa1c144828b19d21e0418582b5059a2f2a165c24b0f5e1ad4059828b0512027c3ae8cc10f4a0e6405882eb05960c1c1e786310c3a0d7c166c28f0edd0b2e1458289050a0b2c5e68bd5059a2f6a165c0b10166092c17583f707ca138416542eb899e1caa165c28905162fb41658bf283eb092c3d7824b05160a2404f875d19821e9435e80b3073202c44f1872a81c7038c1d681f50d85092e059809f07ee0f94176824b06f2265c3aa839909c20baa125c2ed0166027c05883f707ca136c125876286f30bb41c7809f050e0a2c3ac832306c71cd417ac66d06e10bb61f282890516330417682f506c60ee46148a4c86c70a2c05982850cc50bd6176828b051233041db42ed81660fdc1f284e105160a246608d3105d70a1414582b197062de41a88b5a849b0fdc1f284e08497132c23c8b8881ab027c058824101aa1c7412e86e48167027c3a9824b0f2e02cc3c980b10b160934145828919820ee4694424d849a1c2c69a860b0f1e1dd437a810508fe11ea126cd290f1e0e3c19183cf0c5a184c145828919821e2c3fa8c2d0eea0bb434840b3813e1d4c12587970a560fdc1f280b304ba353a059c0b10b1e0a2c144809f0ea633043c586f5049a02cc359424d8dea092c3cb828b0512027c3a98cc10f16006c1f9825f129e05a469a8775056a0a245a2824f0e4502ce059839d04aa0de2125c09f0ea60a2c1448cc10a720a141db82d0813f0fdc1f2809f09b61344142828903f326745308bd305b6295a0fac38f1a561eaa071c3b3075e1e5a04fc09f01c6338407783e507da0a1c145808f0d9e01242b2857508be128c69e409f81c60a2c2e880b1013e1aec3598673064a1aa435380e5842626da04fc0e319c203bc1438289013e0c1c17f8d3b0d1a1a6a04fc0b10b1e091c07280e319c202bc05883f707ca138404f872903ea19f204fc21314fe027c34d40e581c6338405780b10f1e1a442c681f504961c8a071c0e501c607e210fc2db1a9907e63d1878b0b320e845a586310cb202c43d1858d050e0a2c36783710aea19b42518bef0e75038e07281f907260a245a5862d0c66188c56b87f1043e34d460e8d43060e038c0c1c70b0c061a42071c523169618cc56b83c30b3202c4143828b01c61b3c27381830d02180c382421f8a460f0c2cc80b10eea038c39c84eb030507e6072801507da0a1c145878f073207e4183821f0c0a1df417a871106e230c43368049027d087e0fc869b066a34d4388878f0eda0a3c08081f9060e02c42c783990a460a14143828b06e219b439f820d04f617fc2d985f50cd632bc16d8b5e83f302c42c78d430efa0934241872d0e21060e2c68b4b0c6218b432c85c70a1211f4158415d867a0d8a072c0e501620a1c144828b030605740fc87930f5e1e94071879d067633a20fcc18302ba34d435a80b103f20f0c291821f1a7e1e1434d8561064e192c557876c843f148c1e18d350d6a02c4143828907260c8c1e78635043e18ec23e833b05f9087e27484eb0e0a139434041f98f161e8c387869707420c8c61583ce83071ad40c1824d0f161e8c3d2869707420c2c1e78105120618cc63d8ad703f10396072815d05d6087c23f84830e25087e1e386b5016209343c587a30f4a1c3c1d0830b15aa18b431a85db05e618ec628821f18110d961068c1485e70a1c14584e909d61e62175c0e507150936126839306160bca126c0b11a7e18f43c741838aba11fc3d787a5020a0c2c05a83d482bb02c43ba877d0f021de407183230722300439c40e5850e0a2c3cf85750d9d02c6143828905161e543d983c1074202c40c187b90d6a18341918ad50c5a18bc31f80e50ebe093429e82ea81cb060c144828b198203941db8be081cb0a2c1448cc10f4e1ecc0c187b906461e541d08ad50c5a184c30680b107a2253c1768783056a1fd4651871501ca057423d870085db0f3403a872e849b1ecc0c187b906461e541d08ad50c5a183435a80b107820a1c144828b049a0bae3dd8ac90f4e148c5fb85c6849b09340ad4183850e02c414581830f4e0a24696894483071ecc14383d10c0a1e0c18580b10f2a0e84142828906e60ad41b283b7169618b431786130c4618443fa87f10e2a1d7c63c825f0e021dc414782eb05da060c5de4365850e0f4430287170f0502c63d986bf01fe1e541d0828905162d2c31785bf06ca0ee4660875f0162056a1b2c7b30f2a0e841b286bf169618bc2df80ff132e1e9c231815a86cb1ecc35f80ff07a21e541d0828705161eec1df836517c218b430286230f0618a43d383859a5a0e121e8cc991a9a1a7c5fd87150f660c943ca83a102060f443198ad70cd5353e2708b089a9b0a141448b5f05aa2db264cc69f19322fec38a4c998f660c943ca83a102060f443198ad7050a0a24034808705ce0b6c5aa4bfb8d3e1ecc19287950742040c1e8863315ae34d45fd8782870b0a24145838d12ba0e120fcc2db03f12fee34f806b19321dc25fbc4e70d9d2f861fb83e509b61ee43ca828505161eec1d6847917ee2f841a88bfa8e2f1dc43ca828505120e6415a828f179d0ab63448d35055a1d9c3b7806b0e2d352e19286889a930c4419487808f3f0a1c144879e9a8f0aac544460784a6084c3034d45961a2afc0b98a2a97e3120c5f84d3f850e0a2c27484eb1a7d1d2603580690e911ce6143828b0e7219b43bb4681850e)) (q (ReplayFast.packedGroup 6 0xc64176869c82eb07cc1448177022a0444089850b0346197c0d0857508fa15bc34e80ef0a0a08fc341810f022604140be8677048a2c4c5628175190105f633f817d0cf608144ec417d821e044c120818682ef07cc0818a5902ee04540898b2904362c4a0bbc28903e605dc08a81110226068c32f81a10ade2ff43ad417985360444089865f0efd05de0818a590536043c089824103521d340bb81870dd105de087811302ee191c0bc817f157505de087811302ee05f455d41f385120a6c3bd82ed0f5a11fc1e381150222044c28581a303421a6417585750ade019c0778505047e1cf43ab81150222044c2c9810116522c4c57d8221044607c40f9866e85db0444089865e85d70a2414d82ed05d61a62176c28905360cbc18d877a85d70c5c34542cf859e1e8435c839b0f190b3e16786b707221ac2167c397074a1e22166c2490dd10ab615686a3048e1ba2156c24504aa1aaa0d4c115022608dc11c80ef0ade06a214dc07f092a06a2145c61f06ed0a2661086e1050f043c142c11314c90a0608781131915093622d81468167031c0594197801a065c66d424b88560544627420f8052101c107421f8a1e14542bf421d89e210da0fac8f906561f720c1c0ef01b90576017804a8217162429d827481cb003429785330bad038e211852081a3034458340d78b36128a059c115022614d411f409f94662d541738b6c8107040c312406d890601b2029c3a1083d00762ca8ace803716545f8400d801a0a1414481c6802b13b40ae400d8036005404f8285050e00343d785930f0a007434d832d00a6127421c8b19067234d438880b30256327439f82050e51014e006801d0d361d2400d87af013e0cb4080864f0b66022200ec00d002a006c3d787850b261e3c145836f0f36027c1f283ed01ae007424e80530f460cf45bd804908b9014e32886010c9218fc00d87af05120a2c660875906061aec6958ac9071e1edc124853c803b006c00687af013e110402486d8801b007469a801b002a0f9414283ed0516003421c845d0a2e012433187930d2217e4385400d8106041404f83e5050a00341438b19060e29641208053009234e2029c09f050a0a1c58c801b067500762ca801b002a0dbc04f8285050e352464386330c9600743ce877708fe127421c844116321b540248338803b005404f8285050e0a2c00e877500a6344c58c405380360cca00ec09f00363524143829b06662d8a00dc01505160dbc04f8285050e006c6a18b190a2e198c3c787750f0e0a6c1888b628037038c18383351a6a34cc03380ef01ca1654643863315ae060c18380e3002a0cd469a8d3300ce03bc0728595190e18cc56b82f106de006c34986030e19006e2ca8c870c662b5c316810514b20f04041816f013e006c1f98285050e0a24145828f16a62d545ac8361067a16840298b1102da0864660801d0e1e087c335405380a611a410e810b0b4e0a02072c01505160dbc04f828505121e6c3c7869b051e04045aa8b59067a1e8c660838719c20e343ac838f0f6e14742d8824905b6334a071c01506de027c14282870c0a038c3cd878f0efa0a6c1478b5281c70c1c0828a590482012404183e5001a34e2041c0e50106038a072c083049607d4072424b820a324404f41f581060954127824503ea082c36541f58e3a07d41458289198209b4041801506de1c6439286a70e4e32744a780bb18c6066c07c8723067a26ea0fac08303ea092c36f82110e65092e082809f050e0a2412b8a5918a20c1c1958311072a0e8c617877483eb020c072c6c704221b92071c6d904221ca2041c08301c6020c024809f0d36041418e8a59049e19f2041c083013e0054142828701ca115c58c81f506690396142828906762912071c0490cf1027e071804901c61db43b486890206027c52c80e50ee6094c38f40e58d12040c04f859507ae0a2c125876b0e961744072424b8a7218b43098689013e00541568707185a2da43b7876703eb122467640e381c61b42072ca7d0d5d038e108871e81af0a1c144830706260ca4617877c80572b140158b5681ab108c04a85208167180c6648c40816317b42e5409f8656352a00ec28905161a5c6608684802b00541428289059d005600a809f016600541f283f709c2007204fc28505122d5200ec2890516007452d82e717d50076142828906a207e200ac0b3002a0e3c698899701c50056059809f05120a2c00e837319821d640728015051e1d2a00ac28b0512330404f85d10d5a03fc67080af0a5202c42c683cf0c5e18442df801507ca0fdc0fa80b3015e027c356816f01aa353a00ac28b051233043568015050a00343758cb900ca289c177817901ad0396145801d050e0e1200ec0e5003a0edc694401d83ea34cc07782871a6a0fdc00e801b07e60a2c126824b0a560b2c0b4823f05ea06f2165c52b04ba2c22125c287013e0a2c1b140e583ea027c1fb83e5049603943a782cb07720edc27085990a562fa2165c0b301620fdc1f282850516138439084cf17c5039605880b3056a0bcc072872684971e8c15a877c83eb02cc04f80b1050e0a24145824b0eba33043d283c307321ad43d782cb14be19b43a184eb05d60c1c1e7862d03ea0dd42e3847d1a7907d6059824b05160a2404f875d19820b2c52f87a507320b34143866d03ea0fdc00e8285179e35041db42eb850a) (ReplayFast.packedGroup 6 0x2ce1e683c901660b040ac40b3816605660ac896105b227f20acc2e905ae2562059c3e107920f341618297016627ac174895481670b8c172896081570e9c20f4013874e29c2005cc2100160a1c371400b8026002c05980aa81f70ba45af40b38166045408889f308ae07f410980fa81db0c94076412d8b0a11e456540fb840a1d12059c0b301f60f9c1f7812d08b227ca096c10f0222093433a40fb8166002c08a8c610cfe03ec05540b3822a04440fe800b016604b40c740fb81f604540878158831f21cc055412d81660fbc1f3845902ea063c0878c828167002c08a810f0222318407d80b302aa02ac21c812d02b307bc59781dd157904b60ba87410b6a1cda059c00b01f60454630817501660c3c09683850e8102ce0ba8069003209040ac812d0e82040405984811842170424d8cef02f61b9a0acc17500d2006412086db020202cc2408c210b82126c677817b0d8903ee08a810f02220dd2059c211015f081436640ab822a043c02fcb3f157e0744591400b8016017c00980af01661a6461080aa8167002c1b140af88ae0d82055c17500d2006412087b10df6163c310405f87f20f9c271801901560a1c2a5800b015e0b3c0598c2100be1a8c1d286fa815f04540878a93015e2b1a055c01904c2002c05582870df902ae06580fb056616440ba84810032090405540fb803209840ac40ab90462f4417488ec80bf05d43c8868f0ea21ac407d86f280170c1c02f800b06f21224055830886f30de434e83250f590de619383230d31002e08a811100160c3c085845b0a1a080c1bc87410cfe0e16197873c86f305d40888914861f1b6c33a832f0dad002e183805f001612243e3430987f20f9c51484dc80bf017c187830886eb2bcc55a81d116010c3e18783210ec90c26345805f06121a1a159c019021e044c35c826114ca1bea0acc2870ced01ae54c8a8303a229ba02fcc2102ea0de403482b302b20064120806b00be1a8c2ca862080bf040c00c824102ea0dd41c2805f19b22b5c2fe8c7c80d70064120877b0df61d5c059806b0f410e1637480b30df10de615981590ce21a6434180b30d2a0dd61cb8cc300310ace6108159003208641314159803209040ac8cb50d31056600c817506ea0d8c3da877b04be09843ab86fb02b2177c60482b30bba2b242f98c890f410dd600c824102ea16241b9cbb70bfe16cc3014363996e00621b0c10f0222055400942b58b22327a074c06101d10a6602f8cbc810f0a6c06e405d80ba11cc0b4406b80d604040318621056a021c2ac82990b5d0d7e1228cb480fb01f400f433d94360c0401f432d865e040c607431b86362882195c5290a9d0c66251830d8aea159c28d430b83e618dc22c4303874e3492145c42d086100561458014844b084c112400d801a3462179c00d1a4d0bc60068b7085df003429642eb801a195a060c00d01810b360068998855b0034432429d801a2c8214dc00d18790a46006840a8513003430d4281801a31a211cc00d087508de0068290844f003466d40b9801a02e2038c00d00e1088e00684928443003462b421b801a308a104c00d0a49007e006801e83e700341fd40778956345452a807683e3332c55e41ad8ade12a20d4c0f10e1106861f383ef08bd06760ce8178832713045d2419180fa0a72098c48b0261046e200811a829b053454d418592760c320bcc46d0ddd05de25c897c823b0ebc49e40ed874e208a057c1cf165500660ba8113023a05e46738177023a02bc00c8be719261bec33b8103064a296200cc10f0226061c05780ed07ea00641628ac9023a1bc437c82b5168905de0bb8c930dfa047437d8c7d0bfe18d4082820907421bca05ac0b5044d05e608a8113015e317464986e902ef0a0408ec11d02ed014e192805282ef045408980af18ba324c374824f0e3504760878113048a090c0c386e28217043c088814681fb0f9c1f7845c81db324c0768115022602bc62e8175022203f437486fb023a05e457b8223032605dc08586e682ef06b4371411d822a044c0578c5d0559042e1e081150222165463e85f7023a171a07ec115022602bc62e82ad050103b608a8113015e317464982ad161d02be0578281021502be0578257021502be0858115022602bc12282550ec2199c36040af821605d408a8113030a05643b080b3046e05dc05d87a9015e1d1c36083c301fa1cc410280ed0bfe09ca0c2c1150222044c5788b1d163e07bc0fe874681db05d408a8111022608145c58b05163e07c40c880ec8217042c4f98439192605d41fc83e707ea0fbc02486770dda16d437e84570dc60fe408a810f07ce29720bec1150222345a0bcc1151649042e0878113030e05d40bc810b07f2045408783e707ea04441f781130e061ba4166858915ee26c45608b0f025a064c0a286e704ea13fc2fb86f719e213a464e86fe823b139c101410b82161b740bb8747022a044c11b80bb0d8205d4096811115ee0944398410b822a044c11b80bb0216047412986a4823b0964085c175023a042c096817999261b1208ec11302ee043c0c286e68217044408782190166045408982390a3a08dc05d8af116062adc0c386c50df21a8c105839f01fa1f8c085851f00460744204811d124505de08a8111022608e42b6820282eb0a240888113135605d4144829b05da0cda0bac28903e605d428582eb02f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2e41a6826889031594282856b040232ac185823707d2347211ec12302420f7c11e417f82fe2dd20b3c47102cd10ee1628a4482f308bc0b785bd14ca11a421d859b192a05e4253443b82de08bc2de8a650092309c6668615011d0c6665a8880845f08bc240831914c908be21d8481045e01240b7859b18de239221dc469090208bc21d859b02de31bc251848517ca3182240c22f00921144240816f02462992240c43b045e166c24f810d08a2112c137811308e207cc0718c60887710ec2408319845e166c024816f11de0c62240c04902de190c21dc43b14c911ee42c820510d901b642f885510a2218c036885a88770604234822f0b36044c179804902de02346278c31087506064a689c1030225fa16bc2d708f308540ad43ad917e2e7c512422f809205bc332822e82d301640b58169017e122c156422f811a11a453283ad04da08bc02643ad94ca11a4046804902de11e466e83cd04ca30cc1d64479999a118c0b38271009911de51c8a2f055628c2237ca8703ce2d42234c62b158228b40c08b4e88cf2a546a38a8a88cb2c3459e817b14550eb60b380b304c90e161d6838503ba2ab2231c05913e1116e02c816a87eb0a3c4d9405184da013c02883f4887701341178164846311c411844318a6a2872217c599094508c61188166885b058c62344278b360c620d6c5630359108e00082a487cb150c1f2440b8ada08b40ff440980020a82201c0b900990fee2cb810c878b0484091800507890fde054813e86b30d6414143f58a5e07ca1f9c62709f607ca1f8c3f102d50fbe006830c86a70d4c1ae8a6687db035462343519426285c1a88a1487cb152402743db89fa13e40f943d788de013a1eac3230fbd0f4613882e8879f0a442a843cd8ad615f425142818502146a1e5c06500c61f021e4c4ab14890f1e1868cec878b0f7c09f43c384ae095441643c181ee30341db43bd84ae095441943ad870a29ca1cfc28101250e760a081f2807f348401f4375853601320f8c37503e10e6e05d80dc872f076c0ef8acc872b076c56242d58b520b54452439397fe2dd21c5c0f5011d0e1e2b28575094d0e160ed81df15d90de60c4822f03190dd60f38af486c710240138a5086c3212441d883f108221140368836865332ec59e4317862e0ca4189889686530c5c48383291209093664e830b08be109c12640e584da03940274357944628c45238a2a862f23f447b831711f50d3606180bf003d0d261988b9c861f02e406e430b84de0132184c90917bd0ba6039804c857b0af42988ce3060900ee01d804c85bb10bc5e28a1a85070a0c16e8ab106ae2a9a16ec34b069a2aaa141caa91565086e0468c61009a08dc10d82830172016406442d980b2013216bc87310aa0b56106815a800300042dc428b80020a2a167c0010615087e000821e859300046634283800229aa13ec0010c1d05960008164849b0004258421b8002290a0d7c00118fd063e000847682c7000425e4141800212da097c0010281046e0008a18821b00044c740f98002170a07bc0010b6d038e00084be81bf000439740d5800232c2059c0010c6d02a60008c4a8127000410d40918002144a028c0011821013e000857e809b000407c403384c202f41da80de8007085460540018006000416e82df12c1000601980030002257c505898a80670f34001827d0af603dc1e4818f023600cc02689fd12c225e45078d0b004a101c4d485ef06920b040278109140a11944d184af01a90136001818f023600cc1738003080609f42bd80f707920f344b18943012625640148d0b129617bc1a482c308ce04244ad804d129212bc071403380060b4c00182d512c100061e583710a02000c0b1824d000200cc5e38403080e283a019c00302c625ec1a8812e800315dc2b4824d0a3614041e683cb141a000c13e8163079200046218343068207fc0488017095a0fc412582c9016625ec4b68973059e259c4ba810d03de00cc4a180a9004a0142059c3cd07962834001827d02c600a426289f713ba273c4d289ff021a07bc0198963035e0146028859c8003000c0b180b3137a0f245038977080e1354014835d0a720ef4000424d8006145c4af83ff1942282c16b412f895e250c01286688237000c1e689b907b6255a084c03702a2329a001c9b5000615a41e5857706e2305c28d40f3865e222a051c3eb07c61172001ccfd12aa33f405189710042000a051c051009e0932001ca8d19fa279404a89e913be063c051803313a6257c0a4810902560a0c1e280030b92174c08d812f131207bc20a89c9097603cc27042d782c62f1c5008a8d1886280c14b89cc859f0f2c1e4896a852f101c14b42b387d61382053c0a7025d058e0b189ae83ab005c0b5416383aa134c0b1423d800a04f20b1cca103be058c05189c482c732840ef89c503aa32840e281d7082a04ac05989bd07920acc0798c55138d03ce05989bd082a15dc100810f0af615c407984bb193606f40dd854b001208f456f8163001a27a410e42b3816626f461a84e10976271a0eac1d5016626f4159854b1942076c0e28947130212ec271841313de264a159c2b3132a077c4b242b383b607744bd429783a613220eac297056625b40ea896e8567076c0f089d0852f260c4b281d713090a1e215845c849b278468589a683a308542e2418f8a2e316a0acc00f0095) (ReplayFast.packedGroup 6 0x4f42cd811505e601b427a804904de038c6378cab1939038e2cd811505e6004c24f8451009e038c0f98471197d065e08a806d027a166c25384a508a208840db8196827b01b4137811504ba012409e82cb036606840618226859709bc02281a1012e27e4093413d802604f412e806d04de004c0c48115011a068411b805901722df2154c34f06b22f7212ec049022a065c00b806d0366025c1e884a50026134c6668cac82c3058451d8c85146905860b08b5705ce2dd20b0c2e105be2d7a09ec1890452063209dc205176501b6024825d00da08ba057ccdf112901b612e813d015e112c2288161027a0974057851700263084165851108a2112c2cc8349182e134c0c48cff148a266c0fc849f03ba024c188847b06de01b2057c59918de128c242848702760fbc0878147015d0586138850b091605841cf425d855204f42cc80130946121461084a516ca0f34637808d05d20974633804d008212c462681891872071a174cb0919f20632161c09700990586009816118ed04f609e80130586134c0c642c385d20b0c1174311838605144bf42c38586134c09e430d9a122702161c59b069204f460b8013049630c40c484ab148a127c046851113f60b0a174c13d0553305c26982a88587013c16c8ae68553004c0c48a410b9e071a0bcc7fd04b2221a057c0af0d9104f609e826d02f2043c01684a5011a01041a64179802604f413684a506f2068209ec13d0026129469083cd184202340bc8c8d07be0f846278c310552062c16c816c8553100c1334179860e08bc0c68189048212ac0738147189e0f7c14981c681cf08bc4ec80e682d321ac1068878827b166c2518cdd0a3631bc1e68cf900260624612806f05b1039e438889b10c622640738876815306e419f81ba813f027c05440f780b205b204fc09f05a60b6c51740a9813e33ac51d403f9196084c4544013809200fc0bc8849007e05e4009859501ee267c1378179007e0414362859b193a20fc054833110820dbc4228bf1106e086c63b40a9806e190405440f7807e05e4009883b040a20e2009c04902d210e4009803f02f221342c7813d0b320aa41838331093e210441f8849020a29b466b89cb048218c4273855f0cb203dc283883d098e34dc1958846855304f40bc803f17ce2104424883f06222cda09ec03f02f221240bc803f109e004c4268169087204f441c41698092004c01f8179109a12941838aeb1091004e01f817902d2115c228844b0d8a0aa4198849f002608241b789ed053e275413e42a982f200fc0b48457107e21242cd8b9d108226e4188836f13da2eba0b4c049007e05e44248595020a12941988841107e004c619883717e205a2134c291009d06b622b89f30b320f3466e82f3078e02cc00641a1811a01320bac3f3009d035e21585cd01ad02a609581c31956329c0d680a882d30dbc4224013807e05e441c884f1092094c009413d899a19743034013860e004a092c4e5116d035e01d82e9027900fe0a18041008a00fc2cc80d7024a044467b84ad0212331463b80730616129c0b4821b199904960bc8125061a049461880d70b7a05e448b81750aea127c100849d05aa0aa4276417581ae01040928917188a050c66681a1182e16f401f8599008a05e4253808d009a12c40e384c91572050c4cd814506ae2bfc1738af8824b30c406b8179193a04940e184ed182e0fd4451412581ae16f40bc81250912127c27c412581ae327401f817902ea0a2413e40d7807e16640a180d7095a128a06bc1430cca051a01fc0450082050c09280d7007e04246668cc518ee01cc0b4830a807f050c0928cf70222011402082c3007e31dc03982e900b208dc26280b90192025c062ccdd03fd00fe1618041008a04940a18cf7007e18140888cab07be0fa4252808d052609a411b80c509020b3468f42c38586049206bc143024a12b467b80450082166c06b8109198a31dc174810d08e205a2161c14319ee0114020813f02720fa463b816905d104961618179024a0c3613784c91359049609280410586245c0a18ccd034216f460b8c31008a05e427e84ed09920aa424e808d061913f60a182c3024a068430c8045008208040fe8387011a01342628097037d13ee11681ba824b0b0c0228041028605e42528147011a043c5fc8125079a33741f0820109920c360e384b100990b0e0bc82c309120c3424f85bd09f3233c24e430d82860c34477814685873274618817901ae114414982c3038626cc276828f114513b645c85a511410b0e0bc8c9d0bd205d406b845105260234198804d046e2574168805b058505d60ba85a50dcd0df61be83b68553305c4dc8b3305522cd2274c1411a0111e6108847889cb096440344dd919a096440644db84a6094440e44d586ba0d545df42758b1e09d206ac0d5068d134605f8226899f0c2c11581fc89970c2c02d82268993085410588bc898b09b41a644c1996a231a25fc1c3015112f64ec88c685170a2c21144b98b3631d2062c037195633d41f580a906160314060801f017e14da1a6c34d009912de12782571049031606280c30a6d12c60608c588217042c369443789f610da256c48b14ed12a65668173163509a60228269009912765628afb028a2cda16bc26d009908be43982d682f308bc0bc84a489370064006854e8927200410687fa890733f428d42698082)) (q (ReplayFast.packedGroup 6 0xcfc27041a1971a29941f08614811f05cc047417d927e10220b9c0490cca05ca06ac23701a905de0ee8b3a82e701240098173182e118428b80a306de05dc183817d04da25a44d989c306ba0fc20bec1e7011a0fb423c41778092004c0518461182e0234183818103ce0fb4331817702fa086c532417790ba0adc1a34173811a0c1c0248045008205cc1b781a1034a044467b84c5046e0fc44848176834b02340a386c510861fdc42484c5177506860b98181034208740888497034a086c1318170843b01140c081a108e205cc0a3828503420dbc04683070092125c11b821d02ef0ee408e8176843b22441af887482e701240b9821d19ee0d3210ec013009205cc10e834d011a044411b83b9023a2dfa1a6c013043a0ebc1ac8b3a82e706040d08371011a0d340888497046e06941dc811d174228dc56380c902e62c521a6c04503020684238808d060e01240a383af069a11fc1dc811d16b60a3c1bc447f809208dc06386a08137026c5d04471971a299423483e108c5116e43d834c81ff224443e8889112a1ffc44980ff08fe2bf20bbcb6102ee2e8a106c20d08e10ec61d883a50746207221fc0c714d10ec646e83b1102d106620c8bf486f302bc1bc438387060b1a1f8caa104650ebe55c8c9d06e10ace1ef82b2855f0abc2604233996a234a02cc05904660fc418d41b780f60eba092c1b70249093e127825110190496240812486af07f40ff843319550b2e11782ca843b268410e855706ad0326137830b0586016406441dd803a10fc24981dc887f110c21f8934834b012467a8c4f034a0f441f4845a892f030c2684493888224da248c82310c500ae5b9802b16c507260e48a82883f107c486448184aa12da0f0ca8703c22b0223dcc0b116111e633188ac88e32764469446f96e62b140a58b36830b24ec0c2446b849e230a0cfc46d033d11762cb849a887b24945514347904209541cb4083902e206404187be833f067c30a4327876a0d1a0f1c1e306460c943ec41e38fae0c9c46d400382b620e400188b083bb00744a041d983c62ee40ec81dd15b9078e5dc81e315b1091e1238cb483cb0cdc602809883af079421e8a9903ae2d4221ec1d903be2a1a0f2cb31167e079454244358baa0bfc24882a482bb00dc0ae43ef8b460fba204c931087e24ca150c449081101ee24b807b00fe0a821f7c7eb064e0c8c3f443af92220a8c2aa434f97460d3c43f4399875e0e844154185830a0c8c49641cb8396078455e411d905e0e6408e439793b2243203ec07900f90e061c08396846b013411a831a8487094c1218928823b20bc08e439987320ebc41a41bb837606f2111c2230fc10f6e23c899e861b0c344d9435396ca2c221a8c35106a6293c52b41d187de124a057c1d1015d018e0318cb507b50fce66e820087df0854105882687b71f5c030881687af1fb410987da841308242a743c78b320f1a1eac22f14810f361ed8200841b22ec10688d6827704ec1e642d980aa0b621e6c3cd02b50f3e18e83210fad0f3610688ea871310c402e8cc0804b09b41c4802487870f0c26e43cb879610d21e3c01300160f3a1dec59b0753004c1cfc55b09450e5e17c804c872b150410f438d8026002c242848707dd08ee11d83b682f7007442440e58b36004c00580e5031d019654b8a8102f62842031c06300ca32d43e14385996a21221bccc0b1121065e2458196853f11e442c8213110900f601e829e86b71f2467987ca86b3132466743578882237a1aac86f040a21721a6cc9706310d2e19b8392866b004c19a43498852108a166cad105990cc6424884b10821fdc4a8884281f303e40f9432f80ca018c3de40c9846603220f1c1e317310cae01d8ca686370b0c0df4223864e0f5209bc4f5044604da188ca7515c5047608e8830826f04dc04942f3877a236412c881085cb036402642b180d60b92154c0c107190a0e158828306b60aa2160c5790ad6146a10ec83f119610fc4644137826e0872012c02505810ba600e88fa85af2a241a58a90845708ac0df8233031506ee04b82d70375079e1748abf150a079c59f42e582b60b9442c843f11f90b96221843c85c7009416341d3950a2cfc0e98b2283c3078417940fb85c628bc07d8b5a85c70c4417182e514750c465c082e7146d0bd6532822908d10bce0e78b2485e3165c28d42ed957e2a140e78b22804b11ac1eb4021804200a40128a1085d30e5c53782e183ba2a6216fc395151d0b362378ac084bb136404941f184ba1f52035c1f100d50a6614c805c8597254c17389da857b0ea441642ad855a2d745c38a9503462cb2156c14905572bcc57c8a7903462c0214ec3e907c2117214ccc8f09550976469832f11a909365a88a8706ba2d02079c7cd111a1f3418d80f2804328bc0108a88844f2e5c5cd82ab1729069667b803719ea01cc0d240e58b360392110c2550531083e00c82cc836f093c26d41a386ba083a0cbc1a305e1057e176829c82b30c444d6413d898613ea071c48d0579035e285800a818b04ac25f408b86aa022a04cc385153d01b60038158802701b40718c6100da004c07180c480270124036801301ae127c250808d199a0c2c04c8109049a10440c4837901ed026606b806d011a0c2c19880451372127c0098c7702be0ab404c82f4822b11e443140d781c601b41c3804904de035c10140e3832e) (ReplayFast.packedGroup 6 0x108c00083e90c2a10d204cc2fd033e0bfa039c36f01320d141cd807304b602641b78345149a006c3f280bb04da0864280837d047e067410f8029921200a204cc0df0176037412d8c6d04be019c00d87e5011609b41c783b70a6a330402b84ab13ea0b1410f83e119a201c450f8099097222c43e8832d1165022e12d8c17017609b41b783490a2e086400d8501023a323c3f28029951e2cdc5bb8b57080e0d740ef80290362022c594834516dd047628c8c170a2e032c08485bd003604743f28b9d07dd04765478b7716ae2b1424e83630c8a300a08cc54b05e1044e25782b882231f9c192892e821f006c5d5410b89ea0bc2081cb93164e28fa02dc05b009903fe12c82530ff103f6293847481cf098407340f98032165c2278455041103de2b283aa811f023c1aa40f18a8a14fc0a080f881cf17640c640d789a6261a06ac28916c9021e00580090022021a068c2b3082a0e72064c40f050d030e23180dc816b22b43ee88e31216243c05a88f081732b4c0cf804e815f05c4068800c8107006c19d407d808e00dc09581c3022206cc00f807d01860132022c12b0386044412e402b88de2cdc16f802a801b205c05c800d024a0112006c0af01061fdc66b801d0c5a0854311800d103502be40480830fee201c103801c8107020c40c801d035a032440d4083815e206c00d8499010603261098806815f006c3df810315c218e4300862d0c4602bc40484990106081440340af8b22003400d87bf024a2eda006c00d07f614ac2948811101620541c8837701a9003640b80af1032122440780130f7e003440d858d18d502be057800d1036203423e8aaf0c9e18d400d87bf186e205a057c0af10190036406800d015f02bc4078489063e2062057c315062602ba006c8170d46035c1c780c9103200341d88810801b121c242856f001a3122064c01b0f7e040c406856708fa15d435180c9105210e428d836f0472204c329880e819311f400d87bf0206032206bc01b0f7e040c406856708fa15d435180d71032178457284390c66192c28d836f1026194c407849504722014096881c81af165400d87bf0912203c2458805020620345f880d586de204a064c303103902e640b8323064a02be40c80130f7d02b653282f503aa06e2042cadb010902760098bc2801f003c003804b8036012a011c0230231026e19a833281030024008804a80e300d4040404986ce10da022ccb5102d010606f816480370104078801b01b601040248045048201c4090838b02b20604183838480e3006c130804101e20374024807119f230d460d8ce506de340c00d804101e203742be80f504e2004c1c580ad013501c6484801b04c2010407880dd009209040388049008209b42be80f50ad609bc2bc827100260e2c0ac830701ce0dbc28d8d0d053a02b46564071936615ac137857909a6146c16540418036004c024804101fa02e40228461009a0dbc288830f07a2112445a810900e2080420c827d032604f404e40ad866631941db404192120584484801b011a012402086650806044c53280fe8083010400d8045041e006c130808d0092013417280b907ce0fe42718b610215026e12d8cac80e7293411d406f85aa11ea010c5670ade153a00dc02107160084613807312120dbc0108049002617342248185003601bc19584d30939006e0c281391952006a039c04900420dc448480d5075e0f52037c46f029a2cdc5b9814915f5006e448888910a6223c43e810500350086024830700e62424010826d136601bc0ac84d302b233e4160406f82720a3c44887ff048e21d2010c01300e60ccc046836f0042035c11b81b68043004c039833308920234022804106de01240378021053a144428c8d0d015a308421284c501ee0622010c07312120234022804106de1404024806f1842131411b81af077204740108cf91a4500860108b5b16722dfc5c18a9316f20ffc0ef808a80e70234039826f00920dc41d78ba1022208dc04d80c905b901ce039801300920c1c0b988850ffa220c43e886d11020e6408782b480e70124037808d002624240578169184201cc1fa823680e711841dc811d167201cc147830882d32424046804900de004c0578c2107ea01140208049098a08dc0bb843d03a229f40b44177823a0ee41478ba682e711844908176821f18e43008364815f118408780af167504e63fe831904a22162056c30500b60e0c0d4408f842209fa03ac179063101ce49084430882082c493406f8092199403780ad02e60124009808f01de03d40398075027210e428b832b0662079c18b849c8273004c024808f00e602b41b780f501de0a8403a806f02e6011402080ff00e20684655813907be0d5c0d982931632231415741a1993a051c1b0417d94f60514188406f80921994056808f06de03d407782a100ea01cc0b98049008a010400981a100de05f414e861514c905f658c814708b501be039806f1322299207fc11101fd02c605882ba821f05f45d440ad80260124230817306e20354056834c81ff043c0a386c481ab0124022811101aa01cc0388c1919ea31cc1ab40d5809233dc0888041046e03fc09f85ab07d610cc06a836c81ff012467b81111742026c16184cb067902b6024866500260124230814706e205cc022808f00e601d407f845b03422c6460f836707be198c056807500e2))) (q (q (ReplayFast.packedGroup 6 0xe3c1da80d90166046c01d8307175a2e741ad403b8236124406d806b14ca11b40564029809e000c0a4803b0a86149c052802914ca00c407d40298ada08c401481a6814b013c0018149078a030c532403b80360524001825f014a128c2a68045071e0ed406c814d086600ec09f414d8482046c5d6849100d6036e01881210246001c1f080d5858e027a04bc0d50309013e02780db0292025c46940db8006097c0a480db0cb601ac018812102462d8400483e3064d036e4848662812f052402780030482006c63e85f70be2210c06d806b0c86025c11e8c330349036e12f88c1048206ac32d8c130ba22342027c0030482052400d87d1116231f42ff863511620c9466b404191620e3c1928822801f20e41ed820b00022292001c021001e22d42f78553071e03dc0a4801b0016036c636810d00b205ac1f483e10246013c23481c10005003e0a4801b01ee01041d6814d07b60bc460b8665001d05360a48553071e006c02083ad08f60b34321823d06a6025c0f1817a8293098406b835301ce006c2a98021116a062c222833b0baa0f220a0c34f05ae2e8a088c111063a0c843f941399a8a2c5c28184a9196504de00d809c80b70be4015405780ae016a007c18d026e11a407d8161013e003c24f84a106fe011428883da826f0cec0b0413581be03c2039c0bd1a221b3c15282fb00e5028612188f10492244a013c027014104be0808bb48253006c005804700860682059c03b0165044e0868ad280b7053402d410d829a0b62068c14d01a101060a6804080b3053402c4107829a0e02072c14d01c903e60a684e881eb053421640f1829a0c6a064c14d05c503160a682e4817305340ba40b3829a0fda01dc14d007502c60a682ce814b053416440a3829a0592049c14d031d02460a68162810f0534097407d829a041a039c14d19a901560a68c3a809f0534049404d829a0242022c14d009d00ae0a6804c804b053416c816c8003021c00d8c9d0016000427a805506de279c17884d918c212ec2cb8501004a04d40398045091a0ce460283d9090600aa012c0250036327400084f500aa0bc426c8c610976002c1b789e7026e165c655823d018a0524295816700f9021e00080550b2e0e342514055829a006c0058001004a327427a842b00aa0a24059845c80ab3274000802518c2021c02a8bb10a2e196c07c80c90cc5021e2cb852b021a145c0104055804a006c64e808701e2088c61f40018146145c0518c610002341c0048129004a015454381ed0a022cc45a68ac1017203c405840a38002015407a801b18c232740008519029a054404081bf031e12b40514001800204940528c9d01ea305c0438001004a31841b78345059a2a1c17a800d028222b207acc9d004a31840f6801b0a020dbc1ee8345059a02e408940a598c206d4271840d082a104c0128001024a31841b78345150e2cc456081db0149021e0a78642804b00940bc8c9c804b009464e8c610452073427b826502720fea012c1a918c212ec00d808718c20dbc1a2851519fa13d400d800b0002102c13580f5021a08e401282d0810f099413181bf0a96021a0d4c1a9021609ac00082648353305c28c8c6106de0d1400d81a9013a079c331890d115a07d450f41a9829a318427a801b021a08b41328263031e0f9404340b1842e009c05840a596922a1c5a080b9014a2b02089cb3116a22d345a4821707fa178c32a8113150d06960f88232830b053413e40ff81fe06120d0c14d06e9067e0a6859904d2128a00cc14d089a004c0058599016600620cac14d08da0e520a3c8ad11620e941c8800d0ba222ba08dc147012f17640a18665033e00b40a18195024e0f8c04b814d0036046a0cfc14319f106560a1801b055a2cfc5998a8516460a5c5d58a4a830303ec0a6809f0702058204ccc8f00ba02620bcc01b07b905de12788a904aa207a01ec489007a34ba0b9cb73166e2ddc20d8a8e82d310142008b8482b3122c4eb409d813a0cea0a6c9ad029a26fc60b830c829b10e4186856b0af225a4241814d0836270a0a6ccfd0619052e0218047003d052629f8545018905061a880cd09aa2a92020c8b5008103c65988ac103b62a1a00cc3c708a603c400c401180220024025413d96d60b4c16d890914a503d62a583be805303d401441398ae604e203cc07918c904de1378136812f025c1154139898608d2096c241039500f6214803c80330064104411d80361f1207fc0130fc90186197800d00c21f1207ec0ff10d2094440140bb8bb6065205ccb31169a052c56040af8b1e165449b408b81160ecc1d3882a81170af449c407d81c202ba03dc48f01f901ce0f98135079901562358055116e091447a40558a72095c453402980aa02e2000c0bb0002006c19d809b0b36122406e83c10a22128a000c36f0036096c0398001073600a452683b7071201ec647402980360dbc10c850100fa166c28a83ef005101f61cd825b00e6047409683b70a6a006c1b7800101c6323c045813d02723274086807d172104f600d800b07c612ec1404139837a002414a8160825b02ec12f80da823b0e6c1b780bb04da04741db85970a560a2a08ec07306de02ec136842307d6279c64e801b04b6000429a8cfb0375000605d826d068a293400080870686311c29a8431194a0fac211829880030d14136837d076e0dec11f83010132) (ReplayFast.packedGroup 6 0x16617c81c680af05bc182802b08ca10fc151404f809e00b4194404f80262eac232801300160164484804f038d00e600c8489001210bc01880130016242400b82d100ae0be401c814b08e601b4133818a810f00041de4085916a002448483bd04c2137c035c06b1412106c0fc40838062026c17c812880ff00b45d5407b8fda1f6c3f487ef0fce094c08283a307a501de08d8909169a2d0c57b8b41150e0934053403f82760a7c01f807b00122474637403f80ee02bc14f8069007e01fc08082210b5a2b5c31985fd04f209040108cd7105501fe039829e807f0a7c039807700d202bc09d829f001200fc66e820102560dcc1208c710c06061c2d78157017501f60048c6e80f723a410988e080ef004c1eb4073860e00c2038c009186501be09282268073011c021803880db02fc015403b810200ea035c13d14c5017e15482bf01350166086814a80a331440288cb480ab2f641004027811a009a028c01b0742044201ec899007a200444a815b04a2317a01ec03d0006227402a80ec807b006c3e74039896200aa019c009085d003e00780fa8033026c07f8048802b0cec024400f82c200e404f40018036002c2cd8009182e020428b836f0a2200f400c849f012e061407a80010506112c2cd801b001611440288009182e134c07280a118c2023c00783968003112c228801b00160bbc0048c17071e005400085bd00b2079c047841e802b0e3c2cd849f01ea112c00d800b08a2014400480e5182e3184269818d0482003c00a8a9d072d003e2c3805f001e29d404740158496305c019808f10c2215442b801510bd0066288801b00120dbc0368c1708a2112c2cd800b0032129c242843a807b0024225801b06de144403684510b36002c18380ff0033122400c803c80b32d840c9866280ab094c0ad4053878612f2027c4ab05460bec03e4039895611cc083402580720092026c5d902c101264848b57051a0582022c003120101061f483e108be002422c403b86de311a019c4d302fa0aac0a28ac3028a00cc54c8aef020612cc0f781c50bc900ce0a28a6f028a068c55e403180121292014c08515d1009601a8304800b239c00287e88033011417780c88013002460b80fa8013305c004809b02c10026018845706e2114c22680130016122401484a10032011405c836b0012038c01283b68063114c226801300160bbc14883b6805312241b8838712562e740c88599077e0edc039836706f634ba013c2f900e100661b88369012202c41be8044801f076c17040098136038c1dc400580d204ba001c031004a0024001803301be00ac05b800f1a0e0014014819d14ca001c17680090062000c019802b001e02dc06f8d07000a00a40ce8a650a9602f468d88ad12120502002c031004a002400d8004801f000c01980df00620094004801b096a03c400c800588d2003c00380048033000c2a580310012006453280c3032a23ca00cc0030a9612d401980df01e2009400485650ada15d400c802b016e02f468d80310196001c01382ed028d009e5498ac716f22cac0b481cf004d00ce07788b50a960372013c095004d00c6012800911de000a014c5470a820112012c0170006152c010c8b50251006602680f8801f078409681c914dd002607382610006006c0048033031a03840c58c6d0546151400588f301a200940ac8a448013000c26b80d70b2e006c00584d905d6020c073816080070524001801b00120cec1f78b3716ee077c5474003803200a406c825f0482006c0078009076a000c05a802100360cec60b8160804315240108119021613cc27884ef010e0d040aa85d90cc5008611180208053006c00481d701ee088c014801b001e002401881d7087211a4458889f0fa217e445940318012006c0eb822301ee3344208802985e2008619d81728013000c2cc801b0012054c1cf4009800600a401080f7001100a600181ad0b3200641c7800f0036097c0f3839f06e204240518ab914ca01ba00cc0170005003e001800f002f03740778128801f0064396801900620c04014800f076a006c602801703b22d9c5a38ac502fe22aa018c3b5088a244403b40298006011c00783b50036002c58581290086345400f807f0c16035c07380030036002c01080f7023e01ec48c82f106e202a419f898d03e604cc0244019801e000c00d833b02be2c22007c00f0a86152404d891100d6246a007c54904be09841da86410c2e01dc00780178bb22912007c01b180a098412081e5072601043e8400980320d4a003c3db001e00041088205107500163e888b100a622b2001c149000a190c027800304be29945348c17013d00160018005009e052412f85970a92001c2cc8a6511fe037407780590561001e0908123000e0f840b5866100ca28f420d8464800b052400b80310242048c00383e1000a0ed406a40058292005c09080090006097c09183e3037e001c1f0816b07be0014018802900360a9c62984a3040601544888c05066e193200bc03b002e013c001825f0292006c08980a3033a01ac48d84a301e60d2a01dca65009d005e027800304be052408d801709ee299200bc04f0052046c0f3800304be052400b803b0ada13d40ad8357027201ae0cd80c50a9900ee0a4800304be013c014811b03fe005e0fd8093008a299400b8866805300a42b7804f000609040a4801b054e)) (q (ReplayFast.packedGroup 5 0x5e400e801303da07f410084cf026a03dc07e8076803b30e400d807f09a6292a009c02d024e0f8c61c8cf9003608bc01d8663011d001610882130079000e00484a5060e008401f801d000a000c49c8021015e00fc00987e9020209ec2fd85e7126e007c08b800911f6337412984cd03d206ac0ff8939007224da002c82b0046022c011838f004202bc01f80130fd2040413d85fb0bce007c08b800900e2001406980cf085e23ec0f582a680470084057803f00261fa4080827b0bfe23ec12880e8803f007c00484a5060e01c4010803f004e00242528307004200fc01180ab126d008e00f807d0b0200242528307004200fc0098023020209ec2fd85eb0066019c0758b8f026204ac0fb80ab123d00e600e82e9044a13ac48f4033803e01f42c08021007e040413d85ff0b66002425283070111007e039801e804714e403d401f804200fc00e8021002600fc00f8241004617fc2d987e90c06239a00fc18d003d008e13a827302021fb200fc039008a004c01981710fa60404010803f119618242fb85db114201a400481430932007c5608401145a008c2e5859f088e108420e8198806700cc01cc177145a004c1e540338006240402e8a2d169e0b6c5a24027803a24e2010c0090779005600d83ef0029007e5e48a4912120b9c5e0400b8072004c005800919ba00c404e819f00322d9400780470086001c1dd80c100f2007c02d8276801f16ec0198019001e0bdc018400f800e0efc48482d0800f0064003800f0042010c009800b008e0a6c01580830109008600780070086004c00580470536013c0048087007e0b5418583cf030622d40248c3512120be4035400f800e002425280070086004c00580470032242414d80590055001e4848bd7010e001c0278020800f009c009804f02ba05e4003800f0311009e009822f01020152010c25b000d005e02b8179009e129466e811b060e080400b835902f5005e668841707be05e466e8201094a0c1c5b28d0f00ae013c16a80171a0a00841208a4b00bd0086584802100de014a00bc17919ba080402b804f19a20b540218417094a2d946878a9d002e01945848021004d019602782d5153a129418382410419017e01f84bc804f05e40168013001600641dd891b00be030415480270055005e0bc8cdd040212941838b651a1e015c0278017180e0bcc10640579a1e109a027c04f00ae0234330404f812201b4027808d147a106c032408d9212003a036c09100da0234117804e8123015c1de406d82de343c036805702a90236036805707e501b6484800f02f2299202bc16f0b7a305c0078a64809f0064244816f009e119404c890900ae) (q (ReplayFast.packedGroup 3 0x4c002815b042a002402882410319002e0438003000a0452004c03d0036047401488488003000c0258035006e043c0098011032e0004252811b060e00641d48137004a166403a8909000611dc015801b00120622000c0010082305c0c08018801333fc06382a2800700244848003001600c4183800f009e001c23b800d08ce033400b401b8036018200bc01b00c5004e009801b06760132009c01309a6002c00b401389a605e408d802d024e0f8c67c804b006a05e400d801d00262ae464e8201099e03dc2c14013803a2164016812707c633e400d8081037a004c0e9401d805a049c1f18cf9009600d400d807f09a6) (ReplayFast.packedGroup 0 0x540038001005e2f5c0018007009e021c01f800b063a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17593 : (runProg 6 (evenMask 217) (s17593,get4 s17593 0) p17593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h68 h70 h76 h88 h90 h96 h100 h102 h106 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u76 (R u68 Z600 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z606 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z609 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z611 68) 76) 108)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s17593 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5071,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1392 u75 75) u92 92),Z6632,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,(R u49 Z2545 49),Z3619⟩,⟨⟨Z349,(R (R Z5273 u100 100) u112 112),Z349,Z349⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z2815 63),Z4000⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5550 u90 90) u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2027,(R (R Z7319 u24 24) u88 88),Z2027,Z2027⟩,Z3071,Z4308⟩,⟨⟨Z1095,Z6184,Z1095,Z1095⟩,⟨Z2330,(R (R (R Z7562 u24 24) u88 88) u118 118),Z2330,Z2330⟩,Z3264,Z4640⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5108 u90 90) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1464,(R (R Z6915 u70 70) u118 118),Z1464,Z1464⟩,(R u49 Z2598 49),Z3719⟩,⟨⟨(R Z480 u12 12),(R Z5317 u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1813 u100 100),(R (R Z7112 u74 74) u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2902,Z4122⟩,⟨⟨(R Z911 u90 90),(R Z5615 u100 100),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z2043 38),(R Z7472 u118 118),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u63 Z3128 63),(R Z4392 u90 90)⟩,⟨⟨(R Z1176 u88 88),Z6268,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2359 38),(R Z7644 u92 92),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3323,(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z5200,(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨Z1500,(R (R Z6972 u70 70) u92 92),Z1500,Z1500⟩,Z2666,Z3793⟩,⟨⟨(R u79 Z657 79),(R Z5356 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1918 u102 102),(R (R Z7204 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2955 113),Z4186⟩,⟨⟨Z969,(R Z5869 u112 112),Z969,Z969⟩,⟨(R Z2130 u106 106),(R (R Z7512 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3210,Z4458⟩,⟨⟨Z1289,(R (R (R Z6394 u24 24) u88 88) u118 118),Z1289,Z1289⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7694,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3456,(R Z4758 u100 100)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5230 u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1546,(R Z7015 u70 70),Z1546,Z1546⟩,(R Z2698 u100 100),Z3868⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),(R (R Z5421 u90 90) u100 100),(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,⟨(R u38 Z1940 38),Z7249,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R (R Z3015 u90 90) u106 106),Z4254⟩,⟨⟨Z1053,(R (R Z6096 u70 70) u118 118),Z1053,Z1053⟩,⟨Z2204,(R (R Z7530 u24 24) u88 88),Z2204,Z2204⟩,(R u63 (R Z3247 u31 31) 63),Z4510⟩,⟨⟨Z1305,Z6540,Z1305,Z1305⟩,⟨(R u113 Z2526 113),(R Z7764 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3553,(R Z4823 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5075,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1398,(R Z6702 u118 118),Z1398,Z1398⟩,(R u49 Z2550 49),Z3639⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z5285 u106 106),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2840 127),(R Z4012 u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5564 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2031 38),Z7361,(R u38 Z2031 38),(R u38 Z2031 38)⟩,(R Z3096 u44 44),Z4340⟩,⟨⟨(R (R (R Z1125 u70 70) u88 88) u118 118),Z6196,(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2344,(R (R (R Z7566 u24 24) u88 88) u118 118),Z2344,Z2344⟩,(R u63 (R u32 Z3268 32) 63),(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5128 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1478,(R Z6939 u70 70),Z1478,Z1478⟩,(R u113 Z2623 113),Z3739⟩,⟨⟨Z484,(R (R Z5330 u90 90) u100 100),Z484,Z484⟩,⟨Z1819,(R Z7133 u74 74),Z1819,Z1819⟩,(R Z2910 u88 88),Z4140⟩,⟨⟨(R Z915 u90 90),(R Z5692 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2047,(R (R Z7494 u24 24) u88 88),Z2047,Z2047⟩,(R u127 Z3153 127),(R (R Z4408 u90 90) u112 112)⟩,⟨⟨Z1181,(R Z6344 u118 118),Z1181,Z1181⟩,⟨(R u38 Z2363 38),(R Z7649 u92 92),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3328,Z4706⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),(R Z5204 u112 112),(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨(R u32 Z1504 32),(R Z6989 u70 70),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2671,Z3827⟩,⟨⟨Z669,(R Z5379 u100 100),Z669,Z669⟩,⟨Z1923,(R (R Z7212 u24 24) u88 88),Z1923,Z1923⟩,Z2968,(R Z4198 u90 90)⟩,⟨⟨Z979,(R Z6040 u70 70),Z979,Z979⟩,⟨Z2135,(R (R Z7516 u24 24) u88 88),Z2135,Z2135⟩,Z3219,Z4468⟩,⟨⟨Z1293,Z6412,Z1293,Z1293⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7730 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3488,Z4776⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5234 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1550 u96 96),(R (R Z7032 u70 70) u118 118),(R Z1550 u96 96),(R Z1550 u96 96)⟩,(R u49 Z2719 49),Z3881⟩,⟨⟨(R u15 Z732 15),(R Z5471 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1944 38),(R Z7270 u118 118),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u63 Z3024 63),Z4266⟩,⟨⟨Z1072,(R (R (R Z6114 u24 24) u74 74) u88 88),Z1072,Z1072⟩,⟨(R u108 Z2218 108),(R (R Z7542 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3251 127),(R (R Z4564 u100 100) u106 106)⟩,⟨⟨Z1310,Z6560,Z1310,Z1310⟩,⟨(R u113 Z2530 113),(R Z7801 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3572,(R (R Z4864 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5081 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1405 32),(R (R (R (R Z6887 u24 24) u70 70) u74 74) u88 88),(R u32 Z1405 32),(R u32 Z1405 32)⟩,(R u113 Z2571 113),Z3672⟩,⟨⟨Z406,(R (R Z5294 u106 106) u112 112),Z406,Z406⟩,⟨Z1736,(R (R (R Z7089 u24 24) u74 74) u88 88),Z1736,Z1736⟩,(R u127 Z2849 127),(R Z4024 u106 106)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5570 u90 90) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2035,(R (R Z7401 u24 24) u88 88),Z2035,Z2035⟩,(R u108 Z3105 108),(R Z4356 u112 112)⟩,⟨⟨Z1141,(R Z6226 u118 118),Z1141,Z1141⟩,⟨Z2349,Z7596,Z2349,Z2349⟩,(R u63 Z3272 63),(R Z4662 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5174 u106 106) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1482,(R (R (R Z6950 u24 24) u70 70) u88 88),Z1482,Z1482⟩,(R u113 Z2634 113),Z3760⟩,⟨⟨(R u15 Z621 15),(R (R Z5336 u90 90) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z7162 u74 74),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,(R u49 Z2921 49),(R Z4162 u106 106)⟩,⟨⟨Z948,(R (R Z5771 u100 100) u106 106),Z948,Z948⟩,⟨Z2066,(R (R (R Z7501 u24 24) u88 88) u92 92),Z2066,Z2066⟩,(R u127 Z3164 127),(R Z4418 u90 90)⟩,⟨⟨Z1260,(R (R Z6359 u24 24) u88 88),Z1260,Z1260⟩,⟨Z2367,(R Z7657 u92 92),Z2367,Z2367⟩,Z3395,(R Z4714 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5208 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1512 32),(R Z6997 u70 70),(R u32 Z1512 32),(R u32 Z1512 32)⟩,Z2684,Z3832⟩,⟨⟨Z690,(R Z5398 u106 106),Z690,Z690⟩,⟨(R u38 Z1929 38),Z7216,(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z2984,(R Z4216 u100 100)⟩,⟨⟨(R u68 Z1006 68),(R Z6052 u70 70),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2144,(R (R Z7521 u24 24) u88 88),Z2144,Z2144⟩,(R Z3227 u118 118),(R Z4486 u106 106)⟩,⟨⟨Z1297,(R Z6452 u92 92),Z1297,Z1297⟩,⟨(R Z2476 u44 44),(R Z7746 u118 118),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3496,(R Z4785 u90 90)⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5243 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7043 u74 74),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2744 113),Z3978⟩,⟨⟨(R u79 Z749 79),(R (R Z5525 u90 90) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,Z7296,Z1977,Z1977⟩,(R u127 Z3049 127),Z4282⟩,⟨⟨Z1081,(R Z6132 u74 74),Z1081,Z1081⟩,⟨(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R (R Z7548 u24 24) u88 88),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112)⟩,(R u127 Z3255 127),(R Z4584 u100 100)⟩,⟨⟨Z1355,Z6580,Z1355,Z1355⟩,⟨(R u113 Z2534 113),(R Z7817 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589,(R Z4879 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5085,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1447,(R (R (R Z6903 u24 24) u70 70) u88 88),Z1447,Z1447⟩,(R Z2593 u118 118),Z3684⟩,⟨⟨(R u65 Z450 65),(R Z5308 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z7094 u24 24) u74 74) u88 88),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z2859,(R Z4034 u112 112)⟩,⟨⟨Z887,(R (R Z5582 u90 90) u112 112),Z887,Z887⟩,⟨Z2039,(R (R (R Z7409 u24 24) u88 88) u118 118),Z2039,Z2039⟩,(R u108 Z3114 108),(R Z4372 u90 90)⟩,⟨⟨(R (R Z1154 u24 24) u31 31),(R (R Z6240 u24 24) u88 88),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u38 Z2353 38),(R Z7636 u92 92),(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u127 Z3292 127),Z4676⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5194 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1495,(R (R (R Z6956 u24 24) u70 70) u88 88),Z1495,Z1495⟩,Z2647,Z3764⟩,⟨⟨(R u79 Z646 79),(R Z5342 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u38 Z1879 38),(R (R Z7188 u24 24) u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u113 Z2946 113),(R Z4174 u112 112)⟩,⟨⟨Z964,(R (R Z5785 u100 100) u112 112),Z964,Z964⟩,⟨(R (R Z2081 u100 100) u112 112),(R (R (R Z7508 u24 24) u88 88) u92 92),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3177,Z4440⟩,⟨⟨(R Z1282 u90 90),(R (R Z6368 u24 24) u88 88),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z7672 u92 92),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3417,Z4724⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5225 u90 90) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1516 32),(R Z7009 u70 70),(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R Z2694 u100 100),Z3860⟩,⟨⟨Z707,(R Z5402 u106 106),Z707,Z707⟩,⟨(R u38 Z1933 38),(R Z7231 u92 92),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3002,(R Z4240 u112 112)⟩,⟨⟨Z1025,(R Z6072 u70 70),Z1025,Z1025⟩,⟨Z2154,(R (R Z7525 u24 24) u88 88),Z2154,Z2154⟩,(R u63 Z3234 63),(R Z4500 u112 112)⟩,⟨⟨Z1301,(R Z6472 u92 92),Z1301,Z1301⟩,⟨(R u49 Z2509 49),(R Z7752 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3524,Z4796⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5256,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,(R u38 Z2767 38),Z3988⟩,⟨⟨(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R (R Z5544 u90 90) u100 100) u106 106),(R (R u79 (R Z757 u75 75) 79) u80 80),(R (R u79 (R Z757 u75 75) 79) u80 80)⟩,⟨Z2007,(R (R Z7310 u24 24) u88 88),Z2007,Z2007⟩,(R u127 Z3057 127),Z4294⟩,⟨⟨Z1085,(R (R Z6164 u74 74) u118 118),Z1085,Z1085⟩,⟨Z2319,(R (R Z7553 u24 24) u88 88),Z2319,Z2319⟩,(R u127 Z3259 127),Z4632⟩,⟨⟨(R Z1367 u31 31),Z6620,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u113 Z2538 113),Z7839,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3615,(R Z5059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5072,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1393 u75 75),Z6652,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u49 Z2547 49),Z3620⟩,⟨⟨Z353,(R Z5274 u100 100),Z353,Z353⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z2826 63),Z4002⟩,⟨⟨(R u15 Z767 15),(R Z5561 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2028,Z7321,Z2028,Z2028⟩,Z3086,Z4310⟩,⟨⟨Z1096,(R Z6188 u92 92),Z1096,Z1096⟩,⟨Z2341,(R (R Z7563 u24 24) u88 88),Z2341,Z2341⟩,(R u63 Z3265 63),Z4644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5113 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1465,(R (R (R Z6918 u24 24) u70 70) u88 88),Z1465,Z1465⟩,(R u49 Z2610 49),Z3733⟩,⟨⟨(R Z481 u12 12),(R Z5320 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1814 u100 100),(R (R Z7117 u74 74) u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2907 u88 88) u118 118),Z4126⟩,⟨⟨(R Z912 u90 90),(R Z5636 u106 106),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z2044 38),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u63 Z3140 63),(R (R Z4396 u90 90) u106 106)⟩,⟨⟨(R Z1177 u88 88),(R Z6288 u118 118),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2360,(R Z7645 u92 92),Z2360,Z2360⟩,Z3324,(R Z4696 u112 112)⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),(R Z5201 u106 106),(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u32 Z1501 32),(R (R Z6974 u70 70) u92 92),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2667,Z3794⟩,⟨⟨(R u79 Z658 79),Z5362,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1919 u102 102),(R (R Z7205 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2956 113),Z4188⟩,⟨⟨Z970,(R (R Z6032 u70 70) u74 74),Z970,Z970⟩,⟨(R Z2131 u106 106),(R (R Z7513 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3213,Z4460⟩,⟨⟨Z1290,(R (R Z6398 u24 24) u88 88),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7696,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3458,(R Z4764 u112 112)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R Z5231 u90 90) u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z7018 u70 70),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R Z2699 u100 100),Z3874⟩,⟨⟨(R u15 Z727 15),(R (R Z5424 u90 90) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1941 38),Z7251,(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R (R Z3016 u90 90) u106 106),(R Z4258 u90 90)⟩,⟨⟨Z1058,(R Z6100 u70 70),Z1058,Z1058⟩,⟨(R Z2212 u44 44),(R (R Z7532 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3248 127),Z4512⟩,⟨⟨Z1306,Z6544,Z1306,Z1306⟩,⟨(R u113 Z2527 113),Z7765,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3559,(R Z4824 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5076,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1399 32),(R Z6704 u118 118),(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u49 Z2551 49),Z3641⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z5288 u112 112),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2841 127),Z4018⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5567 u90 90) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2032 38),Z7387,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R Z3097 u44 44),(R Z4344 u106 106)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z6200,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2345,(R Z7567 u92 92),Z2345,Z2345⟩,(R u63 Z3269 63),(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5153 u100 100) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1479,(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),Z1479,Z1479⟩,(R u113 Z2624 113),Z3756⟩,⟨⟨(R Z485 u12 12),(R Z5332 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1821,(R Z7136 u74 74),Z1821,Z1821⟩,(R (R Z2911 u88 88) u118 118),Z4142⟩,⟨⟨Z917,(R (R Z5764 u100 100) u112 112),Z917,Z917⟩,⟨Z2048,(R (R Z7497 u24 24) u88 88),Z2048,Z2048⟩,(R u127 Z3154 127),(R Z4412 u90 90)⟩,⟨⟨Z1235,(R (R Z6350 u24 24) u88 88),Z1235,Z1235⟩,⟨Z2364,(R (R Z7650 u92 92) u118 118),Z2364,Z2364⟩,Z3335,Z4708⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z5205,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1506,(R Z6993 u70 70),Z1506,Z1506⟩,Z2678,Z3829⟩,⟨⟨Z671,(R Z5380 u100 100),Z671,Z671⟩,⟨(R u38 Z1925 38),(R (R (R Z7213 u24 24) u88 88) u118 118),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z2977,(R Z4200 u90 90)⟩,⟨⟨Z985,(R Z6044 u70 70),Z985,Z985⟩,⟨Z2141,(R (R Z7518 u24 24) u88 88),Z2141,Z2141⟩,Z3222,(R Z4476 u100 100)⟩,⟨⟨Z1294,Z6416,Z1294,Z1294⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7741,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3489,(R Z4780 u112 112)⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5235,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z7034 u70 70) u118 118),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u113 Z2738 113),Z3882⟩,⟨⟨(R u15 Z735 15),(R (R Z5511 u90 90) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1945 38),(R Z7276 u118 118),(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u63 Z3025 63),Z4268⟩,⟨⟨Z1074,(R Z6120 u74 74),Z1074,Z1074⟩,⟨(R u108 Z2223 108),(R (R Z7543 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3252 127),(R Z4572 u100 100)⟩,⟨⟨Z1314,(R Z6564 u118 118),Z1314,Z1314⟩,⟨(R u113 Z2531 113),(R Z7806 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3575,(R Z4865 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5082,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z1407 32),(R (R Z6891 u70 70) u74 74),(R u32 Z1407 32),(R u32 Z1407 32)⟩,(R u113 Z2575 113),Z3680⟩,⟨⟨(R u1 Z414 1),(R Z5295 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z7091 u24 24) u74 74) u88 88),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R u127 Z2850 127),Z4028⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5571 u90 90) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2036,(R (R Z7404 u24 24) u88 88),Z2036,Z2036⟩,Z3108,Z4360⟩,⟨⟨Z1142,(R Z6228 u118 118),Z1142,Z1142⟩,⟨(R u38 Z2350 38),(R Z7632 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 (R u32 Z3273 32) 63),(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5177 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1490,(R (R (R Z6951 u24 24) u70 70) u88 88),Z1490,Z1490⟩,(R u113 Z2635 113),Z3761⟩,⟨⟨(R u15 Z622 15),(R Z5337 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,(R Z7169 u74 74),Z1871,Z1871⟩,(R u49 Z2932 49),(R Z4164 u106 106)⟩,⟨⟨Z950,(R (R Z5772 u100 100) u106 106),Z950,Z950⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z7502 u24 24) u88 88) u92 92),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R u127 Z3165 127),(R Z4420 u90 90)⟩,⟨⟨Z1273,(R (R Z6362 u24 24) u88 88),Z1273,Z1273⟩,⟨(R u38 Z2368 38),(R (R Z7665 u92 92) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3397,(R Z4716 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5215 u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1513 32),(R Z6998 u70 70),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2686,Z3848⟩,⟨⟨Z691,(R (R Z5399 u106 106) u112 112),Z691,Z691⟩,⟨(R u38 Z1930 38),Z7217,(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z2989,(R Z4226 u106 106)⟩,⟨⟨(R u68 Z1012 68),(R (R Z6054 u70 70) u92 92),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2145,(R (R Z7522 u24 24) u88 88),Z2145,Z2145⟩,(R Z3228 u118 118),(R Z4488 u106 106)⟩,⟨⟨Z1298,(R Z6456 u92 92),Z1298,Z1298⟩,⟨(R Z2477 u44 44),Z7747,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3505,(R Z4789 u100 100)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z5245,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z7046 u74 74),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,(R u113 Z2745 113),Z3980⟩,⟨⟨(R u79 Z750 79),(R Z5530 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2001,(R (R Z7307 u24 24) u88 88),Z2001,Z2001⟩,(R u127 Z3050 127),(R Z4286 u106 106)⟩,⟨⟨Z1082,(R Z6136 u74 74),Z1082,Z1082⟩,⟨Z2295,(R (R Z7549 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3256 127),(R Z4588 u100 100)⟩,⟨⟨Z1356,(R Z6594 u118 118),Z1356,Z1356⟩,⟨(R u113 Z2535 113),Z7822,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3591,(R (R Z4885 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5086,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1452,(R Z6907 u70 70),Z1452,Z1452⟩,Z2594,Z3686⟩,⟨⟨(R u65 Z452 65),(R Z5309 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1770,(R Z7097 u74 74),Z1770,Z1770⟩,(R Z2883 u24 24),(R Z4036 u112 112)⟩,⟨⟨Z888,(R Z5584 u90 90),Z888,Z888⟩,⟨Z2040,(R (R Z7410 u24 24) u88 88),Z2040,Z2040⟩,(R Z3119 u92 92),(R Z4374 u90 90)⟩,⟨⟨Z1167,(R Z6248 u92 92),Z1167,Z1167⟩,⟨Z2355,(R Z7640 u92 92),Z2355,Z2355⟩,(R u127 Z3295 127),(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5195,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1496,(R (R (R (R Z6957 u24 24) u70 70) u88 88) u118 118),Z1496,Z1496⟩,Z2657,Z3765⟩,⟨⟨(R u79 Z647 79),(R Z5345 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1897,Z7195,Z1897,Z1897⟩,(R u113 Z2947 113),(R Z4176 u112 112)⟩,⟨⟨Z965,(R Z5832 u112 112),Z965,Z965⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z7509 u24 24) u88 88) u92 92),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,Z3200,Z4452⟩,⟨⟨(R Z1283 u90 90),(R (R Z6380 u24 24) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7677 u92 92),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3418,Z4732⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5227 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1534,(R Z7010 u70 70),Z1534,Z1534⟩,Z2695,Z3861⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u80 80),(R Z5412 u112 112),(R (R (R Z718 u70 70) u74 74) u80 80),(R (R (R Z718 u70 70) u74 74) u80 80)⟩,⟨(R u38 Z1934 38),(R Z7237 u92 92),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R Z3012 u106 106),Z4242⟩,⟨⟨Z1048,(R Z6080 u70 70),Z1048,Z1048⟩,⟨Z2155,(R (R Z7527 u24 24) u88 88),Z2155,Z2155⟩,(R u63 Z3237 63),Z4502⟩,⟨⟨Z1302,(R (R Z6486 u92 92) u118 118),Z1302,Z1302⟩,⟨(R u49 Z2515 49),(R Z7757 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3536,(R (R Z4816 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5269 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R Z7058 u74 74),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,(R u38 Z2769 38),(R Z3994 u90 90)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5547 u90 90) u100 100) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2016,(R (R Z7313 u24 24) u88 88),Z2016,Z2016⟩,(R u127 Z3061 127),(R Z4298 u112 112)⟩,⟨⟨Z1086,(R Z6168 u74 74),Z1086,Z1086⟩,⟨Z2326,(R (R Z7554 u24 24) u88 88),Z2326,Z2326⟩,(R u127 Z3260 127),(R Z4634 u112 112)⟩,⟨⟨Z1382,(R Z6622 u118 118),Z1382,Z1382⟩,⟨(R u113 Z2540 113),(R Z7851 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3616,Z5060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5073,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z1395 32),(R Z6668 u118 118),(R u32 Z1395 32),(R u32 Z1395 32)⟩,(R u49 Z2548 49),Z3632⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z5275 u100 100),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2834 127),Z4004⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5562 u90 90) u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2029,(R Z7332 u92 92),Z2029,Z2029⟩,(R Z3094 u44 44),Z4320⟩,⟨⟨(R (R Z1123 u70 70) u88 88),Z6192,(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2342,(R (R (R Z7564 u24 24) u88 88) u118 118),Z2342,Z2342⟩,(R u63 Z3266 63),Z4648⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5114 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1470 u31 31),(R (R (R Z6932 u24 24) u70 70) u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2621 113),Z3735⟩,⟨⟨(R Z482 u12 12),(R Z5327 u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1815 u100 100),(R Z7127 u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2908 u88 88) u118 118),(R Z4134 u90 90)⟩,⟨⟨Z913,(R Z5648 u112 112),Z913,Z913⟩,⟨(R u38 Z2045 38),(R (R Z7490 u24 24) u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u127 Z3151 127),(R Z4400 u90 90)⟩,⟨⟨(R Z1179 u88 88),Z6292,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2361,(R Z7646 u92 92),Z2361,Z2361⟩,Z3325,Z4700⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z5202,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨(R u32 Z1502 32),(R (R Z6975 u70 70) u92 92),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2669,Z3823⟩,⟨⟨(R u79 Z659 79),(R Z5374 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1920 u102 102),(R (R Z7208 u24 24) u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2958 113),Z4190⟩,⟨⟨Z972,(R Z6034 u70 70),Z972,Z972⟩,⟨(R Z2133 u106 106),(R (R Z7514 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3215,Z4462⟩,⟨⟨Z1291,(R (R Z6400 u24 24) u88 88),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7717,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3460,Z4768⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5232 u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7020 u70 70) u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,Z2700,Z3875⟩,⟨⟨(R u15 Z728 15),(R Z5429 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1942 38),(R Z7255 u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R (R Z3017 u90 90) u106 106),(R Z4260 u90 90)⟩,⟨⟨Z1070,(R Z6104 u74 74),Z1070,Z1070⟩,⟨(R Z2214 u44 44),(R (R Z7536 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3249 127),(R Z4558 u100 100)⟩,⟨⟨Z1307,Z6548,Z1307,Z1307⟩,⟨(R u113 Z2528 113),(R Z7766 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3560,(R Z4860 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5078 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1401 32),(R Z6710 u118 118),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R u113 Z2569 113),Z3654⟩,⟨⟨(R u68 Z386 68),Z5289,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1712,(R (R (R Z7087 u24 24) u74 74) u88 88),Z1712,Z1712⟩,(R u127 Z2846 127),Z4020⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2033 38),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u38 Z2033 38),(R u38 Z2033 38)⟩,Z3099,Z4348⟩,⟨⟨(R (R (R Z1128 u70 70) u88 88) u118 118),Z6220,(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2347,(R Z7577 u92 92),Z2347,Z2347⟩,(R u63 Z3270 63),(R (R Z4658 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5156 u100 100),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1480,(R (R (R Z6948 u24 24) u70 70) u88 88),Z1480,Z1480⟩,(R u113 Z2632 113),Z3758⟩,⟨⟨(R u15 Z531 15),(R (R Z5333 u90 90) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1824,(R Z7157 u74 74),Z1824,Z1824⟩,Z2912,Z4144⟩,⟨⟨Z922,(R Z5765 u100 100),Z922,Z922⟩,⟨Z2049,(R (R Z7498 u24 24) u88 88),Z2049,Z2049⟩,(R u127 Z3162 127),(R Z4414 u90 90)⟩,⟨⟨Z1236,(R (R (R Z6354 u24 24) u88 88) u92 92),Z1236,Z1236⟩,⟨(R u38 Z2365 38),(R Z7651 u92 92),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3341,(R Z4710 u112 112)⟩⟩,⟨⟨⟨Z194,Z5206,Z194,Z194⟩,⟨Z1507,(R Z6994 u70 70),Z1507,Z1507⟩,Z2680,Z3830⟩,⟨⟨Z688,(R Z5381 u100 100),Z688,Z688⟩,⟨(R u38 Z1927 38),(R (R Z7214 u24 24) u88 88),(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z2978,Z4202⟩,⟨⟨(R u68 Z999 68),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2142,(R (R Z7519 u24 24) u88 88),Z2142,Z2142⟩,(R Z3224 u118 118),Z4482⟩,⟨⟨Z1295,Z6424,Z1295,Z1295⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7742,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3493,Z4781⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5237 u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7036 u70 70) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2739 113),Z3884⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5514 u90 90) u106 106),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1946 38),Z7277,(R u38 Z1946 38),(R u38 Z1946 38)⟩,(R u63 Z3037 63),(R Z4274 u100 100)⟩,⟨⟨Z1075,(R (R Z6124 u74 74) u92 92),Z1075,Z1075⟩,⟨(R Z2241 u75 75),(R (R (R Z7544 u24 24) u88 88) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u127 Z3253 127),(R (R Z4576 u100 100) u112 112)⟩,⟨⟨Z1341,Z6568,Z1341,Z1341⟩,⟨(R u113 Z2532 113),Z7807,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3582,(R Z4866 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5083,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u32 Z1412 32),(R (R Z6895 u70 70) u74 74),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R u113 Z2576 113),Z3682⟩,⟨⟨(R u1 Z415 1),(R Z5296 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z7092 u24 24) u74 74) u88 88),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u127 Z2852 127),Z4030⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5579 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2037,(R (R Z7407 u24 24) u88 88),Z2037,Z2037⟩,(R u108 Z3109 108),Z4364⟩,⟨⟨(R (R Z1150 u24 24) u31 31),Z6232,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2351,(R Z7633 u92 92),Z2351,Z2351⟩,(R u63 (R u32 Z3274 32) 63),(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5183 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1492,(R (R (R Z6952 u24 24) u70 70) u88 88),Z1492,Z1492⟩,(R u113 Z2636 113),Z3762⟩,⟨⟨(R u15 Z634 15),(R Z5338 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1873 38),(R (R Z7174 u24 24) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u113 Z2940 113),Z4168⟩,⟨⟨Z952,(R (R Z5783 u100 100) u112 112),Z952,Z952⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z7503 u24 24) u88 88) u92 92),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R u127 Z3166 127),Z4424⟩,⟨⟨Z1274,(R (R Z6364 u24 24) u88 88),Z1274,Z1274⟩,⟨Z2384,(R Z7670 u92 92),Z2384,Z2384⟩,Z3399,(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5222 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1514 32),(R (R Z6999 u70 70) u118 118),(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2688,Z3849⟩,⟨⟨Z694,(R Z5400 u106 106),Z694,Z694⟩,⟨(R u38 Z1931 38),Z7226,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2991,Z4232⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z6064 u70 70),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2146,(R (R Z7523 u24 24) u88 88),Z2146,Z2146⟩,(R Z3229 u118 118),Z4496⟩,⟨⟨Z1299,(R Z6458 u92 92),Z1299,Z1299⟩,⟨Z2478,Z7748,Z2478,Z2478⟩,Z3506,(R Z4792 u106 106)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5251 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z7047 u74 74),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,(R Z2750 u118 118),Z3982⟩,⟨⟨(R u79 Z754 79),(R Z5531 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2002,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2002,Z2002⟩,(R u127 Z3051 127),(R Z4288 u106 106)⟩,⟨⟨Z1083,(R Z6140 u74 74),Z1083,Z1083⟩,⟨Z2312,(R (R (R Z7550 u24 24) u88 88) u118 118),Z2312,Z2312⟩,(R u127 Z3257 127),(R Z4624 u106 106)⟩,⟨⟨(R Z1364 u31 31),(R Z6596 u118 118),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2536 113),(R Z7828 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3613,(R Z4898 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5087,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1455,(R Z6909 u70 70),Z1455,Z1455⟩,(R u49 Z2595 49),Z3710⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5312,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1809,(R (R Z7108 u74 74) u92 92),Z1809,Z1809⟩,(R Z2884 u24 24),Z4038⟩,⟨⟨Z889,(R Z5586 u90 90),Z889,Z889⟩,⟨(R u38 Z2041 38),Z7412,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z3124,(R Z4376 u90 90)⟩,⟨⟨Z1168,Z6256,Z1168,Z1168⟩,⟨(R u38 Z2357 38),(R Z7642 u92 92),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3317,Z4684⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5196,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1497,(R (R (R Z6958 u24 24) u70 70) u88 88),Z1497,Z1497⟩,Z2664,Z3771⟩,⟨⟨(R u79 Z648 79),Z5350,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1911,(R (R Z7202 u24 24) u88 88),Z1911,Z1911⟩,(R u113 Z2952 113),Z4180⟩,⟨⟨Z966,(R (R Z5843 u106 106) u112 112),Z966,Z966⟩,⟨Z2084,(R (R (R (R Z7510 u24 24) u88 88) u92 92) u118 118),Z2084,Z2084⟩,Z3201,(R Z4454 u112 112)⟩,⟨⟨(R Z1285 u90 90),(R (R Z6388 u24 24) u88 88),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7689,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3420,Z4751⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5228 u90 90) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1535,(R Z7012 u70 70),Z1535,Z1535⟩,(R Z2696 u100 100),Z3864⟩,⟨⟨(R (R (R Z719 u70 70) u74 74) u80 80),(R Z5414 u112 112),(R (R (R Z719 u70 70) u74 74) u80 80),(R (R (R Z719 u70 70) u74 74) u80 80)⟩,⟨(R u38 Z1936 38),Z7241,(R u38 Z1936 38),(R u38 Z1936 38)⟩,(R Z3013 u90 90),Z4250⟩,⟨⟨Z1051,(R Z6090 u70 70),Z1051,Z1051⟩,⟨Z2156,(R (R Z7528 u24 24) u88 88),Z2156,Z2156⟩,(R u63 Z3238 63),Z4504⟩,⟨⟨Z1303,(R Z6492 u92 92),Z1303,Z1303⟩,⟨(R u49 Z2524 49),Z7758,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3538,(R (R Z4819 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z5270 u100 100) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7062 u74 74),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2806,(R Z3996 u90 90)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5548 u90 90) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2024,(R (R Z7317 u24 24) u88 88),Z2024,Z2024⟩,(R u127 Z3062 127),Z4302⟩,⟨⟨Z1093,Z6172,Z1093,Z1093⟩,⟨Z2327,(R (R Z7556 u24 24) u88 88),Z2327,Z2327⟩,(R u127 Z3261 127),(R Z4636 u112 112)⟩,⟨⟨(R (R Z1388 u75 75) u92 92),(R Z6624 u118 118),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,(R u49 Z2543 49),Z3617,(R Z5063 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5074 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1396,Z6672,Z1396,Z1396⟩,(R u49 Z2549 49),Z3637⟩,⟨⟨(R Z377 u24 24),(R Z5276 u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2837 127),(R Z4010 u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5563 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2030,Z7356,Z2030,Z2030⟩,(R Z3095 u44 44),(R Z4332 u100 100)⟩,⟨⟨(R (R Z1124 u88 88) u118 118),Z6194,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2343,(R (R Z7565 u24 24) u88 88),Z2343,Z2343⟩,(R u63 Z3267 63),(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5125,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1471 u31 31),(R Z6936 u70 70),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2622 113),Z3738⟩,⟨⟨(R Z483 u12 12),(R Z5328 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1817,(R Z7131 u74 74),Z1817,Z1817⟩,(R (R Z2909 u88 88) u118 118),(R Z4136 u90 90)⟩,⟨⟨(R Z914 u90 90),Z5650,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u38 Z2046 38),(R (R Z7491 u24 24) u88 88),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u127 Z3152 127),(R Z4404 u90 90)⟩,⟨⟨(R Z1180 u88 88),Z6312,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2362 38),(R Z7648 u92 92),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3326,Z4704⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z5203,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u32 Z1503 32),(R (R (R Z6980 u70 70) u92 92) u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,Z2670,Z3826⟩,⟨⟨(R u79 Z660 79),(R (R Z5378 u100 100) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1922 u102 102),(R (R Z7211 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2965,Z4192⟩,⟨⟨Z974,(R Z6036 u70 70),Z974,Z974⟩,⟨(R Z2134 u106 106),(R (R Z7515 u24 24) u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3216,Z4466⟩,⟨⟨Z1292,Z6408,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7722,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3465,(R Z4774 u100 100)⟩⟩,⟨⟨⟨Z300,(R Z5233 u90 90),Z300,Z300⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7026 u70 70),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u49 Z2707 49),Z3880⟩,⟨⟨(R u15 Z731 15),(R (R Z5469 u100 100) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1943 38),Z7256,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3018,Z4262⟩,⟨⟨Z1071,(R Z6108 u74 74),Z1071,Z1071⟩,⟨(R u108 Z2217 108),(R (R Z7539 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3250 127),(R Z4560 u100 100)⟩,⟨⟨Z1308,Z6558,Z1308,Z1308⟩,⟨(R u113 Z2529 113),(R Z7768 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3566,(R (R Z4861 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5080,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1403,(R Z6712 u118 118),Z1403,Z1403⟩,(R u113 Z2570 113),Z3668⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z5292 u106 106),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u38 Z1723 38),(R (R (R Z7088 u24 24) u74 74) u88 88),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u127 Z2847 127),(R Z4022 u106 106)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5569 u90 90) u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z2034 38),(R (R Z7400 u24 24) u88 88),(R u38 Z2034 38),(R u38 Z2034 38)⟩,(R u108 Z3100 108),Z4352⟩,⟨⟨Z1129,Z6222,Z1129,Z1129⟩,⟨Z2348,Z7587,Z2348,Z2348⟩,(R u63 (R u32 Z3271 32) 63),(R (R Z4660 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5173 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1481,(R (R (R Z6949 u24 24) u70 70) u88 88),Z1481,Z1481⟩,(R u113 Z2633 113),Z3759⟩,⟨⟨Z618,(R Z5335 u90 90),Z618,Z618⟩,⟨Z1830,(R Z7159 u74 74),Z1830,Z1830⟩,(R u49 Z2920 49),(R Z4152 u100 100)⟩,⟨⟨Z941,(R (R (R Z5770 u100 100) u106 106) u112 112),Z941,Z941⟩,⟨Z2050,(R (R Z7500 u24 24) u88 88),Z2050,Z2050⟩,(R u127 Z3163 127),(R Z4416 u90 90)⟩,⟨⟨Z1259,(R (R (R Z6356 u24 24) u88 88) u92 92),Z1259,Z1259⟩,⟨(R u38 Z2366 38),(R Z7653 u92 92),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3392,(R Z4712 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5207,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1511 32),(R Z6995 u70 70),(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2682,Z3831⟩,⟨⟨Z689,(R Z5393 u112 112),Z689,Z689⟩,⟨(R u38 Z1928 38),(R Z7215 u92 92),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z2981,Z4206⟩,⟨⟨Z1000,(R (R (R Z6048 u24 24) u70 70) u88 88),Z1000,Z1000⟩,⟨Z2143,(R (R (R Z7520 u24 24) u88 88) u118 118),Z2143,Z2143⟩,(R Z3225 u118 118),Z4484⟩,⟨⟨Z1296,Z6448,Z1296,Z1296⟩,⟨(R Z2475 u44 44),Z7744,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3495,Z4782⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z5240 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2743 113),Z3885⟩,⟨⟨(R u79 Z748 79),(R Z5519 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1950 38),Z7282,(R u38 Z1950 38),(R u38 Z1950 38)⟩,(R u127 Z3045 127),(R Z4276 u100 100)⟩,⟨⟨Z1076,(R Z6128 u74 74),Z1076,Z1076⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z7546 u24 24) u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u127 Z3254 127),(R Z4580 u100 100)⟩,⟨⟨Z1343,Z6576,Z1343,Z1343⟩,⟨(R u113 Z2533 113),(R Z7815 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3587,(R Z4867 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5084 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1418 u12 12),(R (R Z6900 u70 70) u74 74),(R Z1418 u12 12),(R Z1418 u12 12)⟩,(R u113 Z2577 113),Z3683⟩,⟨⟨(R u65 Z449 65),(R Z5307 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R (R Z7093 u24 24) u74 74) u88 88) u118 118),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2855,Z4032⟩,⟨⟨Z864,(R (R Z5581 u90 90) u112 112),Z864,Z864⟩,⟨Z2038,(R (R Z7408 u24 24) u88 88),Z2038,Z2038⟩,(R u108 Z3111 108),Z4368⟩,⟨⟨(R (R Z1153 u24 24) u31 31),(R (R Z6238 u24 24) u88 88),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2352,(R Z7634 u92 92),Z2352,Z2352⟩,(R u127 Z3291 127),(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5193,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1494,(R (R (R Z6955 u24 24) u70 70) u88 88),Z1494,Z1494⟩,Z2645,Z3763⟩,⟨⟨(R u79 Z645 79),(R Z5339 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1874 38),Z7177,(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u113 Z2943 113),Z4170⟩,⟨⟨Z961,(R (R Z5784 u100 100) u112 112),Z961,Z961⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R (R Z7505 u24 24) u88 88) u92 92),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3175,(R Z4430 u100 100)⟩,⟨⟨Z1277,(R (R Z6366 u24 24) u88 88),Z1277,Z1277⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z7671 u92 92) u118 118),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3412,(R Z4720 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5223 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1515 32),(R Z7000 u70 70),(R u32 Z1515 32),(R u32 Z1515 32)⟩,Z2691,Z3858⟩,⟨⟨Z695,(R Z5401 u106 106),Z695,Z695⟩,⟨(R u38 Z1932 38),(R Z7227 u92 92),(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z2992,(R Z4238 u112 112)⟩,⟨⟨Z1023,(R Z6068 u70 70),Z1023,Z1023⟩,⟨Z2153,(R (R Z7524 u24 24) u88 88),Z2153,Z2153⟩,(R u63 Z3233 63),(R Z4498 u112 112)⟩,⟨⟨Z1300,(R Z6460 u92 92),Z1300,Z1300⟩,⟨(R Z2479 u44 44),Z7750,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3517,(R Z4795 u112 112)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5254 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z7052 u74 74),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u38 Z2756 38),Z3986⟩,⟨⟨(R u79 Z755 79),(R (R Z5543 u90 90) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2004,(R (R Z7309 u24 24) u88 88),Z2004,Z2004⟩,(R u127 Z3056 127),Z4290⟩,⟨⟨Z1084,(R Z6148 u74 74),Z1084,Z1084⟩,⟨Z2318,(R (R Z7551 u24 24) u88 88),Z2318,Z2318⟩,(R u127 Z3258 127),Z4628⟩,⟨⟨(R Z1366 u31 31),Z6600,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2537 113),(R Z7838 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3614,Z5057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5105 u90 90) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1456,(R Z6910 u70 70),Z1456,Z1456⟩,(R u49 Z2597 49),Z3718⟩,⟨⟨Z478,(R Z5313 u90 90),Z478,Z478⟩,⟨(R Z1812 u100 100),(R (R Z7111 u74 74) u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2891,Z4044⟩,⟨⟨Z903,(R (R Z5613 u100 100) u112 112),Z903,Z903⟩,⟨(R u38 Z2042 38),(R Z7423 u92 92),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u63 Z3127 63),(R (R Z4384 u90 90) u100 100)⟩,⟨⟨Z1171,Z6260,Z1171,Z1171⟩,⟨Z2358,(R Z7643 u92 92),Z2358,Z2358⟩,Z3320,Z4692⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5198 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1499,(R Z6970 u70 70),Z1499,Z1499⟩,Z2665,Z3773⟩,⟨⟨(R u79 Z656 79),(R Z5353 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1912,(R (R (R Z7203 u24 24) u88 88) u92 92),Z1912,Z1912⟩,(R u113 Z2953 113),Z4184⟩,⟨⟨Z967,(R Z5850 u106 106),Z967,Z967⟩,⟨Z2125,(R (R (R Z7511 u24 24) u88 88) u92 92),Z2125,Z2125⟩,Z3209,(R Z4456 u112 112)⟩,⟨⟨(R Z1286 u90 90),(R (R Z6390 u24 24) u88 88),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z7691,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3452,Z4752⟩⟩,⟨⟨⟨Z261,(R Z5229 u90 90),Z261,Z261⟩,⟨Z1536,(R (R Z7014 u70 70) u118 118),Z1536,Z1536⟩,(R Z2697 u100 100),Z3866⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z5415,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u38 Z1937 38),Z7247,(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R (R Z3014 u90 90) u106 106),Z4252⟩,⟨⟨Z1052,(R Z6092 u70 70),Z1052,Z1052⟩,⟨(R Z2157 u44 44),(R (R (R Z7529 u24 24) u88 88) u118 118),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u63 Z3241 63),Z4508⟩,⟨⟨Z1304,Z6536,Z1304,Z1304⟩,⟨(R u113 Z2525 113),Z7763,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3542,(R (R Z4822 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5271 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7067 u74 74),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u63 Z2814 63),Z3998⟩,⟨⟨(R u15 Z762 15),(R (R Z5549 u90 90) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2025,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2025,Z2025⟩,(R u127 Z3063 127),Z4306⟩,⟨⟨Z1094,(R (R Z6178 u24 24) u88 88),Z1094,Z1094⟩,⟨Z2329,(R (R Z7561 u24 24) u88 88),Z2329,Z2329⟩,(R u127 Z3263 127),Z4638⟩,⟨⟨(R (R Z1390 u75 75) u92 92),Z6628,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,(R u49 Z2544 49),Z3618,(R Z5066 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17593 ok17593)
