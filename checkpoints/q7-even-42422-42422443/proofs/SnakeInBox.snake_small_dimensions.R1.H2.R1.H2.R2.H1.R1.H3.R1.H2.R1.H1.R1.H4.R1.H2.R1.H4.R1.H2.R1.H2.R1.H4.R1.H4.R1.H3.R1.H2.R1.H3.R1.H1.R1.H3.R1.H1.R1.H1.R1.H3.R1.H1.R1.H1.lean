import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s32828 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260781) (lf 990907372917112912) (lf 90117)) (node (lf 6509830161) (lf 8855247889082935050268) (lf 6509830161) (lf 6509830161)) (node (lf 110514207752328) (lf 1080987063925211232) (lf 110514207752328) (lf 110514207752328)) (node (lf 7852679251) (lf 9003001981259928535060) (lf 7852679251) (lf 7852679251))) (node (node (lf 110510650499207) (lf 1008895937198424092) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419407) (lf 123156980039726) (lf 11745419407) (lf 11745419407)) (node (lf 51132995510293) (lf 13154115652) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366109) (lf 655396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9731956873) (lf 1080987068958376032) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669491) (lf 1135009369000771642) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218653) (lf 882780298319200264) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293443) (lf 9002839868166017318962) (lf 3293443) (lf 3293443))) (node (node (lf 10537361555) (lf 819754091852234776) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 8265069196502723313736) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 1098997065730392076) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 120952453726268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3408249) (lf 9003002015344788996178) (lf 1335435)) (node (lf 1368103) (lf 1008892084880932892) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 860268902083624972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 11408850980) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403029131) (lf 102265520652346) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319406406334308386) (lf 98961684168756) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804116164807) (lf 1769663) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975724) (lf 7231889380094826070054) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12013723795) (lf 702640712344371216) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 8043744288718243676218) (lf 35737953558553) (lf 35737953558553)) (node (lf 12987084341976450695248) (lf 118756383260680) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3293461) (lf 1062950674377441336) (lf 3293461) (lf 3293461))) (node (node (lf 51131384569869) (lf 12482723864) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 13825114190) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 972868788909555732) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 972888583340376132) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 162731479318564) (lf 10469965852) (lf 162731479318564) (lf 162731479318564)) (node (lf 62127843434569) (lf 1564708) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 990893079265738788) (lf 2023543) (lf 2023543))) (node (node (lf 86321394720907) (lf 109964249694280) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579221) (lf 927840484922605620) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 8117197971152999383048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 7748542329347709157414) (lf 2105591) (lf 2105591))) (node (node (lf 99516339626131) (lf 79172890787856) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416630964) (lf 14630469696) (lf 12416630964) (lf 12416630964)) (node (lf 942183) (lf 828739301008506892) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 945857082321141816) (lf 3522847) (lf 3522847))) (node (node (lf 990878240020267148) (lf 981894675969933336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 14362280022) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 101165002326036) (lf 16980484325) (lf 16980484325)) (node (lf 3227987) (lf 1098997069488488516) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13355835527) (lf 131952334995480) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 1134992876326813724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 11946156082) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2056315) (lf 107757508788260) (lf 2056315) (lf 2056315))) (node (node (lf 9731956871) (lf 16107462768) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299797) (lf 900819985864589366) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555817045) (lf 9127100424) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067521) (lf 7453367404769078444074) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642887) (lf 963849493148254224) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 1008926169741606976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990819) (lf 9395732492) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 9003002001051137835064) (lf 3309867) (lf 3309867))) (node (node (lf 1269911) (lf 138546787287064) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 981897976518230094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 108861583835156) (lf 16040911023) (lf 16040911023)) (node (lf 3440987) (lf 945866977925791818) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 1769552) (lf 155659)) (node (lf 15100813457) (lf 7379535384781250838556) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 105012756471820) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 91263491948580) (lf 16846332147) (lf 16846332147))) (node (node (lf 900799099506311300) (lf 13087653934) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384938639) (lf 6863008549512073887796) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200348022960848916) (lf 13289119814) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 114852675792889672658419804) (lf 990907372917112868) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805715081) (lf 702640708586242064) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 9298059835337991585850) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944732) (lf 7453367386077380771848) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178765) (lf 972885283597484082) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 98961684070424) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 981894675970031688) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 801722100888141844) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 990907372917112892) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3506553) (lf 15839461484) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 109961632350236) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 9396019212) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 97861903990820) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624270987) (lf 524323) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 1135006070465888308) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571222) (lf 1098999268176199772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609204256988) (lf 7231952430489609371686) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14161436819) (lf 810727102059282448) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 9298239979323086733370) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450596896) (lf 115457848393736) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3424537) (lf 882806687403638840) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 1135009369000722456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 131955220676686) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 6789203541226405904404) (lf 16846250155) (lf 16846250155)) (node (lf 3162443) (lf 945863679390908484) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (node (lf 32438747488267) (lf 8855364982673246896156) (lf 32438747488267) (lf 32438747488267)) (node (lf 62127843434513) (lf 860288695306485802) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 107756703416356) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940485) (lf 13825761358) (lf 9731940485) (lf 9731940485)) (node (lf 64325524299827) (lf 1080962874132299828) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 7231790284410349322248) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 9002956955159259398182) (lf 2056439) (lf 2056439))) (node (node (lf 98966516703378) (lf 8043681215233716191248) (lf 98966516703378) (lf 98966516703378)) (node (lf 1531963) (lf 16912449600) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 9395535884) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 1062950674377605176) (lf 3260709) (lf 3260709))) (node (node (lf 778273) (lf 688152) (lf 778273) (lf 778273)) (node (lf 98531217821732469624815622) (lf 14630715482) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 118757188403220) (lf 7584211047) (lf 7584211047)) (node (lf 3375445) (lf 134153572876356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7305658333200028598407) (lf 837759151358033948) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1941645) (lf 8264952088618760306734) (lf 1941645) (lf 1941645)) (node (lf 1089990970954113218) (lf 105015709139000) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 13153894436) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706443) (lf 16912769148) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 109963377180726) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398294557) (lf 7231889363602151653384) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969249) (lf 7748542331546732412970) (lf 8657969249) (lf 8657969249))) (node (node (lf 18143619751945) (lf 1134986279257047056) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026781) (lf 131949449314368) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 972885281047347212) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 891820483057057852) (lf 3162419) (lf 3162419))) (node (node (lf 1237135) (lf 123153356161048) (lf 1237135) (lf 1237135)) (node (lf 44535120453701) (lf 9298239990318203011150) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856946257) (lf 118757188567060) (lf 62129856946257) (lf 62129856946257)) (node (lf 3318163) (lf 1098989367538090058) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1062970465587003472) (lf 1204357)) (node (lf 319523) (lf 8264979100320919928860) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 860268901815189512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 11140382756) (lf 16577880243) (lf 16577880243))) (node (node (lf 1138699) (lf 13087703092) (lf 1138699) (lf 1138699)) (node (lf 1974417) (lf 7379535397975390371892) (lf 1974417) (lf 1974417)) (node (lf 12617996332616565440534) (lf 1098989372571549770) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139105067245805) (lf 1769508) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3422724115) (lf 79170474541072) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 119859250413626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 107761266884616) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 134152364916786) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 1135006070465789976) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 1135017065582329928) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 81369229459476) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 129756868476988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 134156257230956) (lf 2483101701)) (node (lf 1035927981531652258) (lf 8855337961075482624028) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405532717199) (lf 860288693830090772) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664576181) (lf 1098976173398310948) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7453250302387237781643) (lf 117658683621440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6863008549520194945170) (lf 113261777895476) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123159866687688) (lf 16375513183) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056863) (lf 882796790993616934) (lf 1056863) (lf 1056863))) (node (node (lf 29139004497941) (lf 8264952072126085890064) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 109956800512064) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564942040) (lf 1062968268442927112) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391773) (lf 107764488110136) (lf 3391773) (lf 3391773))) (node (node (lf 88521223348365) (lf 5637668888) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 14630469716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639371844329750628) (lf 97866467393556) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457359) (lf 1098986069003206724) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617319431) (lf 107212852920344) (lf 2617319431) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 1134992876326518812) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62128917192721) (lf 990896932791222314) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 115454224334884) (lf 16577781975) (lf 16577781975))) (node (node (lf 1171471) (lf 1597524) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 8265123228703135580212) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410684874907) (lf 81372987424776) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 129753513033766) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 9664364560) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 113257751363648) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 91268860657676) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 115461069619256) (lf 3211559) (lf 3211559))) (node (node (lf 778267) (lf 16107044888) (lf 778267) (lf 778267)) (node (lf 113812943986823) (lf 138553498501216) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449731119) (lf 882786896194338836) (lf 7449731119) (lf 7449731119)) (node (lf 3539285) (lf 1098987168514834502) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1677795335) (lf 10940022812) (lf 1677795335) (lf 1677795335)) (node (lf 61026049810471) (lf 837765193840148526) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 1062954527768805432) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 118760543928356) (lf 16846315739) (lf 16846315739))) (node (node (lf 7600842263877932630150) (lf 119859854393428) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098979476296319124) (lf 12214796342) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057693) (lf 801715505831755784) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050849) (lf 115460130095146) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330428896601853558792) (lf 900805692213133336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 13422461000) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 9002902897670079692812) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 118760409694268) (lf 3359031) (lf 3359031))) (node (node (lf 2214830105) (lf 783712102706954268) (lf 2214830105) (lf 2214830105)) (node (lf 1477224663142154248) (lf 119854821228628) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1657386792662171728) (lf 1098959680724140052) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3473761) (lf 990910678834053194) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 990910679370924114) (lf 1204359)) (node (lf 1400995) (lf 900805692213428252) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 945860934235734024) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224480056519836713138) (lf 909820588183601188) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033271307) (lf 13087719478) (lf 5033271307) (lf 5033271307)) (node (lf 32439150206995) (lf 8855274923874838855732) (lf 32439150206995) (lf 32439150206995)) (node (lf 135804250415315) (lf 14093639762) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224719069) (lf 1098999263142838308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10134659219) (lf 6862891436130552741904) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 138550948364346) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 7748542312855034740744) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 945857082320977976) (lf 3490065) (lf 3490065))) (node (node (lf 33537051025421) (lf 12214255640) (lf 33537051025421) (lf 33537051025421)) (node (lf 1597507) (lf 9298167929425630068808) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 9932406804) (lf 7181262891) (lf 7181262891)) (node (lf 3293509) (lf 15838576700) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 3825524773) (lf 117658213859356) (lf 3825524773) (lf 3825524773)) (node (lf 1071978770998050958) (lf 1098983322371915796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554908754100) (lf 909828284765110308) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1206973497100812292) (lf 138549404860480) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061901273685835922) (lf 123157382692916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15034163400) (lf 6789032397843495747592) (lf 15034163400) (lf 15034163400)) (node (lf 974959) (lf 7453367402570055188518) (lf 974959) (lf 974959))) (node (node (lf 46732801187861) (lf 9297996761853464100880) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023577) (lf 1135017065582231616) (lf 66524816023577) (lf 66524816023577)) (node (lf 1153045214564909216) (lf 134149546344456) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359007) (lf 8117459206319666413624) (lf 3359007) (lf 3359007))) (node (node (lf 720662262378037388) (lf 8053587992) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 109964384813188) (lf 16912449620) (lf 109964384813188) (lf 109964384813188)) (node (lf 16175177963) (lf 828743700665794580) (lf 16175177963) (lf 16175177963)) (node (lf 3244369) (lf 9002956971651933814852) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134560903) (lf 109964249595928) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 9298140883638609985564) (lf 15772016811) (lf 15772016811)) (node (lf 50033618231379) (lf 1098983323848310826) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259515448) (lf 129749620326436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301739535) (lf 14631329882) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864357) (lf 9298239976024551850036) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675162) (lf 882780298319003656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 972878685990748202) (lf 2105473) (lf 2105473))) (node (node (lf 5838675991) (lf 131951059927056) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 8053751872) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 828739302619283468) (lf 1990891) (lf 1990891)) (node (lf 3522857) (lf 1062968271664152632) (lf 3522857) (lf 3522857))) (node (node (lf 1319067) (lf 981897974504865816) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 963883575726997582) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 107762072190996) (lf 16175194287) (lf 16175194287)) (node (lf 3490135) (lf 14497136710) (lf 3490135) (lf 3490135)))) (node (node (node (lf 40133852274697) (lf 107212853379100) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594819598) (lf 109962840309806) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158341) (lf 1564732) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 13556596772) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035389073414974177288) (lf 1008923977362178134) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855638) (lf 12482773050) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492374438441861148) (lf 828737102253850632) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3187075) (lf 828760191998033970) (lf 3187075) (lf 3187075))) (node (node (lf 1946378251) (lf 85769960259608) (lf 1946378251) (lf 1946378251)) (node (lf 68723570810909) (lf 13422755912) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 972892977628856332) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 111056043720764) (lf 3506491) (lf 3506491))) (node (node (lf 2214797329) (lf 98966515908636) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125705) (lf 1080981566367072342) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194349) (lf 9002956945263654748180) (lf 16175194349) (lf 16175194349)) (node (lf 3162467) (lf 9003002010946742485066) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 548869) (lf 3309933) (lf 14093533264) (lf 548869)) (node (lf 6510092321) (lf 9297969746852769595420) (lf 6510092321) (lf 6510092321)) (node (lf 972888033719779464) (lf 9298240000213807661152) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7852679219) (lf 129752305074196) (lf 7852679219) (lf 7852679219))) (node (node (lf 110510650499205) (lf 1008913529384468508) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040452263) (lf 131953073193006) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045589) (lf 1062957277017636932) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366077) (lf 129749620490276) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88520417976457) (lf 123158389522528) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 109963645616186) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295962) (lf 74772159889416) (lf 138553499295962) (lf 138553499295962)) (node (lf 3318163) (lf 97861904072754) (lf 3318163) (lf 3318163))) (node (node (lf 10537361547) (lf 98960341893144) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 927851482454802504) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 120955675049996) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 655420) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3424633) (lf 129756465823826) (lf 1597579)) (node (lf 3691372583) (lf 1080949679992602652) (lf 3691372583) (lf 3691372583)) (node (lf 1695823) (lf 860288693293219852) (lf 1695823) (lf 1695823)) (node (lf 66528306045013) (lf 828760191729549348) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11476770955) (lf 12483584058) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 1008905279020466228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 1769567) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975708) (lf 93469628776486) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161207443) (lf 8043483056850111528976) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 9298122885732774887482) (lf 66524816023607) (lf 66524816023607)) (node (lf 12986944728738600452128) (lf 9127460872) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326229) (lf 1098979471933276216) (lf 3326229) (lf 3326229))) (node (node (lf 85835946946058649289785356) (lf 981886979388424216) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 117661569302606) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 91269397528596) (lf 16040943819) (lf 16040943819)) (node (lf 3424585) (lf 8117477227315245695044) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 10939293760) (lf 10000343173) (lf 10000343173)) (node (lf 162731479318536) (lf 138548935098396) (lf 162731479318536) (lf 162731479318536)) (node (lf 44535523123217) (lf 778276) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147495) (lf 12348489764) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940491) (lf 963880284506996808) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864371) (lf 963869282075836468) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 76974940848136) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 118758396526630) (lf 2105583) (lf 2105583))) (node (node (lf 99516339626117) (lf 1134986279256588304) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416630964) (lf 15033172032) (lf 12416630964) (lf 12416630964)) (node (lf 942187) (lf 882782497342259212) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 118759604486200) (lf 3178789) (lf 3178789))) (node (node (lf 990879889489035404) (lf 1008916274136809496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768226848834) (lf 138552827412566) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1135039063399416036) (lf 9002839851673342902292) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277139) (lf 120959433146436) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208417415) (lf 10939727896) (lf 11208417415) (lf 11208417415)) (node (lf 1400973) (lf 6862999539014284247086) (lf 1400973) (lf 1400973)) (node (lf 102158438020456222074355730) (lf 105015708975160) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615707) (lf 945863679390810148) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745239183) (lf 16107724912) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 12214337590) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057755) (lf 1098953083654012936) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 882798990822244394) (lf 8658034801) (lf 8658034801))) (node (node (lf 14429905047) (lf 8265123208911926280208) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 1080987063388209216) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1597603) (lf 7305793435686459179020) (lf 1597603) (lf 1597603)) (node (lf 3359023) (lf 129754720993336) (lf 3359023) (lf 3359023))) (node (node (lf 1269903) (lf 981902372551442456) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 1008919574282502222) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 7748542319452104507412) (lf 16040714415) (lf 16040714415)) (node (lf 3490139) (lf 118760812445770) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 129756868477008) (lf 77978150488493595035746308)) (node (lf 123156108116112) (lf 102265050841116) (lf 123156108116112) (lf 123156108116112)) (node (lf 58829979639883) (lf 12818571324) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 891803990382395428) (lf 16443662547) (lf 16443662547))) (node (node (lf 109960357789828) (lf 837768497676632116) (lf 109960357789828) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 819754092523339828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509879316) (lf 13288333382) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792889672658419772) (lf 14093533220) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 720655664502898824) (lf 810727101253746704) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 113262180548666) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499295900) (lf 882780299124572168) (lf 138553499295900) (lf 138553499295900)) (node (lf 3195149) (lf 8117450195821876772914) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 1008905279020367896) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 1008916274136907848) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 828743699055018004) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 14093533244) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3539321) (lf 16376332404) (lf 1089541)) (node (lf 127005875364007) (lf 7600959364060951412764) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 1098983321835044876) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676557187077582389300) (lf 118759201587236) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11476885643) (lf 1335360) (lf 11476885643) (lf 11476885643)) (node (lf 133602945179827) (lf 109963242962996) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798002144061472918) (lf 15839256684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056891) (lf 828753596270444582) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 7379508356586416799760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 1135009369001230394) (lf 4362543157) (lf 4362543157)) (node (lf 141302345474265) (lf 9002956938666584981512) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490073) (lf 7748515317645549535288) (lf 3490073) (lf 3490073))) (node (node (lf 86322065875085) (lf 109955995140120) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 13825409102) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 801722101559345172) (lf 15772246187) (lf 15772246187)) (node (lf 3195211) (lf 118760409792580) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 927827293198991388) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192777) (lf 882810541734133802) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 108856349261860) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537279629) (lf 13826023502) (lf 10537279629) (lf 10537279629)) (node (lf 29140480991253) (lf 1135006070466052148) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 666607517010395144) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 990910676418134054) (lf 2056431) (lf 2056431))) (node (node (lf 98966046916740) (lf 900799098364952592) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064487979) (lf 963883575726948416) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 6567788564747913576460) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 1098979471933440056) (lf 3309861) (lf 3309861))) (node (node (lf 221207) (lf 14362001432) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 138553095848026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 990873288056471572) (lf 7584211023) (lf 7584211023)) (node (lf 3391829) (lf 9003074065242245660740) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 89620667170844) (lf 1122313) (lf 1122313)) (node (lf 15839084684) (lf 6863008546213539004462) (lf 15839084684) (lf 15839084684)) (node (lf 981902380672499858) (lf 945860937456959544) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 1062957271447273508) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222791) (lf 16913031292) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 12214501430) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 8117333079141820743688) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 118758664962090) (lf 8657969217) (lf 8657969217))) (node (node (lf 84626873552489231146975240) (lf 810733698323546136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 1135039055815114816) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 107761535320076) (lf 7315693637) (lf 7315693637)) (node (lf 3227955) (lf 909834881834975292) (lf 3227955) (lf 3227955))) (node (node (lf 1564815) (lf 1135030259721961496) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 981902372551442516) (lf 40136939708425) (lf 40136939708425)) (node (lf 70926084186193) (lf 990873288056635412) (lf 70926084186193) (lf 70926084186193)) (node (lf 3375457) (lf 8117513259410799607882) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1098999263142838352) (lf 1335429)) (node (lf 352291) (lf 8855274910680699322396) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 860288693024784392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 828755793682972708) (lf 16846315731) (lf 16846315731))) (node (node (lf 1006739467) (lf 100066497396790) (lf 1006739467) (lf 1006739467)) (node (lf 16107552912) (lf 102266661453876) (lf 16107552912) (lf 16107552912)) (node (lf 12618104422856248672278) (lf 655423) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067245789) (lf 129756868476964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5570207763) (lf 1008885487810838544) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 123157785346106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 8707745983091911983112) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 882806686598266936) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 837769590141796376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 9298140907827865796680) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 945837291111481364) (lf 8255283307) (lf 8255283307)) (node (lf 3195205) (lf 134154915053628) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 9298059818845317169180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532684431) (lf 882810540257738772) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664461493) (lf 101159096746020) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155085) (lf 117660831105088) (lf 1155085) (lf 1155085)) (node (lf 8929061901273753084066) (lf 12080283700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15034163414) (lf 1099008064269221996) (lf 15034163414) (lf 15034163414)) (node (lf 1007735) (lf 990883183661121574) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 8855247882485865283600) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279119897) (lf 981894675969933376) (lf 66524279119897) (lf 66524279119897)) (node (lf 1013431976714764448) (lf 120955406614536) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440925) (lf 8707746009480191049784) (lf 3440925) (lf 3440925))) (node (node (lf 121506840682645) (lf 119852807749656) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 15033172052) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441600868458) (lf 9002812830075578630164) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3490127) (lf 972892981386952772) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764803079) (lf 107214597963800) (lf 4764803079) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 8043744272225569259548) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396644407632502259728) (lf 12819185706) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 14496006180) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973579) (lf 14362632278) (lf 1140973579) (lf 1140973579)) (node (lf 33538930286613) (lf 9298140896832749518900) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855771) (lf 9002677715489687502856) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 134151559610406) (lf 1958111) (lf 1958111))) (node (node (lf 1677910035) (lf 117657408552976) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550600218) (lf 117653516222528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 7231925394598193938444) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 9002956965054864048184) (lf 3424553) (lf 3424553))) (node (node (lf 188431) (lf 983064) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 16107110512) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194347) (lf 7748515297854340235284) (lf 16175194347) (lf 16175194347)) (node (lf 3359063) (lf 115462009143366) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1140924421) (lf 10469531676) (lf 1140924421) (lf 1140924421)) (node (lf 61026049810447) (lf 8855274920576303972398) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995625029) (lf 1098983324787834936) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 13288128548) (lf 16846315707) (lf 16846315707))) (node (node (lf 1187857) (lf 123156241842260) (lf 1187857) (lf 1187857)) (node (lf 134152566751380) (lf 138550679928886) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718556701) (lf 8117369107938839773192) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 990910676686569514) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330428900450345598984) (lf 10469212184) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738221977629) (lf 119860189937736) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 945832893065330700) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 990899676335603772) (lf 3424567) (lf 3424567))) (node (node (lf 2214830097) (lf 6862999529118679597084) (lf 2214830097) (lf 2214830097)) (node (lf 1477224663142137864) (lf 1135030259721961556) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13577380161132323242064) (lf 972892978165727252) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3490145) (lf 14497169482) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3342709) (lf 14497235026) (lf 1335431)) (node (lf 1466531) (lf 10469507100) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 12818907144) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007157) (lf 93463857414180) (lf 2007157) (lf 2007157))) (node (node (lf 5033287691) (lf 981884785264377910) (lf 5033287691) (lf 5033287691)) (node (lf 32439284424723) (lf 9297996781644673400884) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748119) (lf 1062964973599031378) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224653533) (lf 15838576676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10403094675) (lf 702640711002193936) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 1008908577555513402) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 972888579313844232) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 118759604322360) (lf 3522833) (lf 3522833))) (node (node (lf 33537050976269) (lf 981884780365135896) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 1080973869785677896) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1098959680723779604) (lf 16040960235) (lf 16040960235)) (node (lf 3342661) (lf 16375513148) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 2617548809) (lf 119857237147676) (lf 2617548809) (lf 2617548809)) (node (lf 1071978770998018190) (lf 105015306240036) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 134706416615604) (lf 101160438923300) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1206980094371930122) (lf 13423108168) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1482805) (lf 131953475846196) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 630578718649188360) (lf 1794139) (lf 1794139)) (node (lf 974943) (lf 7748515307749944885286) (lf 974943) (lf 974943))) (node (node (lf 83417800140907063963435012) (lf 900799095143661584) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120639513) (lf 13825065024) (lf 8120639513) (lf 8120639513)) (node (lf 876645) (lf 6789068428839538032652) (lf 876645) (lf 876645)) (node (lf 3440927) (lf 108863999754296) (lf 3440927) (lf 3440927))) (node (node (lf 8117288054694580748428) (lf 138546787123224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026930679425286276) (lf 119861129461846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484331) (lf 7748461254658811691028) (lf 16980484331) (lf 16980484331)) (node (lf 3293521) (lf 990910678431400004) (lf 3293521) (lf 3293521)))) (node (node (node (lf 11208302727) (lf 1335320) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 8855446047466539712540) (lf 12550758539) (lf 12550758539)) (node (lf 63228026216531) (lf 860288695843356722) (lf 63228026216531) (lf 63228026216531)) (node (lf 1693419988264583224) (lf 134148203708452) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3154239495) (lf 15033172003) (lf 3154239495) (lf 3154239495)) (node (lf 64325255864341) (lf 837769590544482358) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029609626) (lf 74772159692808) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 101166478721066) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159251) (lf 9664659472) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 138546787287104) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 972878683977482252) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 1098997068683182136) (lf 3162411) (lf 3162411))) (node (node (lf 1319063) (lf 113257751363608) (lf 1319063) (lf 1319063)) (node (lf 127008023044231) (lf 981897974504915022) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943823) (lf 9002893894868871446548) (lf 16040943823) (lf 16040943823)) (node (lf 3539287) (lf 1062968272603676742) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4899086345) (lf 963877533110681628) (lf 4899086345) (lf 4899086345)) (node (lf 11745452199) (lf 8265042160611307880494) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 778300) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298289549712696230074) (lf 115454224498724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10035389081661512728584) (lf 1008926174237950042) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 1008908577555349562) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218715) (lf 828737103596027912) (lf 139103322218715) (lf 139103322218715)) (node (lf 3219847) (lf 828760193340211250) (lf 3219847) (lf 3219847))) (node (node (lf 3959660571) (lf 1134992876326060056) (lf 3959660571) (lf 3959660571)) (node (lf 11658900734477227950108) (lf 138551887888456) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 134156258156740) (lf 115458116829196) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178813) (lf 118760812396604) (lf 3178813) (lf 3178813))) (node (node (lf 4362346521) (lf 810733700471226396) (lf 4362346521) (lf 4362346521)) (node (lf 119310502109321) (lf 8855446081551400173658) (lf 119310502109321) (lf 119310502109321)) (node (lf 17248952557) (lf 14496727060) (lf 17248952557) (lf 17248952557)) (node (lf 3309923) (lf 129755928952906) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90119) (lf 3342701) (lf 1098993765584617552) (lf 90119)) (node (lf 10805813393) (lf 100066027552796) (lf 10805813393) (lf 10805813393)) (node (lf 118760746303624) (lf 1135039055815180400) (lf 118760746303624) (lf 118760746303624)) (node (lf 7718199347) (lf 134150351650836) (lf 7718199347) (lf 7718199347))) (node (node (lf 79174032212100) (lf 1134996726765027356) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452239) (lf 138550143057966) (lf 16040452239) (lf 16040452239)) (node (lf 64327135043605) (lf 1098986074036666436) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329235005) (lf 134148203872292) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731940489) (lf 1135030262339436640) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 900822185693216826) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 990866690986704904) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326211) (lf 11945869362) (lf 3326211) (lf 3326211))) (node (node (lf 12550643867) (lf 900818886352863256) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 9298086864632337252424) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 129751768203276) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 134148203872316) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3449251) (lf 134154512400466) (lf 1335443)) (node (lf 3154436103) (lf 85769960554524) (lf 3154436103) (lf 3154436103)) (node (lf 44535523139655) (lf 945860934504169484) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528305913909) (lf 97860561813540) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624254603) (lf 13087752250) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 1080962874132135988) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 1827032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606910172) (lf 801731997163995174) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12013756563) (lf 9297861653864642740240) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 981886981401952314) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450695200) (lf 1098953083654373384) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3375385) (lf 7305793459875714990136) (lf 3375385) (lf 3375385))) (node (node (lf 85837127537679366701088780) (lf 1008908577555300376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 119860592590926) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 9002758786880050085908) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 111063828348996) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 1335363) (lf 13221568645) (lf 13221568645)) (node (lf 162731479302152) (lf 7896134290838605381660) (lf 162731479302152) (lf 162731479302152)) (node (lf 62128917192783) (lf 12819152934) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 1062950674377408548) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 1008916278633300040) (lf 10537246859) (lf 10537246859)) (node (lf 33538661834789) (lf 981883680853753908) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139091) (lf 666607514057605128) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 11140726822) (lf 2105567) (lf 2105567))) (node (node (lf 810733704834072708) (lf 109960827043856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515702) (lf 16107044928) (lf 1515702) (lf 1515702)) (node (lf 106994141370981130044981282) (lf 76971182948364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 990893079265935416) (lf 3195173) (lf 3195173))) (node (node (lf 270359) (lf 109959216431128) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 123159932829786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 882786895388966932) (lf 1957999) (lf 1957999)) (node (lf 3293523) (lf 9003002007648207601732) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355901063) (lf 819744752848519196) (lf 13355901063) (lf 13355901063)) (node (lf 1941675) (lf 810743594733699118) (lf 1941675) (lf 1941675)) (node (lf 133605361377491) (lf 882810542673657912) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 118760409694244) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892722831) (lf 1335416) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 981884780365217846) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555816989) (lf 747672310303211528) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 972885283060613162) (lf 8658034785) (lf 8658034785))) (node (node (lf 963870385950048390) (lf 1008885489422041104) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 123153356161088) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 882782498147827724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440943) (lf 134152767569976) (lf 3440943) (lf 3440943))) (node (node (lf 1564827) (lf 1008926169741606936) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 9298167932724164952142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 972888580119150612) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244381) (lf 990902974870585418) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 134154915053648) (lf 1106053)) (node (lf 1335331) (lf 837755298235498524) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063694914) (lf 115461539487826) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662515) (lf 909818389160312868) (lf 16443662515) (lf 16443662515))) (node (node (lf 109960827576454) (lf 98966985769012) (lf 109960827576454) (lf 109960827576454)) (node (lf 1433745) (lf 100067638165556) (lf 1433745) (lf 1433745)) (node (lf 12544308438262509764628) (lf 13557555274) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852675792889672658288700) (lf 1098993765584617508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1204243) (lf 79169132363792) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 12482936890) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 7748515291257270468616) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 11946033202) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 1080962874132037656) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 1080973869248577608) (lf 1564847) (lf 1564847)) (node (lf 1108016365720617126) (lf 81367887282196) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 120960775323708) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3187075) (lf 129757136912476) (lf 872488965)) (node (lf 127005875298439) (lf 900805693018800156) (lf 127005875298439) (lf 127005875298439)) (node (lf 131405532717255) (lf 860280997248581652) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434528969722038816768052) (lf 990889780730806308) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624369291) (lf 548928) (lf 13624369291) (lf 13624369291)) (node (lf 133603213615283) (lf 900818887158333492) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798001593970114710) (lf 15838576735) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056887) (lf 8117396146029278461990) (lf 1056887) (lf 1056887))) (node (node (lf 1220629) (lf 98965710602256) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 13422362688) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890961569) (lf 990910674404868104) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522841) (lf 972885284000137272) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230805) (lf 524312) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940565910847266882) (lf 138552290541646) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9224444023324234301610) (lf 801722102901522452) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244363) (lf 990899676335702084) (lf 3244363) (lf 3244363)))) (node (node (node (lf 882786900221427845) (lf 981891930814890000) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994520702000933650442) (lf 1008892084881096732) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750363153) (lf 909832139498405930) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 111055640952868) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537246853) (lf 1335380) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412517) (lf 8043744285419708792884) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 7748299118475156291592) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056383) (lf 14496874534) (lf 2056383) (lf 2056383))) (node (node (lf 810733704834072708) (lf 9298059812248247402512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32439015923739) (lf 1008919572671742016) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 747674507984289804) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 972892980581646392) (lf 3326245) (lf 3326245))) (node (node (lf 221199) (lf 14630469656) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 131956428636256) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 9932603412) (lf 7584210991) (lf 7584210991)) (node (lf 3424597) (lf 9002920943954426413126) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1140924423) (lf 900827138327379996) (lf 1140924423) (lf 1140924423)) (node (lf 1433647) (lf 837765192497971246) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 12819300408) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 1098986069003108388) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706439) (lf 981897981551394894) (lf 13892706439) (lf 13892706439)) (node (lf 101167217918100) (lf 123157516910646) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725987057749) (lf 93467615510536) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657838145) (lf 11409162282) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330320810210796666888) (lf 837755296490422296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504349) (lf 138546787582016) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693605) (lf 7748524300655548481548) (lf 7315693605) (lf 7315693605)) (node (lf 3277107) (lf 107757508788284) (lf 3277107) (lf 3277107))) (node (node (lf 8191210140627507527822) (lf 131949449314328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535120453641) (lf 1135024762163740756) (lf 44535120453641) (lf 44535120453641)) (node (lf 13577380161132323242064) (lf 9932767252) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3408225) (lf 115462277578826) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 15838576720) (lf 1597573)) (node (lf 417827) (lf 837755300651417628) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 882780300131205128) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 93462515236900) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812045835) (lf 107214598045750) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 837768492375031860) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 778320) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067180253) (lf 134154915053604) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3422740499) (lf 79172890460176) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 131953878499386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 9002893888271801679880) (lf 778319) (lf 778319)) (node (lf 3440913) (lf 909828284765143096) (lf 3440913) (lf 3440913))) (node (node (lf 1286173) (lf 100059853537304) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 8855446071655795523656) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315742795) (lf 118757188206612) (lf 7315742795) (lf 7315742795)) (node (lf 3227973) (lf 14764703804) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981061849222) (lf 113260167282716) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998051014) (lf 9932890132) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908754148) (lf 882806686598234148) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 15944059559947) (lf 123156241842240) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929043885775664726162) (lf 117659824472116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564376776) (lf 5460866824533992112136) (lf 14564376776) (lf 14564376776)) (node (lf 1007727) (lf 11140562982) (lf 1007727) (lf 1007727))) (node (node (lf 46730922074117) (lf 837748699823554576) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362543129) (lf 1008916274136809536) (lf 4362543129) (lf 4362543129)) (node (lf 9445746397716005191840) (lf 9003001974662858768392) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3490077) (lf 9002893914660080746552) (lf 3490077) (lf 3490077))) (node (node (lf 121506840682637) (lf 123151745286168) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907571875973) (lf 16107044948) (lf 125907571875973) (lf 125907571875973)) (node (lf 1639378441399517284) (lf 828743699323617300) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178833) (lf 8117513256112264724548) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 10939269144) (lf 4765048839) (lf 4765048839)) (node (lf 12550791339) (lf 9298122869240100470812) (lf 12550791339) (lf 12550791339)) (node (lf 101553901350691461298454544) (lf 11409285162) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 120952453562404) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140973575) (lf 14362894422) (lf 1140973575) (lf 1140973575)) (node (lf 64325524332597) (lf 8855446060660679245876) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675210) (lf 801715503818375176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 7231952432688632627242) (lf 1958079) (lf 1958079))) (node (node (lf 1677910023) (lf 119856431841296) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124557991190806554) (lf 119852807913536) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892547) (lf 828739301277106188) (lf 1892547) (lf 1892547)) (node (lf 3457321) (lf 990910677626093624) (lf 3457321) (lf 3457321))) (node (node (lf 778263) (lf 16912449560) (lf 778263) (lf 778263)) (node (lf 118210990497927) (lf 138554572243056) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194343) (lf 972885281584218132) (lf 16175194343) (lf 16175194343)) (node (lf 3408215) (lf 9002956972751445442630) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1677795333) (lf 13087506460) (lf 1677795333) (lf 1677795333)) (node (lf 11142112669538808283150) (lf 11677466670) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045651) (lf 107758515421244) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250203) (lf 111056043720740) (lf 16846250203) (lf 16846250203))) (node (node (lf 44531361882121) (lf 981902379597906006) (lf 44531361882121) (lf 44531361882121)) (node (lf 134152768102548) (lf 8265123229802647207990) (lf 134152768102548) (lf 134152768102548)) (node (lf 12839492374438441861204) (lf 97865662087176) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304157569248) (lf 14496907306) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 10330428900450345582600) (lf 927827290380009496) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311925) (lf 123158724870216) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443613413) (lf 118756651696140) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 13153894460) (lf 3506487) (lf 3506487))) (node (node (lf 4362346525) (lf 810733699129049116) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125765) (lf 981902374564741206) (lf 119310502125765) (lf 119310502125765)) (node (lf 1657395039200723024) (lf 8117513229723985657876) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3514795) (lf 1062968272872112202) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1098997070428012626) (lf 1597575)) (node (lf 6778429477) (lf 85767544635420) (lf 6778429477) (lf 6778429477)) (node (lf 1053955576127045770) (lf 9127583752) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528306159701) (lf 118758664650788) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5033517067) (lf 1008913531129298998) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 900818886352961588) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415303) (lf 1098993765584617535) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664527069) (lf 16375513124) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12013707411) (lf 7379400270195359711248) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 102262635135034) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 8117477194329896861704) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 990893079265771576) (lf 3178773) (lf 3178773))) (node (node (lf 51129237020685) (lf 100063611633688) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 9298239987019668127816) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 7231871355800711905300) (lf 16846266603) (lf 16846266603)) (node (lf 3162439) (lf 108864805060676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 3825524745) (lf 123155772080156) (lf 3825524745) (lf 3825524745)) (node (lf 8781650092016033906830) (lf 105015708942372) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980596) (lf 945857082320945188) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1206980094170578948) (lf 13423370312) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538930286643) (lf 12080578612) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 7231754255613330292744) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 107763280150566) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 83418980840614172431630340) (lf 9664200720) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416630964) (lf 688192) (lf 12416630964) (lf 12416630964)) (node (lf 942181) (lf 7231790286609372577804) (lf 942181) (lf 942181)) (node (lf 3473695) (lf 972888582535069752) (lf 3473695) (lf 3473695))) (node (node (lf 990879889489084564) (lf 13422362648) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1026930679425286276) (lf 123159664394326) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175177957) (lf 972878684514353172) (lf 16175177957) (lf 16175177957)) (node (lf 3342673) (lf 14497120324) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355786375) (lf 1597464) (lf 13355786375) (lf 13355786375)) (node (lf 15772115115) (lf 9298167905236374257692) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222141603906) (lf 882810542271004722) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1693423836756623416) (lf 891820483057057828) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5301985295) (lf 15033720928) (lf 5301985295) (lf 5301985295)) (node (lf 33538661720085) (lf 102266795671606) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 945830694041714696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 882798990016872490) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642899) (lf 138548129792016) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 981902372551442496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925283) (lf 8117396131735627300876) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 120958627840056) (lf 3244331) (lf 3244331))) (node (node (lf 1319055) (lf 119852807913496) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 8043744299713359953998) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943791) (lf 7748524305053594992660) (lf 16040943791) (lf 16040943791)) (node (lf 3359067) (lf 129755660517446) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899151881) (lf 981874339434151964) (lf 4899151881) (lf 4899151881)) (node (lf 11745452175) (lf 113261375242286) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158293) (lf 891820484734795844) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 14496170020) (lf 2072701) (lf 2072701))) (node (node (lf 10035389081661512712200) (lf 1008926176385433690) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107957927) (lf 1080966172667019322) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890977949) (lf 8117396129536604045320) (lf 123709890977949) (lf 123709890977949)) (node (lf 3227907) (lf 972878686527619122) (lf 3227907) (lf 3227907))) (node (node (lf 6107144219) (lf 837765192095219736) (lf 6107144219) (lf 6107144219)) (node (lf 11658900736126696718364) (lf 927851480038883400) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1892455) (lf 14496661516) (lf 1892455) (lf 1892455)) (node (lf 3244349) (lf 13556596796) (lf 3244349) (lf 3244349))) (node (node (lf 6509830169) (lf 7896017197248293535772) (lf 6509830169) (lf 6509830169)) (node (lf 118760746303684) (lf 1008926171352268890) (lf 118760746303684) (lf 118760746303684)) (node (lf 140753663541484) (lf 1098997066267262996) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178861) (lf 134153975529546) (lf 3178861) (lf 3178861)))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 120960775323728) (lf 155655)) (node (lf 15100813469) (lf 837755296893321244) (lf 15100813469) (lf 15100813469)) (node (lf 118760746287240) (lf 105012488036360) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577896691) (lf 828753594659684388) (lf 16577896691) (lf 16577896691))) (node (node (lf 900799099506311300) (lf 11678277678) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971431) (lf 8265123225404600696878) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879364) (lf 945864779774967878) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68726792364093) (lf 118761349333028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10805715085) (lf 131954482544752) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669463) (lf 8265042167208377647162) (lf 135802102669463) (lf 135802102669463)) (node (lf 1135030266232520860) (lf 9127297032) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 1098976173398392882) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 12080021528) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 963880277192114248) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 134149814779916) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 118761349333052) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3473785) (lf 14765719644) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 1134992876326354972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028331806795) (lf 12818939916) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727329169461) (lf 882803388063301668) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476787339) (lf 1135009371618508858) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 98964100087860) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191327264458147414166) (lf 14764728412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548161054703836) (lf 7231925408891845099558) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161240211) (lf 95667175669776) (lf 14161240211) (lf 14161240211)) (node (lf 8120639543) (lf 9298167921729048674362) (lf 8120639543) (lf 8120639543)) (node (lf 106390194929471084095471648) (lf 8117513223126915891208) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408153) (lf 7453367412465659838520) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280084) (lf 102262634922008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 123159127523406) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 93468420816916) (lf 16846250187) (lf 16846250187)) (node (lf 3539273) (lf 9002920942854914785348) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10000375941) (lf 878287698908119056) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8265069172313467502620) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 11140849702) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 1098979471933243428) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321394720901) (lf 109964249989192) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538661834773) (lf 1008905279020630068) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 666607515668217864) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 115459861659686) (lf 2105535) (lf 2105535))) (node (node (lf 85771907383428) (lf 900799095949033488) (lf 85771907383428) (lf 85771907383428)) (node (lf 1515700) (lf 983104) (lf 1515700) (lf 1515700)) (node (lf 1892581) (lf 118756651335692) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 12348686392) (lf 3227941) (lf 3227941))) (node (node (lf 270351) (lf 13825064984) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 131956025983066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211051) (lf 81369229656084) (lf 7584211051) (lf 7584211051)) (node (lf 3342675) (lf 129755526299716) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13356032135) (lf 878301993364799516) (lf 13356032135) (lf 13356032135)) (node (lf 15906201741) (lf 98967723868206) (lf 15906201741) (lf 15906201741)) (node (lf 120410953375891) (lf 909832140437930040) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255135803) (lf 990899676335603748) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222795) (lf 1597560) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 100063611715638) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605909) (lf 91268592222216) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658034753) (lf 8117450191423830261802) (lf 8658034753) (lf 8658034753))) (node (node (lf 13745439023113) (lf 9298167898639304491024) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026805) (lf 1135030259721961536) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 7748515293456293724172) (lf 1876069) (lf 1876069)) (node (lf 3457327) (lf 9003074058645175894072) (lf 3457327) (lf 3457327))) (node (node (lf 1826971) (lf 1135026961187029016) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 1080977168320561230) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 945837291111841812) (lf 1974385) (lf 1974385)) (node (lf 3277149) (lf 13556645962) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 14764703824) (lf 1138821)) (node (lf 303139) (lf 7896044218846057807900) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 1564767) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880275) (lf 91264834125860) (lf 16577880275) (lf 16577880275))) (node (node (lf 109960827576452) (lf 12080930868) (lf 109960827576452) (lf 109960827576452)) (node (lf 1974447) (lf 819754096281436212) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 13556768842) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 120960775323684) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1543675923) (lf 9663873040) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 117660227125306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 8117450172732132589576) (lf 794719) (lf 794719)) (node (lf 3260685) (lf 1098976173398556722) (lf 3260685) (lf 3260685))) (node (node (lf 14698111115) (lf 98964099989528) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 109959216529480) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 882786895388770324) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 1769532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 134155183489116) (lf 1409359877)) (node (lf 819750800901554310) (lf 8265042150715703230492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813078204559) (lf 860285395295158292) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676543674628493180980) (lf 11945787428) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624500363) (lf 1597504) (lf 13624500363) (lf 13624500363)) (node (lf 133602810945683) (lf 9298059832039456702516) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709622509769) (lf 16375513151) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056879) (lf 101166210285606) (lf 1056879) (lf 1056879))) (node (node (lf 46730922074131) (lf 810727103401459728) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524816023605) (lf 927851479636181056) (lf 66524816023605) (lf 66524816023605)) (node (lf 141302345441441) (lf 14496628744) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375389) (lf 8117450199120411656248) (lf 3375389) (lf 3375389))) (node (node (lf 121506572230797) (lf 113254932676632) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940559313576148996) (lf 14362001492) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1941613) (lf 972875385979420692) (lf 1941613) (lf 1941613)) (node (lf 3293515) (lf 13153992772) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 1008895936393117712) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601250) (lf 85769960718364) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 62127843385361) (lf 945860936517435434) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880247) (lf 5369200676) (lf 16577880247) (lf 16577880247))) (node (node (lf 702640716170477700) (lf 688195) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64324987412501) (lf 9298122882434240004148) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 8117233999950018412552) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 120957419880486) (lf 2023663) (lf 2023663))) (node (node (lf 98966516703364) (lf 113259361976336) (lf 98966516703364) (lf 98966516703364)) (node (lf 67623924949035) (lf 1080977167783411776) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 7748380185467472363532) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 8117513249515194957880) (lf 3162407) (lf 3162407))) (node (node (lf 516123) (lf 15033171992) (lf 516123) (lf 516123)) (node (lf 127007486189767) (lf 15033368672) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449927727) (lf 1098959680723976212) (lf 7449927727) (lf 7449927727)) (node (lf 3490133) (lf 13288210502) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40133315338247) (lf 10469269532) (lf 40133315338247) (lf 40133315338247)) (node (lf 25841409253391) (lf 102266258800686) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970752647314) (lf 12348809272) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 108857020432420) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 119857706909780) (lf 13892968591) (lf 13892968591)) (node (lf 134152768102578) (lf 131953610063926) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555767837) (lf 7231925392399170682888) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050865) (lf 1098971775352045610) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330428900450345598996) (lf 85766202163224) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 113263120072776) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 108861046964236) (lf 7852564549) (lf 7852564549)) (node (lf 3309875) (lf 945863679390810172) (lf 3309875) (lf 3309875))) (node (node (lf 1318945) (lf 95667980976156) (lf 1318945) (lf 1318945)) (node (lf 44535120437257) (lf 1008926169741606996) (lf 44535120437257) (lf 44535120437257)) (node (lf 1657395039200723052) (lf 1062930883168305172) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440993) (lf 9002956974950468698186) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 16375513168) (lf 1138823)) (node (lf 1368227) (lf 9297996768450533867548) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 891787499385962504) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 882798990016725028) (lf 16309182643) (lf 16309182643))) (node (node (lf 2885787659) (lf 12215148598) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 8264979113515059462196) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 990907379560972370) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224719085) (lf 14764703780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5570453523) (lf 6641530507245635469328) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 12483231802) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 108860778528776) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 101160438956088) (lf 3457297) (lf 3457297))) (node (node (lf 15944730714125) (lf 900819985864507416) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705568800) (lf 1008916275747618888) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742763) (lf 990873288056274964) (lf 7315742763) (lf 7315742763)) (node (lf 3260741) (lf 1098999263142838332) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 10469670940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 1062954525352886292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135041812513980596) (lf 891813885987192868) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887580933094851559428) (lf 131952334995520) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929061900174174208146) (lf 119858847760436) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123159866687688) (lf 630578717038575624) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007711) (lf 1062940778772791334) (lf 1007711) (lf 1007711))) (node (node (lf 46732801155093) (lf 102264245534736) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705081) (lf 1080973869248479296) (lf 8120705081) (lf 8120705081)) (node (lf 1153045214564941984) (lf 129751499767816) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 972886383511781432) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 131948912050200) (lf 121506572181645) (lf 121506572181645)) (node (lf 125357748953282) (lf 983124) (lf 125357748953282) (lf 125357748953282)) (node (lf 1639378441600868452) (lf 7231952420594004721684) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211601) (lf 115461874925636) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9597689991) (lf 13086752792) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 8265123215508996046876) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 1062954526829281322) (lf 1728595) (lf 1728595)) (node (lf 1693423836756623476) (lf 491556) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3154255887) (lf 14631067738) (lf 3154255887) (lf 3154255887)) (node (lf 31339638464533) (lf 9298167918430513791028) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191345281055680184474) (lf 74770817515528) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 828755795293700138) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3691192343) (lf 123154966773776) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 123151745450048) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 7231952416195958210572) (lf 1892515) (lf 1892515)) (node (lf 3506473) (lf 14497022008) (lf 3506473) (lf 3506473))) (node (node (lf 86441664369572614215221262) (lf 963883575726948376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 16912449656) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 8117450179329202356244) (lf 16175194319) (lf 16175194319)) (node (lf 3424599) (lf 990910678565617734) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1677860873) (lf 89620667334684) (lf 1677860873) (lf 1677860873)) (node (lf 11142328850567594852366) (lf 95663149285422) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995624981) (lf 516156) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250171) (lf 118760812396580) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035172900632860393480) (lf 1008923975214694486) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 900822184887844922) (lf 1499191) (lf 1499191)) (node (lf 12839366271999406669852) (lf 9002812823478508863496) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3162371) (lf 134151828045866) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1008892084880637976) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 131954818023496) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 9395896332) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 13288128572) (lf 3359035) (lf 3359035))) (node (node (lf 6509830173) (lf 7379508363183486566428) (lf 6509830173) (lf 6509830173)) (node (lf 110514274869385) (lf 9298140915524447191126) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657395039200706640) (lf 115458653700116) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3539297) (lf 1098997069891141706) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3375481) (lf 120960372670546) (lf 1204363)) (node (lf 10773348927598900822020) (lf 963856087936139292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053962173196812426) (lf 1098983321566609416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727597867093) (lf 990885382684229668) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722763) (lf 1080963977066709046) (lf 9597722763) (lf 9597722763)) (node (lf 92484965266054652776169490) (lf 12080119860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441649815) (lf 1098993770618060882) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131228) (lf 765703200144965670) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161191059) (lf 85771570872336) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 1135009369000935482) (lf 4362543159) (lf 4362543159)) (node (lf 1843297) (lf 111059801817096) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 12348522552) (lf 3277077) (lf 3277077))) (node (node (lf 51131384569877) (lf 102258876825624) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 1135017065582624840) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 7748380189865518874644) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 909834882237677636) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 3825508361) (lf 131951865233436) (lf 3825508361) (lf 3825508361)) (node (lf 53331750412361) (lf 12818284580) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554908639412) (lf 118759604289572) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1206980094371930116) (lf 109962102210632) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 31339638579237) (lf 138550545711156) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357961242) (lf 972854494452875272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 9002893904764476096550) (lf 2105595) (lf 2105595))) (node (node (lf 83418980840616371454885892) (lf 1008885487811166224) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416630964) (lf 14362001472) (lf 12416630964) (lf 12416630964)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 111063023042616) (lf 3490079) (lf 3490079))) (node (node (lf 990879889489084556) (lf 109956800512024) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125357547602052) (lf 131955757547606) (lf 125357547602052) (lf 125357547602052)) (node (lf 16980517101) (lf 8117396136133673811988) (lf 16980517101) (lf 16980517101)) (node (lf 3162451) (lf 1062968272469459012) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208351879) (lf 123156241842200) (lf 11208351879) (lf 11208351879)) (node (lf 15771984011) (lf 9298239962830412316700) (lf 15771984011) (lf 15771984011)) (node (lf 102158438002440724053245970) (lf 12819251250) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1693423836756607032) (lf 909834881834975268) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 9731956875) (lf 15033983072) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299813) (lf 8855274924974350483510) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810525) (lf 118756382900232) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 11408998442) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159239) (lf 1008885487811330064) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 1135024762163740736) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990851) (lf 101164465455116) (lf 1990851) (lf 1990851)) (node (lf 3260715) (lf 8707854095871248138296) (lf 3260715) (lf 3260715))) (node (node (lf 1564833) (lf 123151745450008) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 9298122896727891165262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 972886381095862292) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 134153707094086) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760533807327459983364) (lf 981891931620196380) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 11677630510) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045637) (lf 13154902084) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732019261) (lf 120952453726244) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9731956877) (lf 1080987066810892384) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 102262634971194) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 101164197019656) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 101167015591986) (lf 3285391) (lf 3285391))) (node (node (lf 6107389979) (lf 11677319192) (lf 6107389979) (lf 6107389979)) (node (lf 1564735) (lf 8043708267617806041160) (lf 1564735) (lf 1564735)) (node (lf 7449927719) (lf 1062968268711362572) (lf 7449927719) (lf 7449927719)) (node (lf 3277117) (lf 115454224498748) (lf 3277117) (lf 3277117))) (node (node (lf 4362346513) (lf 8264952078723155656732) (lf 4362346513) (lf 4362346513)) (node (lf 972888033719779464) (lf 9298167939321234718810) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990771) (lf 120956211920916) (lf 1990771) (lf 1990771)) (node (lf 3244397) (lf 118761349333072) (lf 3244397) (lf 3244397)))))))
set_option maxRecDepth 524288 in
private def p32828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c88884590fba1f7c41d88350fd61f5429281c509251cde3c78736a24f080c893511182fe199c22c84be9ccf19bc1af4e63a222398c6c784771ccd14a62878528877b01141de51319f7a37ec2409026a25f17542e98564a25b1fbc411c8251045331e28781f709de14924cac33b064e0cdc4ca4cc18196070265dcd071986066c6684cb5997633040cf81a119693306667819b198132ee6638cbb033a3412895c05b2253010c0424fc59c023f1423d902095cf1b04364869e88db185c236499d95ce2672764c183018a06e26d2c6ef0b7e1a824e2cda51d9211ec75f446d825211b24a5c9c500ee252a4dcca4109de2f3a4d3c9b906d2269a893c50f0dda149485f8394a24b27a403b8964a247155400e823486c30e241b04ae7866a0c94573499d933a0c7c4dc5121823e11ba88fc015003a021288bcb1d222d447602181472237006404251198a36145c259511780b608d25acc5190a3611a258ec5890b0a1b5a151c2150545293e5278b1d06d22d6288ac3a9023e11b2889c66f06c144468888d9308e6365a888c48108f63a22887cb4714820da458b510d875211b24cbc997063e26aa885c04301154426189910782be022a882c0d704f10d8e1c48362a2070e243378362954f06140df4a8b93022a2a547c5e10bba1592545c213012e094a29cc6f30a71263e7de83eb1fb126063d5870886330c644c0898f15160ce4547498f86420ca455349818632263c4c083231305440636e868ca0bb0e7c2cc905d21ff084c04e82528f331fa43cc47218fd21c8287ec79b0e471e043914d359a6a120c23b8d2a9a6b349c23e8d34a1f715442a9867aa1f315242a5867a8c73162c31c50f78272069a87ac6cd0d961b24115831503d20a2a21cc51701ca10e2879c6e1072543c628786e908a2149a354c0cb018a1aa402f8028a1df0e6c2b583aea1db15a401890a4a1d7025c85650e98ad21a0c2da50e78ada165c1098097043e0944872c7ab0e851ebe2cc809d0ae200dc3d790a50fd21d2a871c28b015203bc20e47af873e1c443d790e29007027412847a9873e165404c85b50ffa200c41687e90f521c44871c411089202e23b4c82d0ed13f2e072810a9cd739ac2b8856d1f9539ae73585691cd90be61c282f8a17b0e0485e50e180660eba86fc3a500c203bc1f24233842e019c1418232a1bb0bf431c50db814a106a86cc1870306106a86bc51b20ae00a40c081eca1ab1144222894ea1a71e0c3b1c83b0ec543460ef81eb02151cc641a8730a19f191c85d50cd8cd619a42b250cb842e08ca864c0a5083918e610b8638a18f19b427f86a4a0cf14740779066a18b029420f50c389fe1a9a860c50f040642f429390bf8f161fce3fa87f2a17b080c1cb50bb870a088c2e6827903a60bea85cc66702fe0d4285bc519071219e436b43bb80960eea0e1c61702520ad20e0c1c103b2070a855c545215616d21e4c58100aa0f2285ac0ab0aae15542a88261031200a2383c745105e1c1a84cce3f21323d6a859c66f0dad42c63ff8746a15f1f4c41d8724a15b00b407a80b8a1571ff441687f8a1531a04241862e843f083c01b821ea14f16542d850a5841e428e16f821ea1431a0c2d9509f875e16d484ec7950fff20743ff509b85be4246341862e8eb742443ad46ff8dfe205c317509985be3c6a84bc65502c60c4284ac20f043d424e3d49091905a1e42847c017001e0222846c1b7028d422e2b7803d090a0eca844c55f0a960efa843c47d022604fa842c57105c6087a841c65502c612a2840c13f20ff1d2438fc8070e3d41f602483baa0f70564322907982e641de32e90758e561fd4414414f870a055c32382fb0cba1dc441d881e829319b426c408f829e00440a4408d811e0034046506f8a2e14e22dbc3a720dd16ce2db853b0b6541ce8348144a0e316542da506f8b5602bc20e506d8cee0d7a835c5650bca182436b5069823604640f650678bc610e281cc51d0bc610f21dcc3a307711aa60d581b1018a07b408c90388d4f1a9c35f86a8a073085c0678029035606c481c505384360ba482950658a3a10e2831c6bd0bea20e441d8808a0c320b43d4479d87460efa37cc6f90f393b8608e814a8ed70e8c3b54e198b2e165470c47ab905a1d6a37dc6fb0f551f0e2cb85951dc11e7e37f87c28edb1bfc3b646fb8df61e7a70bc2631c2d417e1d183bca0bb104438187608ea320bc3a8476b8af20efa0a6c11d02991c0e38187ae8e9f20b43a7475d8ed620743ae505b823e053282cc7f10e2f203c38b505782ba0584014505582be056c014463f8cda061c26c463980ce08d21cac38107290c76053827d04c10c6e31f854b0c710c6618c831b06660c744ca431b86322b9c18d89b886330cbc18c832d1339414e08e860d056941460ed81e1037d413e0c18187083d1b1636386c5035a06cc0f6504d83ba078c0df504588fe11cc7a9504185fa0d0281fd041208a40fa77dcefb209a0af41688e28a09b3c0c15f8e4ea08b411472d82bf1e0d412e36386bf04b60d8a820d04105aa0af41688e30a093236422c88d4a08f1b1c35f818506c1411616182d91c49410e25e88d8a07f40fc820d04105920b7c71150419c8e0b14780503f9c663be41668f22a07b2dd42288944a077112c2208ba69df73bec71d82c51e2d40e603181eca06f01241df5035808e0532819c2030725) (ReplayFast.packedGroup 6 0x46be03c80faa35b458c2f951ab8a5245440b951a980920ee28d3c74d0f35416682c8528a34b09642d651a3872646868af8172a33f4154189519d8cf213728cdc13302dd46662de8564a32f03240618028a32b011c06747378e6e20da8c9c17f0981464602d90caa31f17642fe518d8aee0eda8c5c15902e546263708394a30f1c9c0b65185830e136a8c1c07b01f546062c583e2a2ff078c085517d8cc613028bdc56d22f3456485885b48d5f0f3421b45f78266069a2f8c5f70d5e17c28bbc1f522eb1bac1ca517389fa14da8b8c7190f1545862809160a2df1bb41ca4527a17e149a8b6c71701f545ae40685f4a2d31e3440951678dee1e428b2c2090a6d1c9e3988726a2c720442945161840e14da8afc72b0f1545262e585f490231fcc40851438ba209e2870c0fb21c217d289ac79f0f2d44ce33184bea22f205c3f65111a0b203ea884c20720dd44160ac816ea1e7015c02c81eca1c7075c3fd50e18e36204a867c5d7087543062eb85fca1530f3425550a581b203ea84fc4f122b5426e3bb8350a10b04a430b82b68d53011c3544289871a0a2282ec39b213d40ce3229132933b0e2c8844995842e445a420c3a721c520fe19390ce907b085c8a145258dca149241dc569215120e62b8909a906b0e04860414f8652053a419c389229120be28c9134905b14448884825813a41721dfc3a7077d20761c39104901f26544ce4803870243ca3fac39b21c11fa62cc88028fc700ec84244138ae2429214fc215053d0e5e1c0839684ef0e1c13b424f8426093a129c21304a509461098250873f0e7c20945278a1e149a1e1c39d07850bee1c282fa844f08441134279870e09e213ac38704e910461cf8410849b084c12642a5842a0a92150c21505411e3e1c0903287270e041c9439187020e421c7c381071d0ebe1cd83ae875b0e6c1d643b387360eca22fc3a108bd0f161ce83c4878f0e741e343cb873a0f2a22ec3a108b9118e1d084628983144426044298a2a10a239dc78f0e751e363c7878c8eb31e3c3ac472d8f1e1cb238dc78f0e35075e3fa81d68f9f1fd43e747358fea1cd23d9c7f50f651e063fa87e28e331fd438c472b8fea1caa005c78100151d363c0874c8e271e0438947018fd21c023ddc7e90f751c463f487108f8b1fa43e2480d901e20323d8c80f0f611e9640787a48ecf203c3b34755901e1d523e6c8250f991f5e41287d68f4720943d14817906a20ca3efc8350fbd1f2e41a87ca8e8320ec3a0470590761c123eec83b0fb91f4e41d87d28eef20ec3bb477190761dc2403c807102d1f9e40387e68eff201c3bf47e5903a1f923dcc81d0f711eb640e87ac8efb20743be470d903a1c323dbc82f0f6d151641685448def20b437b47bf905a1efa35ec83d0d791fee42086bc8ff320fc35e474190721af22a2c7f90a891cfe3fd854483af1cfc0eb473d8e7a075a39dc74103ad1ce639d81d68e0b1ce40eb400b8e0a002a380c70100151bf637e800a8def1bdc00550a3841e15a4851515d80961e721aac38306a90d461c1835086a70e0c1a944bf8a2212fa249c513092512462898490892b144c24a442b8a2a10aa207c39f081d10361cf840c88c30e84230515b8a1e1492290c50f0a41148e2878522a2830e8c8a04d9f8406367a733c3891ccd0ef61d183bc829314640a445398a2e14e281bc3a3206d444e1c49112a2430ea489050dd8b164372878c20121e142f637690bca1ff166487f50d9874e436286dc3a721b543161d390c4a1170e6c84551598ada087a85cc383217143261d390c887930e741e45089809242221ddc3a3077541f61d1907ca0db0e24836463f89fe18fa145c38d051510f628e843ca2470e9c81b44d58a3213521dbc3a3076d10861d3842088370e9c20d4419874e106221bc51d086d10d628e84348877147421d430f87160c3a189c38b06250c561c5831488d30ea4234436587120d921afc38906bd0d761c4835c846b085c11a4231842e08c211bc217046d0c7610c831c8563086c15842b584360ad2238c3a908e111ae1d4846a845f085c11743e3874a0f8a256c51b095912ae28d84aa8953146c254430d87160c32188c38b06210ae610d82b88567086c15942b784360ada130c21904c10f961d283e487c30e941f043dd874a0f721efc3a507bd10761d3841c883f0e9c20f446f875211ba252c51b0949129e28d84a68a6b145c29a44dd8a32137226cc51909b1135e28c84d689b7146426d504f874e413a299c5170a6514c628b85308a6f145c29b504b874a412a5acc3a916b1158e2b19122a107146c84141c38436070a84bc38b212d455e025876aa2ab010c88d8144a2a705bc8a8c7ef0e532094394514f8c72100a119c58b0465453626381eca1fb04fc87e83b0a297154c31b4753904a1d4a3ecc7f50fb11dce4128772a29309541ae5147830a06e26cec799103127166ce89c4a28b1c8440c514380be03ac86551418aee0efa89fc05b00ce100a144c6d7051207b2825c0670b160f9275dc21b0cde19a415c40eb81d6039c01443b187360ec26cfc50f0dda1492570c18d2095265e4cb847d08f237524cbcdf3090a3eca192c325066a265a192c9ab064a2b82236c3a908d936766ce8d9f090a3aea6cec47d08f2367289ec1f506d244ee0bd81a6a27311f47da5137890a11f47db5135831e037c0f651338dca)) (q (ReplayFast.packedGroup 6 0x30840828c1081370afc01f929b0422026c6048c25184604f461582e300a301443f1413d87120e2c19f409b857e08ec09e82e3013504f6082813c867f183417382b2827b0e2c6098c1f05ce0cfa04dc2bf047600fc94d9095020a301c60c80518c0211f408983a1057e08441bf87430e961d243df8721100e117c2309087027a18b4317864502b2198c275817d03e21b6c32e907b105201443c081d70dee026c2604c8584720afa632d291190a0b9c6324c4b84c6312a654c47d0c024242622c2bf07120e2c91482e5188a319611c8c64988b0e2c1c49229057600fc93d838b071248a417282bf188a325e11c8c22988b0e2c1c4922905ca4b6408e905325360a5464b8c45071632a44078c62995317fc41c82691955311615f82391889028e1c4838d0145325e0238ca9008e11e423f908d192d32a664f8473211a32a2971c041020a021a2d0c389071a168405152b9871a0a4a858d0b10b614ade39d87db24b11bee37d8410991b0e34644d0d1052531ce305910c988b0e2c639905318b5306e2ac82608eb71d6c1d742bfa5720afc63f857318810afe95c8c45057e310493992b7191231fc60d83eb00a600fc1c5838d045e08c496880170aa215f462f8389071a0984629909518f21d0c1a587ab0df243fc1e38c8d08461072970c5510b854b7e17a92d905dd4b7608b86f6a5b715d431a85590b854b661c4838b259f047415c527582b2494461fd07502dd30ee2ba869d0c6918de2ac8636857f0afc15d92cf187630fc93a8c3ca5ab1bdc969c709016d30fe15e8c3e857f0aec96982c5057e4b5296bc00d0032052a96ad27518c54b4e9678c5ea5a30e241c5838d045e006415c855304614b3e1c4838b071a4b3615982b10aa6006411b529187120e2c642929118b9028e0518260a597025c05c52c987120e34963c5ab015e098295ccc4507160e3495c854704614b16006905ea5870e2c40752c18b32104295fc0110f394af611b92bb801a1e7295cd2b918891f163e2874aa5730e2c1c6879d001a08ba95bc38b071a4ad62c58067046d4ace2b69095216241c2958c017019d4abe1d992790f354ab63a1874b0e8e418438887ff082202e422485b0a55747b40d352a9a3d24252953c4c321894a9624b92a380ba0f8a58fc36906ee2c7a950c579206d18ae3a488070c554a7e3058634a53b0e2c1a2529b87120e2c94cc1290c2e0ae294bc59f0b854a563a5871101714a4e2618508a52318341594a9b86d22a6a947c09701794a3633e863ca5171c343a352898c161a7431e49f393ea27cc1b58a02a50f15e41de5285892e4452941c0432503047c0a5527f8af249f61fd83bca4f7206c93cc74d212949de3059120a4eb0e2c19e527387160e34938c05b045d49be1c186650e812a469378a9d06d62a42937c36f06ea2bda308c6150c2149b66dc8f4b05c638ea935c57920f949a610485388853080406c84290a51499e1e08400a4cb064433c84d8a22f1b7c88b40df81be03840145263a2e20e5a930c17b0cca0d4292fc653062949761038534a4b70824837525982b219142495257852a186c17945ed8fde1fc4411880d0cba1ae42f64be7a0aa00a4154831086ab0a541aa4b8397ce112c2228b829493112c21f8a489463111451842fb8c8e0bea92ac1630959494e0fe8172a4a3191432c524f830206e2091c127024607b2926c9d509e225ca925c6e5235707f48d552498cc6139c880524783f60dd4370832d072549161c4818503d947de07685d723ed490e0c28362a3c301e48f04be7973610fc5f34d9d8bc603bc21d46298ade0ebc6ce8628a4831b0c351523f857648a481f523d8096052a91ccbd324722f3a91dd0d304ed45be101916ea327199c8c9523988962de291ad23512b548de0c29112a46b2f3c2288bd2a467183431d52318ec61e0c1cb522f82fa13a487b51e5830a479282cc20120b203ea39cc7390e5205aa916c07902e51de63bc81a6a4571b243278655222a13623d8c043010d10a621487b10fe148a608e82b0a44f058c2555117a2b6445c346472787520e9c26b41a38e4e068a912c18b03d9488e35f86c309b648860f190648ef31cd43bc521f8e521ce239bc7370d1948760f184daa43700e41d792198172485e389879aa427070482681bf2426042a90ac6cd0d4946d610391b4a427010c04091e2a423010c0a551a1a3420e5a907c049228143ce02190f300514836021920ba1e60212904c0450771481e39492058f0e0e5a901c5bf0bf9396675b823b1cb148060f8813302ea1c9c0d251d783ee04cc8eb8cc6a3ff010c8fed069029547ee0c384fd037d47e62a485590c7547de1e8843aa3eb12bc23451f3826606928f8c281062547be0fc807701f506a61ca81a923db1cd43c551eb84aa09aa8f4d1a7076145863789160a3cf1f4c3f58528a3cb095488151e38302060c01451e182ae05ca3d3c71b0f4d477e3059114a3bb07b4184828aa3b701ec87051d9830a440a8ebd15102e947562bc863aa3a71b0436486a4a3a31c4c40251cf8cd64736130826aa3971bc433786a4a393193436b46118c221b5a8e3c5d104ed47163c587f30a51470e20887030e7d470601c80bca37f017404351bd8cda13ec35251bb8e8642528c4c377231146e61148313236f1b3c14551b58de614da8d9c6e1072a1a3e34791b1902e1e123d2c7a50fe1) (ReplayFast.packedGroup 6 0x38aa989c47f090a37fa988d30b26123442985d30d26163eba986c3ef26194c3e7ef83e9202d4c361f58fcea6170fb47ce53099a460fa468b4c07980e0afa983c611056d147628e80e503d94c160fd816ea60707d40ff81fb12111f963f287c0a6034c049818aa1026226c2981c1390266260a980c96f13ea04dc50e52ff86ce0da44ff45ab8b5602bc27f841e992f172c64b52fd8bb6159241ac6ed106910ae06c84490b9610aa97dc60d0c694be605684cb083d4bde36186cb0d3d489628c9224a5eb1b9492852bf88d6152c95f52f380760b8c6c352f18c060a8a8f3c6e503fa479c92c52efa4a24bb63e9881ea1cb010497647e3841e1f8c87287e8a5db016c97252eb85fa0ad400c8460a5d30b9477052e7823a011c0a552e5820a0212625c47318954b6617e82b2a55f05bc8af8392a55b068405e52a785fa08ba0a2c19502894a6e059826aa52310948b55217a42e02f2946c0432236052a944c6470e8115162cc8544a4f7080c3768397217e367a92ad217075d416622380d920b148ce021922980b6022a408c11d056d12f640885f2849b12f412651b1869643fa8c0c60d023a0ba415b517f85fa414a88cc8230ff1329688c8ca4a2d701542c083c69b0f18046c39086a28b07f4372912da2b642ce896865ca15b0cec83d5091884a2e9a846c57722b9108605785ab08413fee30682b69fbb11144e84da7a3621a2a6c3d1450c5d361606e91c69a7f03742e8923a997b1bac2e581ff089232ce64b839699571ba422890f1195320442fa4c9f81721c3638686fc99371bac1c84c97a2d61e22648d1b10d192d663058b58990b047c2354c838b3e106263fc05d07bd31e6378850124b931c632286e718db0ce4635c39718cb1e1c411865c98bf19e40c88362933f0ddc1b8899e98bb019c8c04a498a1e13b430f8525225a1962518ca49146228aa62cc6ef2165315e091910c98a707648bf4c51813216549564c4f8d9e17f2626c66d09a9312e25e8bb0989319442b24c458b3e107261cc20f0fc530c62d5841e8e4717f437984b280130124022804b001a15e42bb83b5001230c423e8722986703d405f47238a8e40c474e8d871a721c8c6194c37813202e2619c00d04763b4c865826d04f6439c77b4c318a8e380c7028d9919a234fc618823b1b46432c136827b21ce369a617c503030e142a41dc18709b9206604c859508211f1e1708ca903362064390908688c30bf411a400b85fa0ad2004c547001a002400590311d3a361c230872385ba3e6a230c113005645643a58721027e066c7cd400b8226159c0158601001640a4748820f05c61f1c3f184610e961d2425d8721100e421c317883b032a19f42849026801715242a3802b001a1c8c74d8d371b0a083c6178601022600ac007800d08be118424784bb07c6107c7ee8ffb00a6026400547238c02044c2b385470e46352466187c708be123c1f18d6f16e20fb46bb47c7841e30ba005c20f0c02044c1d0800b0f8e30da391cc390e460b8472b4723987233843008113188a117c3e387bf0e462054843862f1076065433e8e970a1614b474080f5186625447398fcb07c1311661c848f07c639cc6198e8098731804089820f0fc61d0c3df8c3788be123c25a40099c0638146cc8cd11a7e30c4004848f07c637846f68c3387da2dc2618c2df1b99002630091590e861d2c3df871108be00248568dec985f1f143f14c2d8d921b04615c6330d41309e32a9254984b0f741f2805d080d1df684a837b0efa1d1a611c037006232f23afc25b031a0d7229ec03b06960444129875f0f561db43a182a50a7a4252610c2e924651d4689a83b28e8b1d443a24c1f89864482609c03f0ae60eca608c573007e42521bfc393053f2a2432c41a983ea06a2126c1170c0a1182051cc79184e310402880a3186600ec62e82c504d2320c2b690950e861eac3b48c4b02220afc1a5859718260a7a051c0a318be00fc2b982bb212a1d0c3b487ab182209341318c2c849b0d2c1bf824f049a150c60cc00905490dfe1a58269186e165c1bf825300120a7a608c03f0ae60aec84a87430ed21eac15f811118220d2c14f82a50a86304e111824e9823098c6294a958ae6298e01f92ae81470e240518a63185e0b1454a834b1821298e16e8ab281470e2c0518c850682316a2d0c5970b69028e1628a63182211ec24284810b4215cc01f8c1f014642543a387ff182516862d08c59189e31442ba9288814732cc64d8c570c1630640514c138b2a304a60fcc1f2592028c8fc8c90983f31646278c51189a182c9538c198a9218ea609c5b50cfa098c18d8c58982315cc01f8c2d0b42028c61b858f0a92156484a87470ffe43a42da928d1871298e16282bf07120e2c1c68a6295131e344154a638696298c1118a8898131b9c56ec65910561e341cb437f84460afa19fc6e7072d08462a485590c6904f65028ae306d22b7204dc2690d4101466208295057e01442b9857118c9014615f8c4518fe026c19f8051185604f464b405198fe311404d833f184200fc171929b184a302415f821100a10cfe1bf833e80a308e40284c07847231b21bfd29b057e0dfc23d8485193e04f411c8c6a86ff4a741bf462d8022007c067437f807e0afc1c6823904d20a4c63882630bce31242cb83b3213a16c219fcc85253a30c204dd2c318fe311415f823b0136))) (q (q (ReplayFast.packedGroup 6 0x282a9c6d38d06d22c62787cf0f058a3a12a20ce4f1e060b347c2543f90e213bc466543d823e051a504c36b141150ee24b8400a873160c1f25437879a12ca57ec3a70aaa288e0728436940328045528afd06da288aa1ac34b10492d8e37286e716c550ce2228baa98cb1b9c63253498dce4d22a18d0091a5e0fb47ec542f840607dc0fe896ea85b169413049b7936e2a92a15c58307b950a61048534a84f03840af8068a7c3151c9f04f01858e3c02a12cb6b14460dc457e54239e4636d41678ef8a84318c46d2465fa786197aa0fc36706e60dd450b541d936a07c45104b9b8dce1bac5cd541b9fc63eac7ff8c4b200d50665a28b43088a2cea9f0c5490bc92c960be817b16494cce1ba933294034f84500836915314f861b98367142515562aa93e0a82f168c20e54158daa1b4ca09c0a1013e07b2a08c06107c1503e2b0846ea81b0a5485c540b854e444c0f08310a813058c9e08314a80f007c0a35405a7820bca99ac32926694ca636586cf08ca4ca2a01c33927d51c163828724a803054418a53ff8fb21e2a61fcc3f0cb94cd636d81f10266187c9f4519b83e2466a156c2ad26694ca61568618912b18c430c485790ae0ca444a4775a6521dd43b887f30e56207c292816f090619629fdc6cf02c64fec61383a5151e085c9fec21b06294fee2ee85e10d9e0ea49e08a8f042e0c52917c373245d1ece3d9878aa7f3119430c53f78402111c29453f598be14129f9c1f506ee200c54493d08e0b05f438253f18a021a929f7c5530ab217929afc1f126be0e4a9f6c1fb0dce1b2c36193e90c361a829f5c13303f60ddc279880326bf1e1c3c587290e6a4d7a9f4c1570c8e4e7a9f3c32d15794f962328518a4df49bc3c153e386220c3c0af90caa7c3156c2f250f782f60db487b53dfa2a2456a524c1fd14914f76099939ea7b7160c20053d9830a4f5e1538360a7ab085c10d830ea6bf4d7c0b747cb89161f2c3ea46bd8fbe1af28b9c6d50da606b40a180df03d91de68b9837102f61de297ec5df25f94f4e1568360a7a31b6c30f86588a4713bc099852322a205b29e5c1632796309a9e7c6d50da641a40a352af865a4aba83ad07526094abe0fd92aea79b04dc312939ea797185c18a53c986d60d4a957c13106e64aba9e3c047028d4f1625484a502c20f829e1c3a9074a12929e0c21b0752185c2b253bf85560c428a9c2e11d29331e0fe813322a6331a9ded3370f214eee73983eb1cd1197e82b84aa8cb7197c356865aa773187c92853b7830e11ba9dac36b0cca187c34653b380ce10020aec4ab02ba12929d8cb9f1722189455753af97ae189455f53ad89ba078425653ab8c3e18844c453a982b2468a9d3c6271579499e03592668d17208c40b86210d154e960b1882ea61f4c3c7e453a383e241ea9d0c4ff23091c3638680bca73f30fc32c539d9502111c53e4539895e14e29cdc2a7212d4e660b183148d171a2c3598658a72f017421b5395854e0bca9c9c45909254e46102851ca71f42bc0b9538d89e20ddc6cf538b888a07f48d65389895e489a0aec15d08dd4e1e1539112a70b0a9c889938383c20c529c0c1572651149e37685270c7d4dfe3228494a6fb205c410537b8dd214a29bcc6e90a41068e0f881a302dd4dde27d84da931f263c6974b4d88822d329bac647065219728d6c6e92359487e90f816ea6e704940f6537181ca0284052851d268e10da9b7c6870d063d829b6c191031211ba9b5c6e526d305cc83a8658a6cf058c18953658c3e197a9b1c1db09554d860ed906e9857048c23741c58d961b0c61541758e52055c0b5417182ea07140b8535f8396069a9aec2e3090a2a529add34b00ce178c98e5359937a2cb419c8b78a6af1b9c8d149b7936e0ccc5b45355867626da9a9c0630469468e0fd91a2a6a30164256534f8dca02fa9a6c19106c94d2e03390ca969f2d3c21f8b62a67b018c99e51e195120e4a83bc64720ee47829a4c1fb18cb31941c9534780ca127c1f153459bb24c4c7025343801e005c045534180b6016418a533f8dca07f4294533d860608d23d2c7a50a514cee0178cd8a673047415a53378f561e3a6cfcd9f217e18fa859c12308e102fe8598528817702fc00080baa66b06141b053338c420cbc791530d850e1792984c20503714bc602e83e0a4c304449784d878e82207c32c44618a96151c17e846100320ae2354c2170d51325e2278c9698af11f46c34b5996b2315a29ec2c70a7941762b5905ca3f7025c9564a498db629223e3c5690f8d30ce0168c328853111c21451e183f247824cad273132921061c68840a3134c349844c5987123162838c56b20e114962878524910b15cc4424c23807e308a8b9c37124c122e61039172914f07d48c447e9840e47ea3c7c2130fd118fe376878e8a33146431f4885807e0eba434c8b910d2229c1b4888490d30dac1bb88689173228445c837110d54cc60098015225d298e2b9848114c54bce23e92f284a3025c2cb8250a65f130c20f5213840a484a996c05d07f2442a913c655244d4cae30682e70c754ca632382f8a64f095462f532589fa46d2991c18709b14c861038532a63f01941ef531d8b060f8298dc6d50d9e146c0b084ab263301840f65317a62e255c2218ba6a62f113421f894ea62b4c54226844b12b14c564ab844f179936be98a8daf058a365298ac2dd058e) (ReplayFast.packedGroup 6 0x3004629810b1f964c240df80e30aaa511ca4c51e9a2d252328d8c5f322e9469e03e81729d730fac7ef4c7183f631c2750d49116ed17ce8b485f29d3302749604e8980265052695c47f08e634aa70cc163096535466a4823b1aa1365e7448d9708fa3a6270bcbb5176611145d04dbb938a08eca5c4d13982215cc01f91e89a1308a41a247078e0e0d12595c56f1d3914f66db8dc308f236ea04dd4c101921e745958407299e09a4a60809b01921e740658b2b07ce03fc083826308021e7433e93cf047a0aec36782e7068a0c54032849f2872108c216853d1a1233840198e9b1c324172684ce491c2e397ca1a8e268a7b3f1c750853d0f8730448d388848a7b33246898d011a1233bc67487c30a793a86018823b212a1d0c3a587ab0f3222147508eb11d4e46c475c54cfa98203243ce94cb1655026e36586c30135533617a948f05dd532617a870785fa0bca03fc03100fe1c1c84a4e11a5421a8211ec23d19c233fc11c8ce6847b532411e823f1c21532e1198400a993390c11d8eaea98f15ac74d4fc78ada15cc7e354c58b0a432aa61c5850506432a9edc59b27b61792a60c5c103893d4ea60848508f63d4aa60cf3508fa3caa669d4c11992333423c8cd2a9835304242847b1a55530668a847d1a1952fe23d8e8c8c5f180c31754bd8c0218baa5dcd071cae08ec75a54b99d3a44dc6cc54af969e50aaa4ec2ef29370c541a25415804a086ca02c14705e5375e34e85051bae13740a394049baf1a7428284dd023e04a41794c2b8daa1b4c9e782f305ea4dcc1a282a705fe50ca595c29104d202cc36586c31856098c0e280cb051a1a84352907d29362bf431884df226252a46eb941529462cac3738b7514622c0c1b4949ca82b12e48044dd7820e4c442c184b91bad44c610b931b1d8722ec755c8dd08962382707cd211cfa08ec7614ce599ca3aaa615c28d185533967078ce519b5383e11e823f1c1d3aae7558e3b047633ea615d1310d86041c29b84fb24b609a49e280ff15fa071406480c3185537d62ed90c5144530ae36586c30d4218c461586d50da61b3c9e784b5282a0bb410d937320ae07b4256819304664e144078b7116f22ba45148df516595056367932b068a309c0b1823306294c6ea5b8d22a2630a348984ce584723392898c6d501fe1b4c08386c324b609a48d493110b064d1c0f6941504662bf429b84fb278a1b2c3678263038a1a843188ea325fa4c7400c8193270a0d144078e431d5e08ec67f4ea3804a086c7338192917f44c445f4dd787ba4c746eb94af098e4c6a710ce2104763a8aa5bce8104763b12a5acd071eea0fbc7c154b38ad63ef2a58c56d1d21508610d9420a95f4c746eb801908dd45e62ca9178a95b185c49454ab80763322735c56b1cd55076319857a8a7b027429e497792ee5072a54c6cb0d861a840e294a4a94f1b2c36186a4a94b18c497e54a3968a2d0c2258b2ca94328fc2208a34a93f13945d8549d82f606a2a4dc6cb0d86317c28286a4a93305048b94b978d961b0c35082ed0c622e5aa4bcb47167a286c4d68b4515c61b8ca4ac13303e20ca49f45489976a13bc51f542f83f60ce4a49541da85e50728a6c6d50da6058c8a68c26a8571b9ca448396a7e31b5436993ed824611aa654cca926f54f1636586c327e137d64de813327d9375e3678583278a50aa42fc20303f6217a615c6d50da630aa5a7c1fb03ea25c25a6cdf508f2375a597cb4d166a2cbc59b4b4d969e112c5a648958d961b3c44a54938dd60e5aa48c44516dd215e19183391331214e429833910ad17ce37585f2a38b471485e548f823a051a8f9c5850ac92cbe2228b2ea03307c48f948f78d460bac0e048f384061bb429490bf22dd22062b0846911ee23cc44088fb09d2116480c548d8dd617baa19c19303d930060ed81e902150ffe1d283a307fd25dea1781fb03ea25da5f1cbe306d60ddc5084be3964e0da452e4b97a6e60ae25c1c5e1170618c4a3642af8d961b3c014946d0c620abc179811f0c312e0e36586c30d4207143188a8e96572e0c6008be308822e5a530d43317a52856530836b06ee2852530ca6106d22caa4a1c91b1285512e36a86d30b4a0984a2580a703d9445e30f84ed222d522e1b78af8a48f188492394899512196aa43d085184d521603c81708bef13cc2fb509f8db6427aa41c64521c524d6096816e923751dc48d8371126952061e684aca8ff18c4179547d86da0dbc513491986e60d9c48c547b89fa4612a29c6e728a551e602080cea8ef0dac1bb8918a4a32a24928547585ba37c2a39c1fb03e2246aa38c59b0b853be66da8ef9059638caa37c2030a5151b62cd946b8b821592a10d3730051250636594210b7e071489740bf8dca191405f4929825211ba48ac4fb0d3d0cb6494832d12820ccc486432d865a0cbc48a4929957a24a419c890aa8d34c5c4a25363a6c641baa33c451168951960208086a8c704cc39c546183b214da835c5a520d5517e1ec8068a8bb1b2c36186a0a8b70ddc63254598b2a42aaa2bc0130042033a958c00d256151560a081b8a75b1b2c36793ac90a7215c1918852a8a71b6c5b354518c620aac17753738daa1b4c0909372a89f096c058544d8dd60e4aa25c0ab28591e963d283f0a89300fc01d8dd4a88f155c2ae85e495fb0e9457e544594422bec1b88b66a71b4e34521944386d6)) (q (ReplayFast.packedGroup 6 0x28d247bcb45162a0da451f47a99eea15ac47b8dcd1ac23df401e87a891ef2f4c5a2935713a122fe7cc906b14ea2cf459d89ad1682286c1c380dd0a2a05f40f89462912b168c20c47af8d961b4c36189e91329151623d8d12855f1ebc06588f709fe15148f485c1055e026c2cd85e314ee177c3679343068a107c95d949c8f5f225404d91e90b821514157859b26860d1404d85df0d9e178c53b92bb0d86496c3658afd2012527475592fd0c621ebc99786a2912b0abc8f485e3013629dc2a285df01ca17041de86cf0b364d0c1a2810915fa4aeca4e94a1117e1a749978e89112922fe36586c3117d4aeea049082a3d30abc2a2831723d231e406588f709be4c7495d9008a3d3151436191e924b64c76804903ba9b240ec21f8ba886af02ac1ab8125032547a62a286c324b60abc2a2834504ca53447c79009294624a41b48b029deb004c00d808a917f1a8c45f94a49baf017498e488183f6453225ec3cd244d0abe04d8545068a22040418317055e45041fe42af8d3a137c2e086c324b6166c2d785c5074a47a407283cd085a0abc10280cb09fe4fc413284bd112b4bf43d7c2ab112912f66eb87af097a535445a47af9bae3e3c7f98e911afa3bd43d7902a9baf22dc93d88fe855f026c2cd91e9085a160c1d2808301021b0c92d869d0b82166c3658dd7282a14140c782aea3d3160c8f448818d961b0c35182eb1982170404d834501061e74318854524b61b3ca5f85e30bbe2bf453b83fd28da50d41e6842d03c2136c813943f110152fe04185c10f3a166c1fe8583184a4fec2f24de1a24213fca1e45458d8615146f0869d2867459425c4de18a8a535c36586c30d4613ec2808209051a50ca6b7c929297e15f41f48d6f03363782a4ec5df2546288aa19c09b14ee4d0c36a86d30d9e12d41a28163270a527415481012865536e0fd89cea9b340ec5e654d78a8a12e2a67c045228152fe9ed8f74a943010c9e753db87d23dda9d1c577077930ae0b9915f071d29de02d94c494e31b2c36784ad03c213624d8c0ad09a2064a494d4a1145115f66b5819b1bb1151618b809b07ce0fec04183f91252082436184af22c214dc27d869d0102530c3678345270a0a3415d86d50a8a039421b93cf185602b417982ff0a3915162cd85af00d617142f293ef083215f4234810104ca4f3c9548545149e41ac5a28a1b13622d4c37193a293e329c453b836913e115162a28f74a55344dc9ed902508f63812494c09b01021b3c494834529a627a64f494c49253026c084810107f2020c04086cb0d860a343518afd298a533c17294211d9224a421b84170a0924a6365809b051a042404081010d861a8ca6283f927de24a22a2c5451f35394601f92a88a8b15bc1cd8a95075a394470a8e4d0f2218041098544a92306341b153db88f212146fb51379bb244dc7e453bfa77e52fc6cd53bf88f212146c9535f820a026a95dd4a324f62dd24f4c6330c624fec25945558d961b0c17586a081370a4404d4489866e27a2070c6cb0d861b3c9af409b8aaa026c2448209051a042c07094c50479155604d848904120a349ad93e10d961b0c3678c0118a6155408580e1298a4aec1db931d26224d7c1328363297628a4581836916594aee04d848904120a3408580e1298a300436586c30d9e4aec9af535b84123f2a95dc5af062e026c2448209051a17141a28c530aaa3f2c95d93db270e4234a5d906b143647cea5d8cbb1aa2066c6cc823b1b4541ae83581f506d2453458a506b947e45340fd8972897b1ba425e9378934f0da458949799a663a5c11d8ece8913026c36586c3091225e40e286a10c6212e44d38c01051a2bf48359131901e3d5a4d3c6cb0d8625e43508631038a026c13582190b4a0a343678c0115fa269a4bcc97901361b3c600828d15fa08f410b858529324efca3649798d9e12242e0859b013630041468afd226225e431889a7a3e650d24bcc4890d9e026c2aa834522620a3457e85c1076e166c36a86cb0da61b0c35184df26b6179458e931b294625e44d3535b8d961b3c2ef935b2921535647f885f0be5269e2f28b750b064c42244c4890d961b0c35089a701361b3c600828d080a160c9a594350479269e24489a6a937058c83549a7838a1b2c36186a10c62026c600828d15fa269c835823d29331614118506b8daa1b4c36186cf27aa0c4c97e858520d609aa4d3c6cb0d861a8431881c50d9e534c13582170b4a4bf49864979a4f6449c18b880f066a0cdca0589a712f147a614685e4a29b47a4a494489851a2bf4244823d042e1614a3694510461122604d859b0b820a34244840715fa1e7400694c52922166c146848929321792494c3450d9e526ca6584b3229a24a2a69c2e7293512261a2809b0b36170413294d1062e0a3457e86cb0d861b3c6008555257625dca5d9491062a4c6c2f293db05ce50642c183ab0d46137c93d94cb08ae12243e8878d134b524c1cb8b6317a5122651e83691636122409989a48be717cca4954d1854e399a9add35b298a0bf497e8a23002e4cbc30c54cf8d9e526aa65c3452983309c259549b868a4e6425954998b061012a48cc010d9e177c1a283150556086c2b2543585ce526a95dc5c129964aeca62530d8b0a4c329afc3450d420b9c18a52c182664d7a4c0d0eb13020942768ced11d3608ec69b48f78d961b0c47b4555840a) (q (ReplayFast.packedGroup 6 0x1f9c61487e504d232b25edc567020600cc1d88c990a96103c8908c35090a2f6a207c5150a22130c64787f50f224184206840f195a026404e82679852099c62a44f79962040c27b4bdb8a2a1444289850f17122f6c5f58bef079a12bc1fe47e58a22143ca7044f7988622143c886f90f361d3428a8513187230d427b804f00ba1ee61e28c8a89ef159c01f83b11932010c44287970fce1e4483085110a1e1ee4653847f09ee0654a1e47b98a9e15342a585150a22010c08f91210052130c048840f191d0ec623c83b1226a117628885130c0211721d9c5150a1e114c3dc83ac8207153c2a685670a8e1444286851307ce32041f783e9183a303c6518c8b25e24d1c02e92a3092e326423c860108ba1e7c3cb87e501ca0ecc845802b007230d4614810329bd1f96043802b076513d628885130c0211d427a87e508b9538e2aa814689eb1444287868108ea13d2a32c0a50051040ea09810328c9538634084f4a9bf00a40819068a9bb027c0529064881b145428885950819536604c840ea9af047c01454d58de64302151c6050545534e2398a948a4f080c2935469a8d22dd42238b6ea33316e48cc50ad83f201dc8564c31815e30c2a63c067298d4eee9dd8ce09257261403b892aa98f162c1f053b180fa01ec4854621a7624e9c5568621171d52fe03b8970a74f187c9d354b18c26183c36b464d8c9a1b5c30984aca95f2ee45598621176d52a64de807712891ee63dc8794a94b182430386d6a4a307fc3739251072d460e0ff8443230552760a0814301d5526e1b0812b0cf219cc234514381ba450a2e8c5d104462072a48c6ed040651ce1cb87871046514a857c13302de42bc249438f8e621e141c751c58dd6080c22591c4a8db0e5c0e987870e5248b2a35c6ed0402481c0b7515f866a457aa31c5bb28d503ee0ff80faa8a7191432e5447879a42a40f4843aa88b07fc03b80fba4c603ea8afc07724a6457c85e543f82b2191437383970f0e1ca43eb8823260a496423e8658a6ff05649bf522d83f248b2a10d15f292514a63748528a82b0f346ce54098d7217d2294c20108a214a29f8c33921794f3e010841ea7970e2c1a2880f180e30f29e2c02522194e862c386d6a6a32a449a853818aee417a9bbc47308fe40929b9c21705154d9e8db8314a6bf12046fe535783fe0e529a8cb3906ce2c229a5c6e30be940862738459204141fe83f813aa66307fca15531d8c1611a2986cb7d128e2e3465e8b308113022402b805d08754bce19b942aa57707740f180cb261251540a180dea4ff012c1dc51e98b4e10628eec6cb0d7e17f2654c6e3089632a28edc347212d45e6373917384064712885c98f1eae26744074c2f985e4c2428545e5874a179252fc36b14bd2f8e5f19444850f0a1c53b4b6b8dd21b7c5b55107890a344a848cf471e620fa479d506b8ae24bca3e3c0350f8d40ce27090329f3b096ca4845a58b4a4c326ebc573298d35be2d78e6a972f1b94a294b6383f251ca57ec6e316c527a63369376932b0ca49c048bf8caa4f2a156c6730559225633693a08f5f19549b346d38b164d2a0e2c44f23b503861c691dc8137026c07081c5051a29dc1dfc6d31ead0716070809b077e155477a86cb0d861b3c3d781c50d421a9430d863124fe12e428084fb096a11bc44a808b221600540649331051a52a4a4d8dd7101e525c45f8d6f1e8d22fea578b78912b01749a847af877e038404d86c3097245948b0869d0eb20bbc021948e8eb31a7417a46d39d2208e476643bf81360efc3d78083038a1e721dfc6cb0d861ebc3508631038a0efc9af829104d60a3410c85a515fa0ff42f2c5830ac90efe1df857d8afa1d645a3457d866e0cec4d643bf85220a3457e809b0102041408494c302020fe41fd87af01c2020c1f3826b077e16942f290b50afa444c12d94208afb09ac2db86c30d961a9426f857d278a3d1ca0c927b1e7e424479d457d8daa1b4c0f681510d861b2c35086310c3601ac33e82bb0b8a1b3ca508b9726ce2d6426e88bf0afa3d1a3d7c09b01c2020c36785bf0b822254318879d0f5e0a341fe8afd0b0651b49ea91308f5f1b3c04d889501021b0c34e91650f5e0384259936707f218c42df859b010604140808109051a099457e899505da4f3c90981bf288e413c51149958d964dcca109491057122562df809b01c2166c04180810d961b0c351810502020424146826505de0bd457e9421211a22541fe85830bca10b405881ad2941225636585bf051a2bf404d81090202020c04080e105de1b0c35182f5211a4dcc10d94c307ce0aec36781470a0245cc259849b26ce203c7b28e431ea23cc42b887a988f239423acc33513a5038614880e08aab004400c808a855f50d4883834481c31b2c36182af0d420b9c070809b0d9e4d0c1a293410116530c0649385051a50b413540e1855e03842f18afd077f026ca548105043209aa070c09b01060204157867d05761b2c36186cf01c20714a6186a1286a0d140b1943907fa4a841df9029296235f474891791fe5151612187530f0d038604d808107ce0abca538555062e01ac33e82bb0d961b0c2e286cf07f60fe4350861b068a530c07094d3270a05440ed81e902b6058c9e284fb27e222541468afd288e465c45f857d1f5e3a046f68545200515f63d4910f0cb620ac3ac82450f8615f47ce8fa5084a) (ReplayFast.packedGroup 6 0x10ea003c007194513d628a8511174911965b98955089e2f1a003c50f000e13d4207c51117890ec621a84370d9e00ae0f484ac800f00ac65892930e5e001c1d88435086e1b2c0f184dc800f4a4c015840f086a4a4c1d484f5000e143c83c846511ba4bf2207c72f07ce31d465883f507f2320460e856f08fe103c653472fa52600ac27a872f109e175c1d480070a1e41e47558c3e909f144c2878435092e2ef2397c84f252613d401580070a1e41e49d683a50e5e4194a7b81e3120a19b426e472f89ea143c5ba802b0d9620ec94984f520f24eb424e83a5233a461c2eb86cb09be31d427a80070d6e07440e4850f1d56142c51e8b13262a4bf404d861915720a5487b836d21361cba427c4f5096200ac427800709ea4a4c28793ad074a231446e94f6918b13d4949802b2442213c365883b0cfa142a427c007005613d4949850f075212c424b8465086a288c2eb92fd118a213c22788fea443467490e84970961487621a84370d9648728cec4d509ae1b2c9104beb82662faa628cc5122b1461e0c8919c97d707440e481d506e2069c5f59186a527145428784f5174d31d627a94e4987f119497e4beb87de31d227ac4f519621444289929317ea2fac4f1861f17ee45845298133187e0ce45ae529389ea00ac65885130c9a1de637884fb28c227a227ac4af29d6001c1db8779196214449498c8109f611e45b98c9907d213d23bcc007095e53ac65887790a564a4a3bcd4f129d600ac0038cb10a2a14440e494f3117253d45d589d311ca239c5208bd702664e9c27994f70d9e1b2c97e932908ca186458b82950ef153de21a9065092e0f5c0f1867109b953d630f8c0d13a953ce5e4861f179553c625794eb196253be5bc861f16f54eb69d68434a9d712bc5b894e1976e30344e4467592a2113c5da46718ce219d42b2545b8d7607244e48b3d177228dc19c945a9893175c832402b80565384a7584af000e0edc658929319022cf45b88bb713920ce462454eb805632c42878ca729d6320423f8bb2a9d700ac65380071962143c5d9879d0906012c61a54bd8ae211d434282df297953860158cb10a262cfc5ed8bc113960ce4a708c3ea9d319b435154e18906329a624c3ef189131b619c8c3f8d7607240ea86b1187d2d5635d851103921ac45f889dd18da2d52645cc8b07d23202606c07d1819537e35d81c90d620ce432e8a8929254a96072843aa527329c23f848319020eec61a4c0d867631221d8c3e707ea0fe460e8c81193200cc2b783b0805700ac288851320f230345dd50798a26143c5de4c0d805632c427d85130c9b2ebc5e1861f178100ae00392a50056193420f800f181a417c6404c0d8a22143ca6f464d80564a94606864d190f02b420f4c498d7607240ea86b120f130a6367842d0959303601585110a1e14b45e2464d80564a9420c864d092e30340f586d508753036326849b254a14340f680a9265d1e7e18b8329212e2bd2326c02b254a32c428884190c9a11e45d8464d8a2214342878c0d08ba321c5e283e9095e2dca22ec49f085e07b2015d2a51962130c26594e11852105c949852d0a5613f464c847908ba1e7c3cb94eb1932303c1d380070a1a53a4015905703da10bc21884ad0c9a3122015ccb10ade00ac02183b129db0fbc60e54eba11630d2949ccb129c2130c94994e4a9cf0f9c25c4c29985232c2a70c4c3000e32c4a7094e7190153a60098025028d501e00794069d573aac46254e7a2ba326423e8c34a9c35384a72c50f1765538600384af076e3202952ccb1254a1054614c5150a1e2e9c27d8c2917414a962d185a7000e144428792a5076e537e2578bc4a54b32c4288850d214614ac6078c810dae12645d8929388f23262851c5110a1e2f1282dc49709864cbc2ac846898ab09ec3694c47851a1b4a5f5c5110a262faa621c0450f3930a65d6861f175520062cf85648f7f0fe495244f7806e104a1cfc5150a2202742cc839e82071bc492d40078206001c27b8ca28a831bc429844f787ce152c27b8c9900120ee227bc3e7077248240088c1d221a0fb427ac49719150f1600c814687870fec046404f808a0fdc8df4007820632c40278c29000e329c2bb8c4309ee32b41e1804b076a30d42418b70878713d464c85150a1e0ee41e1874b0f76114c07a8c1d07f6328a1e1d15918720aec82d8c34800f15dc62184f7195a001c8ac8c3905760b3461a8c6100960532003cc43006e15dc65685670a2a143c3a1874b0e8e314437c87bf0f761ffc647845301ea307402283b90aee32b42b385150a22144c1fb8c8b07860f1429f8541000e16d4231867d2526326227bc037195a1454289819509ee1d0c3a586f90e2202f46198005183a0f140228c8b0f730fdc1dc44f7806e428c63d404f820615dc65685671962013c0ca84f70f72329a27bc5110a1e13dc63d8683179613f45e847b98a22143c34084f90fce200413185b50b2e3152027c1030092310c2bb8cad0a8e32c428a8511009e02440528c8f0b2a0e7c83087fd21d231ea027ccad0a2a144c067828d020a31ec60e90ed04761d0c62386f921961b4c02787b8a9b30b940475135801e0212081c10319012fbe2878bdb16e212bc5d94bdb8a262eba3f2c0470c5a051a27bc5110a1e13fc8b08bc48767145428894d8820732c427b81030ace30745ed8ca708fe1fd41d9879701ea))))) (q (q (q (ReplayFast.packedGroup 6 0x12861338bda88cb0ce49b4426784ce1e7c47d91610f5a099c250879f11f6001c30d84650d9622c429b81d912921c9c26c860b221a009497e85790c0d252635d851103920754358851311664f744f148b18f3e23ec13385110a2613ec5dd446591f61e7c25082670a22144c232894909f622c24a4c46504ce12843cf88fb000e1434298853703b207740ef90650876529425a83a7079e0fd430388b30cda105426c93c50ac922ce288851311632d7419c89e28c0f001c2ba941d03aa1ac42898ab5167e4abc4e5446591f61e7c00384650aea46f447d80070af215d4a0e84a104ce1aec28881c903aa1ac42898acd279a278a232c8fb0f3e099c00385110a1a144c4a48b5d116622c427d877908ca105429b86070aca07742c3843a92931aec25086b1000e186c32c882b0f1a07241cb492386464fca47dc79f04ce144428988fb11722eea47dc2670f5a128413388578a262cfc5e1940313951eb62898a388c13182430593228caf06448c3846d0cad1e7e13390788e6f064432bc67906c1128613385131781119633684fb0dae077c29b439f86ee17da133c511073e099c5e4442f87fa310c2024267873e428c13381dd000e41bc25790f7085e099c0ee906f095e0e7c07284650942195c1f4808d182d195e0468c1489430fbc1f68c7c88cb001c30d86bb0a2207240ea86b113822524543807726d110be13381dd20de14dc257839f01ca07ac00385110a1a10cca528c3b08c90f5ea768c80873f099c07281eb03ba001c30d86bb0d6e14340e881c903aa1ac43cf94a507ae41bc45c84af0a6e13ec87b84df187617f42178435093a42dc1cf87370cae302c48f844f147d10be00390f7085e130c6458c2716f62ba44de8a29266a2de21ebc2670f3e0f5c2508499194512863cf826707ae128421a8415074e194432a86c903d6143400394a501ca078c28784d91876215c63a80070c361aec0e481d50d62143c2bc85fd080248d40358aed0f5a273a42bc0070a1e43dc6458b7489431b242508c3e87af03940f581e90a1a1b5c42b83a507ae0f34003850f11ba19c42ba85fd262a2dd242bc4ad099e10d23cfc6cf04ce07a421984ad000e182c1d484ab0862176c2ef80e503c6215c45c84af13d21e7c64589bd16f228a44918b7a90af175c2ed85df000e1aec0e481d50d62143c98a923507672dd430d88dd14e2273a133c0070c361aec0e481d50d62143c3e082670766215c1e6843708760e9c20a841711ba273c5e788fb0c1629c62b28579080201ac19d936891f7237436783a7184e29c42568aed0996076c82b832927d204b40998a3d019a06e242bcca3076612e23d6c32926d10ece651800711f60ecc25782671172186c35d86b703a2072435887ad20ca10dc2eb8497233a461c26f8737181a195e4ea89a112e627441b8910126fa195a3d6cca311f60ecc13384af11721aec3d6843b093a2bd460789d512e626b427993f310ae0e2c5f54c0f800e1aec35b81d1039207543588c0b1486282c50d833906d64d22605c61b02664e7c19c8b490bee2ff61b88af88bef13cc2fb473796f628a44de8b0309e60dc42fbc7370bed1eb600390f70f5a2dec51489bd1247500c59648fb8766001c1338ca3095e43dc45c861b0d7607240ea86b109f61de429b81d90292125c21d87ad26b228a49ee89bc8767001c1338ca3095e43dc45c83b311f613ec29b81d90292125c49148fb9946099c45c83b3000e12bc87b850d11f6137c29b916503be2de43d694a50c6a15d42fe8bd3089e256a47dcca304ce22e41d98007095e43dc47d8af51247248c21d4af5893a10b485b48fb9946099c45c83b3095e2bd421d849d11f62fae28686d70992329a57ac00721ee248e3d68b7891f7443c60543b3800e12bc87b84370ef2125c8ce918709be0e7e4e98b7914822f5c5f58b1684cf1f0465180070a22099c1cf9065086e176c1d28497079a1e7c1d98bc88f3f15e482f80130ac90ece49180070c361aec28881c903aa1ac4640865719320fbc414847b0e5605b44e6439f84ce328c003861b0d7614440e481d50d62143c1d383b3095e0f341cf88fb17fa279421d94ad25fa15e4200806b0f3e4da21d9cca3000e43dc1d984971916248a1d9c00721ee0ecc4914a8786722cca491c51116e51f062ef83d708750ece1d987ad885a322a1d9cc81194610ec1d9850d07de303c64c8c1d08f611cc61a8ca7008614b422e906908c706b40a343b38972328a133cca3000e186c35d85110d62143c3058267073e0ecc206c51117910ece35881d50392144435d80070c1a186c1d98327273e2732193c33b064d0ece288800716e618342ac84b907662732193c317212e0c9c4cd43b3825a144409983b3062e0ce4194909715c90ece003861b0d7614440e481d50d621964414872b02e648b403583b3124643149ad43b3840e431482781b8873f12bc1e689e517fa36748678c27150e2fec57a83290cb2207c3b187712175099e003860b0c1a17fc2888513191e318464c811708c61f043d6840d073e0ecc1338cac88cb17f423250f78af20eda400c3a70aea200284dc6c30d82511a83bc1d10392144c59f8a3913960ddc45391ed0bed3aae0c58028996314542878ba698eb23742b24c3f83c610bc26e4905840a3f2a47fc32920ed1a3e3478392918b47b41c9484fa79e1592397c3cf0bbe) (ReplayFast.packedGroup 6 0xa3436989a3068e0aec079819526120bac3d449b39e5a3d3423d8dbc934707849fe91e2933b0cdc9aa499b93da0cd45b4494988ca0abc06583e701e6065428f857d13363d5c1a382bb1afa02ec388874b22b23a423d4c9491a8e35a46bc87a91b0125266b780bb0e261c443cd874b22b239944a483ac933706548058d7f1fb602ec38587b708a610947fa8c3104d525d601b8c5092933a543268e86922704040f642af820a4c8490483df040e41bc360926908ca458428b82af25b6156c4008555011648a423580df00b2017436292451226267488582f5101e18847ad48018aba153c2e1455b8ab615342e142afa4120f7c103906f0d861b04232916104d630c421c8c7f055e40ac8048fbd1fb20fa440042af863648a42be82af1ead1936326845929e5248e10c937287bf0a3410380c7001e41bc361846507be10e420f8c310b3e09aa1efc20708ca41bc36080c70106010c1ef892300224bc42a9846f11f612a2491c8fb09550f7e1038083001e003483786c30d7e1b04232916107be22cc041801108d6010c02280c7068e0d149ec930903c2244c8c882fd0a8e154c31a82f292270d1ca1a8913165a2dec581836b1f1d244e98789970c9a2edc59e8c71139123ee0f081b8916715f47ab43df87be0f8c21c8551083d215e91386d30f5d2006a778b708f930e3437985d90dad1eb6154830c8f3f1b9c0ac907528a51c168f181b88def00d40cd80bc8d771c4c40290e88d6f07ec0ff89128d6305648af46ada8c61a82355ca37177213c45d9468b8426025c37b4607802e44d22f0d2190fe914ce370832f10061e1c34587848a1b012406744f58da603bca6344bf8a5242fca49445d830e081c27e81bc881f139c41643b3a46e061455392e703790e7e3ee87c884cf1ab43558459092612fc3ef87d483ab1c140b741d1871a178436b41c9840a032c0df40078a2a001c1338511081e0ecc2898bdd095e2dfc5f08c0d13b1001e0e883b304ce001c0e491611172061c30486bf09b618d42a490c90fd1072613380070c361aec28a81c903aa1ac451a89c717422cec22e8baa83a3001c1d985130d6207240e885150d6e186c133840f09fa13ec1cf84f5145625d46068a4a89eb0ecc27d853288bb0ce49ee439f895e2f7c5228bd913ae0e7c5a5440f881e099c27a440f8766099c003861b0d6e14540e881c90d621174207850c8a67099c003861b0d6e14540e881c90d62103a286c2670a2a0ecc51a846589fa4c8222ec6f109f614c2207cb3b175a271c1cf8ba0829313ec0a4418f831e3aaa206c04128c90f5e338880109b50ece658826784ce328a193c6ef0c69099e0038267081a0c9c2878bcf076618d43778b43179a537c4e743b384ce1b0c289850f081a2ef4207849707ae10d420a8007179e237c19386bb0392075435885470af2322c1d9440f881a099c36086c3005712e425983cd005510361eb8267194614ac29786f1064e1afc003861b0d6e07440e486b10c6a15e420784af08ba1034645849724ca11945eb89d3168e2edc50a85f714811196a2d8c81194e11cc64c445d9946001c13386bf0d8e0c9c1eb86f10a5614bc911840f095e18d42bc861b0d7614340e486b1030e11746458b79165a4d6456e440f8a262f045d788570f5a061c99191df037910365148b2d16f626f41cf8b7087af099c20786f107ae0c5c20680070a220c6c651852b11662d544919097273652b45a0851106721e7c4f3836b18f5103e2878511081a0f5c19b8b6087af0f5c20685110a1e103c5b043d7881a144c28883d7081e2d721ebc2670de2103419380070c361aec28881c903aa1ac465184af0cb218d441585790f1a11944d98b3326d201ac1eb446583921ac41cb440f8c0e001a1bfc2090a650c9e28884651792103c003861b04ce183423286f106fe144419388fa9247248c19c83231335248e4d9832915c923ee00384650a22181c5a0479f8a22268c6368c9908ee329a1bfc6bb0a220724358851317ee2d745fa879f11660dfa3cfc5110a260ddc1b58a53208e2c82303c61b0d7607243588adc881f143c20784658f3e099c35f86c3000e182c30384d903c2078c21d86c10a26143c5de846509511e7e13386bf0d86001c305860724ca4c8c26c81d903c610ec35d81c90de61bc429988b10f3e0f3447d8a4312e6282c50d8a4106720dac63248fb800e1e7c30688fb212e0c5c4918949176e274c9f58b469293001c30d86bb03921ac432c882b0f1a25244e889ad133e51324a4c0070c361aec0e481d50d624da49cf806b02660f5c5f7492393aa2f5c6068b7a91f7001c30d81c90d62525c47d8bb913aa2f5c579813306724fa247dc0070c361adc0e881c90d620ddc47d8923176e17dc4e949238d76248ca2d48fb95d62bc4a01899891630fd487b46078c0e41e413380070d32181c27e879f97b6144c83b8bc28c0f099c003860b0d861b040158ca30a561192015c02b087511961e684b884cf119413394e4894315d42e144658942181c3cf826708c91e7e651826717dd181e133860724b62542303c2670a2212bc30389dd171230345f84607895e181c26f8267000e186c35d86b70d6222e427d879f145a26fc5c78b910676196441088170d1a0ddc598479f84ce5382303c26722ca2544298826717de1196003861b0d7607240ea86b113922cf45db807908c9)) (q (ReplayFast.packedGroup 6 0x322c54d4145828a23041cc83a31ee222143ca87ff07523e1c2058f9308f22342205c55f0a9a18f41d48f87074e3dec1d18f710cfa41c47c8869d1f1a31348214399828a230401383a3002a0e9c20583991f4222143cd874d18220b740a58de48817009c1d1801507523ecc442879b0e9a304416e814b1be50e660a288c11122083c2af802707320e8c1d283a707520b4416e8eeb1baa36bc6de8ddf0ae6221415b82b50f221e648c38c2705fa1be446c88d51b42116c2c0916b08161cfa0a2c8c10e0638744638e53074a39c41d38e770746399401380151d9a351c04c88c30dee02f40a28d9491871c2438990610f360ebc29d809911853b3638182631c39231e1d18e650072098c6a34703874e39dc460855f004e1c0c3b090ff06920adc715834b1ca51c0e1d38e770b3202741d28e710e06230e20884251cf923067a982bb0f860e9473883a71cee39f421288c11af2232a460d11f07ff0e8c1d2898f07fd158e153830f061a1b2456643ff87fe158c42ccd2f1d9a08ec74843ff9a5e0ffc1d283a9184e230c7e388af10b2231c0fd943f11813f1e11f8e909ea70e8c7de4eeb804e00540a54eab83f650aa728c5cd0b9638c64448cc9119536ce0fd8335292536061d183a9132f265c7e08dfd08f640726bfc6c90d4135e61d283a714452f6e1d283a71945241e27d8c4c832f2f6c0cb49038dc6036422485cb21c123e61828234913b227461388f89203309c44c487b90f6240c374890690f71b8c372890090cf219c613887a996b1b8c8564c4d874e0ea46264ca780ee32d2436c879194e21b26b7c2a705dd343e7c58f9508e63dd2393c4fd0e4d22be013801d004600544574cc98bc60e941d380ef087932c60f081db0379329e42883e7003a0e8c00a8847010e01e46538cad1a1e11ec6674cad88ee11cc6644ca787460ea46668d2709023432393c1870e4d328e2eb8434993303bc81c4c8f830205040de4c8b86ee27ca54dc9f3283e2a6a640c4f3147931f61b5911695b33d2c74282d11f092a6654c82df032d2a6654c8d9b0592362254cc2c705c238c2293ca99154a2b641b5852698f71b5c2678bde98eb1a6c34a86d698db3704798847b1ea13186153834698a30634a27417582ea1e1a2cdc59b0b3a1b5a621c2d905a23e4a594c2eb068d297e8068de91fc639f43f18eea9427509452f8a1306ee2ca252fc36914bd30fe0db9320986b05041794c258c1611ba60ecfc71bae39a2073c38d01ce02b40f64b0186f22c0260cc039075d305e2618506982b36641638e2e981f4bec1764c0d807a0eba605c0c5280d094e1a58c1904a52fde34e84a097eb05649c7937e8f47175ca1c4009877200241db43f188964dec3f787a308960fc25f8c65527312fbe26194ac97d70f349524be18b4e132420f4bdfa96211ba5eec4c308dd2f6e16682df05c636aa0cbc19705960b7478341979b9e0b146d9416b81b214543c3878b0e521c640eb816b032e03da5ecd17101f12eee1b4917697130c842f94b7f8bae0f6421d4b69a90e425a31bc5490c6d281e95081b893e727cca0f947d140d2d8637687a896bb0264956451b8a3647225aac61105712d2e2a585c296670a048654b21a46e0d84339863c838f082405284390d861b542ef937124b503f602194d681f303e40e380fc95eb1b8c3c3878910462034579d4090cb91cee1c281570e752b964e78add9fba271a566c1e106c106a6370817d09d606a2543c64f06260c54155834694e319cc9e94a53879a288a525c5472295291619b90bc92eb15b44ba453d9ea614f2515c5df2545279e198833b1579278ea5793a7275d2776a568c2693b30fec904491385ca0d1a457c8af115600a242ec85d10b600a247dc8fb27ce274a47dc32f0672261a3d4c1710cbf07ec903456f8dc21b9c5eb42a3822e0a8a232c59f083d0f7ea56927705dd0abe232820720de1b041ef82af0d8e145c2b7865f019623ea32fd3c3095212ac02e8913024e503c8f1456f8ade032c2329321040e41bc36083df055e1b1c28b81ad0f5212a432f856122411ea60b18345101e356a32fd3c3095207b408f80de8adf081c83786c70a2e1ea415d89dd13b2081c83786c1055e0f7c363851701964f0c13593091d92086408081e10cbe15bc25449dd820247fa4ecd161040e032c232906f0d820f7c15793c30d8e1b0c934880113ba01744ec8c8323c6032c08082650162435a4eec4ab254a197c0f081e91906099405849d9855e0f7c103906f2136022a4e0c5731e611ea6232820720de1b041ef82af02ba49a48b08e9113824b6c3d489d78ae615c47e447a9a2c249a44e088011d22081c83786c107be0abc9e186c701e6065428b864d01221ea24e0ce91006e1194103906f0d820f7c157815d01e606547e390950e96268e38880ba8f53415c32f84a9020215be02e91e3094607b20aed2090f3a0fdc2a5815c8ab700e487742af87be081c934846522c20abc1f380810f52450496d855b1002478c2b7464d806e425494580b68adf3ef4326856f2055193607981950c9a00e44a4d255017519362be80cb1b02356c1a382bb28aa11ac6bc8d470c9a39423d4d029055e0f7c4a4857d07ee02041f381051eae0e94103906f0d820d1c1a287a903d2038c07286d3184a0c542ab82e50e091ea6103834520de52cc1d286c70d8211948b0851727da) (q (ReplayFast.packedGroup 6 0x228a249c849004a006c0108013095e233446988e510ba0ca40fc943f11550a1644b88c901b214542ae8021083a081c28b838d004a006c00986c30d960a1492e947b119a12bc42e88d711a605940ac81f90c9611640f6849302ee1cec3ed486780ee05c2429c6652365214610d8f04909b006c10b8013010a52ea2a6c1910a99212e10d82191ccd211e2ee828a90631b9c07d415d808a0572410c1f7213d1fee5308bce8fbb125c62e47d9840611142e583fe8eeb514c976937e8ebb120423d8f4e8ea30b8c61c803b20fd1c9e3708c9107211a3637680fa8c4b0dd4521455f89d213cc2778bfe8a9b086c10c867906c910f626e84d70cda142a213c42706ea0dcc528442795960ddc4fd43ff8dd632ca1d8cf7507d6341a1d4cc5303710e9e64b9492874b1bac3d443a383f650849824385846a4c6a17ccdbb19a507563769172828b0fac79d402781b2111c88893f680471b2c351401d83c220ca00ac2f907520e9c0a29187070a1d740ea81fd11ce1b9400e801510f2219c011912c802b23440a28427246e0a543ae81d511ce0e8c1d8801d0abe009c2a68015074a0ea431d814b056a53046c043b1828a109c33793d911310e8e0fe86e50c8e055c3ba4145828a22921c2c145114a0ea41d3918711ce1d744578339070a239c3ae833903aa23c4272927a870b239c0ea86e50eba00741d183a523ae01ac1ff840109710be63ae833b11cd075600e88de81a314440ea40878c4a0cbc928402380461384277887e8047220c27488fc803b009c00e8023002a21741d283a901a2109c37882f9010e12bc3a842f9874a0ea40688c27084e0514473854d114a234439388990cde1a2428883850c8e055c194887503e204cc0be816f243e1c943b882f9052a399c1b081e1095a1b3c21e88cb01ba09544444087874a0ea40688c27084e239c043850111a21c9c44c884b108e21d4288838502ae0ca444881d582660752043c8bd003a005404383b1084e0514013854d07462294468884b0d1201e40a3868d195a04cc667468d804e00540a3886c8d1319bc3788501246e081c0c286a3184206f21d8c0d1084e0e941d383a922c20ec434640d1884e458434480d10d1b232c43a88d1004e0074011801510ba051c0998da081a3109c393916110ea05f434488d5120e230c4738027003a008c00a83a5074e332451184371112212c068838703e621740ac92b68d131a24468442791d61a3446888e70c3e109c2af854d0c6a214c1a28f4a8d1b0e941d48c270d191c9e0a283a7075222948c388d88d1b2344473868d11a2109c2af854d0c6a0ea480286898e4e4122213c8d10e4e1a24003855f0a9a18d447383a5074e0ea447588d90db6187c33187d908b2235461383b11132232c3ae83850c8e0ca42138d868fb3001c47383a5074e0ea47ea8c9d084a232c5ed83b111c623543ae887b0fb24962393c145074e0ea439346898abe153431a88e707460e9c344868d1f4d1a260a283a707521a24393d18711491a262af854d0c6a0ea41d387271fde0e947e683e91fee1a2446c88bd08b212bc46a46898abe153431a83a70e4e0ea47f784730a061a22393c8e70d1b187c475468987460e9c1d48fa31fd611e47fc46598c8e0c8c32c440f8de214da0a2c8e7113a1b6c332855f0a9a213431a8383074a0ea40a2868d0e4e234446c861f0a22139c4108c2711aa19148108459081e40743ee87810a5620c443d87fb0d12238c2e285af0bf92086468889d028a1a34473872711b2226432384e70db61d7419493d11042205c9da88ae8d1b239c44e86db0d1a21e443388af06d6214419c81fb23c24f420a2c89d11ce0e941d488d111be05146138ddf004e00740118015074a0ea4613889910ba0ca45244c4d8cca080c63e41458966051244ec84d11d520de0ec86bf0a6d1a36426868d0cca23aa346c84d0d1a23ac27988d08d1b213447388eb11a21b6c1b8861f0d1a20dc3c688a7115d2136473884d120e313426f8d79115e07d41b48337224e22746324d79909a0ea428c88748d7b191435e882c948b1b8c47f490183f6524a426c8d9109a458448088ae91db1b9c476490191ce1b9c013801d00460054468887510ba13a41b488ed86724b0243dc6e3074a0ea472887fb0c8a191c48088d4909b21ec6bc829111fa239c45786e5109a2f6c47693f70fee1e345224d7991be22bc6ee88e7074a0ea4468903311aa309c6bc88989bbb13844684d79864649ea43dc87b0706239c1d283a91af2234446f88e31ca2236442590330a1e138433390f11bba23526efc647113135e66bc88cb0a2a21ec1c188e7074a0ea446888df11c6394446c903309c2111433388d526f2377661387eb251222626d0c3a5074e0ea46f18de7084a377221ec3a5074e10f2645d1510a492a6e13481c0908f07c40fc884691eb080488848c7854e0bb244ec3a507521914323889c9187144c28888f49183035c07b4867874a0ea4322864710cd18161bb81a8854b1814152443d81ca10f2448c0d901ae38c240cd2ab26ad1d76013801d0046005442e4751a6c2129a0d3c1f502fa069a0f3c1e70dad093601f857304991cfe175814a849b1d4412642a5822e0d2c152875d21fd1c0e1f484251832424c40c463d830a0d722c0d00907d23f6222dc2d1182105160a283e707fe007400a808a88170b7c16e8dfc8733) (ReplayFast.packedGroup 6 0x5413681c501d508360f88522835340ec5ba41a79bea4a920c0c3392691045e2e5938a822b1b6c9b240db8c162d62051c36728f901ce0c09454804b07d491740218d920c52001c02110aa036c0d480250dde000c2df90c70522086413580b311ae199c0bf850f0bce19f40e28387041a2124455884501ae08048b7878b0f061c640eb877701ee42e41a9807300da21dc08a82490dfa16ca012c0db042e3ad40d388970432036c0128e1510aa086c712834f069a07141378271000606a48b088ab11ba080c43e4025838a089400180a30196086413585af0352092c44a81a701e6215406d81950ac2086c012820d042e08e414b8bf108e221447c58edf1ac20e8408b8249006e4b5214bc1c51126227c2e6886c834f21540e281a70492028c07980db0006065410d854f042e004c06582231d4a38246a682970c9a15cc44341a781b6071410b821904463a7a06dc29b034e000c05180cb0352086413585af0522086c73381c5114622ac47083670b9a17cc06d888e8537028c12581a90432000c148821b1cce458445588a306ce223c04d887b04f30394832424b802a06a400185610a9e15742ab904f109e07de27f81c8834f000c0d491611001036e00181a90436085c18b82ef0d3a203c828830c814722ac0518335066e218a051c849038a035c01080a30d1a01ac06d40a3909206a414d86ef088e23242df90c08043237400191610351000e43881c5000609e40fb8003800608240d486f10a2e086c10c8e670a9e008410b81a70166173c125809b04d203fc082829d22ca08f475190371d121a4c17580a303da1b5c18383448b9f085c43241a78522000c0d4821b0432399c009826b0b9e137c27d91410d3a22ac47088a311ae23345dd83690f163dd47cd8735090a069a2e7c209081e06a214ec6f123790a6e0e2827984da0a4a139c53703b60c52125c24b11420dcc445424b86d20db444641f7843221d40d44003800622aa06dc2172635000e438821b043206a4733800306d2228a001c87f112e215446e81f70a1e217c0d4867d038a0e1c10d820d042e092c4268ea51c120d3414e829701b617342e7827304f245bc3c581d702ae21842df8eb70ada16d48558805000649e213cc8b7042e38240d4867d041a16fc421886b1d6d036e455821b042e2134752829b053a217c1a781c50492092c46e850f070e1bb48b782790f06035c06d87410c92222475b82171c1215b40d4867d041a21148554889842e382410682691a9a00dc4228c9e84f345bc869827890d715b485541f7840607dc43548878f3a3ac243fc8dd10fe086c10c81a91cce228c0bd887090ff22ac43f916f0f061bb4287821710be0714137821b1d4a09cc5f882190352399c1c388a311a60d3c3a0864511c91bf63ff86fc90eb16fc43a487f8a1e086c10b8bf1035207141c388ab040645bc3c3878b1046075c0a8830d062a0c5c36086c9224e137c351861b11a64bd4472487d8a1e07141c3821b042e1bb48b7878b0f06075c43f874090bf217c45548698f120e5a42fc85510be0da4438485f84323b7a42ac21b043206a473388a2909b088c0e2480190be22d40fe8854835322ac0d4884d038a09b414982190a9e15742e1826b019621a4400484d83520a4443e884c90ff1904a00487d91d20dac4514877842e3962400c217043221fc400826b10cb0414a5d454da5420bca0d4c8e9043608641ae8185035221c21c8c039251d06a60d4837711550c7e0858292835307140d48223063d06a610d821906ba06141af866111121534449889b10ca07d427581a9110e46ca18fc3490a9a086c10c835d030a085c74f8177038a2244435887d0dc20c7c1c8878b0f061e043b1914310ee20948be487789ce21da448c54d112213cc27588ee9123085c759854d043608641ae81850a11222610d821704320d7c1ae86c92705221e2d7929a9107056436f833b0c8a4dac929868527bd21fe2a7855d0432170c43ad45704d50c8e5f884b2838b221c1478875038a221c191887b91ba232422288e090eb221c146887490f3036407d48758036085c0098085263521b6a469169193521760fd833507fd0e9e0ff86eb074d1f6e0ff94928c972fc425a4493866e0ffa1b2cd5119850a160f4828a838b221c1468887050a0a3c1b288490646232445d80d911c2172c8b088e90dba22ac0ff81c486cb212419188c91176036443881f3051e23842e588ab0dd60712142c849110e085c10c828528ae124c47085d9051607741b2449390e2124c47488870646232422485cb03e6086442588ab11460da48d885af04d5124e44383231192112406c88ab114e1e2c38c91ef10b50a1642483231192081c142850111d20d9447084490dba216c19188c901b222ac19a944486cb2334012801b0042004c29c88ab0afa217447288d303fe50fa142c285236a2382191c0ef0bc6248a142c8490436009400d80210aba085c10c8013083a232428a85cb01b20a145f888d30646248c9b386cb02a20784a3d836510ba235c45181f911ca0e0c333817f0dc6520a191c21b042e2fc446980250036008410c801303c607a418a86410d9251ec1b288e510ba235c45186e302b207e41c1866702fe438a142c8c90b96145410388490436085c10c8897050a0a2c0f184930a6a31e436c86bf11d2239445583650c8e07fc191839724de)))) (q (q (ReplayFast.packedGroup 6 0x8e4769503382b21582810c38903d9384637785fd0d96384252cc4e114b140767a38ff999fe0fbc7984ddb8d6e01246ed4c4f8d82313a630c31318c20c527fbc30306893fd646293c69c1b1bf41a24e0b8a8e154c31a46fb9c16109470645998b32027421286fb25213fbe00180289fd72ae493d8a9e891312244da4fe3815600a27eec231045e151c9624fdb82c61954153831492f722744bd4fd980d2217a7eac9230c220bca6a6cb2d03aa2dd263ecd4d18fa0b646f84fcd9bca0c427e3cde506293e9e2d685649f231b8c32e46e58dca1b6c6014f8d8d923e3277bcef71d323ff27c6c5ad1bc919e633c934c9f0f166c33d4f858b1a15927bdc89107c93d4e5bf822e9dd708140dd4ecd9bca1b5a75bc8eb04693ace18286d69d4b082c1a2830303d93a8e2408b4c9d3f2d342428fc49d1304ac01446738b3a19cc2b2451b8a3619442b24e5b8a9611a272cc3d30b1939462238b3a921b07f44864e318ce24fe26fec123221937e66fc848109063cd26fccf2f090a3d826fac47f1b7d37ce2c183e09bcb194c32785649ae3063c26d45a78b4e1b5a6b6cd7108f235b26f1cf7527b63e0a6efcd071eee0fb47c143b187623dda6eec58d0e05376e200849f080d23e62c488f89ba711fc7cd4dbb84420afc308830b0b3615926d0c49b087a14126c3c23510be1bf40f64d8183c635e60ee81bc9aa306d40d781ec91fb23f485b85029a9b31f46c84cc98e0e0d1a659c95b12a2187c4ae4cad9e460b8c6da4c7598ea3e12652c6971245327e5438344993b39342128e4a99370bf495a4c9785b6396a490c85f03d9245e08380ff03d9242e02b93969213248448b890b0272242248bc133026e245a490c911125e04c44904a8b95164b2a64acd451c3600d49654c91815a07b226cc18f09b131f616b82db1d091e863ff87a08e1f1dfc3874c7ba4ca4b1a63cd2cb0d161c2263ac2e31b8d31661718f929883184415a443f888210fc6014a478882291a269c4d303cd30b62a28396985719c426d4c218cda064a603c09911b12ffe73f819d1a8906360c68be7831200a25efc15b02552f6e22681d49777037c0854887910e4cfa43fcc5f29590fc60fe807d07e11e96372820100f61e920cbc19710fe3632044d2a501111f761fa87dc970703ac1454b7f80c6017c0f64b6b83c6436482785db0875002e09486170015117e300845e8bc300cc2f042cf859e49825afc01f02952d365a68b5f1bf211fc6e94b5f88e611d46ed4b4d969a3802272c4e524f52d6605581ec96ab0cec32d4b2b85c6441a58ec41d0836169c26c4a8f83da217c4834891994a2242530cca52415226e652889a8b0732942c1488b994a222a073cca501cd166e652859a9493329463d4a33994a2f7a515cca518e9286665291fc941332945aa41d1994a07424cfcca523fd25be65293ec92db32949834941994a504a49dcca52961248e65294a4920f329483948fd994a3162308cca50c2123c665292448247329409147d9994a1f62477cca52419038665280e08513329414448eb994a2c72354cca50d51231665290688daf329436b41ed994a07b21c7c1f506d2231489e402583ea0dcc1c7802491d33294a5890b291cf0cdc93d48e580824b92471d1130c69183e2a9860f23220c52208c53f0821238619c949091bf2eac4ad8447179d2376148847091b3456401b929491af09ec13548d5866e2852469c93b28ee2532468c5530c75232e198832b135523261b48b5e8bc303d42f0462f8ae20b34317489f913e28ca461c6450dc6418a45ec28f15010cce47d8b47135a0ccc54f48bb89e22f145e884e7176522de5e384e1176913c627884ed09c22f2a45ac4e517a22f142758a3c89cb139452184e3147513c65dc84e31761139627284f1179522be45784ef293d22be51d84e1146d145e1c485170de219bc2c148ab87720edc006854707c1229e06c91c6914b0ccc92348a389f64592436c33710d922866038c40913f282450c489d933e25b41b5896e9137010490548998da6489a44bc11d05d2052a22fc11308f6117a449cc5f057122460329318911f4d6c21c888f14461b0c1fc925a911f03949ad8439145610da446c1910cf24f5a445c7d90375222642f81ba80434f6415386fd0041221e3fb878d27e121fe72d82cf1c4921f6076802890f7074c0b94877802a0974616856490eb033406286b690e31b4c83394c690d70a3c963486580d200a2431c66d0d41160e2c193a0802b0054a314861802a2e0a07ec01501f90f5e00a83d6881b005420646ad802a1ab2427c015109d19c600a8670831f00540c74705802a1c1242fc01523c5215600a92ba90a30054a4e484d802a467a424c0152331211600a89409087005497e483d802a484a06fc01501bd201600a8be69003005454747d9802a43ca3e4c015232d1eb600a883c8e7f005489746a9802a1aa2381c01521991bf600a90548d6f005482b4029802a00a22b2c0150ac91a360ac86ed23551926377920287370e6c60c803922cd173e7108cec8ac307ec615455d97e20d120f3c1e503cd155e0ff83968a470cdc3ec424d88e60932287c56b0e051436021873e897f080c25f4471a62e51a21a9c0d923050d3e376946e869b03b45bf43078ae62caa14dc2030d6d0a5e052850c84df145c3e4424b82b61eb2124c6ed16d508960038c9481d7) (ReplayFast.packedGroup 6 0x3a4243cc879174225442248bb4944b285451252958f8a425287dc2ab28fd3f8e87d85829f631a5c3488ecc9f3f178ca1c43ada1aa3ebc3e183ad1c364ef473a4ee3842e5324771947f00293b8e25086f50b35374617f81211fc607b23f1cfb11f3e3b8c3f18dd0a2e307848b85293872e49ec3c187632513255c54088a7174d412e833904a8bb710dc95285db25f149e60c784dca4df0b7460850af88b242ba7c6c6cf1f1949a64ee84b2a1fb00f487e512f8d6e12a41fc84ac82430484897520ba1060fe46134e9f9cb2367e51986710dad2d3674f8b4d0906367a8efcdc11c860b2c77f45a38b4610625eed32f0ab22f72346cb87137e2e2c3468b3089a7134c8805021824a048481082b28c6f2fdc34e863690f325445da8b3d17421bac43c51a1a68a482c8d04aad937e2ab40988a2c8b4f4fbc49145a38b46169a86ad0d523bd49862258b70a4bb210c9525255958e49ec55044c3898611aa929c5971515435686a8959088e2ea252dd03b14b549465588abb088a2ae2923c205228d491616482df1c5105c60b881fd27bd47162428ab2a1c32dc45d98b3d238a2ed254ec8cb21c22a7263fcc7f2546177c13c523b8c6e1282917c1d1267a0a22911c33927cd48862e6914ca43f10dc21a8d9d03ba07a4a25433186622722909c90f13a211444e7520d957624b42288ab8a0d7151c9704de9a23a442436293209a7b41ac6f447c5807e34f222fcdcd1cae3e6c7c58f7518721f1422f468f8cca1a3a905d345262612048174ecd87163b32903c09b28e1480e2dd8de523f947fea1e8c269f533ea423a8fb0a3fb026c51551ed97c21b5a143c8f9050e1b5a5f7c4ff03812676259909717de309a4cdc99d1335478e261931ca3c336742db4d3d806e00ec69e51df92ae2e9c2248bcca3930614885442188424b1a750cc310e6e4b1a210c7370841296e7508b74948f1f0c7de4a31840a07040dc81e514563e1a517ca31145e291c52d4af786ee2bda8e3cbb312a211445da4fbb8f8611fc74a4a1d9ee21f0c7294a0d941a29441b58a1c83bf077c0dc4e8f9f761f0c74751bd9f561f0c73e51b38d9610ea8d8ca3f146a111451e51ab808a42428d1c2a71f7146867e484831f85467e1538361233b1b2463051998ff650645728afd0f51465e87d88eaa30f1f0c9df41f383e6240a8c1cde510992d2e2ac8b4aa237004488d4db1a3060b741628db0a3073c141658dcca2fb44ac8b94ef385fa1844779517785be1f0a8b9c607008602144268913268145c60ed81b88bc30fbc2f04b8983f62e22382c0030e0945be0fd943ea15f07c485743e987d216623d2c44d0f49183e30b860e8cb31b9c32c4861800621823cfc3390f3d1b9637186e491471bc445151698986152420f801f0a9611ba475c22111d505ae0fc816a903307cc40c40d183e203422fbc1f10bed17b637185ec964306145904b898b9a2e220c4c189293542be0ac90aea2cf1b8c8a4415d93b2057241ec003107920169ea88049fe324f47288b429faf06d40d7889a9de716f400188490e7e1632765cef31fae3b2c80385991fe12a1654289ef06e229ba441c90f12ba256c44189528c7f2d1c5a4861f1679009e0138b9717ae1b7c5e7402792ee208431f8b3b004e24f28afd09704564f028a8c2dd05be370a8a5c0f103d944f65d98ba1088e25426eacfbb1f82120c6ea4fa780063e9a63ecc7d24d944e67948db9090a3d2a434c75510d128869a0905493ff44e4510837506ee27fa870c33513093f3618893d50df93ee67e6821706193a8e88f90ff24f643826cfc4771d463ee220dc419083615445b2c0172195276e19b833513b51226244833506762d9231fcd9f0c7e4932410cbbd16864ea44e7463f8c7e468c3c581590fe62f0c5e08821147128865518379144144e652e8b6706e62b5a5adcb5b06f2287289ad4270f9121369ea884ca25f04940f64fc59f8a2f8a79bcf2d1e6e356c7ac8f430a1e3cf2853cc3723a2429a1c9d23b072544b600180de9f8b4e347e24a11942244b4551836d15f544b697f8373152d284651092ff1421447e4e7911f16851a3e0fa868ea23f2f4451e93eb1765369e9f58bd08d1f1b843474b018dce0e3a401c6e11b4e200a431c6a710c61412051c0a316012c261b48b089f4f1cfc7d3511789da2d22888c1fd1359442e05582609f8b2be450d837116913a7e7e28e9f22722d3287fc51f21fd441e35b849700d144060918a32a1ff1aac879c4ed09de290a617cc2f198143865a489ad14362cf436f91d68a37146c36b453383f60dd429950d78bb25262868cb7f2195031e06080c700513e1e0c38f86a19b07d41cb50bf8da6216285dc6d30801248610281010102020c49050b98282050c01450b782b246827c3c1e503ce06147c34d01a3ba1a8266bccd70f863402859cf1f2157395c11f8d06a147395c78f82391d69427e02194e2a127088411888eb857e23aa83cd31f0da6497c1ee50778992140a44cc89917e141d6104810aa0e7000c0df81c10086217a834c18f09ad353e0f080b10df9352e6a782a31a95418e0a181411775417e1b1818918820d7a82bcb69096541561c586fd005207b409283148ac3055c2b04f7b98a643447e58f7aa09323140a34bc5915e2f145d984e91479411e49186348b0316047de47b9808a1ee2821c6510b1939663288e58a073)) (q (ReplayFast.packedGroup 6 0x395a36fcc1d162a1bec50686df12423a0237dcc1d0a3e065437d8a0d1cc239ec23d8d908df730745068b1f0df52c5658a8b4506d62f5258fc921089207fc9798baa941b1f0c94a928b1ad6376437b80991f49200e15d82931b3a000c30d806b1bca359418a8631124645c429588791cc6200c3e18a131f5e1b7c49048bf8526000c13584a1917e156431884a0917f15d44008635104316ec7d848039cc61f0c7b98dc508ee3dba36fd30325e62852307c34705ce0d14307827b0645183e1a382e716520d1413584b30caa2fc41158ee2804f009c1a344d18dbe41621d6c2df28e902ae63a8e4e804f02ac94d8317004e0d1491393890caa058c90583fb075a200c8ee857b22fa446c303800300d60a3c9ca8da50c1e11bc39f85fd0db222fc059804121ca098c042858d23ee3e9c6a584d1019e06f40f78e49072e1e2c38c882103aa03e44ab482191be20844ab895112ba313449b48bf851e392c03584351c923a8c0e0826b09be091c7044803868a489c1fd857b0caa45f490593892236000c1498d6910061bd487d826b299209f46b2480382c619544018315050608ac6cf48038caa0bf415593fb1d3d0eb6055929b1aea0eb23f1c61f10050eb61a280ab004e19548be929b244e0fec9c482bb0c0e000c1f3829304ca09b46ce8c45299222fc6a383ad21aa3ebc6f687e3090a3a12441cb1f14191c8e37392311b09009e5a983450156181c001929b062e37446278de9004e010487286fd18c22a1c391482181ee035c9ce4723808247746d286070e460fec41086f32212033a410c041010a47dc13180b323ba181c0358821052e39746a590db16d61b64991889b1c92115c0f7839711062e8a410d1dd07f64394020860707ce01ac0678fd7230a3b2c27888211183397c5a1472380060ff42bd873f0e45220e3c587191cbe075403588271182220a72fcb1306d62f426a5c0410c0e3f5c0674027868a0c5c6a58c4f008a021402d860700061bf4630826b285a17f437982610a9245f403580269cbb17f486094169c9709ac17982a710d5352e2bd8345189e45f40018d4b0de617f439f82ab05e5009e8ee8da5000609ac179824705560a9c39f92c70bfa10d436c8e491c12137c0e08fc5004d392649e8b4320b22cea704c29b252537a61478b529ba32d4c055929b1aeb17ec2fc8345000616e42de8de522fa358e77982f297472e8c41088f3168e2cfc8f389ac90432f3c5cb882097473fc446f8b971042358c82c89c720662e8a6b1c90f2066254a527ca4f23792d4e0558293068a446c30380031ac62d4c02283fb010a1bf4075805b150e35d46e880cf1fae4c826e8c345150e446c8868de91f1e40ac80d90291afa1f1c6fd4d7584ca15dc6e84d69a1ca38225a9c0ab16a615ec6b4929b0526367415d83e7062e01ac43c8d7508da0bca704c2932236181c001804104c61bf40758a871ba320041454d75a30e44da5a9d29b01560a4c1a2831704ca2d4c179846d0526367403592a910f1358e055929b1ac60fec1498d9d1adb43548044d6985260d14001912b22e62d4c12c8de49acb200414582591bca3e126b1d29b1a9712cc1fe4d478b82314600a88010b192d4e88d86070006010c89582e50dfa2a660759366875b1bd41a282bb05e60c041d6859b0ace170a527ca4f0f8639dc7498e710a1e351a527ce651f4235a44ba8fbe924324f42248b3a908b16fc42285fc904f4e7449347e38f861f8a3dacfad0f8639fa3aac043036606b4530470b975e27248198b3c8c9b314401446258eaa209c7c840ab81560d1a1f4c1e1062a09ec85a919081571ed400183e901060204084810125360c5c54c8029015607b4312834502c60c0c0828195015e024415d80f307ce1c2c49082af07f63a043e1864d1ac9248625989208e170414041808102121c140968195020210dc14880f307ce01ac8cc851f055e0fec37d87c30c9a35aa37dcc1d1a9202ec384870b0e261be43db879b08a6306437d8e5d2522397a326c8d90c9a15c48184625821204043da808301021892490d00b1cfa23646ba482f8dce1ea23dac10504d60fa613280830102000c0848101020a0fa438288c5005220f4846812d10be24840ca80f325360f9c05883fd24220aec172834505ee058c18184b30986147c3f48c83084620bc3da84531f5e1ef63e18e7b08f23a123dac7b50f7a1be43b487130176352c8b58d6d1ac520be4e48baf167a1e7c5db43e984ca0fa2312c003068a0d1c6e88a9928090fa6001808301020424080929b068a0d1c54c802907d2058c90591ff105e52b417943e981060204001810102120d1c54c802905760d1494d8317028e0bcca6482ff06020aac153846d03da20bc05683e90136163400a43e98b5e0a441f38509051a18941fd8b4d07d227c60358a1313e21734527462587fa15dc21743e987d218947274a4f949e28344e486e316a50fa61f487c31ed23dac75885991db92d4e0f8914d20f62d4a1f4ce4b1c2a392470483e91c993e1e09c813712e51e8e3d185fc86f30de454f89f906ee2afa286c0830e0a23142864a99918a048417946258f863dd20cbca99032d0de63128b4906f2286a312c3730c49359e7848fb31f420a947724d539f0e06e23e2cdb11cad0a8e3e292950f861d0c3a587690e2202e46b382a31aa54a6e3dc83f9148f0d1c15d83e7148e) (q (ReplayFast.packedGroup 6 0x19bc11082bf046208bc7a988eb002e00646104c81847e3a5a63fcd391d723f2263ac595155d0b6e87f8c8117a10b0e63a82db058636aa63acdcf05823c1a580cb2d16f228a45808b0298c713bc93d4c3d987a318a5acc7bd1e51029e0538b58828b3cc40a28cfe98b728dc1b48b3c98af443429e4c3d987a0b1462d4c4da6de3d9c3428f5e8b530d642d44c1b82c2306a621c597155d30be0db9194983703b4a2f4ba39bf236dc6fa8dc2972742741d7484580061bbc422430f861e0c346f281e90b3e353a5bec1e91a9d2db605481ec96cf490c62f91e896b71ebc2594b5385920b846d44b3785c226ea58fce371c2638ec70385991c712c6e0f18068962b0a3c3694b078c5a40d257fc0cd018a213257dc941019d2b3651b8b3d06d22c32557c56d216242524d7c9db135d2a661bf833b11392a4617792cf05e929660a086a8942b00341f1439386e60e4a4ddc68318ad26a62238ac6913b22744bd89bb06d226a21bfca1506fd19ee4e8890f0892271a2d4c5a90cf5295647590d0941f531c5074a4f8de6463a401c8032131293634587429463390c3e18f30944b38fc3e18f2c9443134c0f64a1f9bca0c4a507c7af07ba4c7c2c38312941b178c4d549f1a01234bc1f78fbc894f3d5c2538e90935703bc14543c5801a0f124cbc56b1ec5240e09082b8917f01dc0fc890291270b7c78b44a7847e34ba252d0830c721294253858926a520862e691ac9007310c72982d51d291bee6568e32856f048415b46df98be4312356ca4d16ae0da458d468d8abe13b452c4625a9162d22307ca9706d62b5a1f4c36706ea2c621bfca2515fe0dc45b642af884e2d6c550428787d22e2a0b8cbb7167a25444e48baf0dce42b206dcd9d0525008694e802081132dec59683771451009e4bd8a250eea283c52a836b143d00860108027250e0d1c01082e705760d14013808d051a04149a18171011209ac06d85510ca6382c13093410de24e14337828681b70234082919117e212d4951925b0b021b0c52792a50b6d02260468ef50aea036c0444171868e00841738b29068a009c0468291051a155418b84b9113231cc8708fbd1bf611ec80d40db81362082044c08d05224b6a010c347068a009c0468109020215549a18ef5062e0abc02182e50fb248cc0148e0d14422fc402e8a8724be1b0436486cf0d5a02249a18ef50aaa010c014805d025a02341468105213e12d401081872212036c1bf858081b70234148806b02e2036c7c742af868e0abc17945a79f7a2a5474842af868e0d14013831706020bfc157445f96322d241b48a42877b2dd493d8b2c855f4e54046828d020a4d0c157804506ff0ef49c0854923990abe046939505760a3408280f326860abc13592c7285a09842d486d706fe1bc4312845f0a5622fa22fc1c12342220a1bfc4b9117d0abe0468101021207b4155939505220a342aa93430b5e117c2d3925b06fe040c15786c30326131c2659083132e09e463f89f10b02182a2d3c08d0522169c8fe91a121c1169e046810500d630bc751445f811a12e422f86f123fa459222fc4b5091e023408285a7038246844418b711bc6125c22f460b96fa2e3c5c68b310b9621b22d3c4b5091e12e42d7808d020204240f682910a56182c26684c70b4e1b5a305c4b5091e16bc0468101021207b414881050aaa4d0ca5681931462169e2e2845f162a4aa44e488811679143e7f183e28a1b306c13543e9a4f62cc21b7cafb06de2d9a193ca9126a22aba151c893295905c65be8b8b171a111434640db81b626ac59b8b39166a1b74276817081b7036c93d84e109da2e4a06dcb0706d62e62013c0db0522009c94d8345068e0b9c1f48265064e0ff402282a2864f09941a382e7068a0a3c1488607189e47749a0832709661bcc2fe8287285a2b3418a4327a4162fc4305919111d6151c19343e9804e036c1a382e7068a0a440c4826b00820a8e0428c4f268106262ba85bf0bf217ec82340db804e183c1a283470df6099408081050212020417382bb01064a6c1468803163e22fc94d860f020204240418345004e0d1c17386fb051a02044018b1f14462ca4082850d15322fc4001826505760bdc07983e707f6036c2d383e90a920a8c01486fd03120982151cc1d01220a8c74d8e791a9239cc734850f1d01169e307810507f6009c1a2834700061bec132929b0202042404182e7051a02044018b1f183a0c5c594850d15320aec07983e700d618c404d86f122ca1a4c36b86410ca621dc2d386258dbe3e622d3c8f7221e2834312824487d330745f880db00060aec17b86350c9e169c1f490550a5629c404882a31cc6395c441c88316792c7e0018421015e4a943678a209533020c191876b07f922fe7489009205235f44ba8ff29007042408083051fee0fa40f646fb8c1e0414135860f068a0d1c01380030aea481c41092da8dbf3df46b08c071cad0b2e78182cb1b8d183e013929b0006181c88d82931b3a0d141a382e70dbe183c37d826504fa09ec40180450af235947068a8690070d1c15d83e70b6e293a37dc0030c0e446c149834705ce0d141fe8045010a3834075805b26cd1b7e1a2804121ca098c7068a988c1f0fec013929b05260d1c17382bb16520d146ce911b0c360f9c18b806b0c1e12bc63988bf04ca095412c827f04fa09ec40186330b6e21e436f8f750f86) (ReplayFast.packedGroup 6 0xb94213c8af068906060b882e5004e06a4010826504d21bc435186cb0a6e45940ee8293051643742009311137e28b4653894682e3009c2d783170abe05c4047819715422b244fd842703ea453435c8c65157905c60d4826506fe157c013888305e60f1415d8027035200842d78345071605c4a5a916503023e5414984af08023e7c2978f751f16534c72b452f927644520b8c2690b5e14bca5a8181095e05c4200479fa7fe4dfa0b8d4bb0b163dec0b84181971e2e3459889bf10da1ae40c042a59a4e33cc6828ceb054a3472307d3770c1d1a367858ee71f6a0a947d1402784ca009c3468ce31b3d1a3617291a0804f0d1c0138233a04e40ac23f8fbc804f1a340d4802104ca1e7c11980268c1f3edc23a8fc8804f0bcc18b88d3004e0dfe1af883706b9009e3078d0f06fe12bc013423384660d121bfc89d00fa276a119c26518be1e7c34681a900420c5c119887f096a009e687837f14262274371840107821dd401384f311922c8a43fc4af17e2309c369828d10fe343a119c2f30466099462f8021095e125c98889db1ba63dd24edc89f09e626e65848b3892f752a466b487f90fe34e423f8d108f3f1e7c179868d1132234e5a591208f3f1a343cf8899a05e3f0c23c901e90ff227403e807711a51e7e1328c5f05e606a401083170f3d1f8e72a87c31ee51e7e0968b4b222a4a1425786ada6222c02346c1a90de21a8c336855f295a53645a6460f9a56343423a8d148abf06a437886a30b82000c38182650abe0d122d3ca210525157e87a91650525138e56584e3158912f627084ed15a50e9655b84e1157106a60d4834686df0a2c149422d8c1e0dbc1ba8367164d06a60d483a5045909265dc8b3d06d62c32116c2bb0b4d07264df8077128d06a63f183a503520b946ea847f26bd06a615d87e3074a099418b82f3025a06a40e48141028609a418b8265074a1f8c09681c9209a000c1a286f5045a0e940108859074a1f8c010823310fe0f9c62e898e84672d2c88a422d8716420c32a922717e2019c119802910be292405841c98392157c34684ef09da092462f897b144e285c3d4807d1f763b941a58f0883530bcc1d287e3039206a435641c99f2611fc7b841a985e60aec0a0814304d241442dd85c10fc60e940108003062e0d146f28315045a005438186190352138425e846b112a061c0e48293045200a4203841707c643543cf44bd913238c41468bc7168212fc4aa41a9800617042dd8de504d2414418a822d002a1c0c30c904d04ca12f40d4422d800608b4115885f03920a4a0d4c003222a11ac2a98895030e072414982290052101c20b83e303521e7e4c791bc897b17042dd8de5244e019c2c5802910be00540588e31083212f44f88b748d5b501c1328e67025a0d144dc86ad134e13bc51c8a1b0f3e25ca41ec2a70689183e3078aa28fc70e9481344d198be52b426846ad84ca399c44c828d1b5117ce55c84ef13f113461af835d0c264db21d2c4d1074a09a48269051038216ec2e0800304ca0d1c1a284b3097205040a182e51bca0c5441e8293045208ac014885f002a02c47188daa89e317342f944d1874a0084132834509a20d1c25984b929a22fcca64897889a30d141d2802104ca2f1462f866d0d460d1c25984b90d862fcc00190fb2992396400a43a589a21ab418b83a50fc649ec27884ed030e2f540e484bf12b91f8e1d28345071609a4268904d03821ab4010800304ca445c1a3814102860b9425986f50c7a19545f887e30b360a4c2e18229050600a442f86d7016243e420b8a491fe2400480984791f590e961a2838b04d213440e0812d0d5a008413285af062e0d1c17284b30c7a19545f88b43074a1f8e1348b56874b1bd4149829b074a0a0c36b8bcf118219843f144d180421ab4835834507160c5c1a384b309721bd452b90f324f625e4a6483c521960a3414182810416276c1e684d094af0c5c88f43a593d6300c4b380770749277e0c384d686470c8c1a2455f97c6317c2af8a5d09ce295a4afc9df17651ab625c84b3068a257c1a382690d5a07040a0814305ca2fc441e8269209a16ec0018265052608a4115885f0052005405893e51b57505420c46ad868e257c132834529a212e425980210d5a2fce172940717e22fcc6d4cbf102c6000c2e085bb1bca0e2c149820b04560a0400a88c503da38c40c946ad800643eca6480150d5a3964336924092bf0d1425984b907ce0d1c15d8269062e2d2c6d481c1025a0b945f8895f051a072436981872242309a6d4c6ab1f86344c74b4bf3851a42ea457d3952992220ca5d46ada97625e445786ac96af314c0e4495f92be277e5da8b3d097e25424afcb5717e6257c4ef86e11b4b01dc3d447bd9cda345411d8ebe8f6b1ed43de8fa89b3f023c5a64ce3a95a317c84249b1824e26c266acce30592335261dcc3b0d3a2d2a0f9c92d15762ac40f989f89afb2afc4fc8371152535d6a569327210935ae6cc82e11d3935a67438e1d1cee0a947154d4b9c9a3a6470a4d478386065a656d2451e1d326636486cf0da2146a643c59f190d2e4e81082b496a3367431c8a0c9443283431c8c9890ff3eec7e084751f650eb643f9298815702ac1d68e8505c23642268cb3b127a26b45a4807709a1276e0b186551442309a4d3cb43134e28f24d7c9db16a20cec4d745b1972616c2610c23111d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14da385c95101ea1c2a593c06101e12c8e21d8b6b1af11ade0a186b70c152c2642889b885970b2c16e82c51b5907ce03b81f28be717cc5594b0594522dc42748b7295ef0d1470683148a6b003429a4899837e2a9c885460f8c1e2262073c52d04420afc257840115ee3e7c0738b018a5647b257bd04b08012bd6019803d19892a968fe869b19310c9e15d83269043208455247b58f6a257a297c46d0a5e0bca569c60b07892b2655d892d153e12fc55c4ac5818a033401449898d221a5c318898894b3088415f8a5895530bf49664aa1886e10d407694c494d344546428553185529765bf83032295295e15780a309a22d3230cc0150e0618624dcc1e303ba06e21adcc5f0ebe107a0f3c2ff06020d6c0f381ec913f227c4dc8af706920dc444f4a4785be1ab669c823b1da50c7e356831f059238ba4f9ce571a263dd21ccc2c71b21028e6be89f30732028a516cb9d173211145c2487d81d221f2508ca9f14360db457c4a01a62a40f45bb4919a41a28445008451123224f2513c0ab10221a3a011c6c30045285e48f8a39147e25cc65a8a4093d3048450449db92ae2f344e78bbd196a2f3a278c1d515aa13c45344027804e008413289e913b615d418d82bb253e4cac4f89297143a35a43e18d6693b7009c4ed80270d2e27a4348802100060054475885893d3009c4f492da9427066c6cc49e9804e27a41a386970d221a742ba932b000618c400a88eb097214dc0ed925f068927a601386970d22008400182690802263c00a89db8c620d1a4c7c5870b060744644498991d60052489c4a1052521fe63f82df27751ab6a5d831f1d391a3e65694408c1706cc0d681ec8bcb2aa4567916f1321109e0078b5e804f009c1a34289850e0d2c7108ce8850f33bc753823b1c4d037e6418c450fd2501a013c0270512109c14380df004209942f283170c16244c88486bf248609247c7460b8a12317c43f45e5850e0a4c001802705121a6c34a85bb0b8200841a2885905063b32143c4270512037c01380210006099413483170d5a0a1c2d7906b0a16142483a935b18be5044441898f0c150a1e26f810313e20a1a213ca470513109c06f80270042000c13483170d1e179483586ad05260e344c4852d16e24c44a5a93470512451c124498985260e3426f8003050e4c4498a934726360a24a6486388bcb1794347c42701be009c26f802104ca16bc18b89890a12317c44194b5145a2cc45c8868f1609109e0138a17084e0a4c06f802104ca0c5c1a28a132992283443c442781be00844ed89e9084d276e50b8293004e17042dd86950d36276a50bc021000609a435680270042000c134834513f6142c8358401095e14b47bd49fb8716170490149c580061ab61028855021518ae07a8cd88ae3346411d8ec089eb15c4315909483030dac39340df81be06041d6c02110b1037e01380df04420afc0c080210006099418b834529920c1418183ad051204b426f8b4b0a12317c3568c5d10e2307c252428983660a221d6c221057e47f4515828305250a260d687ad03d9060606f8027004209941348a17051227140c084b5092e0be20c0c9c505e601341d682ff060212e425a852d0a56060425694ad20d60d1425a838b05520bfc1808c270b364f0426384c503da1b5c07593e08513285c06f8027004209941448a130e0d0a2614482f329920eb61d692a88513088415f8345097212d41e281630caa14b4295859b0512309c27a89fb10e10a2683585092196131c2628288942f037c01389890a0212e24e2c2e50c97192c1a240df948e008401380df14260bcc1a294c9138a11b417c49c58042100424b89c49427000c1328269036606b40a1834507161eb40f681630606353c25987e90302320a3d6c85510a20a4a2f2c02709fe1a6c34a85010b76170425987ad05e60d140018ecd24d243ec2f247ad800617042dd869b0d2a0b940d981ad0282050c1a2838b1d9a058c5f881ed0b0a1eb24e2d4b919a6100486e823b1389037e013898900420d141c589e905e60aac1548269009a037c14980eb0a1612bc2968dfd2551037e001826901be41d428549e9868a009c01082e5078a27a4149840104ca142c257852d071641ac1f290df141a419c181859f13f74be40f649e9804e008414682690a1612bc29684011ef63004369925e9313009c2e085bb0d2a1a6c4c4829313b7000c1a28ecd1bca0a0c40082ab21f62a1c30c8bf1280e07842598c85265e27a24c4c00301363b341a2493b93122a844438ac6922727c45c58b31171a12fc4a3447fa00e403423f8faa91a7000c2e087030d45185630a924290db000c2e0886c91932d0c2708b4086b707b41ad82b6915f1bf418a486d8d461b2c6ee48378336360a0d4caf5120105c65d28bc708922552013c1a9004e05c49904535a32e432a18fc2c505be3c420b8c269004e07044898269004e07040d48207037e413482880210006081c1a383450286217c0b884b517e208a418f41718a6e1b049d98314804f0d1c0b880270352008413282690a6a0b9402683450abe0bf415486f10d4650a436588368a6b09940d481710a6a009c1a2886d10ff220c7c7453586be0d7435f81d90a6921e643c895100ee2722436c00304ca170437886a328521c0c87a829282e305c41a34181a6b62834149417182e2009c01081810abd20de5c182928abf) (ReplayFast.packedGroup 6 0x2a44185922b06260a0c1148a49100a105c86a857d1e8a3d0471d94d31e510c2e64190f90bc626ac18586d68ce70a9c9218c5f16ce1b2c23285218a4226aa2f6c2651696057496f852701b642340a081430a06317c548829301d61d543058e19080d149e17a815d8e0e0572252c221057e1aa20aec15d066612941f3908d1461148600b823482bb036c0ae8b4b094a40fc4088185267241ac001826524861b2436586730aee0a4c290820701c207a48f84521908e43542ce9415096512960f9815d1696036c1328269137245c414983330a42081c22e8ec9249e11942379067128612bc25291b7095114860ae82930666036c13481f3157a1b940f9920d0382137c2d786fb0a4208b478f45218a4e17b429046fb83824c9c28144f1957e2a7c1b58a92850b13c45328821154507ce14281f30df6325c6c646fb85aa0b4c6cd42858df6454472382e11b15057638380db22c20ccc564829302ba036c8f28803108e43546ce9415265a42cc60f89da82bb036c0ae85011535057600180db052621b490685c10b7609a40e08bef0666402434d83e709660a1464c815d131d21b606d800310da40fc13489f31005285e3608c9893e717042dd81c117de45c434d84b3295a3264a4049398072485a423c84715b20b5416c8e4e809f013c11e4919a19608f2441d0bb047916761fe840700ba44a2119c2a90556220a06dc0db0b3a08cc17a8919127240fc4368265052603bc50b85770a1635d452b493981b6167411982f5123217cc28583331eb9246606d859d04660bd4199826505262b2443686fb141a31f448c8aa118be321c8814285871a1a6c34a89250a3508ce047829301b61674177823312720a9c142857d13e60fe46ce8b2a93e73f14859493981b616744f9906b127127ce06d859d05de203c08e8ebb04ca27cc9938f9d08ca2884595d0d51e8d27ce54885531273447449c4893a1aa4c6a423cad9112638ea119c233011d170e7198d131e2508ce14980db0b3a0bbc59582ab023a000c119857700962004075888320d61bd42e182651b76211a119c2331655220e2e08015100208ac1328b828467036c2ce82ef054e0aec1f382850a1608cc44189f296570a4c84680db0b3a44748a78265141a43546724a5794ae2d343558840942f51c494b906492d719cc1b1486da1aa31f2164cf1b1eb60b2477e41f385ae0b4416c8dce81cf44fc11b40db83e60f9c383886d095e039c047833312d60fd406d83790df525ae199808f0e0e09944b58e331e2636d45958f2292d7028c15784d10a79039e0f9886d095e1c1c5a5906b05ea0bbc84683c5222a4474149896b054e08f485983090616039c441496b85ea24e61e282350479039e073860e90db21b419987071ead21b6436870705e90b0e1619422921318e411e486da23a423420341f383e621b438382f5050a423488e914f047921e67ad8f1b05c236f20f9c70710da09a4199829321322af443c9415011e24240f9898690f3023c43c8ab2921324246de487992d6356c78d819b1b7921b643c886d050b1c1c2e085bb000637941329451002a0a4c400822b050a0c4a436c08f0e0e12bc132886d066624e40cb8ce30a7a2ed45db89c9167a28dc5d786e302b24aba49cc333095e3192436c8790de20fec1fa87070b8216ec0018de507160a4c43689251455036e06d894290f321e438382f5299a0bbc08e83c500863aec13486f1191a3adc11e48799272023c2578878931f36e47a58e3b16563ca243cc3190e0e09941498b5110f2250c6a3853c9287316443c49398e0e12bc2e083fb0f3a0fd49078011011e0c643788293191a367443c8c59032e3104492c283047921b6469822b10d9102e4c7840b22a6365218fc31f29751c1e2ce8a1704d209940138577211a070428085c3068e26e438388470525246e4a1891b12720da44924a17942e2a368c6802694cf261c5468a9f14ce2e2455d45e5957a023c1578b570bca25ac279837726023802632cab318b32af462c8ab4942f285c1a34c59930e45bc54f4b39886a10dc3618b38942f167462c802704d2423438384af07f647cc50b4c59804e0084846870710b131465ea8449175924864908b4498072ce4145459d804e16748c648419b9639541718f968307060c058459d90821bd413280270aee0c5ca3885c31696300c62c859d18a2065c5644c5198a20aca62cc8410dea009c2bb85c318060bcc62883448b3b16741c4906d20be31461c583010b3521064208292983f307c615d4671279307e1b38b0f13421ac449b4a5fa4864fd24fece7d201a34f47ff498f9b9231647294841868e263c0018265180616ec013857713fa008c13683452992283442090d514bd300e8468026931f0d1c013908d000615dc4c789fd87ea27f41a2498f804e16ec13480030d361a548468577299e10bc4c7856521f60d125f9d065086e177c1f14bbd977a120c23a8de69543419c3698aa093fb16ec6f294c921f6314224ac64502b24bbc24a49f5977a400423e8dea92d727f44b5916f13e92ef66f8900508ee404a534c4e91795275e642818714d10c1e4eb83071cd12e7643e843a9733191c0ab936897230e24158499f933e06e2206c87d081a10da5c7c1dd20dd21fe3789164876321fc1d84b8d854e46741af4b8597e241e25afd0171f920fbc69c4b57957a4e9c2f24b3983ba)) (q (ReplayFast.packedGroup 6 0xa16148828512d6262c0fd8aa2837f08140df8141028624924facf8d062927ce4d6897306ee27524eed1130e6e141a4edc6b9269d275e4708a38936b28fc2258a3c8a2f145c4d443a9840a0ea24d4c3e1095e0f924c7c577004d260e5de89f492d707f41018982927f2e9c6c28a80927312cca1d84b8925f126c6fe45a98c2216a436b425f84be09aa492d12d0c15244e337890d8de21a8247ec8b512f123a611f8d1091a3306c3e448c193ba425a44ec00312d5213e797875d1b7d14862908f5c8f8b390c6af8f63180e3cfa3dec54711a11eee1418eb28edf15e4995476d942e12b23afd3fd20a91ce636392148e0f335416282df19ed1b3614886cc85b308e475e4145828a4eec16c8c7e8df736c460a87c48d9b3f2c52d439987323d72348ca471ad519c636686a087333a5c11c8ece85970b2c71483991c9d18de3af80a28c571ca43eb918b24ce4dfa2bac29b0ae9189614d862b03f224fa095c1e9025621f226ec4dd163649e21f4c3e90c4918ae14d8575136917fe49e927b12ad17ce2ea8e588aeb0804486455f8ec614be8a1881d129d13de5c88c4089af2c7426b44a1958226a4497445588ee3caa073d2bd01cd0f4e2ec94c4879f0fd421b43878cca198c58842a190be3a22144d29f02550a1e0ff926301ed09ce1ae875f17cd066687f911e83132ae455984ed157d05766058c2e81bf227403b891a800f057400380df253a062206fc00305260d1c2508344800f0574383828f0b7a001c21786d30759001e0ae8003000e0d1c1a2838b0312244a003c15d00061c1c2fd85bd0b7217e42ba834507163794003908d07ea358a003c00302ba1c1c2de85b9068a37941c585750bf216fc14785fb004209a420086d3000e037c17282ab038215942af8e590a5e2d3206fc34504e60c8a003c15d0e0e0a3c01084010da6000c2fc85bd0bf616e41a28ecd1bca0e2c2ba85bf062e09a413283d3095e14b4297800705ca0aac6a992a90abd001e1c580031d9a10041e984af0782379417b82bb05e60c54096815103c207a40af835d01be41945be83e502860d94a5d86fb221e2a1444e891b000e0e1c06b8b6300ee1ce45fa81991471037e001840107a6147c18385e707ce037c58084c908460f3c0489407109e06542ff836529764c6c2f287bd050e0a24150876f0eda1eec3a4845509ee18aa2f2c93918310f4e259850307a619c22bac34702b9138e60782f482bb138c2ba815d0bf616fc2fc81d1a796411a0aec4e30aea0574132800325b61a742dd8697128618c40e882931002300a0e8c57525b618c400185650d2e1a440e884b31942160c21741d18006159450b81d1052514d693d88c08a633d1c691823f1d0114866408d3289c7057417a82ef023a0aec13283e70006423401185bd051e16e42fc88830b3a0fe4895860700862e748c1841d101e1484271415d82ba179429a815d0c6e48ec34b853102ba18dc19985350aea09a447481c10be618ec3068daf1df117ce31b83330be63d52474d1570b3914d6199815d0a6a23a42ba863b0c1a477a474c575251a18ec18d85bf06660a4c492898e8a6b05742f283330a6917962df831a8a6b05742ba923b0c760a4c1c6869707ce248c1418a3107f608f2116c28f110505760ae85bf045a0ccc4f18f5a845b0574147833313ae07cc2df822d095e14d48da85e510a514d60ae826504d20a3c2fc85fb0666275c11685bf0a5a14d42848c5f0146214e4f18f228a6b228425781f30b7e16f48a389b9264a23a442983fb0f3a14d411e48538a7a2aca116c15d0b72000c2de85fb04d20a3c2fc833313ae07cc55e85bf0b5e12cc5cb8a17153e0a6c1cb878b0fe608b40e088530a4a27fc78e422d89be23f4292822c93af4234946888293572aec49684491561263e3068c3d19490dc61b88b0e89c7203c2cc44bd89c612f456b84e715a1214e04781f30be508b6498898b03f22b5c5518a97045a214a4c4d23f03e5257e0018b089287085c4c444638236118a0fbc18703ed232619c916e9187032c9234877842e361a436c00d220d219e0f08da08a27144c461484b909621da1ebc57507ad15868af87ae86430c842b0482191922cf2271c4e3158d1ed64eb854b22291eb65be8a1e87a30f445ce46fba636162c20046a98676219a344c5ed0342067c69d467390be06fa2f6cdb51e3a06746aa45a796b61b4c82b459fa08a3cd22ccce3b0f863ca2280c3751e450e965be8310868300ac86a4233a3b60d02070c6f109f653a206dcc8716da1192039c3a51565008e38382690466038406d815d05de0bd41038073000609943d68293071a16642e086890de214040118a088b330bd40a1906b16962a4492188f10d964d4c5c140e184d2036c119815d05ea03841774527a09a41447ec81be81c3050c1038073000609943d682930a4e037c2cf904f0bc60382293cb7d030646e40144521963e1f0c7548ed51e4e1664792430b8aa6193c9f1423381b60c2c293815d211a050c15d83e7000609948ec82ef052608cc4078a912532154c28c85210b4e43545ac895e8a43320c23285e30a410c2e5a5852702ba036c846814102860f9c13282690bda0a4c339830b252d19ce828904d0006060c014867323722a42339c2ef05760a9c268880f0b4e43543da430b8a9241445a592df05de1bd4835908d0282050c15d904f0ce6) (ReplayFast.packedGroup 6 0x1b4c43086d683ef362c71a847b1c7907ae0ef94a71696050c0e080c5019a077c66094a723a60aec073916103d6006488d8805101e40741768599144a04a41a041eb828607040ef86a70c62360466094a705da033400180c50052098c1b7829323b208a415c414383be000c0a081eb0e72050c0628a59036206ac3ec823c8287077c0f586a705d2474c828831104d648dc31986310282050c15d880f03ee03cc14692c70f8907de0ef826b294e474c00181f70526095c13d8259005215942c6805d047907de0ef94a7169507ae0a181eb0ab237840d981ad036e05040ef80e70006458442281f7097212cc12f840107aa0c9212fc00304be1f64368912e83ef000c0fb831907fa0174192c25f00510c66650831883ef2eec0fb431980060f7a0f5c1b3035a06dc0a0814303be039c0019161032a211418c832503d632841efd3430fb107ae073832507ce0aec0f5432583be0c940db85ab04d50c9607381df22c212cc2be84ff097206540018143028206dc0d9884506320fe446083e705760f7c19280f301020a3404d8029045e50742cc80912086159454286310d750c9686a832487bf21f4357432598d21d5218ccbbb03ee12e425983e708020f541e6802921aa02442be8f291ab2265c2f241f7880e27c450093591e8507ae2be8a2483bf07ac0ef85bf01ce009c2dd9161268602341348101040a07dc232832514b6242c5509065011641cc5f9809b0086137c5fb87af063207cc7f5432583d6077c9a1808d03ee119413291d9051a09a42aa85bf01ce009c2dd85c10b5e000c8b083e5008648a404587ad00b201741fb83df0eda12c42c083251e8d0fde1588efb12d507ae8b085bf03be07ac50080e7004e14c20f5d16103be000c10280cb0d9a0a341f2906303be081406591610d9a0a340f5904d021507ae0ef85bf01ce009c2dd85af22c22fdc0f543e583be16fc07380270b7616bc8b08cc117ee1d640f5c4b9066607aa0efc0070196077c18ec3a9050b081404180810e09077e00380cb040a16fc07380270b76000c0ef804301020994080907310be47645fb869b050a026c17789fb114227a2142c8a1133d077e003828d0b7e039c013888281cf039c84681de83d7200c14241df81ce463400380cb299e0ea20a5c3330509039e0a580e70af22d5a073c1eb029615e400181c113721e74135800d001e004402285ab063a039c45881de870b1db425941df875245c45f79161096630942568c27189e194486a838481cf052c0f581df03821a6413585790f3a003c1fb8003137243dc2d5831d17de00446128045001a1a4c8b89161080a160c1f283a90aca12a4841825904ba313c0738b6d26350fde3068923246e09fca16431d8af241948338843285a183491b41eba2ae052a0a7c33d0479052e35383f722ba1524025814f04d651745a5814b03d207ac18e9237023a24945ad44ab8d4e182c362867082975174353814f04d616ac8328b4b07ee45742a58547009606b40d984ab02960a3408589d923220efa0a5c00325720a4c46281ed23ca095c0a586fd152112ae0d991610042042c86a84aa87ef1a9c0a7826b0b5651748b089b907ee07cc8328b4b0156435401083a888170d1c59543f7a8ba053c13589b90d4e16ac8b0906516960fdc86a92510752008417a43f7829e430c5b3826b28ba26e435385ab20ca0fdc5a5840b13b22b44255c4ab0525102e8b8867d032a102c4fe4ad187521d464ec9008895709ec98d440b95a212ac72d43f791560fd4804414f8d4e2d9c861945d22c206dc5ab91a92112159c2a490c51c220fdc1fa89d9086a12cc06590d501560f9c0018195091e21d425694ad08de0bcc0868abd15763a04691803123761da437c86e3202e37b47e78f0d0ea20b3c1e4814e87ef2d9c70890c316ae152486286a7211246a40db81af019a032ca2e800322c219f40ca83f710ea42a46b643f78816000c23489fd21aa483421a906720ca04ac17a83f7193621625b6d0d5079a487a14dc29b072d2c8e59190c886df098c1b74b678d8235fa5b1c347270e0d125adc27d05252d6695c875483bf07940ef4b57819a1e725a8c951089a2eca52eca5d1ea5155e148916116961b542ec94a70bae175426f8b5104d6091c1998f4711be3fc437388e712ae155c9444b51852206d40d790d1113608f25a5c6ef0bf92cae1998b1b89663d5a586d4c7047928561db83b90a8e2852497cb3d161a0d9c55944958dc612522d0c92f03d9149e0018526872316841c84b09a51e16868e885a095b3050c02641e783ce2e4a56bc54b0a8e4baa568c42f076d2ae678a8f191e3a312c78947d595721f52564c29101192b1e3f881d322d91f7e19a83968faf05648d347d5895e0f3484d8b8f087506a619c81a88cc707e403c86e7067251b407d41cf8c8a198c22c92590faa1f5c3ef87f9039e44ca560c6e9088a458c8b34ab9879a2a8e36186cf095e4d8a54dc1370f8505be0fe8c8b02dd2a5e940908306852a163e18d571e6625d47934563901e158c1994a819e5e1f0c7204a6794ce536c5a14a678406444235dce451a82391c71a8e391c6600e42ca86bb017128ae515887e94cb10d421d81e901b5295e5bb894508922dba2abd0d30aad29262df80268f6301743d84305860a08c2510cb7f11f1287e24f84b6941312e469749ff8da62e124b5c29114cd))) (q (q (ReplayFast.packedGroup 6 0x2cfc3d7828d0da646ac91443d5a21e05fc1b483d507ee31c411087af161d034688786e302fe07c409e80d10fbe1e1c4119374881f0d0422f8661121a01d21c8d10f02fe0d542be839106d21b9c1ea807d0f5204b417a43918afa0d0422f86a709be443c08b893d11ee01dc65a80d1167e1ebc11082430eae1fcc878839116850f5658183d50682117c35384df221e103c49b8af906721b9c0bf81f106aa0d0422f83970f161fcc214884511ed10a665a88bf21e22c3c58587d51625103e148828d11ee443c57c83390dce05fc0f88a6f072e1e1c3c1877310461d8c41f9453027a2c3c42b84af00e90f568878af906722c0c0bf81f10682117c2d785bf11ee0d9c9108a6e86cf0a34003417f94820f5448f897314360ce40fd829111ee1bac1cb8787104605fc35c8f9082ff286c1ea891f052223dc4b98367147a282c1a0845f081e13ec51d866702fe2b32207c3d5123e286c14888f712e60d9c51e82090682103c22f417f89be282c0bf851107aa247c4b98a1b067207ec14888f70dd60e04437887306821f7c979914d0f161e0c2b4861d0f021d04260864328b10fc633385110d790f561aa834108be211450d83d5066a25ca1eaca1b11ee1bac3ed87870f12208c406910f07aa28f465e83f1146a17d42278a290faa514c51c43f780fa07ec37585450fbd0fc635c86eb066e197454487da87ab443c4b9836786aa0d0422f8339097e247c04d8887067212fc48f844b088a28a451a8beb13ad0d56508835514160d9c4fc435586d20dcc549407594ce269c1a0845f10c61a9c26f910f0a4a1fbc41186ef11ee1b64a2e8acd00ea0c5c93d8f9128a6286c4d686b9167e475c655807d127a2cb40b7cbeb15822cea03ac34108be1a9c26f910f0a4a1fdc3c687ed0e621fac3bb87ef10461ca403a93f112e60da44d04075a21e0d0422f86a709be2b344568af9143626b40bd813320321aa42be914528a605bc8eb86b3167e05540a98075212e31e41aa43b3a39e24321c8c0f3022e23dc88788bf16761f54596808d06db113c691411794360d0422f8af906da211454f40d1827a055c8878647101e286c57c8383115222b41a0845f0dc6045c1c8829d16822b34a4a86230c3a466c068872909d2199c288817b07061ccc3f087f92032464c2e585c70b92024c8e14391827a443c3718157101e286c4d38cc71599045e88780dd127a001c5228b2c81bb0d0422f80dd062e286c57c836d153e026c2dd85c100060d1408b838b1bca28aa06eca1b135a07c4887834108be16fc47b86e30b76170457c836d153e000c2be811701ba01ac83d887f11422a9459f40dd8afa045c1a0845f0b7e286c4d681f1221e23dc37185af15f205ec146826914ea4d6c2e68b3b0bde145406e880b1012204c41187630e76514c8a1813d167e08843d741178682117c2df89ad14362be41b68a9f0136443c47b86e30b5e269c08b8b3b254a0f041f88775165a2fac59f43418682510c50d434186ee2ff2192cd17047e3cea18ecb7b165a0dd43e141eb8aee49f2071c007011902f6547890703c2267a028c5970b2a3ba2002c57d03be3d8c2be80e71e62001406680cb0afa077c4cb805122c23c7c05e8dc101c60f9c2ab8a011e8d038e606879b0e9a49bc72140bd836e06c49408f5d07663d44239892e800b15f40ef89971166038c8b0867d032a357c01c81eb1e7e2c2476d85ab03820c743c8879b0f2e1e5437c87130fce1ffc05e80bb0b6a16cc002853f0b220c946188f5d0cfa065425d8519218e182427c92850db210a41e38f3a864b15f42278f46863b00e4a7383ae85932f643ed40e383be1a9c2be805101ce038c7ac8e6b1eb6039c79682c91ab606dc43c91c51b790b2633e819503d63cf42d583911db107ae04c907123a24702071d16109720b24065831d0592032c07381df218645845b384b300a2081412f832503d61b1c35381ad068207b41ea80e30386448491b850c87ab12cc25c84ad07f20a344414341840a032c0f4834102150b26192916103be2d9c25984b903d61bbc363857d00a2039c33e82c907a90f9616183df96a63c046e143d588020d0425681c3207e2af4906893b250644e21a0c00303c2076c0f48875133d0b261f383cd07f2125c1644325a2c2077c25c83e7096607ac37790c30afa0144073867d212e1ebc46094ad079a0fe462382c9a1aa3d047948cfb1e96180401984790c52211c49d41eb83be1a9c26f857d00a24584350866f0cd207ac192828d1fd6169c1644325a2c2077c0f586a10cd219bc2be8051064a0d0416484b90966425c5b48811079a435493642c98592204443c434183be3402192d16103be01442be86a709be3faa12fc4271d9107ae0ef857d00a24584350866f0d4e137c4c48fea828719ac8d2405182860bb40f584ff0286039c8b082f50c621a64349834104be0f7c19280b300a20f92192c143064a0bd40f586990d2645840ef84ff06820f5425c83e70576039c13585ab150a16621f2c0cb019a06bc0da8a6104790f7e9688eb7212600648f282b884bf12cc1c5825e87ab12cc40792c304bd0d060f58143064a039c27f94ad057606542be89b31b7a3c6c7968f4d289249bc0899080864b07ac27f94ad0286077c15d80e722c206542be8c1d1b1638d471e81f7022643f41f384b91c7d0c66001887522e1097e93487af0caa) (ReplayFast.packedGroup 6 0x2fa42258be485b300c401d8cca857f0b6473442859d0215cc7d7427192362f8c226889e84b70b6c355424b84961bac3708bd484972d1436e8b4884371bcc3d1421985fa3a8210ac2bb068d060e04e818280c7088415f92b100be018c6a841e783c607740dd41b385d612e404791610635060e83086f900a6109420883c682eb085496e41438286167c7b0414382863d3c23c8f2e8287411423a8f2a821306dc35340b98bba050a048d11d01030244082808081230244046800704d606c40d5889b0d8e1b542fe92b881230994131826b000a04248ab80430102021402e8607225602348268091219e0a3c2db821104c222641c4856301723cda048c10922ae4144040912b04d60a4c12a9181061a203c8c0809101190206084905122ae010c0008205011648a4553805d23020c3440790910101042600181ad036604245ac80010aaa4d0c45087d882130a4404686070eaa0e341c48007000a09ac10882608203000400340b980860fec05c8897012102f66268f231e3a1a0479040b980021d54021808500ae0164895806b0732428c103800701721a1c3428f66817304b42558b4917a22d844ea409187ce02067988eff1e3e020c72140018042000202ac61103cd00062be805500021ee479d4001800215f408280f307ce357c7218f31110a1e6c389808104ca3b6a041c2c50f85020601b92ca80ab02f42be8eaf0afa04146af80b90afa3bfc00082650afa3b6c05e90a3012e01541ce857d01e60f9c1a5809101023cc401c921b0a762a2a040c083020a000405c80bd000615dc18785af0afa0204035800305220a341398101021229b44be8a6b03f605d44804109844609c456d888113250406539822315bd024604b80350222066c34592d2800300041fd88b2800315f40828d5f0afa04240808081010603cc1f381830432086c0008091013200a41258997075e1e6c38980bb04b6231478f819b1b81096e9648c66849715f4798421b81e6086a0c1c0f30306086e0a58f308307025c76d414b932e486a05cc109020203cc082857d01721ee404180811142086c090802907f202441f38d5f1e62052c71f40b9830602f42be808101060f9c7a3810102120414079821b1142357c0908029012202bc721803701721c2437c8eaf1e764a4479f41838afa020404183e70496450479881010212041407988a10242086c0148d5f0122390c0a5c0392432221205ec25b020a020408494c302020a34369843b232216242a985510a8e49c493982170afa020c1f3818304d60c1413990971f723f340ad82f1017a0a14184830b18ae170c0a58a2b01450c2e2a885471f62292a184cef907ca3ec431b414b8b5e0a44928814a85e3020c14682f123210c1610b81210682193415b418381060a348c8818305e3151c3ce4183821204141469271010646442c48081100a096c080854724e60bc41a08183299a09ac4a192fa85e30424082828d0da60ff4938808323221624040880524e60c1412d94c3020210ec10b83a506120bc42598e0b0de2228c2d14309820a0424146919104b61b4c1fe80812986020c10b92710b120e944029273060a040421d84b3209219cc27e841a84b70424146919124e249cc0808081010642d40f6830904b60bb4185904884b70424082828d24e2085c041810124e602048c890b503da1bf412d857d017a0a141aa8f1e8683085c0908309192200a2185c27b000a464470582ee860b4e94460424b820a09aa0b7c38307e104f6155830a822f1b2436088eb06090376360830109ed01d60bf80dd06d201d44d640dd80ea268205fc6e7066e31aa03ac075017e0d12068c5bf151902fe8878391017e0374068878681bb01d418b817f03e20e5a068d10f017e05fc1b487291046037449b80d10d5103761a0845f00ea443c05f80dd022e269c378817f06d20e4418b925b095e514c587411782fe0da41c88075062e0d541a0845f022e24dc148809b11ee148c4708b0b17d62c3a08bc0770f52067c93d40dd82fe02fc1b48075221e0c5c581839100fa1ea4068c133159902fe1aa8075221e0e441c58021062e05fc0f8834108be2be408b817b01a2037404d80bf165a01f483d8b3f0caa04f4378829d0dae2d0456684e9026634cc9008cd10d2602cca03828d076504f6a518d22817f0d0422f835501ba026c03a811711ee443c1c8831702fe07c409e89a7017e05bc59f40bf8eea02fc1e092a5283104f603a811701a20c5c0bf834108be1bc414e925b159a2d042578b3f0c8a42ba06ec11711ee01d48878391062e05fc49e8077196a22fc59f8b3b01ba1f544d391d71599037603a811711ee24f403b802106da2cb2068c02701ba001c8c6407580ea034406e8007127a2cb403c857d011a33fa068d10f06720d0422f80750b7e23dc0bf81f125e6186c1ea80d080eb443c1c8817f00ea186c5669495049604f2207c38309d20fc21c8c6e30dce045c47b424b82fe443c30d81f125e615f40bf8acd0266186c88781f1022e23dc3719275167e425c8c08dc080eb443c0bf81f106aa0d0422f800316ce0e4414888f70dc615f406883d500ea1ebc189824b167e057c83d87c900d6300203ac391052215f447b80d107aa05fc0f8910f0dc610a46378b2d15f20e0c207828d14ea01d42e68b3f0c8a4464a2940758da64e2403a44298afa0f9c03e907b19fe)) (q (ReplayFast.packedGroup 6 0x1ce611287408e6318c431988428e1f0fec93f470986361c168b084b88def2d445b8405580aa065a370c65125611b7e08f84a523291b5e88486f305251b5647882b688d34afc23446d18d962f84832442b8fb61ecc21546cd807641fc84a40bf83fe02fa363c28d14fd1366014846709b11b16257925a861334d47028309199d17ae2f584ac81c7038c35ec57d003d1aee35d8f46857f0afc79846bb9d0208e476245f183c217c235bcd491426395a357d1c904d510469e584108d574f2c48146a1a7964e42345d3cb20911a269e58a5c837f4f2c0df4687a796299202ad3cb00a91a169e58ff48b534f2c2d44673a7961eea338d3cb15f519a69e58ad28ccf4f2c580460ba796182a32fd3cb13d119469e58d508c9b4f2c52a42b7a7960ada31bd3cb0ea904869e581208c534f2c6fe45a3a796168a28dd3cb0a3518969e58ea48c474f2c6f9461da7963ada30cd3cb1ea5185e9e58b7e8c234f2c43b4609a796245a2fad3cb112117c69e58a608bdf4f2c44d4583a796160a2f6d3cb111517ae9e58a328bbb4f2c50c45dba79625ba2e4d3cb12d9171e9e589408a3b4f2c28e45c3a79648922dad3cb120d048e9e581228b634f2c3ec45a7a79623ba2d0d3cb118916269e586d683db4f2c0f64587800e09aa287c28314ed10664a38b8b166226fc3588b8686170c2c7a343bba796168218ed3cb035642e40d88890835b101483e40a7a796029c13040b183f246ba026d3cb0b7e0a4400385bd000609a42fc85fb063a16ac05881c1137206b47ea8849077601342ba8c49087641dc2c1404d937245c41db8207009a1c146a9858700d10eee9e58291000602c42fc85fb035a3f54424826913720c742df8007162a162421d8d53040e15d20d6d3cb04d202c44dc91710b560c742fd85f9051e0a4400385bd0b72000c0d6843b0aea1fa4103910922021db425a41ad8da6036e1a3823c816316ac18e85fb0bf20a3c13482650b7e0a4400385bd0b72036c9e583bb0006143c2ba87e9236a081c8848419035a182c25a80b10d6e058c1a38f530479143e9e58003189210ec369823d068e0d141728ad91bca18f47e38bf1115e019420b850e81b70a44003831d0006036c2ba80ed01d242e425c834704bf0ccc7ab40dba79607740f482690fd2036c2fd906f0522001c2de83bb0b5617e414785b9000612d450b825f15b20504519887d095a169c1a28b0c84bf0774148825f25ae0d1c0788aa1047916ae14880e28b4f0a4404685a7184e12d22d3cb0d05ca27fa18ec5990522001c04684bb0639167e988859b8da64c6a2ccc291000e16f41db431d8b7e0a44003931b1f06336c6858b1523120c722c6c077135915d646e8a5a8ad3181ca3c4563800e2a320fec1fd03e228f22abcca90896276a2aac99524ae19622a2c511011e37320fac1f5135914ee31886330ac9148e199831b10a514562278441129d14460ca851113923e1c4c34511826204cc559450d85ba00ec3be421f858a087a126cf031efe3db4727824d1ef113e62b5875b0f1d117e22f8006857b0b4415e82d31b1113de2f1829289e31b7c13543998cbe4c1214cca8b053231e21c9c2bb22a9052e349869911d5007e0828d5f00021554079814b04ca007a0a5ce4313823cc401c8edb012e4b2c90d871321223d5c3cd932d182637042428c6d1eca125c639401f9c863d1c79881051abe000414880f31ec6007c27889bd16ee052c3e1879b0bd217ac0498097051a1c4c5968a79017607ec1c9401f9c863cc48488f57265a370427b8a950f8a298c636801f073113de6e08e4305ba428a278c8851c85134e37590cc8987016c91980012251130643e8436897752a403d807d121d007e24b801e895751745a5401f8986007c82d44a98b2a026487491d10ded067e254819f033a3582254c8371f2911e60fa833e88ef00040424465a97e247222fc291004d10fe387837a84a71eac3b4860304a510be52d916112510b6616c8d91005e336a214c7630ee220fa20dd35d048910462b287030b361a92206d1690f3a003c0088bdc87fb15b484a40a9815221f420e42a382520bf430b82a2872b11748fa41e583ca0e521c8c017072105d61d0817487171b44510401b80360e2a1a0c6f10681037636780dc87e3017c59943ed8c4a147c2ba43e58b7a263a1eac5c10c310f460018d64878f010420643b38576289a1d2c56b0b610e560ec84d28723006c436438d895e219a1c5c00d07a10d6e836835a8713234c353436d99023d721b4c1e30bb50d561f484f0868319b448a430f958e492a186c5d70522001c238430b9e760fb467f430988ea3332178cd9705e2366c23b8e8c85e311d42418d92843b1a242f68d5d033636fa068c5bf043a009c2e0920f01a2001c0ef82f104ca0a340008c53085e440c369830580ea52ea178c5bf004e17043ce800d241e457400381df00020fd41468c8d18a609948818075297637347c18117298a4a945158e17236204cc572421d81a2001c2be826504d2077c0008c53220601d478f40d181a20c141788b2d04d209945bc83371db628c47218d5f1e62025c1b9821d0bc90c161848b2d000a28a40fa85bf0b5e0c2c146935906090c2e134894526b2355407a808d19f10c2659685bf16ee1bac0028a2903ea0e543c4880d0b5e17c2182cb2d16ee488453c42f18b820eda16dca2d087e) (q (ReplayFast.packedGroup 6 0x19fc7028e9d02ca207c09a8aaf0bd232bc39c418f97aa11445e841659c0a1b3474e41498312028c0db865109fa05220a7c2f505e6048417f82b882930c6425940a3831240dc2a7908900921dac8d4826303ca053c95880cf052e18b40c7809f18be064433883bb071a10f40a4816503c20c0c17f82f3014652ea0f0c2f50146148a0c8c52d0415062e11a94c9068d053e024818903ca40dc2a785490a8e4224907876b001203fc083814f03c24be426384cd03220a3426e823129920adc1a3831106662d9c0518f1e829f0624024876b206e151c0f2818b020e153c0a786170f91053e0c490890c1201240f28263206e153c3b5810701fe030c62f86fd0d56053a0c5c10701fe0064091818b02422f7c11a814f85e6053a0f2c14708c61f9408c8608831301240c481e50237051c08c811b0c1218b20f2c18922ba153c2a58549001246a48468049030e06c40f280c507221b7c88a811f077612bc43e80a9230a47744494391830e4c8c26b86c90d7e1b2c45c802a83cb061c07f810701820eec99191b309ad06268d4826904c6317c0c4829101fe041c06580c3051a000c0248009206e1dac2a385490d4e07941c884b30a6e1afc36184d5087610721c8cddb184e170c118886483cb152c1dd81230c5226c426084af09324f8437a81e48313000c8d4804909ee062495880cf0c5a063c8348d71013e184c88683bb095e082a0c4c00909ee48741318c5f000609a402489df112a03146c0845d230a184c8ee876b21aa0ecc259846700520e4466482f50312403a27bc009014a0a5c6c091230a92107459190cf09ed10b67c090011cfe404c300869e87c72104124c2dd05be3812004c3f5231a0f8c124902307ea00221f1c3f5092e2852124c3f5076e151c1dc800d07c6125c0048659116240141fa865900120edc2a383b9001a0f8c24b8f7f07ea1964004927f076e151c1dc800d07c6125c6f388b107ea19648d48009076e151c1dc800d07c6125c73d8683093a003c2b388ab1ae612a40cd8fe10a1a10b41a482492002199c25c42498b5e137c24186a704911a7e41c881b0e9a43b461c8cce8cc3081444441cb847a072c1a2465987ea0ee400683b70a8e0f8c24b927f13b246a400488b11d1635ec6fb8d29204a03d4171823b11b23b1c04b8c551de10d9e0038001080a0d9c85f46058c5a0aa461a4087810e274a0b8c17f124205c43028c5112b9178604b85730bc1191e01c8033007e32da2e8c75b0efa25c2033c58b00ce18422c0c28d052d133e2c082f522ba15242a3927f13b2133a2c0c2f5211a4774627915d0a96098c1a8d24306a22a42267c291051e161c11e90cb0462005c6b7826086a32bfc0668a590ed60bd214ac581274650c20fec1592725075e0ef91d282fb1a4c34c858882f713b44e440878dce0a4448781ff0afa0cfc3c38823010e05fc8b0820713aa14e44e493b91395021e147897f0522243c06b819503fe15f419f87830ec61e2c00383810de617f462790c10b8a271c40e85d1044226640e5815102c6075c4e5817d02f6272404389cd134222344c341cb98c20c4c03a8021297506660be817b16822be4153867882ff29040bf8a390332072c148891f12e601dc0fc918b0e521e1c19f8a1a839728fc0cc8a4102fe28e43228f9110561e3450d8199120225ca0ccc797148105fe5208a1b02fe0ce44b9417f94820664514817f147a286c8bc8bdb136a0a4448f417f9482286c37381fd140a19540b18199145225cc0fd8339072e1e1c3c187290ea61ddc26782910de6247c03c8663245a110c0e58a350bae1624330824304422fc46308295141605fc1a844cf948206645148a3f143625cc19c81fd140a19540b1807d07ee08843d78c61004205fc68344bfa45a074c8f741fd833225cc520864714520ca40fe8a3f1f2220ac3c68901143507f652081fd0dce286a0feca41052223fc48f4199948207f448f869f147a286c4b98339110e12fc93d8447147e28d41e68ca3033219645024199879a175c32a8c27178a066426786ef0b1119660fe891f0d3e28f450d8a4112e64fc43c38823067249ec0ab865928d6120c51b469f83fa247c3ea8a3501b2286c520897306721b9c362828701661a7c98183970f061d8c14789ef114e1e8e12385868d8b07f44b98077123d1a7e50d81fd148225cc19c891f0faa28d465e8a3e83fb0a4451f89730f4607f43618beb0f6646c20fec7a305221b148d88beb0d9617145208973147a07f451f86e306761eec29284df14361ee4979861b229a16bc34f47bb92e629043fb878d27e2286a3d1ca41052228fc4b987bb0f8a28f499f87ef10461e8c9a547c592e60a4451f87b3895e040c52187b314351eee4b98291147e2904409878d285e286a3dcc1fb0672524c3c587f3147a43fc8ad47b383f6290419c94930f0e208c51b87ad8c3e2d523d1c6b914820cec7c84797867625ca3cac007076d1df6099813913091d6e099813713ed1d660798007097603cc003808d0bce158c37fc57d19fd1b8602b80590cd11a4686c8b1c87c31a44a5d416187c250440b086e085130a2417945438e92150c37f4757806252aa3aac11d094a523a3a0c8eb219518ee002863b0c660d1a31dc60d0c760b9c002473f80061cfa0e2c26d038a2002112c9390055073e11281ce8e7b0894871473b844a1cf20ebc22503ad) (ReplayFast.packedGroup 6 0xcbc4f641998c7e26b459e8af91692066433285f6856313cc2758bb0855f2d14227893c854b01d450e423784ba0d7a056c647184633640168d42805321f401480ad20c9083e2ec85d50bae2d94a0b41e5807e310a0f0d4c50bf902b605681ec8397056422c87cb0921067625b8f56832f295c28a8ba9088625620c8ca01194611c20c5c6330821062636994990875060e179834682e3138c18d414b82960fec7c7416580b6022a0a5c0452452052601090a2827f1b8404541359b9a3be416b82c11c4904ae0a58e0a811711dc045412987ce0342093c2691ef504360478dc101e3174455640e181c20342076c4b91ead03867ab85c10b760f9c001869b0d2a1a748c69091203a160c9a387bf25464bc424e851b08460f54614843329ce03848b0852d294207b429e83571db63c7c79f8c5b104903ae36086c90d9e490c2e440ab85aa0b4c70240a3909e1d7422a403d807e2bd201dc03d00764cea050c11d05ca48f204fc1050bdd01ce659913d0c3e2eb42238bd080ab33f465c819d02fd014609393b6805f0124028807301420f0c0178003018a3832017c09f00aa028c02480a1000601cc028876b001240dc017854b0156171c647802908de01a40758293236a532a055c00303ba01a456286050689027e039805100921dac81b802f0a8e0fc404f81b11991027e0f688f10356027a050c0cb00a1027e23082f280e701243b5807313b200ba039c07305ea1c3c298407380a201244ec876b005e133c0018049206e15244ec80a3218a00243b5802f00a20bd40a084c1036201542a5807304c6435429b86c10d7e0d4204ec2b10c2a0ad2039c10500a20304083800300921dac01782f5035642e430b823c80a3012403980cf00a20fec8474073820a014602880490ed60272028c0490012014481b876b0a9e03fc0838685020a53341798cc9024244d41a240518092098c05982970c5a033c13492b1013e46a481b89d90ed60f3c2a3854b01460154353805103b64f1ca66818b00e605c498d4073989e072a028c62d08de1a9c067809f014219c4345814f06c62b848ee853721aa22d48088983085900be02a80a3235201240049037241e151c2a4854b218a027401781b104c6014477085dd07e20c7a028c1b102120144807807325ae2ce421385dd01fe0434078405180a206c425791b51672177455e8ab301fe19ec49080a991922ad2028c0510522069c9284051a24248348ee8ca324862044076402f813a028c81b854b241e01548d486a7005e0e54a568197097a0ccc7f5402f80aa02a405190370a9243148d48055013a36041e7920f0d4e32c42a58009015604ac47886d504c600bc928829101d900be00491a900aa483c81b85670a96028c2a490c5013a36041e780ab0d4e0f9c2578129156634d4017805081db12f492880ed054904ae3538107040e098c25e925109424774184924301db32040958f948157360465881f3032e1b54083820704c643548ee924325b20f8204ec08f00aa483c35380a3013a40dc2a490c50ace46a400480a901560bc41848031026a04fc257812902924e9c0764149940604cc4c8413fa41e1a9c45a902f205a04fc6e6847d1f1104fe3418abe826b1a9c09a88b507c504d6257812905ba0b8c7cd40ab8d4e0abc4f18f9a815302ac4c18ab2813b40dc2a5846908de126c31681270c11015605191a9009200243b59037241e42242a4854f218a027428281e50a1212bc296852b00aa02a4067862d0ce2244c04f84c11c2202ac0a78abd02fe2ad45598ab115762adc54985cb0dc6103a054c0a9068e14c2054c0ff0092026c5b3890d05ea0bcc337813480ab028c04e85050a5614b4284804903ca40dc844920f0ed600242a490c500923844a2e890d086a19bc05480cf0ce2027c0a78055135502a6486866f16ce517407f80a905ea0bcc09ac14f0cbe11842e380690ebd02a607f890d0cde2d9c15b834701860a347e68c210479015615d805503e5027605180a9013a06dc05190370a92159c844920f00921dac8d483e7001212bc1ca91610252014401d802f19c104a67028dcd1c061a0c6fb8bb9179611645e14051a18a0144076cf9b1ffa3a747ef82dd084a42543a1906104c63bda028c195218a014413180ed02520aec4f14129966e421c38e871f20c21d2484a8c9d1a9503b67cc8e9b05c2421c38f874908250146131902300a203b43fe90e91f1503b67f68fd31a52060c778409d836e065405190370a9243142b39089241e01243b591a900120b64055826301ce140c1ca80ed041e42543a587490e42201c094809d1bda11f4801412981560b640948e051b9a379c6f78601107104a609f8113200503b60558e851b223a0c72789bb1cf502767028d251fa24014029809c8153039c281409d8742044c23e87011fd2027477740a38146032c0c480a309fe13f40db90370a9e151c024876b09be00241318c5f029202a4076812907e252ec11e8317025504a686a843509821b2c41d8129032e0bcc906412b994614d47f8410d85024c6a076c3f1263502a602481890292027c051826318be13fc0d784fd036e065481b854f0a92159c2a39089241e1dac004841d0152103421880ed02560434a6082b2821b04346ce82bb05ea181418b823700561904627931b246a1b948e38ed12976173c2cb8135031e257209ac61f27a2))))) (q (q (q (ReplayFast.packedGroup 6 0xb0ea1e94c085634a2c6194007824e001a0dcc28d076e0ee44ec8547037104a68c68127858200041588291025241ac2008407024e0b0c25980010802311c3d742c3800210041588908824f00041698209024d0ac6160845e853f2cf45db888717650a2e6a4823f198509e608e923c830319940c0427386522e62055c0ab058508e63568e9c846f0cdc24983970d720a7a102c80f068a3d5a084c00110b1030663d8c30814b04240238205187e000c0db81ab036208dc08f928105d608e406080a50b8e1ed425184c121aa027c20283b92862348423f81c88473011c11b9281023e081400181ab036242e42d88238846f0d1c06581410212081400181ab036208dc605831d0b62101211bcc3f000606dc0238273002e0294834823684e7050461f8003035606c485c85b10c2e280470742398c2e216211bc0a514020ee4a0d4109840a011c0848a97040a04241a280030362489c0b185c7063904261a38291035606c42d3820505d609a40848c3f000606dc023823718160c7211bc2bb052250c420283b91d1e10645ba84ed16f508161a38c0b008e4ba40d881b7040a12cc29b86c1000606ac85c861715ed083e0178400840b011c9748347028212942ae402784d6013401341f78f8607da03cc07901621e9c1f941bb871606ea0fac1db0be107ae19a83f6815702ac1ef41df8cee08da0e7c03f0ead07360f881f4817316ec05c401b8032006a0dfc4e7039d06ee917864c830f06fc9844123800609ca042c0010086021437091b5223904060918101090a0afa091c1cd1ec904066e08d990472368a071c1eb0042040409184c301c5048e17a83331eca390c798935d1b81040608085ab25b5040634e8697020250cc04640c783be0a44107851f0aea0a2c0c38123254a09e420b8ec3040a17d426f86a1018e004408c80cb0cc1031e06381ba8247147c26f820f03be0a2c0c386cb02464c8a0ddc2050bda2412091c2050aea039409184df01962414775800303750a2e0ef829102fe5224277926083bf147c2ba8a010bae0a2c37b84ef02fe077c5a5428b851611345bd84ed16e10a2e4ae84ed12a1083e1458291041e112c45b428b841e11344aa84e112a1083e5b984e116e1073681c8e9c82f7502c085d4d10ca6193c4254073a76224aa02cc17f056229a45dc404f80e6273c02c804f249a26b44ea817f06ee449a027c073139e013c0bd810b15b905ee4d6817b00e607344e7410b80e6013c909820501ca032c08541cd8afa20d20bdc05913aa01cc0bd89ce821701cc4e7804f13a2112c0858001137903be0668a5903621772039c57d00e605fc02c89c913aa274c30f84f3135a0ddc39386b327e501ce4e480ef00b227542be89ad00e626f442d89d3041e000406581cd20ea21544c383472665083e4e99331121d073600080cb0636215483a40ef80b2275430f89d280e726b41f3805913aa216c039820901de0dd41b58377130e26840bf8855030a230c065814120ea06ee9a185b081df03bc03580732976311c6ef40ef80e6341c010814b2146311c6f14073935a0f9c0278073011a0a4c199880f215601644ea836b06ee26840bf8087830a0a9c4194073921e013c4e889ad0fb61e0c3bb83a7138e07fc22783e700b2275436e84bb052603ec61680ef0bc60ffc0e6822105161ad4123825527922682037c06f01aa03ea02cc0590c36274c4d6807322c205fc0fa92f280e7299c979405980b215f44d686a709be01cc93d89ce80e701cc02c86a709be15f402789d1135a1bac8b08341122605fc4e689a100ea134c1c78783025a1ddca0682f280b3016404340738afa0d1c0394087809e27442be800502fe07d44e9875901a20384487855710fe273a039c00500b705fc04782e080b30b0452440558a8a05fa027c57d009e26b402a89cf0dda0a4448790bd0f161fcc9fb89c70bae01640038b4a80b301544e789ad24f605ec4ea404f809e0a444878055139e26f44d68029062e2f6a02ac291121e26b40ff89d30afa0cfc3c5871900b626f41a989c729aa0b04027c28f137a0a4404684bb13a64c4436983c10522243c3d28d23139e110c4e394d5009a16fc4f994ba805300a429882c1008a276402c4029809e0b041d588b313b2313c8ee808700521b0c2ea85d9047a1d0486b800d27c61dac14885c50bae176441382210a5e1d943e6820f21ae44f446f91dd096649a46138457095601cc24384df230a096a014c0871166276414882c10bfa2d2c36c8a670afa00a446f8ff100e608f414d8c0904420a3c3c186b90abe209a014c8b3058215f45a5804f010e12e462789d9005e000c8fb8ca3219e00ac0f181dd03d210340148dc10376096c1b680548053012c08f8028810f22cc4ec82c10de6293c2fe85d5010e0ee40dcc00d1231021e45982c10de617f42ea89d9010e0fc411e408791660b0437985fd0ba6293c0178087040e0bc435781b885e3012c8ab84cf0bb9021e45982c10de617f42ea8a4f13b200bc0bf84af052215f46af823d21960f146e0819b0e1604cc02dc0871359013e1488b15009d0166627808b00b2016c189913085c314446e042d58aea4a9450042c18b320b02169c4af06cd0b062bb879504d20994146918d0aee0f9c00080d118a641ac44e908d0f3a4c240068075219652ea15cc1050ad10ade16b82d11b990ace4db9223131a) (ReplayFast.packedGroup 6 0xe2c29b887f0d7e2dec26d837e8717013c0fd829116ee45d43c2881709be23b40bf842f09fa2dec1bfcb730c3e49221b9c19d20ea0084190d3591e3d0bc6596804f01ca41949ad888f059601ac28787af06422ba216cc19d165a0b645b78a2306e60b2c178437391e62dd216ccb2d009e07ec1488b7722ea1e2440686eb22910a8e5ba80c7224d067616c8a6705460b84148819d1e8e203c2448a0f11e603948328b45168e171465442f190e21aea0cec291294615d40729065009e0a4491c8339203a0674035850f06421ebc577844b15d90b6615182d926b610e428786bc85b30b84507880f05c2531c00f901c859700849ad42a3804252d2129c1371b81086e05f804f026605fa109cbcd03aa2d120b2c5c1283904462858110815b02b47988949051504ee14889c3166a29ec5ca8b811a7e2402089c133017d044612d8978816f2d145418ba917a607ec39140718522013c53c8b2d16ee173442e406d895e086a005c00b1f5e011602280211f060114050804522ae348c80b868f263604847408c93202a3c3401890ed0d06180c3a1874709ea1be43ff806d1dda09ec62a8fcf04c6014c6bb917b214214fc2c885930b2a144c7f383cb08461082036c59704a50116178853080173ebc005804502ca002c01086ba801714c41b98faf06fe336c16c826d263609ec038800b05760b2c86e8ad70715002e70d821302423a0c6c88d4504a2025c3b08711001639ec1d081130e0201b405b819b1c9d002e15d800b059501c698d827b1c36084c66d81211d06364416c826d071a351412880970ec20e6c73d813b00e204441518e2880e31c4439080710e0104ee98d839d1cde1f7480440719a8a01c4036813b186e2ffc2068e748737336c1d081130e02014c737800920110e36017900886ff0b641b98faf1bda4c6c13d826d1dda048480a837f0242405480b838d07230b747c1438d8af215b484a90e70e8635dc3d5878f22463f9a1bfcc390e8e1ffc2cb90e91f050dce7d7837306fe4c6c298838d0af21dbc1c8876b072b003400790cb0aa2154c4718260872314c41c6812118aa098c3b782cb03c6314c14985e7219e108416c8fe71d0231d480a438d999214c21bfc37306fe14c2188c3111f72474c108437f86fe3eba1c5c0f720f90dfe8048121005e09aa1b9c7511f5d0db6022816486cf010c045436383f6055c49a855486a7266c244844b26b10a2e1458d5e86a3073c84a4341814a40d2060d1e101810cee00b800f01150cc64f5807712cd0c7e099804e861b35640cd8f168147028c6e0403b8076363a16dc2e706450a7e1f38ac884ef042c2c44245893a12d2111c3471b8106365bd804f165a2aac2998b78824b06341b14121824204942b14121800e0494111812101c6013414786d305820b841228347057625ea122c2e10b7e0222090c5bf044604843798007051e4424369829501123e3a111c3ad009a038c09083e50b7e17e413283470b3252ec379807518be0744268850906fe0b945a680be8243001c25c9009000e0482107c0a5011d04860908125011904860928a010b7e0c34026918d051e17ec13285b90aea0f94001820b041e2a840c48b1505fa3b3498886870cf2132413881211f29083ea5d807518be0d020f5c2fd068906a65978a2f06ee0b6a092c12705222a32090c0c716e9043e0f181d90b4204941794109879a03de1078404817f02fc59e804f01ee0a445da81a9176d03de05f8055167a013c5b889510cc62eda05fc05516e22cf4027810914fe03dc4a8833501ae07ec03e88cf02420e5c3d482870f0e1e0c01a87290ea61d8c916810f02aa2edc05f942b048a1ae461c8a4d04ed04863738bb681ef042453f8055167a013c19a80f703f62dc403e88cd052208245da8db303d611043c3822104462e843948aeb01ca1f5c0b98baf02a21ebc5f8851d004204844688c52821301545b8828f051a19d207bcbb303aa031c93d405581ee042419882bb167a0a7c1488001063e0154482834700b5015615d80cb02fe0dcc02a431f9766385c0ea429f81ee04241988951063e137c15d83470676016a084c04f167a07ec19a80f7176642f43c587190212254403b8353063e137c14f825b0677013c03b8b3d17661bb419a836714fe035c6d28287025a02cc0e0429f800e0a7c8e386ef21810c7e0278b3d066a49ec5d9410981ee2acc1488bb50d8e173459e8bb30dda013c19a81fb176e0a7c979927b06764534340835081ef013c59e833501ee2544148828d0d8e2ed45db86eb1b661e1c3c188230852514c5758baf271212bc369810881ef013c59e833503f62edc07b878b067d03de59e804f00ee03cc18f872b06da2e8453f80d703f61c6407b80b3066a2edc19f87830ec61e8c6c2436d809e0cd40fd87d523162eba18fc04f00ee0cd40fd828f176a36cc3c5871906da2e843ea8d9d175e0f0418f8bb686db11248524367809e09b4363895100ee2cf419a81fb176642f43c5871906a650543588bae86a725445d0913d21490d4604d8bb886772ed45d991c71c2e112c9528b71009e0f041e6833b0eea2eba0e4c1c900fa01ec48840b5816a0e6a1a0c50711f90626117805f03110cde369863918ba1584841432f8666016a194c3471ead0c7e0fd879f067d0c76006801704522132184c02126210bc626186ba85c34c44010857d2121)) (q (ReplayFast.packedGroup 6 0x5fc6e68139017d0406005814b1eea395c016809507261f0a07fc00b02963dd472b802d1f1e0b8404a80211b9a014c78f82d71f362a5423d8f8b092e478a05ec1210f86028608082b6812f041c0054095829602f203fc07f024a002a03fc00b00fe024e0108f1e80ff395c005814b1eea00b40c582b70f85002e0058f99024242ca005d4bb0b5e002c049807f04d5024e1868e570ada341c7c18f75296a1fd43cd90b329761d3460880a101263b7c2f08d612082083c37d4093a976002c03fc02d006309ec149400b9cae01347cc856d1a0e00c47c1807f00160a3c0268f990bce098c6b080f5214e3a847be400b80fe01347cc85e71cae341c0188edf1886002c37d407fa1563c7c0f594ba80a73734845879b0e9a30e472b402d805a358418680fe805b00b476f8e5701fe051c7cc856d0296341c0798c77216652ec11d8c5504f63ddc6ef8053012e373408288d922b201fc04980950e96059c0b4873b0e221d9c05d8275026629fa082c2bb20821bea04bce5701fe052c005402d9cae03fc0a38f990296341c0168f8301e6025c2cb92531302236485994bb069209b415d86d315523ddc782839d00a60a6207fcf7502ea3e642b580ff1a0e04146b0804f00423c7c0798e57020200e46e682b7212a2a543a58133134505d607f8d07020f038c7c740ff9eea3e0c1f780ff0242049c19040ff9eea00cc7c183ef00d63e64877879b0e26395c11d8eb5216602843e181751dbe43ac6b0833d01fe041c17e83030df6182402381ab0b6905d662a827b0802098c19e82190339052602784df0aea21fc5968b7b03f61a049798b78828f04840a590b2824b130c0a441018986428a05ec3e70f620b82005d0b3017a002c8ab8f9a817b341c0188f991f0652d47ba90ef0f361c4c050808f032a02946198d6081430aec3e1400b9a0e00c4a5d90b31f323e0c00586d318aa43741368edf1e0a26041668d61017a0ff42c08743266e3df2005c04b297642cc00583b90f3a10142a38463267a0fc433481ed0c1608d429682c280170eac005814b1f2a341c7bb8053006242cc0908f99062e52ec025812d165202843538f9b1e0a1a0416680bd078a50f40a388f91f16046423a84ad14a218bc4f08bed102a206c0ac81750e9a05e48ac81a2817b00c40908f99032a02946b082b107f902ae001804104c60492040c0ab0102097a055cac9010201541488003009a0fec1fc8c4f000a0a3c88d8607017a175c8fb843b19460f1c5ce833303c6077402185ed09be0c6c015899d03860624055810124a902f6148804d223600146278081017a439457f8263214602741aa40bd85220134147814d01020154035826b048e0ccc7f883ed11be02f419f812d0f161e0c0e087f30ec6137c292893e817b237c7f8882f009d02060408291009a130c14790e50c0e0bb48c8927104d6154415382608103020405e80430522181c1028137109902f605e813706262bfc8b840bd840a0206564808100aa12ca040c7af0522000c02683fb07f217cc8ee8c4f0c0e02f426f81850366010c040912f25320bba0c2c003009a0ab4921818504c609741b081c10aca414c2bd40bd8f5e123c02a804d052201ac0a68ac907ce0fe48ee8c4f108a203c1f680bd0366490c13182f51372186c867804f11be3fc45cb88e704e62bb205ec04d0522179c31b80811d5a3d7c79c80bd0b661e841e441b3863212b494c82ec826f01346274085809a430202ec57502990156564857d0522013430380290de617f4287813700ba021402a8dc081472e8c63980a280ab01341f386f3009e397402a8b1f15360afa02ec6f3009a0a44014805d00da44242ce81b18436370209bc04d0de60a44014804f026e017403691090b3a05fc0898dc0826f1bcc148804d0c0e00a472e804f051e17f4a16850f22360f9c55180850cae01546e082bf08d604dc0fb414d809a06c4740826b1f0606cc15d82d105ba0b147a38ded1e1a011c052814c836706c402690151dda3a042f381e5001506c674082630365027e0d881ab013d062e020818a8367002c14f828f075606cc298931b1bda1b4c18483910f8506ce14f8531057a0eac14f8d77043e0f9c4f881b316bd087e2b9804d202e4c6c80a917f0ab61e6c3a68f83043e3c3215ec3ab053e0a3c2cf91771f050a7e010829f1aee013400580391bae0ebc3cd874d1d023d1c22d8f82852b0134135418b87ce46fc170413f808604fa00ac01523a61bc40c586a6809b16ac02682bd05821002026c04d057a048414a93591ead013615e82c105c216fc163804d01110b1e09080e321650af615e80e3162a048411e42bd800e16e42de8121066e0a44046823c826b04d415e8dc105ba0b1c711435586aa18f41bc430d805e3e3a142c1210a61020e08386090dfa1862038c08306e6002c1d5828d296e311c98580708107002c04183ab06e603cc082934300420a3435d9191050a130c62392710aa237b41708c0d0f361c4c1868a9d1196231c3e1826119290c36606879b0e2603cc6ac830d0175020e66d83ab1a0614c498d8c4705c2020c3e18cf1057641021bfc6d301ed0dce1b98001051a166c000840086e70eac00542f18af2023c8fc84271642098216cc56b20290a8e9ac8d4c833b067459682d9054606741788b2d009e07ec1488b7722ea0dcc0f1820905b21e1440b8b79017e) (q (ReplayFast.packedGroup 6 0x2532063c00112c1030e000894e816f00044ab40ad8002256a04dc0011265024e000895281070004496407f800225a202dc00112790096000895c803f00044b1401392aa0006012805b0006004c1a283470002032406182631c1a007ca5d8b8d00e9007e146805b00021b4c083801e80e306640bf401f80020b842008291003e2dda02fc83d0e6d016e009807f068d007e596801f004a013c0bf8b79280602fa00fc01f16f500b69f580be804b004c06580ad068d007e5968025003e082445180130596069c08186f101ca21fc0e386d10b064d1c28e817722c209142c4809b01e202cc5828317169e524c3c58735034a05fa012c01f1146458458286f100260c5c0388291085e013c59680bf16e61bac099802507460e3c55581571606026c574866f04ed007e5ba8013062e00b403840138026007c1f380ed003e0f9c0098092803f007c065805f065d007e02d8083003d016e000805f00b6004c19789050522092c0278a670666091c146807124a250643fd80b7072e1e0c3b1893f088a22945d6405f80be004c07980cb0afa016c06340f380be15f402d80ad0026031e0388291236250645728095017d02b600089c4812b318c6d34083824e09aa02fc57d1eae007c02d857d00be020c04a8013096502560008c0100262fac5298c29182e096c7ae4083803e0004084857d00262c6a02fc0010196241202dc57d000a016c009801f00be2d0c002817f179e11e43c388230ee61ca4027836315da05ec03a800a80bf026c002817f009e004c038829100be50645a28b4717d64a943748b3f07821dd202fcc63017d00b606383bc803f4d640768013812a0004623801301ee004c065828d012a311c000802d003e0c341858fdd020249ac1998d6f153100b6148828d012a004c10b80c90186020c0658c4700e24d6402f83691252118c0168dc080bf004c9ac8f1f019621fc044401380fe02540008c4726b6017c056830b002621fc038852102920632056c07105224d644cd8441135d017e0098095000241d41f88547051a314c85d915d1dd603ca009c095000241d41f885510a8e3004104828d18a618647dc805f298a311c10b801321761014295915d015a2154079c57d036102b68ae83330f3a004402d91470b91004e04a800120ea0fc42a38c4700fe0ccc3de830b000203cc1db810d060e0654056400f809e15e48ab81710af218d4092831b02520ab4108929f017e137c3b58013001e00bc93e800922ae0eac30d8317075226e48b8876d022e1fa4103852b083e281c0e8843702ee1714095813917862c3c0c08b3e827307e40ac813916222c5c58c8267037d04e61c18139174a2f2406c864517960e1c36d873c82731164416839f090d04ae4ae895b12a624dc4aa86db02dd04a62bc92fb017e137c87b91570756186c0bf850b0a1212bc027813303e212343e8872d02520c5c88287371b9a0dc45e141298af2455c0b84125824a05fc2bc929f017e455c18f8dcd1bfe01649328074824b455c01781c0822f15e494f821107090236000808c820f03dc8d440ff80ee025a06dc2f9017d022e045804d1c21022e06d804101fe0a44958808a81b7036c1478845068e220a06dc04d0dde0a3c07f829125624b8c42281e101b504163a0822f0d26532207fc005108a0d1a068c347068a43d429d40a79052196a04bc30f267d01fe0008c0118a6061c038829105760a3403f8097062e048413580a7188e034407f85470a920fc411890cb20ea0bf400b826116c622341b086cb087622d40bf903b283227743f1837709ca2f4207fc001051a045c623812100064974200826b05221694623807105c2002c16a80750112472c0be891281a3025c14680a7024209ac068800118a61e748ae800d045e4a9c1ca94c881a3029c04b8001051a300462981870a8e15e486583c51991029e04b800118a630041a2919f030e0c12050c46d0285025e000823d00023004629828d012e151c2a880a104d6029c1048585188e4a940c3829101e60aec14590b301a203fc117800d002e0f14a66826105da0d241ac88eb0dea04ac407867d043a10fc05d40ff8aa2151c7dc82a704c2003c3ce90ba81a301c414880d10351029e05391a30c310346000828b048e0a3415d80d10202024c18580fe820306e408140ff80e20a445978a2f0276068493d40d185c24d6451840a1812e00041468c0118a6061c0938265012a311c2c2812905c242cc06892a500e2000414880a1113e08241ae82a70c3102860d490b2812f00041468c0118a6061c04b80950462432c1e288c6812f00046008c53030e01d48594095800208f203fc00118a629c42ac8553051a300403f812104d6098400b90cb193d01fe0008553051a04f4118823c805b044c027401f8da60b82000c07f00020b84010857d00590006000935900d6007c1108b79009e2cb437381fb1859007e000802126b201fc00f409380e20a441a9407f80024822016cc47003d002e72b800b02963dd401687c300fe028478f407f8042002a016c00b012602f403f802d1f06002c04a81c1012e3e646b08e57056e25d407f40bd8016052c7ba8e57005a04040908f1f00a6025405e405382020134005814b1eea01fc0bf8dcd00a6067c61d8f9a82033e0c005814b1eea01fc6b0817f1cae3e640808dcd033e04144ba87c301ff03fc7be41058202) (ReplayFast.packedGroup 6 0x3565a380bf012e05fc0998071006a12bc841845700b62d2431f84f309161f4439686a8812f00d406a809701aa00d4103805b0a722cb422180e9822e2cea06ac0350afa013c5a380bf22c22d24103805b01a62d1429c8b2d028220ac08a40d3806a016c45f814b01a5025e0c381f5012d034e59687d5167501c6571880f068a01c204bc7d5165901c6027815700b607e407481730e4a1dc401a8f57095e02345a382fb044208f201ac04f00b62d0c10080e9006a2cb42268b470afa025a01ac0e9009e016c5a18201029e00d459d90a50e2e1fc499f8b46806b2d0c02d804f00062d140a780e904024dec03887ef0fe2074c06a80d30e521c5c0b680f9006a016c5a1814f115222b405f812f041a1c320a7ce51000606220a5c6e30282204c4158af282831c6c39684be8273033456c4023809a008a098c14d0201047e0268a4e823301342fe4117809a5352070c12101c1042602691dc820f0b4c0304105831e009207ec16107b903d619c882e81d3163402d40dd866a3692068c0030971032e36d81be819315b48ac854322f501762eb805c8173001c055c09501c602ac14240af809a04041328a0c81570c6c055804d015e0b04090808d1ff102be159844f027102ae55581210c422cb49ac80ab0a022e7a055c04d16ee048499987590191029e2fa89a880a3001c0284095800e023409084a6810b08ac080407188a223d42944061809a001c0c2805182420234298404381e60d5c0f6402b87f2367200dc14f03d9000e00d80031165006e0018021080a2c5442c4003809a175c2fe86d929aa313c5a5801b00860fd48678ca3005607a4001840d0afa00bc0f38029068e0d149ca886b00ea02fc027817f012a01c2021c04d29aa313c2eb8b4b00360f9c259802b079a24e465180210102305c2be825b009e05fc6e08131150100f6056809300b618ac902401b810a1bcc36085d7003600f40218051005603f4a1e804b1271014601e80850dde1bcc285825b0bae006c02783670afa34b403b81a68087501c01ec03d008603a462480af03c9010e04286f30d82175c00d81b306660144021804b044a175c00d81b3065101462eb801b0366021437986c1250200ac194403d810a1bcc36085d7003653740238fef0296046408f81412902102a018c125278d007e160802f0af249f400f876b001a003c1b28031000209aa018c6ef231e078200fc57924fa00bc8ab83ab0c3602fc005801f02fe1adc0cd81a11976123407a823f0f9e029c056401f81ce003a00cc2830201005600c80150966006400a808b22c21bc409582b904c6007c01888f90b1219ac06840318242005400c91610572007c13182e7053a18cc0458101034a28340f490db031a0d1200fd1610256070ca1c80f70969006600c9161057200648b086f125420b9c15d906f13e2076488982a480330084950808b080e06148044015802a00c417386310c660bac0908319019a0314131801f0a32082400c803d00c20f641ed865121b6040c07694a70b5900f628c819d095a19ac36781d70b5a19440be90da803f005413180c5019a022c8b0802101ba00c4173819502424a8460e86310c660bac15d861b0cfa02cc18b8051007a3604a5391d3037a07bc0808345034a09b41158229020603b40d881c90b1e02e436c8409003e20840ea8213046e041c16480ca803f3e5400f837b0ef61dfc3d58749049e0d4470f401f9f2a007c1be877f0e920d44716834b1c3d007e4d288350f161e048c9801f17f6279403b82c8807b00c431880150d26014434c81b50376022c8b0802101ba4c6a00ac03101561bc409582e705d60054349855d020a19cc30e403b807a073c01d4015806218c409080ab0de2098c04580150d4a1544068c2e701a2040206ec185021205c2055c0310156049417386310c66022c080834517e2058c07982810456171c0b380ed032602e420a817100ea3e0a055c03105ce045a018c0310116048408b863b0c1a049415a82632206078c17e80ab294e0692055c031022e18ec095866f0156049430682b504c607c462f816301ba309484184ad14be145c3ea817f02ee144466841178cde098c1af4031806204947fd8232806318ec11940038006045a000c0010061034600180d081230004048401580060052104c00305410816000833083ef00045934073800201ca0fac001055d0646000819082c300040b041f180022c1a0f5c00315890796000858683a3000436b41c9800613620e3c00103e9070e0018730837300040e441b3800642e20d8c0030821065e00081968357000423240638002018a0d4c00104e10576000815c834f00042ff41a580020dba0d1c003115d067e0008688833b000c3b6419980020a6a0c6c00313e9062e000913c81bf000406f40238002008a0c4c0011855061e0008920830b0004500418180062e720bec00310f905ee000920c82f3000446f4177800212ea0bac001129505c600090d482df000488d4169800638320b3c0010c49052e000919481fb000c07e414980060f5a0a3c001052d050e001885e827b0004986413b8006214209cc001065904ae00092b082530004981412780024a32092c0010c5904360009234820f0004892410380061c0a067c001019d0406000829281e7000410540f1800224c2076c0030ac903960008926819700044b240c98002)))) (q (q (ReplayFast.packedGroup 6 0x2fc0278133101e2bc40ab839880bb01c430d8339181219042c4886100590146028817e80af004405f916102fe137c01c8913009e0146099807100ea23b403980ad164a01e2008c0390de245842a0853703b607748e586a70d4a474c3198103002212bc397931d0b46013c0bf80bf00ea04cc6e682e922ae0bac188880f1571004631986a50206474c25a80110f82168c06b804f02fe02fc03a81331b9a3e0493b82e90499004687b83b900122b9c97b80110bd500e614e86f109f614dc0ee81d90ef2001c01c84170083035c02840398cda1a8c3528631029231142ef8583087500d67ab802b806a0fec010804f005612bc2be803900822af40368083196a2ad201cc04f02de00b40388039009e038c035812d012204fc3d486a70add00e605f8dc1014604cc296817f08ba257c2ed8c6c805700e4065802b0059010602780bf024e094a01cc0210262038c1fd803507ce15f47d78d7700720b641d787910f5609b47a482511dae09ec35d4035804201741fd8035095e008405f8041038e0cec0b78057019e027c2be80a2806b008405a806b009e032c211800701660f9c01a8a67016e0ce40cc87a90192265c3c3878b181a1ca43f9879302e602fc3db81d309021494143845280af010419d88e5019e015c328405da1ca1aea012c1fb072e1e1c394887b01f500665eb8071009e009402e833901d22eb421583c1080612bc00c40e9809e1f5400ccc711785000e0018018810b000c042400180060002072c0030209037600186f481b3000c5cd40d78006065a06ac0030349034e001817a81a3000c4d240cb800605c2061c003027902de0018afc816b000c086409b8006026a04bc0031319022e0018ad48103000c5fc407380062f4a036c0031575017e0018bbe80bb000c5ea405580063012026c003178d00b600181008053040c2d680ec801b00347684013811a01cc67f400d8d0608e2001c00302fe00b40099161040e1bcc0278029062e0034026807103f615bc1cb87a90f0e04b4394914702e6054408c811f289609aa009d161040e1bcc0278177264a14e405f81190b8a01dc01280ad0026032c049402d80520d1c0168071000605fc084884527b2015472f800a80ab2114084802900be01c418b927b09be0352016c3450051000e001804f00520c5c0068071051e00b402a8176805b01c40148347009e0c5c02e8029062e21140168bd680bb1b9c08987a880ab015412381e480ab108c03b80ad01a6434c23c400380060a3c02a400380da065402e8003051e29f202ec029068e0aec0388021009e0c5c0bb8081022e022c02e82a2811700a41a28117096e175c1a3802100be2a843248fdb01f101b6027826d00aa01c4036817700520d1c15d80210102045c25c408180be00340268b6f01862eac3318d371986347c4ba8ce080db000c0618bab0dce044c06e4055805200841a382bb00be0034026814d00aa05dc6988cbf1a3625d466f4055a17e1012014c06500060f9c0a6804d00e20e04014806b00aa02040bf8977009e15f4064899702f21b9c19f806d174e02dc46d80d902d60a1c0aa8153016901b602791d7031500a6014822d00cb0234045405f80be00a402f80650006023411e8b1505c24d64036405d80e2075405b807b00b9017e1a3800d009a09ac435805f1861022e0bb86fe80db05dc67f4065801a16dc14a40638e0e002a02ec071016e017406b88bc80bb2f3c41880b6801b003402e808105710176010800c802f0c042d4400d812e005c13180e905fa003407289f10212101c045835f00ba047c0e8889f0015017604b801701d20bf400680e5080e0d1c1818063014a0a3c0a6808b0da603342ba819100ba10ec5b5818107e2151c14440638212025c00b826301d20bf400680e5080e27c41af808b113e3e3a00bc859001b022c00680f701ca0b8400b81170de6046408f80650a5a057401d806300da52ea031c06307a501b604b826302120394045804d0bce02240629243035e0c9c0cf8ed1020e173a032d1b50112002a00bc14d01a215d2006c097026e03940268b1501fa0444379806d0232003400b80650229044607e83e7162a098c04b810901ca022c02685e71da2173ca5d8111014a490c01d83e9020d03f658a8097026e053404580fd0aea52ec1a28347096e287c18a8fdb069a0aa40f581a881fb042437981170c46160c09580fd236904560268345068e2a1c0d182e70af61cfa083c597074a310c73440f9835252ea074c345012d03968d4828f06fe00bc42c40978afa025c67f828f110605da06ac25b230a22ea069c0e51b0a030a048cb29012103267988cff13b23d5a058c68105c6120c0644097805e3d5a02dc6e301ba016a03cc6eb103101c6027805b806a01e42be805b00ee07e40388b3f168e191465a918b168a1c9402687d3017e07f408a40798afa01c459f815900b601dc0fc8b49168e191436d863f26d101c60388b2d009e01e45a281f5168e15f4069407980e2016c5968035168e03a4027857d00f6036422180b1028201e438a882b0e521d4c32d841b290901c602780bf168e025c0bf805b026601c439987290d5101c608380d5012e05fc05f8133168e00d43ea8b3b00e24e240b1865500b603e4630866f0da622fc1378b44820f00d406a80bf020e025c0bf84e9022b0a745a040f982fe073457c80752275) (ReplayFast.packedGroup 6 0x8f41418263005e483c0a380270052162c0d640278036001401080250af20ba411e802f001601c401388c70c7206b2012c021000a08f402487550049009e06f803a8037008402f82e505ce0484016826b00b6002c11c80271da200341b287c7016212a44bc80190036000c5bd800f10b1006e016827f04aa008400283450602006c07380dd002e162426284c90ae1006e1738021005a09f417280f3068a0aac17f801b008600f4263857080bf00b40028021047a0b0446b404f8ade0e5a01dc00b11aa33fa002c03b000a004c090802d00420cf417e94bb05ba291c013811d23020d048f540278042009a01dc005068a00840028121183a0aec17283510e961e6401d82fd1da2015400c90ee800b00b402f804f023a001404a80632302095413580692069018e009807100420cac85982df1ec9017e02682bb00321f0a02ac05504763af202ac0211a21014e010804f000a129a027c02100260adc6e082dd216501360108052806b046c60581b28043010401a836d00420efa01ac0411f7a00d415d808d07ce1f0a01ac01300d601341688034809b01047c74035811a008401a402b800612ca013cd991b4608ec668402382ba008c013804d000a0b940118007005501360118007027e018a015c05b0645008e25c80118032000c5bd8023027e001425a802b005a4d646ce8cff018605d430f801105d2382c84b823d046a0a049a98668805714b401540238a5a00ac011400d801a52ea015c00505ca0bac090802d0c960a0402d805f0d09008e001801916f604fc016807126b233fc011819506ee02f2011c019000a12d40d5849f0276182a008c01926b23d92002c0130056000c18d8005003200b40388333001e2dec3108500800b00ac00180130032019c011802b000a023c27e83170006137c1e0812d095e278c05f804f0022072c5e48495009900ae0028023011e00ac305849f096500ae25c8005011e06dc2138061004650dc0fb827d04d500160478023000a01b42588497005602fc382831b0c1d00161f3802b00da01840ca8023084e001405f8055079a125c06586911f5e35dc16c85e501323f942398fe080ab01b42594005814a001418d805480db009c047804f00e20ccc09682070a6e1b640bb87a880570024011c3470045009e007802c8047008c013802b080101a613181eb013a03ac18e4023804e001c015802f04f209ac02b802305e1009e047927f011a004c013870900d204841d886a700cf019c0054069811a00143848013028a2dec54e8cff1eca189c0dc40278e1206dc0468027000a02ac031c26b004600b2013c063036e009c034860b04fa00b2034c2ff0685018e009808d02ee018a033cb7b06ea01c202ac0471dc2015a01ec4cb06ad008e13d823c8033008c1f3808d00ce01c400c804f066a33fc1a282f7007a04840fd80030ade00b413682bb185a34dc670822100de01b402a806900fd01be19a81fb072e1e1c39487d7018e01a4040406d824234dc5f882e700161a0c69c406983f60cd4616844f10ba01bc164857f22b21d14113406787ce02340338d390afa33fc670802d00e20d14136804f05ee1b9c67f80f503f630e419f87430f0e1d3c3b4872910460b3c0b9865d19ea055432182fd044e339a033c57d0c36013c7558070807b0f9c04680190006004c011803d00160b7c670403d863634e200cc3e70032008e03e804e80330234504400f801e008c257802b000601c42b7857d007a15f403880030ade07fc1cb87871046013c05f87ad003100f6038804f03f600f2011c0ad000601c42b784af0afa07fc5e0804f00ee42da007c023000e09ac1fa827d04f6003c033804b076a00940c18347068a0aac1e8406787ea09ec007827d04ae00ac11e8347068a05a40348fef021e0aa40f682f3034614b49158003068e0d140b480691fde0aa461a850900b225e2007c003001d014e4748f308047000c011826300ce04949e3812b0422001c705802f005610044d4906709e201d40294067819a031410382630006008c705802f095e00ac20090df00ce035450686c3014e06bc29b4023817e01b42578263005e0314066857d004602940db80a100ad01b601784af005604949e3802519920d1c179846d01b5008e011802519920d1c1a28169193e0bcc1548b830af6071202fc34700b62964664405d82b6057c0f5917080b7235c016405785de40fc0094051800612e201cc2ed026a004a012c1f305ea004e54f808303fe00940018abd0ade015c009809727560142009c025002600e49118057000615bc55e87d5010607fc1cb87871046016c56193a716a9016e0ff947280af00940098039157a1f540018991159e2324565403995622af404181ff00da00e42e58492802723ec1a3801280a300e411b4025804a014401c8a9f069e1fdc3c68203153e2af42be833e80a3034c0128abd0136025c10089e701fd0106015808c804b262c4f380f1011600e454f898b0dd601dc0124035806a33fa01cc08301a62a7c2248abd0072013c55880bf0faa02a201cc44f155500465e0805f00b6024a001c00322c2023c0bf85110666088a001c003002215f407040118006001c3788041024202bc4a1838905ea0bbc3518085023a3aea001c01100ae1a4c05f916102fe137c01c86f1009e0734028805d00e6042c9c280030b1101ce03880730dd6)) (q (ReplayFast.packedGroup 5 0x52ec006802d00120d1400780510015003e1538255003a2e32002c02d11ae003400780cd018a007c1038004801f088403883170252006401380d910d10036009802d0012003c00d80150022003200ac263141a032c98d401185ca0c8a006c013001200b4007801b002a0b6c135827f04b20d941a28071062e01740e08c9f09be49ec00680e70056059472c80ec801b004c06e94bb1da20bcc00682390602005c1028589098a004200ac001001200840178e69002a00cc67040158002004c00d8ed10042098c2e78597001200bc73494bb005a0f9c13684f91cf2008c00a800a8047098c1a282a706b50086016801b04d60954182401f805a235c06680c5014a00240178345007605a417e89390411006e0168009001e000418b822100e2299c06887870ea6090200ac67d20b900460008cc50f8e3372005c00101be3382004c0011d2100161a2802d050200ec042861080030014000806100060aec05c40058012000409082c100c20014010804d007e30443a5871104d20994003803921660044145852123f606843e18ced00f602ea004c00102420052000c00100120aec02940098026002c0008021216608f400d80150046009401080010a4208f436983250012455c0268c110e961c4401f90b3000a0a2c1358b5d1d421f0c1f58d1e8037001446b827b0502011c0778034802b0084253400b8002001401c40098002001402b40018052085400c8001001200bc01e4009803209ac009800500423b441b2803d006e45640048749100e0054179800d0016008c02580e70a4e011410380e4802b008400f931a801700240108ed10016004c00282f3001a08e4011804b287a25e406092b3297a15c2000c029042a004c000826b005e008400a8139018a02940178005004200b401d81690502050c10481ed040e24e200ac00b00520854009800104d600bc00c80050062005403a873703be13c4268805900361f0c34640298052085400c803d004200a410a804300920294009800505e60054062813904420c5c038802d00760d1414080850c2207bc02787870ea6101c0134049804200a410a80130086002c01880150032101c04440318026001401882f2808700a410a826b0002006401ec7c300a900a610a8028806b04ac0918074805300a40098035000a02942a6403b9a1200b201ac0490026001409592a1006a0bca014c26b0042000442c402782ee090a012c04714b2046a00dc50900061412002c0050c1a006c01240058036001413c801b002609240054025a3aa001200dc02505ce0b9400d8005005e33240108858804b001400d80250af22d5c002801b004a15e4306802d0042) (q (ReplayFast.packedGroup 1 0x19409080028003001c2be80030002390a001c215001201040058005001a00b40388009002600641a28087097252ec0018b7b06d62c0a005c013000a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32828 : (runProg 6 (evenMask 217) (s32828,get4 s32828 0) p32828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h52 h76 h82 h84 h86 h88 h94 h96 h102 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32828 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R Z7819 u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),Z5112,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5869 u124 124),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2920 49),Z7169,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z174,Z4174,Z174,Z174⟩,⟨(R u88 Z1161 88),(R (R Z5477 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2154,(R (R Z6559 u52 52) u116 116),Z2154,Z2154⟩,⟨Z3194,(R (R (R (R Z7275 u52 52) u82 82) u104 104) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u88 Z385 88),Z4712,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1371,(R Z5662 u96 96),Z1371,Z1371⟩,⟨Z2390,(R Z6829 u94 94),Z2390,Z2390⟩,⟨Z3325,Z7577,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z645 79),(R Z4966 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5764,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7030 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R (R Z7714 u94 94) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,Z7839,(R u65 Z29 65)⟩,⟨Z917,(R Z5144 u96 96),Z917,Z917⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨Z2978,(R (R (R Z7199 u52 52) u82 82) u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z225 65),(R Z4470 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1257,(R (R Z5535 u96 96) u106 106),Z1257,Z1257⟩,⟨Z2229,(R (R (R Z6678 u44 44) u52 52) u116 116),Z2229,Z2229⟩,⟨(R Z3225 u94 94),Z7297,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4761 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5693,Z1400,Z1400⟩,⟨(R Z2475 u44 44),(R (R Z6864 u44 44) u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3418,(R Z7641 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z691,(R (R (R Z4993 u38 38) u76 76) u102 102),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5789 u38 38) u102 102) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),(R Z7063 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3645,(R Z7743 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R Z5163 u38 38) u102 102) u124 124),(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨Z2036,(R (R (R Z6222 u52 52) u82 82) u116 116),Z2036,Z2036⟩,⟨Z3018,(R Z7234 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z275,(R Z4564 u106 106),Z275,Z275⟩,⟨Z1291,(R Z5559 u106 106),Z1291,Z1291⟩,⟨Z2319,Z6727,Z2319,Z2319⟩,⟨(R u127 Z3249 127),Z7371,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z491,(R (R Z4857 u96 96) u124 124),Z491,Z491⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z5720 u38 38) u96 96) u102 102),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2515 49),(R Z6905 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,(R Z7667 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z722 u94 94),(R Z5016 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1765,(R (R (R Z5805 u38 38) u102 102) u124 124),Z1765,Z1765⟩,⟨(R u86 Z2797 86),(R (R Z7115 u52 52) u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3701,(R Z7762 u44 44),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4110 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R Z5192 u124 124),Z1075,Z1075⟩,⟨Z2108,(R (R Z6439 u52 52) u116 116),Z2108,Z2108⟩,⟨Z3124,(R (R Z7250 u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4610 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1307,(R Z5598 u96 96),Z1307,Z1307⟩,⟨Z2349,(R (R (R Z6761 u52 52) u82 82) u116 116),Z2349,Z2349⟩,⟨(R u63 Z3268 63),Z7445,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4892 u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),(R Z5743 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2538 113),(R (R (R Z6989 u52 52) u94 94) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3524,Z7684,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5041 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,(R Z5830 u124 124),Z1814,Z1814⟩,⟨(R u127 Z2850 127),(R (R Z7142 u52 52) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3737,(R Z7797 u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R (R (R (R Z7824 u44 44) u52 52) u104 104) u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z793 79),Z5128,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,Z5879,Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4336 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1174,Z5509,Z1174,Z1174⟩,⟨(R Z2158 u44 44),(R (R Z6590 u52 52) u116 116),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3198,(R Z7279 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u88 Z396 88),(R Z4733 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,Z5671,Z1381,Z1381⟩,⟨(R (R Z2399 u102 102) u106 106),Z6840,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3372,(R Z7592 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4972 u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5769 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7040 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,(R Z7719 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3863,(R (R (R Z7846 u44 44) u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z960,(R (R Z5148 u38 38) u102 102),Z960,Z960⟩,⟨Z2001,(R (R Z6091 u52 52) u116 116),Z2001,Z2001⟩,⟨Z2986,(R (R Z7220 u82 82) u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1264,(R Z5541 u96 96),Z1264,Z1264⟩,⟨Z2238,Z6698,Z2238,Z2238⟩,⟨(R Z3229 u94 94),Z7333,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4815 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,Z5706,Z1404,Z1404⟩,⟨(R Z2479 u44 44),(R (R Z6871 u52 52) u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3434,(R Z7645 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z695,(R Z5001 u76 76),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5793 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z7095,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3661,(R Z7748 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4014 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,Z5169,Z1037,Z1037⟩,⟨Z2040,Z6302,Z2040,Z2040⟩,⟨(R u63 Z3036 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4590 u38 38) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1295,(R Z5569 u106 106),Z1295,Z1295⟩,⟨Z2329,Z6738,Z2329,Z2329⟩,⟨(R u127 Z3253 127),Z7387,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4863,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R (R (R Z6914 u52 52) u82 82) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,(R Z7671 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1789,(R (R (R Z5809 u38 38) u102 102) u124 124),Z1789,Z1789⟩,⟨(R u63 Z2811 63),(R (R Z7123 u44 44) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3707,(R (R Z7767 u52 52) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5427,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6466 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),(R (R (R Z7254 u52 52) u82 82) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4618 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,(R (R Z5608 u38 38) u102 102),Z1324,Z1324⟩,⟨Z2355,Z6783,Z2355,Z2355⟩,⟨(R u63 Z3272 63),Z7462,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z576,(R Z4903 u124 124),Z576,Z576⟩,⟨Z1503,(R (R Z5750 u96 96) u124 124),Z1503,Z1503⟩,⟨(R u49 Z2546 49),(R Z6996 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,(R Z7688 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5052 u76 76) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1819,Z5836,Z1819,Z1819⟩,⟨Z2862,(R (R Z7153 u44 44) u104 104),Z2862,Z2862⟩,⟨Z3756,(R Z7802 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R Z7828 u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5134,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5958,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),(R (R (R Z7185 u52 52) u82 82) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z194,(R (R Z4388 u38 38) u102 102),Z194,Z194⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5522,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2211 u44 44),Z6626,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3208,(R (R (R (R Z7284 u44 44) u52 52) u82 82) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4744 u76 76) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R (R Z5675 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6845 u52 52) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R (R Z7631 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z660 79),(R Z4978 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),(R Z5773 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2701 49),(R (R Z7046 u82 82) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3632,(R (R Z7725 u44 44) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,(R (R Z7852 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R Z965 u84 84),Z5154,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2019,Z6122,Z2019,Z2019⟩,⟨Z2998,(R Z7226 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z244,(R Z4530 u96 96),Z244,Z244⟩,⟨Z1282,(R (R Z5551 u38 38) u102 102),Z1282,Z1282⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6707 u52 52) u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3235 63),(R Z7343 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z471,Z4822,Z471,Z471⟩,⟨(R u20 Z1408 20),(R (R Z5710 u96 96) u106 106),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2501 u104 104),(R Z6876 u44 44),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3452,(R (R Z7649 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z708,(R (R (R Z5005 u76 76) u96 96) u106 106),Z708,Z708⟩,⟨Z1736,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1736,Z1736⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7104 u52 52) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3684,(R Z7753 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4052 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R Z5177 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2050,Z6334,Z2050,Z2050⟩,⟨(R u127 Z3061 127),(R (R Z7242 u82 82) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z300,(R (R (R Z4596 u38 38) u102 102) u106 106),Z300,Z300⟩,⟨Z1299,Z5577,Z1299,Z1299⟩,⟨Z2339,(R (R Z6745 u52 52) u116 116),Z2339,Z2339⟩,⟨(R u127 Z3259 127),(R (R Z7395 u52 52) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,(R (R (R Z4869 u38 38) u102 102) u106 106),Z512,Z512⟩,⟨Z1470,(R (R Z5730 u96 96) u124 124),Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R (R Z6929 u52 52) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R (R Z7675 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1798,(R (R Z5813 u38 38) u102 102),Z1798,Z1798⟩,⟨(R u63 Z2826 63),(R Z7130 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3715,(R Z7781 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R (R Z4154 u38 38) u102 102),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1142,(R Z5447 u106 106),Z1142,Z1142⟩,⟨Z2135,Z6486,Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R (R Z7260 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z349,(R Z4656 u106 106),Z349,Z349⟩,⟨(R Z1337 u94 94),(R (R (R Z5623 u38 38) u102 102) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2364,(R Z6811 u104 104),Z2364,Z2364⟩,⟨(R u127 Z3293 127),(R (R Z7476 u52 52) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4911 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2550 49),Z7008,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3572,(R (R Z7692 u44 44) u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z759 15),(R Z5095 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5845 u106 106) u124 124),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7157 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3761,(R Z7808 u44 44),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R Z7833 u44 44),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5138 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z6006,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2961,(R Z7194 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4436 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1241,Z5529,Z1241,Z1241⟩,⟨Z2218,(R (R Z6663 u52 52) u116 116),Z2218,Z2218⟩,⟨Z3215,(R Z7289 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z434 65),Z4756,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,(R (R Z5679 u38 38) u102 102),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6857,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R Z7637 u94 94),Z3397,Z3397⟩⟩,⟨⟨Z679,(R (R (R Z4982 u38 38) u76 76) u102 102),Z679,Z679⟩,⟨Z1659,Z5785,Z1659,Z1659⟩,⟨(R u49 Z2719 49),(R (R (R Z7050 u52 52) u82 82) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3639,(R (R (R Z7730 u52 52) u94 94) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z972 20),(R (R Z5159 u38 38) u102 102),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2027 u104 104),Z6166,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7230 u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4550 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1287,(R (R Z5555 u38 38) u102 102),Z1287,Z1287⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6719,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3241 63),Z7354,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z478,Z4848,Z478,Z478⟩,⟨Z1413,(R Z5716 u96 96),Z1413,Z1413⟩,⟨(R Z2505 u104 104),(R (R Z6882 u52 52) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3460,Z7656,Z3460,Z3460⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5801 u38 38) u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u86 Z2783 86),(R Z7111 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3691,Z7758,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4084 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),Z5186,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2084,Z6346,Z2084,Z2084⟩,⟨(R Z3094 u44 44),(R (R Z7246 u82 82) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4604 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1303,Z5585,Z1303,Z1303⟩,⟨Z2344,(R Z6754 u82 82),Z2344,Z2344⟩,⟨Z3264,(R Z7429 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4873 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z6975 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3515,(R Z7680 u44 44),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z742 79),(R Z5031 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,(R Z5817 u106 106),Z1809,Z1809⟩,⟨(R u127 Z2841 127),(R (R Z7134 u52 52) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3722,(R (R (R Z7788 u44 44) u52 52) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z159,(R Z4164 u106 106),Z159,Z159⟩,⟨(R Z1154 u24 24),(R (R Z5464 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2144,(R (R (R Z6522 u52 52) u94 94) u116 116),Z2144,Z2144⟩,⟨(R u127 Z3166 127),(R (R (R Z7269 u52 52) u82 82) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4680,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1364,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1364,Z1364⟩,⟨(R Z2372 u38 38),(R Z6818 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3318,(R Z7567 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4919 u76 76) u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1519,(R (R (R Z5759 u38 38) u102 102) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2575 113),(R Z7022 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3595,(R (R Z7705 u94 94) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5106 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1853,(R Z5860 u124 124),Z1853,Z1853⟩,⟨(R u88 Z2889 88),Z7162,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3765,Z7814,Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3816,(R (R (R Z7820 u52 52) u104 104) u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z768 15),Z5114,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1868 u116 116),Z5870,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2921 49),(R (R Z7170 u52 52) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z180,Z4176,Z180,Z180⟩,⟨(R u88 Z1162 88),(R (R Z5478 u38 38) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2155,Z6562,Z2155,Z2155⟩,⟨Z3195,(R (R Z7276 u82 82) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z390,(R Z4716 u124 124),Z390,Z390⟩,⟨Z1375,(R (R Z5663 u38 38) u102 102),Z1375,Z1375⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6832 u94 94) u104 104),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3326,(R (R Z7581 u94 94) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4968 u76 76) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5766 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7031 u52 52) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R (R (R (R Z7715 u52 52) u94 94) u104 104) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R (R Z7840 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u20 Z922 20),(R Z5145 u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨Z2979,(R Z7215 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4478 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1259,(R Z5538 u96 96),Z1259,Z1259⟩,⟨Z2230,(R (R (R Z6679 u44 44) u52 52) u116 116),Z2230,Z2230⟩,⟨(R Z3226 u94 94),(R (R Z7304 u52 52) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5697,Z1401,Z1401⟩,⟨(R Z2476 u44 44),(R (R (R Z6866 u52 52) u104 104) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3420,(R Z7642 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z692,(R Z4997 u76 76),Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5790 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z7065 u52 52) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3654,Z7744,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3931 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R (R Z5164 u38 38) u102 102),(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨Z2037,(R (R (R Z6223 u52 52) u82 82) u116 116),Z2037,Z2037⟩,⟨(R u63 Z3023 63),(R (R (R Z7235 u52 52) u82 82) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4568,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1292,(R Z5566 u106 106),Z1292,Z1292⟩,⟨Z2326,(R (R Z6728 u52 52) u116 116),Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R (R Z7378 u44 44) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z502,(R Z4858 u96 96),Z502,Z502⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z5721 u38 38) u96 96) u102 102),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2518 49),(R Z6907 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R (R Z7668 u44 44) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z723 u94 94),(R Z5017 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1786,(R (R Z5806 u38 38) u102 102),Z1786,Z1786⟩,⟨(R Z2800 u102 102),Z7117,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3703,(R (R Z7763 u52 52) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4114 u76 76) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5419,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2109,(R Z6450 u94 94),Z2109,Z2109⟩,⟨(R u63 Z3127 63),(R Z7251 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4612 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1308,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1308,Z1308⟩,⟨Z2351,(R Z6763 u82 82),Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R Z7446 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4894,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),(R Z5747 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2539 113),Z6992,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3536,(R (R Z7685 u52 52) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z748 79),(R Z5042 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R Z5833 u124 124),Z1815,Z1815⟩,⟨(R u127 Z2852 127),Z7146,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3739,(R (R Z7798 u44 44) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R (R Z7825 u44 44) u104 104),(R u1 Z18 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5129 u38 38) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1885,(R Z5911 u94 94),Z1885,Z1885⟩,⟨(R u113 Z2946 113),(R Z7179 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4374,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1181,(R Z5510 u96 96),Z1181,Z1181⟩,⟨(R Z2159 u44 44),(R (R Z6591 u52 52) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3199,(R (R (R Z7280 u52 52) u82 82) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R Z401 u104 104),(R Z4737 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,(R (R Z5672 u38 38) u102 102),Z1382,Z1382⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6841 u104 104),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3373,Z7593,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z657 79),(R Z4975 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5770 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z7041 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R (R (R Z7720 u52 52) u94 94) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3864,(R (R (R Z7847 u44 44) u52 52) u116 116),Z35⟩,⟨Z961,Z5149,Z961,Z961⟩,⟨Z2002,Z6098,Z2002,Z2002⟩,⟨Z2987,(R (R Z7222 u44 44) u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1265,(R (R Z5542 u38 38) u102 102),Z1265,Z1265⟩,⟨Z2240,(R (R Z6702 u52 52) u116 116),Z2240,Z2240⟩,⟨(R u63 Z3232 63),(R Z7336 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,Z4816,Z455,Z455⟩,⟨(R u20 Z1405 20),(R Z5707 u124 124),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2492,Z6873,Z2492,Z2492⟩,⟨Z3437,Z7646,Z3437,Z3437⟩⟩,⟨⟨Z702,(R (R Z5002 u76 76) u96 96),Z702,Z702⟩,⟨Z1712,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R Z7096 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3663,(R (R Z7749 u44 44) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4016 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R Z5170 u124 124),Z1038,Z1038⟩,⟨Z2047,Z6310,Z2047,Z2047⟩,⟨(R u63 Z3037 63),(R (R Z7239 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4592 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1296,(R Z5571 u106 106),Z1296,Z1296⟩,⟨Z2330,(R Z6741 u104 104),Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R Z7388 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4866 u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1452,(R Z5726 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6919,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,(R Z7672 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,(R (R Z5810 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u63 Z2814 63),(R Z7124 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3708,Z7768,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4146 u96 96),Z141,Z141⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5431,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2131 u106 106),Z6470,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),(R Z7255 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4620 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,(R (R (R Z5618 u38 38) u102 102) u106 106),Z1330,Z1330⟩,⟨Z2358,Z6789,Z2358,Z2358⟩,⟨(R u63 Z3273 63),(R (R Z7469 u44 44) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z586,(R Z4907 u76 76),Z586,Z586⟩,⟨Z1504,(R Z5751 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R (R Z6998 u52 52) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3557,(R Z7689 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z754 79),(R Z5053 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,(R Z5838 u106 106),Z1822,Z1822⟩,⟨Z2873,(R Z7154 u104 104),Z2873,Z2873⟩,⟨Z3758,Z7804,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7829 u104 104),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5135,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,Z5982,Z1897,Z1897⟩,⟨(R u113 Z2955 113),(R Z7190 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4426 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5523 u38 38) u102 102),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2212 u44 44),(R (R (R Z6641 u52 52) u104 104) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3209,(R (R Z7285 u44 44) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z415 1),(R Z4747 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R (R Z5676 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6846,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R Z7633 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z669,(R Z4979 u76 76),Z669,Z669⟩,⟨Z1629,Z5782,Z1629,Z1629⟩,⟨(R u49 Z2705 49),(R Z7047 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3633,(R (R Z7726 u44 44) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),Z5156,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2022,Z6130,Z2022,Z2022⟩,⟨Z3009,(R (R Z7227 u82 82) u94 94),Z3009,Z3009⟩⟩,⟨⟨Z247,(R Z4532 u96 96),Z247,Z247⟩,⟨Z1283,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1283,Z1283⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6710,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3237 63),(R Z7349 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z472,Z4823,Z472,Z472⟩,⟨Z1410,(R Z5712 u96 96),Z1410,Z1410⟩,⟨(R Z2502 u104 104),(R (R Z6878 u52 52) u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3454,Z7650,Z3454,Z3454⟩⟩,⟨⟨Z710,(R (R Z5007 u76 76) u96 96),Z710,Z710⟩,⟨(R Z1737 u38 38),(R (R (R Z5798 u38 38) u102 102) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7106,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3686,(R Z7754 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4072 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),Z5178,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2052 u38 38),(R (R Z6338 u52 52) u116 116),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3062 127),(R (R (R Z7243 u44 44) u82 82) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4598 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1300,Z5580,Z1300,Z1300⟩,⟨Z2340,Z6747,Z2340,Z2340⟩,⟨(R u127 Z3260 127),(R (R Z7396 u52 52) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4870 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1471,(R (R Z5732 u96 96) u106 106),Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6961,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,Z7677,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1799,Z1799⟩,⟨(R u127 Z2834 127),Z7131,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3716,(R (R Z7784 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z4155 u38 38) u102 102),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1145,Z5451,Z1145,Z1145⟩,⟨Z2141,Z6490,Z2141,Z2141⟩,⟨(R u127 Z3163 127),(R (R (R Z7262 u52 52) u82 82) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z353,(R Z4658 u106 106),Z353,Z353⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5624 u38 38) u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2367,Z6814,Z2367,Z2367⟩,⟨(R u127 Z3298 127),(R Z7479 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4912 u38 38) u76 76) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1512,(R (R Z5756 u38 38) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2551 49),(R Z7016 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3575,(R Z7693 u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z760 15),Z5103,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5849 u106 106),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2883 u24 24),(R Z7158 u44 44),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3762,(R (R (R Z7809 u44 44) u52 52) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3849,(R (R (R Z7834 u44 44) u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R (R Z6018 u52 52) u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2965,(R (R Z7195 u82 82) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z207 1),Z4450,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1247,Z5531,Z1247,Z1247⟩,⟨Z2219,Z6666,Z2219,Z2219⟩,⟨Z3217,(R (R (R Z7290 u52 52) u82 82) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z437 65),(R Z4757 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,(R Z5689 u106 106),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6858 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,(R (R Z7638 u44 44) u94 94),Z3399,Z3399⟩⟩,⟨⟨Z688,(R Z4986 u76 76),Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5786 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),(R Z7052 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3641,(R (R (R Z7731 u52 52) u94 94) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z973 20),(R (R Z5160 u38 38) u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2028 u104 104),(R Z6182 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7231 u82 82) u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4554 u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1288,(R (R Z5556 u38 38) u102 102),Z1288,Z1288⟩,⟨Z2295,(R Z6720 u94 94),Z2295,Z2295⟩,⟨(R u63 Z3242 63),Z7356,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z480,(R Z4849 u96 96),Z480,Z480⟩,⟨(R u20 Z1414 20),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2510 49),Z6889,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3463,(R (R Z7657 u52 52) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z719,(R (R Z5011 u76 76) u96 96),Z719,Z719⟩,⟨(R Z1761 u102 102),(R (R Z5802 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u86 Z2788 86),Z7112,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3694,(R Z7759 u44 44),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),Z5187,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2095,Z6402,Z2095,Z2095⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z7247 u82 82) u94 94),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4605 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1304,(R Z5587 u96 96),Z1304,Z1304⟩,⟨Z2345,(R (R Z6757 u82 82) u104 104),Z2345,Z2345⟩,⟨(R u63 Z3265 63),(R (R Z7431 u52 52) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R (R Z5737 u96 96) u106 106),Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R Z6977 u44 44),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R Z7681 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5034 u76 76) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1811,(R Z5818 u106 106),Z1811,Z1811⟩,⟨(R u127 Z2846 127),Z7136,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3724,(R Z7789 u44 44),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4168,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1156 88),Z5469,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2145,(R (R (R Z6523 u52 52) u94 94) u116 116),Z2145,Z2145⟩,⟨Z3175,(R (R Z7272 u82 82) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R Z378 u24 24),Z4694,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1366,(R Z5659 u96 96),Z1366,Z1366⟩,⟨Z2377,(R Z6822 u104 104),Z2377,Z2377⟩,⟨Z3320,(R Z7571 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z621 15),(R Z4920 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1525 u22 22),(R (R Z5760 u38 38) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7024 u52 52) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3598,(R (R Z7707 u44 44) u94 94),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z764 15),(R Z5108 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1859,Z5863,Z1859,Z1859⟩,⟨(R u88 Z2900 88),(R (R (R Z7164 u44 44) u52 52) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3773,(R (R Z7815 u52 52) u116 116),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3817,(R Z7822 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R Z5118 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5872 u124 124),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2932 49),(R (R Z7171 u52 52) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4186,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1165 88),(R (R Z5480 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2156,Z6566,Z2156,Z2156⟩,⟨Z3196,(R (R Z7277 u82 82) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u88 Z391 88),Z4718,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1376,(R Z5665 u106 106),Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6835 u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3327,(R (R (R Z7585 u52 52) u94 94) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z647 79),(R Z4969 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5767,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z7034 u52 52) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R (R Z7717 u94 94) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R (R Z7841 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u20 Z923 20),(R (R Z5146 u96 96) u124 124),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1978,Z6078,Z1978,Z1978⟩,⟨Z2981,(R (R Z7216 u82 82) u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4480 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R Z5539 u96 96),Z1260,Z1260⟩,⟨Z2236,(R (R (R Z6680 u44 44) u52 52) u116 116),Z2236,Z2236⟩,⟨(R Z3227 u94 94),(R Z7321 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z449 65),Z4767,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1402 20),(R Z5700 u124 124),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2477 u44 44),(R Z6868 u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3432,Z7643,Z3432,Z3432⟩⟩,⟨⟨Z693,(R Z4998 u76 76),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5791 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z7067,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3656,(R (R Z7745 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3939 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z5166,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨Z2038,(R (R Z6282 u52 52) u116 116),Z2038,Z2038⟩,⟨(R u63 Z3024 63),(R Z7236 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4574,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1293,(R Z5567 u106 106),Z1293,Z1293⟩,⟨Z2327,(R Z6731 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R (R (R Z7380 u52 52) u104 104) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4859 u38 38) u102 102),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R Z5722 u38 38) u96 96) u102 102),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2524 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,(R Z7669 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5019 u76 76) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,(R (R Z5807 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2806,(R Z7118 u94 94),Z2806,Z2806⟩,⟨Z3704,Z7765,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4138,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5420 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2121,Z6454,Z2121,Z2121⟩,⟨(R u63 Z3128 63),(R (R Z7252 u44 44) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,(R Z5603 u96 96),Z1317,Z1317⟩,⟨Z2352,(R Z6772 u104 104),Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R Z7448 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4899 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,(R (R Z5748 u96 96) u124 124),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z6994 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3539,(R (R Z7686 u52 52) u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z749 79),(R Z5047 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z5834,Z1817,Z1817⟩,⟨Z2855,(R Z7147 u44 44),Z2855,Z2855⟩,⟨Z3745,(R Z7799 u104 104),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R (R Z7826 u44 44) u104 104),(R u65 Z19 65)⟩,⟨Z811,(R Z5131 u106 106),Z811,Z811⟩,⟨(R Z1892 u38 38),Z5931,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2947 113),(R Z7180 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4378 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5512 u38 38) u102 102),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2162 u44 44),(R (R Z6618 u52 52) u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3200,(R Z7282 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z406,(R (R Z4740 u76 76) u96 96),Z406,Z406⟩,⟨Z1388,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1388,Z1388⟩,⟨Z2401,Z6842,Z2401,Z2401⟩,⟨Z3375,(R (R (R Z7615 u52 52) u104 104) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z658 79),(R Z4976 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5771 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2645 u116 116),(R (R Z7042 u82 82) u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3619,(R (R Z7723 u44 44) u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R (R Z7849 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z963,(R Z5150 u106 106),Z963,Z963⟩,⟨Z2015,Z6110,Z2015,Z2015⟩,⟨Z2989,(R Z7223 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1268,(R Z5544 u106 106),Z1268,Z1268⟩,⟨Z2241,(R (R Z6703 u52 52) u116 116),Z2241,Z2241⟩,⟨(R u63 Z3233 63),Z7339,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z459,(R (R Z4817 u38 38) u102 102),Z459,Z459⟩,⟨Z1406,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1406,Z1406⟩,⟨Z2493,(R Z6874 u44 44),Z2493,Z2493⟩,⟨Z3439,(R Z7647 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z704,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z704,Z704⟩,⟨(R Z1733 u38 38),(R (R Z5795 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2750,(R Z7100 u104 104),Z2750,Z2750⟩,⟨Z3665,(R Z7750 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4032,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1044 u22 22),(R Z5174 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2048,Z6318,Z2048,Z2048⟩,⟨(R u127 Z3056 127),(R (R Z7240 u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4594 u38 38) u102 102) u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1297,Z5572,Z1297,Z1297⟩,⟨Z2331,Z6742,Z2331,Z2331⟩,⟨(R u127 Z3256 127),(R (R (R Z7389 u44 44) u52 52) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4867,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1464,(R Z5728 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R Z6921 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,(R Z7673 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,(R (R Z5811 u38 38) u102 102),Z1796,Z1796⟩,⟨(R u63 Z2815 63),(R (R (R Z7125 u52 52) u94 94) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3710,Z7775,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4152,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1129,(R Z5443 u96 96),Z1129,Z1129⟩,⟨(R Z2133 u106 106),(R (R Z6482 u52 52) u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),(R Z7256 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4632,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5621 u38 38) u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2360,(R (R Z6790 u52 52) u116 116),Z2360,Z2360⟩,⟨(R u63 Z3274 63),(R (R (R Z7471 u52 52) u104 104) u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4909 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1506,(R (R Z5752 u96 96) u124 124),Z1506,Z1506⟩,⟨(R u49 Z2548 49),Z7003,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3559,(R (R Z7690 u94 94) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5054 u76 76) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1825,(R Z5842 u106 106),Z1825,Z1825⟩,⟨(R Z2880 u52 52),(R (R (R Z7155 u52 52) u104 104) u116 116),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3759,(R (R Z7805 u52 52) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R (R (R Z7830 u52 52) u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5136 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,Z5991,Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4428 u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,(R Z5525 u106 106),Z1235,Z1235⟩,⟨(R Z2214 u44 44),(R (R (R Z6643 u52 52) u104 104) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3211,(R (R Z7286 u44 44) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4749 u76 76) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1393,(R (R Z5677 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6847,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3394,(R Z7635 u94 94),Z3394,Z3394⟩⟩,⟨⟨Z671,(R (R Z4980 u76 76) u96 96),Z671,Z671⟩,⟨(R Z1630 u24 24),Z5783,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z7048 u44 44) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3635,(R (R (R Z7727 u52 52) u94 94) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u84 84),(R (R Z5157 u38 38) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2024 u104 104),(R (R Z6159 u52 52) u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7228 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z249,(R Z4538 u96 96),Z249,Z249⟩,⟨Z1285,(R (R Z5553 u38 38) u102 102),Z1285,Z1285⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6713,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3238 63),(R (R (R Z7350 u52 52) u94 94) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z474,(R Z4838 u96 96),Z474,Z474⟩,⟨(R u20 Z1411 20),(R Z5713 u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2503,Z6880,Z2503,Z2503⟩,⟨Z3456,Z7651,Z3456,Z3456⟩⟩,⟨⟨Z712,(R (R Z5008 u76 76) u96 96),Z712,Z712⟩,⟨Z1754,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1754,Z1754⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7107 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3689,Z7755,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4078 u76 76) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1051 86),Z5182,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2055,(R (R Z6339 u52 52) u116 116),Z2055,Z2055⟩,⟨(R u127 Z3063 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4600 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1301,Z5581,Z1301,Z1301⟩,⟨Z2342,(R Z6751 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z7424,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4871 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1473,(R (R Z5733 u96 96) u106 106),Z1473,Z1473⟩,⟨(R u113 Z2532 113),(R Z6971 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3512,(R Z7678 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1800,(R (R Z5815 u38 38) u102 102),Z1800,Z1800⟩,⟨(R u127 Z2837 127),(R Z7132 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3718,Z7786,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4156 u38 38) u102 102),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1150 u24 24),(R (R (R Z5455 u38 38) u96 96) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2142,(R Z6495 u94 94),Z2142,Z2142⟩,⟨(R u127 Z3164 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z366,Z4676,Z366,Z366⟩,⟨(R (R Z1340 u82 82) u94 94),Z5643,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2369 u38 38),(R (R Z6815 u52 52) u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R (R Z7480 u44 44) u52 52) u116 116),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4913 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1513,(R (R Z5757 u38 38) u102 102),Z1513,Z1513⟩,⟨(R u113 Z2572 113),(R (R Z7017 u44 44) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3578,(R (R (R Z7694 u52 52) u94 94) u116 116),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z761 15),(R Z5104 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1846,(R Z5855 u124 124),Z1846,Z1846⟩,⟨(R (R Z2884 u24 24) u52 52),Z7159,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3763,(R Z7810 u44 44),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R Z7836 u44 44),(R u65 Z27 65)⟩,⟨(R u20 Z879 20),(R (R Z5141 u96 96) u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1920 u102 102),(R (R Z6019 u52 52) u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2968,(R (R Z7197 u44 44) u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u1 Z213 1),Z4456,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,(R Z5532 u96 96),Z1248,Z1248⟩,⟨Z2223,Z6669,Z2223,Z2223⟩,⟨Z3220,(R (R (R Z7291 u52 52) u82 82) u116 116),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z440 65),Z4758,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R (R Z5691 u106 106) u124 124),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6859,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,(R Z7639 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z689,(R (R Z4989 u76 76) u124 124),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5787,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),Z7058,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3642,(R (R Z7738 u52 52) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z978 20),(R (R Z5161 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2029,(R Z6186 u82 82),Z2029,Z2029⟩,⟨(R Z3016 u106 106),(R Z7232 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4556 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1289,(R (R (R Z5557 u38 38) u102 102) u124 124),Z1289,Z1289⟩,⟨Z2300,Z6721,Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R (R Z7359 u52 52) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z483,(R (R (R Z4850 u38 38) u96 96) u102 102),Z483,Z483⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2511 49),Z6891,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3464,(R Z7662 u44 44),Z3464,Z3464⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5012 u38 38) u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1762 u106 106),(R (R Z5803 u38 38) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u86 Z2792 86),(R Z7113 u44 44),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3696,(R (R (R Z7760 u44 44) u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),Z5189,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2104,Z6410,Z2104,Z2104⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7248 u82 82),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4606 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1305,(R (R Z5589 u38 38) u102 102),Z1305,Z1305⟩,⟨Z2347,(R Z6758 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z7434 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4875 u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),(R Z5738 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2536 113),Z6978,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,(R (R Z7682 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5037 u76 76) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,Z5823,Z1812,Z1812⟩,⟨(R u127 Z2847 127),Z7139,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3733,(R (R Z7794 u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4170,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1158 88),(R (R Z5473 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2146,Z6535,Z2146,Z2146⟩,⟨Z3177,(R (R (R Z7273 u44 44) u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z379 u24 24),Z4696,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1369,(R Z5660 u96 96),Z1369,Z1369⟩,⟨Z2378,Z6825,Z2378,Z2378⟩,⟨Z3321,(R Z7573 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z622 15),(R Z4954 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1526 u22 22),(R Z5761 u106 106),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2594,(R (R (R Z7028 u44 44) u52 52) u116 116),Z2594,Z2594⟩,⟨Z3601,(R (R (R Z7709 u52 52) u94 94) u116 116),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z765 15),Z5109,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5864 u124 124),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7166 u44 44),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3810,(R (R Z7816 u52 52) u116 116),Z3810,Z3810⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R (R Z7823 u44 44) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R Z5127 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5875,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2940 113),(R Z7176 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4334 u38 38) u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1168,Z5499,Z1168,Z1168⟩,⟨(R Z2157 u44 44),Z6579,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3197,(R (R Z7278 u44 44) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u88 Z393 88),(R Z4724 u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1377,Z5668,Z1377,Z1377⟩,⟨(R Z2398 u102 102),(R (R (R Z6836 u52 52) u94 94) u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3352,(R Z7587 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5768 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z7035 u52 52) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R (R Z7718 u44 44) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R (R (R Z7843 u44 44) u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z943,(R Z5147 u96 96),Z943,Z943⟩,⟨Z1980,(R (R Z6090 u52 52) u116 116),Z1980,Z1980⟩,⟨Z2984,(R Z7217 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z232 65),Z4510,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,(R (R Z5540 u96 96) u124 124),Z1262,Z1262⟩,⟨Z2237,(R (R Z6691 u52 52) u116 116),Z2237,Z2237⟩,⟨(R Z3228 u94 94),Z7322,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4804 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1403 20),Z5704,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2478,Z6870,Z2478,Z2478⟩,⟨Z3433,Z7644,Z3433,Z3433⟩⟩,⟨⟨Z694,(R (R Z5000 u76 76) u124 124),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5792 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z7079 u52 52) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3660,Z7747,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3980,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5168,Z1023,Z1023⟩,⟨Z2039,(R (R Z6283 u52 52) u116 116),Z2039,Z2039⟩,⟨(R u63 Z3025 63),(R Z7237 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z284,(R Z4584 u124 124),Z284,Z284⟩,⟨Z1294,(R Z5568 u106 106),Z1294,Z1294⟩,⟨Z2328,(R Z6737 u94 94),Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R (R Z7385 u52 52) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4861 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2525 113),(R (R Z6912 u44 44) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,(R (R (R Z7670 u52 52) u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,(R (R Z5808 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u63 Z2808 63),(R (R Z7121 u94 94) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3706,(R (R Z7766 u52 52) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1112 86),(R (R Z5422 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2122,Z6462,Z2122,Z2122⟩,⟨(R u63 Z3140 63),(R Z7253 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,(R (R Z5606 u96 96) u124 124),Z1318,Z1318⟩,⟨Z2354,(R (R Z6776 u52 52) u116 116),Z2354,Z2354⟩,⟨(R u63 Z3271 63),Z7449,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z567,Z4900,Z567,Z567⟩,⟨Z1501,(R Z5749 u96 96),Z1501,Z1501⟩,⟨Z2541,Z6995,Z2541,Z2541⟩,⟨Z3540,Z7687,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z750 79),(R Z5050 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,(R Z5835 u124 124),Z1818,Z1818⟩,⟨Z2859,(R Z7152 u104 104),Z2859,Z2859⟩,⟨Z3746,(R (R (R Z7800 u52 52) u104 104) u116 116),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R (R (R Z7827 u52 52) u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5132,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z5943 u52 52) u116 116),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z7181 u82 82) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4386 u38 38) u102 102),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5519 u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2189,(R (R Z6619 u52 52) u116 116),Z2189,Z2189⟩,⟨Z3201,(R (R Z7283 u44 44) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,(R (R Z5674 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6844,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3376,(R Z7617 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4977 u76 76) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R (R Z5772 u106 106) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,(R Z7043 u82 82),Z2700,Z2700⟩,⟨Z3620,(R (R (R (R Z7724 u44 44) u52 52) u94 94) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R (R Z7850 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R Z964 u84 84),Z5153,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2016,Z6118,Z2016,Z2016⟩,⟨Z2990,(R (R (R Z7224 u52 52) u82 82) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1271,Z5550,Z1271,Z1271⟩,⟨Z2273,(R (R Z6705 u52 52) u116 116),Z2273,Z2273⟩,⟨(R u63 Z3234 63),(R (R Z7340 u52 52) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z463,(R Z4819 u106 106),Z463,Z463⟩,⟨Z1407,(R Z5709 u96 96),Z1407,Z1407⟩,⟨Z2499,(R (R (R Z6875 u44 44) u52 52) u116 116),Z2499,Z2499⟩,⟨Z3451,Z7648,Z3451,Z3451⟩⟩,⟨⟨Z706,(R (R Z5004 u76 76) u96 96),Z706,Z706⟩,⟨(R Z1735 u38 38),(R (R (R Z5796 u38 38) u102 102) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2753,(R Z7102 u44 44),Z2753,Z2753⟩,⟨Z3668,(R (R (R Z7751 u52 52) u104 104) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,⟨(R Z1045 u22 22),(R (R Z5176 u106 106) u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2049,Z6326,Z2049,Z2049⟩,⟨(R u127 Z3057 127),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4595 u38 38) u102 102) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1298,Z5576,Z1298,Z1298⟩,⟨Z2338,Z6744,Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R (R Z7392 u52 52) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4868 u38 38) u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1465,(R Z5729 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6926,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,Z7674,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z733 15),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1797,(R (R (R Z5812 u38 38) u102 102) u124 124),Z1797,Z1797⟩,⟨(R u63 Z2824 63),(R Z7127 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3713,(R (R (R Z7779 u52 52) u104 104) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4153 u38 38) u102 102),Z148,Z148⟩,⟨Z1141,(R (R Z5445 u38 38) u102 102),Z1141,Z1141⟩,⟨(R Z2134 u106 106),(R (R Z6483 u52 52) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4654 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5622 u38 38) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2361,Z6808,Z2361,Z2361⟩,⟨(R u127 Z3292 127),(R Z7473 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4910 u76 76) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1507,(R (R Z5753 u38 38) u102 102),Z1507,Z1507⟩,⟨(R u49 Z2549 49),(R (R Z7006 u52 52) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3560,(R Z7691 u94 94),Z3560,Z3560⟩⟩,⟨⟨Z758,(R (R Z5093 u38 38) u102 102),Z758,Z758⟩,⟨Z1831,(R Z5843 u106 106),Z1831,Z1831⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7156 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3760,Z7807,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R (R (R Z7831 u52 52) u104 104) u116 116),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5137,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5995,Z1912,Z1912⟩,⟨(R u113 Z2958 113),(R Z7192 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4434 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,Z5528,Z1236,Z1236⟩,⟨Z2217,Z6658,Z2217,Z2217⟩,⟨Z3214,(R (R (R Z7287 u52 52) u82 82) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z426 1),Z4754,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6853 u52 52) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,(R (R Z7636 u94 94) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z676,(R Z4981 u76 76),Z676,Z676⟩,⟨(R Z1631 u24 24),(R Z5784 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2707 49),(R Z7049 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3637,(R Z7729 u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R (R (R Z5158 u38 38) u102 102) u106 106),Z969,Z969⟩,⟨(R Z2025 u104 104),Z6162,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3013 u124 124),(R Z7229 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4542 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1286,(R (R Z5554 u38 38) u102 102),Z1286,Z1286⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6714 u82 82),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3239 63),(R Z7351 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z475,(R (R Z4840 u38 38) u102 102),Z475,Z475⟩,⟨(R u20 Z1412 20),(R Z5714 u96 96),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2504 u104 104),(R (R Z6881 u52 52) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3458,(R Z7655 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z715,(R (R Z5009 u76 76) u96 96),Z715,Z715⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7108,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3690,(R (R Z7756 u52 52) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4080 u76 76) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),Z5183,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨(R (R Z3092 u44 44) u52 52),(R (R (R (R Z7245 u52 52) u82 82) u94 94) u116 116),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4602 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1302,Z5583,Z1302,Z1302⟩,⟨Z2343,(R (R Z6753 u82 82) u94 94),Z2343,Z2343⟩,⟨(R u127 Z3263 127),(R Z7427 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4872 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R (R Z5734 u96 96) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2533 113),Z6972,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3514,(R (R (R Z7679 u44 44) u52 52) u116 116),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z741 15),(R Z5030 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1808,Z1808⟩,⟨(R u127 Z2840 127),Z7133,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3719,(R Z7787 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4162 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1153 u24 24),(R (R Z5457 u96 96) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2143,(R (R (R Z6521 u52 52) u94 94) u116 116),Z2143,Z2143⟩,⟨(R u127 Z3165 127),(R (R Z7267 u44 44) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4678,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R Z5653 u96 96),Z1341,Z1341⟩,⟨(R Z2370 u38 38),Z6817,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3317,(R (R Z7487 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z618,(R Z4917 u76 76),Z618,Z618⟩,⟨Z1516,(R (R Z5758 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2573 113),(R (R (R Z7019 u52 52) u104 104) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3589,(R (R (R Z7702 u52 52) u94 94) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z762 15),Z5105,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1848,Z5856,Z1848,Z1848⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z7160 u52 52) u116 116),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3764,(R Z7811 u44 44),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3858,(R (R Z7837 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R Z889 u22 22),(R Z5142 u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1922 u102 102),Z6026,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2977,(R Z7198 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z221 65),Z4458,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1256,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1256,Z1256⟩,⟨Z2224,Z6670,Z2224,Z2224⟩,⟨Z3224,(R Z7296 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4759 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1399 20),(R Z5692 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2454,(R (R Z6860 u52 52) u116 116),Z2454,Z2454⟩,⟨Z3417,(R (R (R Z7640 u52 52) u94 94) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z690,(R (R Z4991 u76 76) u96 96),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5788 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),Z7062,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3644,(R Z7741 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z984 20),(R (R Z5162 u38 38) u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2035,(R (R Z6190 u82 82) u94 94),Z2035,Z2035⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z7233 u44 44) u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4562 u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1290,(R (R Z5558 u38 38) u102 102),Z1290,Z1290⟩,⟨Z2318,(R Z6726 u44 44),Z2318,Z2318⟩,⟨(R u127 Z3248 127),Z7361,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z484,(R Z4855 u96 96),Z484,Z484⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z5719 u38 38) u96 96) u102 102),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2514 49),(R (R Z6898 u52 52) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,(R (R Z7664 u52 52) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5014 u76 76) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5804 u38 38) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u86 Z2794 86),Z7114,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3697,(R Z7761 u44 44),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4106 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1059 86),Z5191,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2107,(R (R Z6438 u52 52) u116 116),Z2107,Z2107⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z7249 u82 82),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4608 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1306,Z5595,Z1306,Z1306⟩,⟨Z2348,(R (R Z6759 u44 44) u82 82),Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R (R (R Z7441 u52 52) u94 94) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4885 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R Z5742 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z6979 u52 52) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3522,Z7683,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5038 u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,Z5827,Z1813,Z1813⟩,⟨(R u127 Z2849 127),(R Z7140 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,(R (R Z7795 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z163,Z4172,Z163,Z163⟩,⟨(R u88 Z1159 88),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2153,(R (R Z6558 u52 52) u116 116),Z2153,Z2153⟩,⟨Z3186,(R (R Z7274 u82 82) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u88 Z382 88),Z4710,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1370,(R (R Z5661 u96 96) u124 124),Z1370,Z1370⟩,⟨Z2384,(R (R Z6826 u52 52) u116 116),Z2384,Z2384⟩,⟨Z3324,(R (R Z7575 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1553,Z5763,Z1553,Z1553⟩,⟨(R u49 Z2607 49),(R Z7029 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3602,(R (R Z7712 u94 94) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z766 15),Z5111,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1866 u104 104),Z5865,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2912,(R (R Z7167 u52 52) u116 116),Z2912,Z2912⟩,⟨Z3813,(R (R Z7818 u44 44) u104 104),Z3813,Z3813⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32828 ok32828)
