import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s38245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 945857084602859576) (lf 57349)) (node (lf 1319055) (lf 1116992771199516696) (lf 1319055) (lf 1319055)) (node (lf 125907571875973) (lf 105014366601224) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 6051198665889813790732) (lf 1892515) (lf 1892515))) (node (node (lf 5033271307) (lf 3293533) (lf 118760812511306) (lf 5033271307)) (node (lf 129205167022219) (lf 112160655638556) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410282221707) (lf 882810541331480612) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990771) (lf 972854492306014220) (lf 1990771) (lf 1990771))) (node (node (lf 18143082815497) (lf 138549404860440) (lf 18143082815497) (lf 18143082815497)) (node (lf 103366442500260) (lf 131953073193006) (lf 103366442500260) (lf 103366442500260)) (node (lf 981902380672499858) (lf 107764958167108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 9933062164) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 702640712344371216) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 117660629778496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 990873288056143880) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227907) (lf 115459861659686) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3375425) (lf 882808888842813500) (lf 1204363)) (node (lf 2214797329) (lf 918844280247222296) (lf 2214797329) (lf 2214797329)) (node (lf 127008023060679) (lf 1564680) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 7231862344203410636812) (lf 1892455) (lf 1892455))) (node (node (lf 42332338626571) (lf 3482023) (lf 990910673062690904) (lf 42332338626571)) (node (lf 11142112669538808283150) (lf 12214255660) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51132458688525) (lf 1004423674323501094) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724936103172250681444) (lf 738671710534139924) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013707411) (lf 1597484) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 112162400469046) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076821) (lf 13557555274) (lf 51133264076821) (lf 51133264076821)) (node (lf 139105067049149) (lf 101166076067876) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 102264245534736) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 119860189937736) (lf 106115557187741) (lf 106115557187741)) (node (lf 9224371956933029675210) (lf 846770192460890120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326221) (lf 846770195413827626) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 120958896275516) (lf 10000375941)) (node (lf 1351717) (lf 16107044888) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1004418175020449804) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044872) (lf 7969759128750899150860) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (node (lf 1974447) (lf 1116998268757737516) (lf 1974447) (lf 1974447)) (node (lf 61028197556295) (lf 990896933328093234) (lf 61028197556295) (lf 61028197556295)) (node (lf 9150697582724241866934) (lf 8117396136133673811988) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046450943836164) (lf 981890282822516800) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937331224) (lf 9298276005921082507318) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 119311441748167) (lf 120959097700444) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105591) (lf 909817292467552292) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 119856431841296) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 963883575726997582) (lf 1564855) (lf 1564855)) (node (lf 12839352759550854397980) (lf 891816085010481160) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3473693) (lf 103366038880306) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 118760409858116) (lf 13355835527)) (node (lf 15503646887) (lf 7084387479601361141788) (lf 15503646887) (lf 15503646887)) (node (lf 13490503876) (lf 1004411578487455764) (lf 13490503876) (lf 13490503876)) (node (lf 7584210991) (lf 846753703544717324) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 89619861700624) (lf 3154239495) (lf 3154239495)) (node (lf 102816619585683) (lf 16107044908) (lf 102816619585683) (lf 102816619585683)) (node (lf 5167980561) (lf 1004423675531460664) (lf 5167980561) (lf 5167980561)) (node (lf 140754200477912) (lf 909808495569223700) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14429642887) (lf 14631067738) (lf 14429642887) (lf 14429642887)) (node (lf 33539064422427) (lf 119859250413626) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106603545) (lf 747674506507681800) (lf 48934106603545) (lf 48934106603545)) (node (lf 8658067569) (lf 97867675353126) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 112155286667288) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 565315) (lf 119861129461846) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 945866977925742600) (lf 1827031) (lf 1827031)) (node (lf 3309863) (lf 846777892800528440) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 990893080071340088) (lf 155655)) (node (lf 1269903) (lf 12482723864) (lf 1269903) (lf 1269903)) (node (lf 8412634141899923931268) (lf 122607894986760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 6789068428839538032652) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3195235) (lf 13556940874) (lf 10403029131)) (node (lf 1053944578863022218) (lf 119857237147676) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129206509461643) (lf 105014367158308) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880275) (lf 9396092940) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 89620667334684) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103366442385556) (lf 7527109351664846848054) (lf 103366442385556) (lf 103366442385556)) (node (lf 51133264076883) (lf 14966882372) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846119099) (lf 91270471270436) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 864770297587662864) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 138551351017536) (lf 35738222026781) (lf 35738222026781)) (node (lf 104576584825608357357961242) (lf 765702099425329160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 11140923430) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 891816088097570876) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 1135017065582231576) (lf 12953329821) (lf 12953329821)) (node (lf 118211393151111) (lf 14966226952) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 738667311682322444) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 3277173) (lf 14764802140) (lf 24740957921293)) (node (lf 11745452199) (lf 900822184887795756) (lf 11745452199) (lf 11745452199)) (node (lf 51132458639373) (lf 801734198536060970) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147479) (lf 747678908983590932) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 11678277678) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 927841584434233398) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045637) (lf 122609103437898) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153060609606779068) (lf 8117414159328276348964) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 18143888187405) (lf 8043681215233716191248) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021021) (lf 138551887888456) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956382669815962) (lf 11408850952) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195157) (lf 108863060230186) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3260747) (lf 12617416764) (lf 13221666949)) (node (lf 1315106069256880132) (lf 1135039055815114776) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7047028805) (lf 9396019212) (lf 7047028805) (lf 7047028805)) (node (lf 8255266891) (lf 97865930522636) (lf 8255266891) (lf 8255266891))) (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (node (lf 131954281660560) (lf 1117002666804314156) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998051014) (lf 11946156082) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440295481) (lf 7969840197942238478356) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85771907383428) (lf 13423108168) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526455) (lf 105565599039546) (lf 12953526455) (lf 12953526455)) (node (lf 119311441649815) (lf 120959097798748) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 8117540260117842952228) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 85764859985944) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 131955220676686) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139103053652125) (lf 12616957960) (lf 139103053652125) (lf 139103053652125)) (node (lf 3408159) (lf 115460666966066) (lf 3408159) (lf 3408159)))) (node (node (node (lf 891803995751956615) (lf 3408215) (lf 990899677946413124) (lf 891803995751956615)) (node (lf 1515687) (lf 9150422815860589019164) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 1004418175557320724) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 107761535320076) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 918823943845543952) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 1135043453861691436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1513252360850833424) (lf 105015709433912) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 1153058410315055288) (lf 945837292588253204) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 31337759301641) (lf 16107462768) (lf 31337759301641) (lf 31337759301641)) (node (lf 94905178124558541550600218) (lf 7527172407557188288576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865737) (lf 882782497342062600) (lf 66526426865737) (lf 66526426865737)) (node (lf 8657969217) (lf 7305757421183091310630) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414155484147122316) (lf 360472) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 131956025983066) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 115455700910088) (lf 876647) (lf 876647)) (node (lf 3391789) (lf 882806689014251576) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 12348981304) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 918839882200645656) (lf 1564823) (lf 1564823)) (node (lf 47833655336967) (lf 122608700391432) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852597349) (lf 666609717644263436) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3211625) (lf 990907373722501202) (lf 13624270987)) (node (lf 33538124898317) (lf 9150666010240467468316) (lf 33538124898317) (lf 33538124898317)) (node (lf 8634058123378647646346) (lf 14966620196) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 6789140490831622602772) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 100066497314860) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 7527136373262611120182) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995625029) (lf 1004418178912763974) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926889558109) (lf 7969759141945038684196) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550643867) (lf 9664036880) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 112163608428616) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439131) (lf 909817289648668680) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211529) (lf 6936777505910978658346) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 945859282820808764) (lf 2483101701)) (node (lf 303139) (lf 113255335444504) (lf 303139) (lf 303139)) (node (lf 8486466154191170060422) (lf 860285394758287372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 6936723446222775697420) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 1116994970222805036) (lf 16040452263) (lf 16040452263)) (node (lf 121509793800333) (lf 12819185706) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 7231889370199221420052) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 864793393975787578) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1116992771199762486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 14966997074) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1056891) (lf 8117450188125295378468) (lf 1056891) (lf 1056891))) (node (node (lf 51131384569877) (lf 918813494458548240) (lf 51131384569877) (lf 51131384569877)) (node (lf 16980091037) (lf 981896874993287244) (lf 16980091037) (lf 16980091037)) (node (lf 51133398294557) (lf 11945787400) (lf 51133398294557) (lf 51133398294557)) (node (lf 3375385) (lf 120957688315946) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006706695) (lf 3178833) (lf 111063828348996) (lf 1006706695)) (node (lf 15369281669) (lf 10469343260) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 860277698713649172) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250187) (lf 7969822179145682452492) (lf 16846250187) (lf 16846250187))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11289920813158002606098) (lf 1117004865827602476) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8781650092016033906830) (lf 882810542673657912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528305946681) (lf 7748515297854340235284) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691192343) (lf 1080976071694614604) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184567) (lf 9150485882748046737466) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 852063) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023663) (lf 11006705700) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 10469212184) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559225) (lf 14362001492) (lf 12953559225) (lf 12953559225)) (node (lf 1135028616763637916) (lf 990899676335603720) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3178789) (lf 7231970454783723536440) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3178841) (lf 111063962566726) (lf 40133852274697)) (node (lf 32438747504683) (lf 105563585773596) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 105013293416468) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 891789699818504204) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 10939924496) (lf 11745222791) (lf 11745222791)) (node (lf 12685041829) (lf 7527136368864564609070) (lf 12685041829) (lf 12685041829)) (node (lf 102158438020456222141603906) (lf 12819333180) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389615675) (lf 972858890352525332) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846101) (lf 1135043456478969976) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399583387) (lf 9298059838636526469184) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900403601495457864) (lf 76973598670856) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 17249018097) (lf 846767997195878438) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 900815587817930776) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 118754235842568) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 891813888269008952) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 7969876248729490063420) (lf 1335429)) (node (lf 8191210140627507527822) (lf 12885426200) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 122610042732552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 6272631652368769122316) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 115456506396754) (lf 7453250302387237781643)) (node (lf 1351112876580225036) (lf 864791188308672556) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 6241755211) (lf 1004410480183771174) (lf 6241755211) (lf 6241755211)) (node (lf 68727597867093) (lf 7969732111551181389844) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570207763) (lf 117658683621420) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 9298023804341949300790) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 46734814781461) (lf 14966898758) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658288700) (lf 6936804524210208047140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 95667175669776) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 981894675970031688) (lf 68723570745373) (lf 68723570745373)) (node (lf 138003407855819) (lf 972868784883023880) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326217) (lf 7969822195638356869162) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 972880880585080892) (lf 4630618117)) (node (lf 1351843) (lf 14362001432) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 882810539720867852) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 91268860657676) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131403384971407) (lf 963875879145439276) (lf 131403384971407) (lf 131403384971407)) (node (lf 120960038027404) (lf 1004410480989077554) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880247) (lf 97866467393556) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 1116994973108994106) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 131953610063926) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151174) (lf 14497079384) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974959) (lf 108862657576996) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 8043708236831480463376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 119860458373196) (lf 516151) (lf 516151)) (node (lf 68725718556749) (lf 990893079265738760) (lf 68725718556749) (lf 68725718556749)) (node (lf 3522841) (lf 101167015591986) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3342673) (lf 115461874925636) (lf 2617368583)) (node (lf 12282355879) (lf 7084369465202851627036) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745161) (lf 1004400583371014164) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 828739305035202572) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 1335363) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 131948912214060) (lf 16308953267) (lf 16308953267)) (node (lf 7583948873) (lf 1004418177973239864) (lf 7583948873) (lf 7583948873)) (node (lf 113643749955258445950812216) (lf 107762072190996) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5838921751) (lf 1135020366734786638) (lf 5838921751) (lf 5838921751)) (node (lf 2039993) (lf 927843783457488954) (lf 2039993) (lf 2039993)) (node (lf 9076798001593970114710) (lf 950367) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1958079) (lf 6936741474914936373286) (lf 1958079) (lf 1958079))) (node (node (lf 103914386137229) (lf 100059182366744) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953526433) (lf 16107044948) (lf 12953526433) (lf 12953526433)) (node (lf 778331) (lf 945864778902454280) (lf 778331) (lf 778331)) (node (lf 3309861) (lf 7969840217733447778360) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277830) (lf 3342681) (lf 120959567364166) (lf 9740205143287027277830)) (node (lf 90068884532266470469812234) (lf 109961632350236) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410416455883) (lf 14966489108) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 7969939272735994298380) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 89620666875928) (lf 1187857) (lf 1187857)) (node (lf 12685090965) (lf 113261375242286) (lf 12685090965) (lf 12685090965)) (node (lf 133605361377491) (lf 1004411581708681284) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599027) (lf 120956211920916) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210772) (lf 900799095143333904) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 113262583201856) (lf 138001260109995) (lf 138001260109995)) (node (lf 136354006221000) (lf 846758097832804360) (lf 136354006221000) (lf 136354006221000)) (node (lf 3162371) (lf 882796794214907942) (lf 3162371) (lf 3162371))) (node (node (lf 516111) (lf 918834384642424856) (lf 516111) (lf 516111)) (node (lf 97926681115941660810297348) (lf 122608700391487) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 120954064437256) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 111063023042616) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90117) (lf 3309875) (lf 8117540271112959230008) (lf 90117)) (node (lf 1564833) (lf 1135007169977434136) (lf 1564833) (lf 1564833)) (node (lf 125907840311429) (lf 122606552645640) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990891) (lf 6124985642184786214924) (lf 1990891) (lf 1990891))) (node (node (lf 2885804043) (lf 3318163) (lf 120959835799626) (lf 2885804043)) (node (lf 837765199679471754) (lf 113260167282716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206375243915) (lf 1004410480049553444) (lf 129206375243915) (lf 129206375243915)) (node (lf 7852679251) (lf 118756651761676) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140957193) (lf 89620667007004) (lf 1140957193) (lf 1140957193)) (node (lf 103366442500244) (lf 136351119769646) (lf 103366442500244) (lf 103366442500244)) (node (lf 1089988771729391762) (lf 107759119622212) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 6936723459416915230756) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378259) (lf 85771570872336) (lf 1946378259) (lf 1946378259)) (node (lf 9224227823600260169882) (lf 119859653066816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626206978123) (lf 9932275720) (lf 67626206978123) (lf 67626206978123)) (node (lf 3260675) (lf 945847188998209574) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3408193) (lf 8117459208518689669180) (lf 1335435)) (node (lf 4362346521) (lf 109956800512024) (lf 4362346521) (lf 4362346521)) (node (lf 118210990497927) (lf 778248) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 7305649320498383061004) (lf 7449944167) (lf 7449944167))) (node (node (lf 24740957888523) (lf 3539313) (lf 14496366680) (lf 24740957888523)) (node (lf 11142328850567594852390) (lf 1116992771199516716) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241755205) (lf 12819152934) (lf 6241755205) (lf 6241755205)) (node (lf 13724918087124272316500) (lf 7231871355800711905300) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161191059) (lf 131952334995500) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 8855355989767643299894) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 13556768842) (lf 64327403610181) (lf 64327403610181)) (node (lf 141304224522429) (lf 7305757420083579682852) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15944730714125) (lf 105562780467216) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472891) (lf 9298140907827865796680) (lf 139101174472891) (lf 139101174472891)) (node (lf 8191345281055680184474) (lf 882798990016725000) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 103365502009386) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 990895279899902012) (lf 11074117765)) (node (lf 1315075282931302404) (lf 16643981336) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 48933166964745) (lf 1004421473555382284) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860028488) (lf 93467883945996) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112710479093899) (lf 3441021) (lf 112710479093899) (lf 112710479093899)) (node (lf 1581201) (lf 1135012667535654956) (lf 1581201) (lf 1581201)) (node (lf 100949364644899552838074382) (lf 1004423675128807474) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2039929) (lf 101165002326036) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046451145187332) (lf 12886237248) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1405189058732695606) (lf 7379562422871689527354) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 135804250415315) (lf 14765514844) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105583) (lf 8117513238520078680100) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 131951059927056) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 13825114190) (lf 1564847) (lf 1564847)) (node (lf 139103053766861) (lf 972880879511109640) (lf 139103053766861) (lf 139103053766861)) (node (lf 3490077) (lf 882803390479368242) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 972885279436898372) (lf 11208417415)) (node (lf 100617059360903) (lf 7379535384781250838556) (lf 100617059360903) (lf 100617059360903)) (node (lf 118760746303684) (lf 909832138022010900) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449731119) (lf 7748515293456293724172) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 819744752043212816) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 16643981356) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583932433) (lf 105015709335608) (lf 7583932433) (lf 7583932433)) (node (lf 140754200477880) (lf 111060607123476) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14429905047) (lf 1117012565295038554) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 131953878499386) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882121) (lf 801717702841434120) (lf 66526426882121) (lf 66526426882121)) (node (lf 8658067521) (lf 6936804525309719674918) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117288054694580748428) (lf 113254932512792) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 581699) (lf 131955757547606) (lf 581699) (lf 581699)) (node (lf 1827023) (lf 972888576092618760) (lf 1827023) (lf 1827023)) (node (lf 3326247) (lf 7748515317645549535288) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548871) (lf 3506487) (lf 120958627840056) (lf 548871)) (node (lf 1564827) (lf 1116994970222805016) (lf 1564827) (lf 1564827)) (node (lf 1026930679425286276) (lf 105015977410568) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 7231790286609372577804) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3309923) (lf 8117540285406610391122) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 131951865233436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478226456770) (lf 11006369828) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 76973599424524) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 981874339434151964) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 837769591886659638) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 107764958265412) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298289549712696230074) (lf 747687705881919524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107389979) (lf 900799095143497744) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 9150666030031676768320) (lf 68723839311931) (lf 68723839311931)) (node (lf 104576584825608357357895706) (lf 828752495148040200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 91267250585638) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3522881) (lf 8117477222917199183932) (lf 1089541)) (node (lf 12953329809) (lf 13690830872) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489772093634) (lf 860268902083624972) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 90169349013516) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 3309941) (lf 120954064535644) (lf 42333143965709)) (node (lf 11745452175) (lf 918836583665713196) (lf 11745452175) (lf 11745452175)) (node (lf 121509793849541) (lf 828755796300333098) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 91269397528596) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 864791194952532022) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 113261912113206) (lf 135801968320663) (lf 135801968320663)) (node (lf 51132995510293) (lf 1004421478253002834) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609606779068) (lf 103365099356196) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 51129505521677) (lf 109960827043856) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953559197) (lf 9298276015816687157320) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 882803388063301640) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 111062083518506) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 7969885260326791331908) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 1135043453861691416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4899512329) (lf 14966423564) (lf 4899512329) (lf 4899512329)) (node (lf 7181262891) (lf 6936804511016068513804) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1135017065582231596) (lf 1466419) (lf 1466419)) (node (lf 999912930287337614) (lf 14966734898) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926621122665) (lf 8117414150532183326740) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 1515703) (lf 9150449853951027707962) (lf 1515703) (lf 1515703)) (node (lf 135804250415255) (lf 122610311397468) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056431) (lf 118758262374436) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730843) (lf 819740897712504856) (lf 121508719730843) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 136353267253326) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 138553297944780) (lf 891820483057057800) (lf 138553297944780) (lf 138553297944780)) (node (lf 3440927) (lf 118759201898546) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13745036271623) (lf 3424599) (lf 13154189380) (lf 13745036271623)) (node (lf 1515685) (lf 9297996768450533867548) (lf 1515685) (lf 1515685)) (node (lf 58829174317131) (lf 1004421474092253204) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194287) (lf 882782500563746828) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 963859940119330832) (lf 13892722831) (lf 13892722831)) (node (lf 12685090995) (lf 7527091332868290822190) (lf 12685090995) (lf 12685090995)) (node (lf 1728595) (lf 122607895478328) (lf 1728595) (lf 1728595)) (node (lf 140754200232120) (lf 115458653700116) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 31338296188949) (lf 16107044931) (lf 31338296188949) (lf 31338296188949)) (node (lf 103916399648939) (lf 900825484228100160) (lf 103916399648939) (lf 103916399648939)) (node (lf 48933972287513) (lf 972854491231649800) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249050873) (lf 7748479278952925855782) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615890572) (lf 136347495268376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630403) (lf 136354072559706) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 14093533192) (lf 942183) (lf 942183)) (node (lf 3440941) (lf 107764488110136) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1106053) (lf 3309881) (lf 7305793462074738245692) (lf 1106053)) (node (lf 1826967) (lf 927847081589604376) (lf 1826967) (lf 1826967)) (node (lf 98531217821735768226848834) (lf 108864469516296) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 81373255860236) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3260777) (lf 120960372670546) (lf 11476885643)) (node (lf 33538124849165) (lf 9298275991627431346204) (lf 33538124849165) (lf 33538124849165)) (node (lf 8634058124478159274122) (lf 105014367256612) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126035163082014898) (lf 7231862348601457147924) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1543675923) (lf 105564055535660) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 864791189650931766) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045651) (lf 1004421477447696454) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329235005) (lf 93469494558756) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 1116971880478507024) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 9150503904843137646664) (lf 35738221912093) (lf 35738221912093)) (node (lf 138003542139083) (lf 945846087204503560) (lf 138003542139083) (lf 138003542139083)) (node (lf 3227913) (lf 97867943788586) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 115461338054716) (lf 4630585349)) (node (lf 319523) (lf 13825064984) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 1004400582834143244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 7748380185467472363532) (lf 16577781927) (lf 16577781927))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452239) (lf 900825483422728236) (lf 16040452239) (lf 16040452239)) (node (lf 120960038027460) (lf 11409285162) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130775) (lf 7969759133148945661972) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496403) (lf 900822184887869498) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651826838) (lf 1135007169977679926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974708232082422267924) (lf 115461539659858) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1056879) (lf 107763145932836) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 112159850332176) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 13690896460) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725718605901) (lf 846777889042399240) (lf 68725718605901) (lf 68725718605901)) (node (lf 3424537) (lf 990885384295252010) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3211601) (lf 7969939303522319876164) (lf 1543577607)) (node (lf 1368103) (lf 1080949679992438812) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1004393986301149204) (lf 7047159881) (lf 7047159881)) (node (lf 16846250155) (lf 8117396131735627300876) (lf 16846250155) (lf 16846250155))) (node (node (lf 918820095555379338) (lf 3506559) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11289920815357025861650) (lf 1135019264605519916) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5302231113) (lf 1004410481391730744) (lf 5302231113) (lf 5302231113)) (node (lf 70926621024313) (lf 7969876226739257507860) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5838675991) (lf 1135019267223158860) (lf 5838675991) (lf 5838675991)) (node (lf 16711622839) (lf 9298059835337991585850) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 1826920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023647) (lf 11006804004) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638221) (lf 1080949679992307736) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197728441) (lf 1117010363385823316) (lf 141300197728441) (lf 141300197728441)) (node (lf 1135028616763637916) (lf 107759119400968) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3195173) (lf 7305757431078695960632) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3211609) (lf 945864780378947654) (lf 9739988966106397196292)) (node (lf 25841543503883) (lf 9150449837458353291292) (lf 25841543503883) (lf 25841543503883)) (node (lf 99740291179273090748661770) (lf 9932627988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 909804097522712588) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 9664225296) (lf 13892706439) (lf 13892706439)) (node (lf 12685041813) (lf 105564793733166) (lf 12685041813) (lf 12685041813)) (node (lf 102158438002440724053245970) (lf 14966816828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332411) (lf 118757188632596) (lf 8255332411) (lf 8255332411))) (node (node (lf 48932092846089) (lf 79167790186512) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393259) (lf 112163071557696) (lf 138001394393259) (lf 138001394393259)) (node (lf 136903762043081) (lf 738671705165299720) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249018049) (lf 7748515307749944885286) (lf 17249018049) (lf 17249018049))) (node (node (lf 221207) (lf 11677319192) (lf 221207) (lf 221207)) (node (lf 97926681115943860034904130) (lf 138555109113976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 14496235528) (lf 1925349) (lf 1925349)) (node (lf 3408175) (lf 108863999754296) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 8117450201319434911804) (lf 1138823)) (node (lf 2214830105) (lf 1080969471201902616) (lf 2214830105) (lf 2214830105)) (node (lf 118211393167559) (lf 120959097602056) (lf 118211393167559) (lf 118211393167559)) (node (lf 6778560549) (lf 6567779557548658819084) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3375473) (lf 14093811794) (lf 1155085)) (node (lf 1351112876580175884) (lf 900819985864507436) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 5167996941) (lf 1004413778718703654) (lf 5167996941) (lf 5167996941)) (node (lf 66528306045013) (lf 8117306064141126238228) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570453523) (lf 119857706909740) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 7527172402059630149686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158293) (lf 122608835002438) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025499227422780) (lf 7231952429390097743908) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698111115) (lf 7084369458605781860368) (lf 14698111115) (lf 14698111115)) (node (lf 11658900734477227884572) (lf 13422461000) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 120410684874907) (lf 91266444738568) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 101166478721066) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 118759872987196) (lf 2483200005)) (node (lf 1368227) (lf 1117010363385823256) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 1004410478438940684) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605860044900) (lf 747674511742386188) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959233624260750) (lf 981890277923356716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120960037978252) (lf 1004413779524010034) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577781975) (lf 6936804515414115024916) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 1135009371618508858) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (node (lf 103366625961301253300994070) (lf 14496292952) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 909407) (lf 891802893958037540) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 113259361976336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 131955086458956) (lf 516143) (lf 516143)) (node (lf 51132995575837) (lf 101162049536008) (lf 51132995575837) (lf 51132995575837)) (node (lf 3375389) (lf 7305757427780161077298) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 945863681672626244) (lf 4764917767)) (node (lf 11745419399) (lf 100066027552796) (lf 11745419399) (lf 11745419399)) (node (lf 119310502125765) (lf 860288693830090772) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211051) (lf 7969840193544191967244) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 138549404860483) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 136347495596076) (lf 12550824083) (lf 12550824083)) (node (lf 5302198289) (lf 972882535221231672) (lf 5302198289) (lf 5302198289)) (node (lf 113643749955258445145505848) (lf 882786898610257940) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159251) (lf 119857706909780) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 113262180548666) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 1826932) (lf 1777753) (lf 1777753)) (node (lf 9445859000902036996286) (lf 7969759143044550311974) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 102258474057752) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559289) (lf 16643981396) (lf 17248559289) (lf 17248559289)) (node (lf 778327) (lf 972886377069330440) (lf 778327) (lf 778327)) (node (lf 3326245) (lf 8117414170323392626744) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205143287027277828) (lf 3391835) (lf 990900777458040902) (lf 9740205143287027277828)) (node (lf 102816082649227) (lf 9150485866255372320796) (lf 102816082649227) (lf 102816082649227)) (node (lf 129206509478091) (lf 105013293514772) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211049) (lf 115458116829196) (lf 7584211049) (lf 7584211049))) (node (node (lf 9346855575561) (lf 10939105304) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416491669) (lf 9150512897748741242926) (lf 12416491669) (lf 12416491669)) (node (lf 120410953375891) (lf 1004413780731969604) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599019) (lf 990873289667346452) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252196339615170568) (lf 9663873040) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010609527555859234970) (lf 12885590080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136354006221000) (lf 882786895388639240) (lf 136354006221000) (lf 136354006221000)) (node (lf 3187075) (lf 108862791794726) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 927841584031383576) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115943859833552900) (lf 122609640030271) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 851976) (lf 1925351) (lf 1925351)) (node (lf 3522863) (lf 7969939296925250109496) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 118759604551736) (lf 155653)) (node (lf 1826977) (lf 864793387331960856) (lf 1826977) (lf 1826977)) (node (lf 1026932878649893058) (lf 105015306240008) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925315) (lf 6272559594774731063308) (lf 1925315) (lf 1925315))) (node (node (lf 5033517067) (lf 3514795) (lf 990902976481296458) (lf 5033517067)) (node (lf 1053944579064422562) (lf 10469670940) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 129207314800843) (lf 1004413778584485924) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 972854493111320588) (lf 7852679219) (lf 7852679219))) (node (node (lf 2214731789) (lf 864780749122306076) (lf 2214731789) (lf 2214731789)) (node (lf 101167016476820) (lf 138550143057966) (lf 101167016476820) (lf 101167016476820)) (node (lf 1089990970752647314) (lf 13154902084) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 7453232293481722200100) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378251) (lf 9150287701274697891856) (lf 1946378251) (lf 1946378251)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 81371645247496) (lf 51133398212635) (lf 51133398212635)) (node (lf 3285391) (lf 118758396592166) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3440961) (lf 891816087292264508) (lf 1597579)) (node (lf 4362346513) (lf 13422362648) (lf 4362346513) (lf 4362346513)) (node (lf 127007083520135) (lf 1826824) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986815079) (lf 7453223273088327909388) (lf 7986815079) (lf 7986815079))) (node (node (lf 42333143932939) (lf 3178869) (lf 118755041280088) (lf 42333143932939)) (node (lf 11142328850567594852366) (lf 1135007169977434156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5167947789) (lf 11140849702) (lf 5167947789) (lf 5167947789)) (node (lf 13724936101522781798484) (lf 7748380189865518874644) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 136350381572140) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9150503894947532996662) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 14966931530) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754468946140) (lf 7453331372673524531236) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 51129237069845) (lf 9150449830861283524624) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107357) (lf 131954818023496) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675162) (lf 972870983906312200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 882798992432857130) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 12617318460) (lf 13221601413)) (node (lf 1315106069726666786) (lf 16912449560) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 57729259986953) (lf 105012756545548) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 6789203536828359393292) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3473789) (lf 86321394720901) (lf 86321394720901)) (node (lf 1974465) (lf 109956800512044) (lf 1974465) (lf 1974465)) (node (lf 131405532717255) (lf 105015306682418) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440393833) (lf 828743703081713684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312403) (lf 1080969474624847936) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058262908952) (lf 7527136375461634375738) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 119311441748119) (lf 14764728412) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105567) (lf 115459727441956) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 136349106503696) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 117661569302606) (lf 1581121) (lf 1581121)) (node (lf 121510733389981) (lf 990895278289027080) (lf 121510733389981) (lf 121510733389981)) (node (lf 3522845) (lf 107764085456946) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 990899677141106756) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 7527109337371195686940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14497161414) (lf 1004413777510744084) (lf 14497161414) (lf 14497161414)) (node (lf 16175194347) (lf 7969876222341210996748) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 837759150552727568) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 16912449580) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583899665) (lf 12819300408) (lf 7583899665) (lf 7583899665)) (node (lf 1153058410315055288) (lf 7969939277134040809492) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 963870385950048390) (lf 1135026963804553306) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94902964506261946789871642) (lf 136351925076026) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 48934106505241) (lf 828739301008310280) (lf 48934106505241) (lf 48934106505241)) (node (lf 8658034801) (lf 101166210285606) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615939732) (lf 5637505048) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614467) (lf 136353804124246) (lf 614467) (lf 614467)) (node (lf 843877) (lf 13556596744) (lf 843877) (lf 843877)) (node (lf 3162411) (lf 7969876246530466807864) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 990893080876646456) (lf 155659)) (node (lf 1826971) (lf 1135009369000722456) (lf 1826971) (lf 1826971)) (node (lf 1026932878448541828) (lf 107764957872136) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 7748299120674179547148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3342691) (lf 118761349382226) (lf 13624254603)) (node (lf 33538124898341) (lf 136349911810076) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043708269824413548682) (lf 12819136548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 9396191244) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 10940022812) (lf 10805715085) (lf 10805715085)) (node (lf 31339772796967) (lf 102266795671606) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610195) (lf 122608700784708) (lf 64327403610195) (lf 64327403610195)) (node (lf 2072701) (lf 6936741473815424745508) (lf 2072701) (lf 2072701))) (node (node (lf 10537361555) (lf 918813493921415184) (lf 10537361555) (lf 10537361555)) (node (lf 33539064438813) (lf 9298276011418640646208) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733439179) (lf 882795691481792520) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 11141021734) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3547567) (lf 111063291478076) (lf 872488965)) (node (lf 105563922071696) (lf 1117004865827602456) (lf 105563922071696) (lf 105563922071696)) (node (lf 7896134315035445444742) (lf 1004384090159480844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 738667312487628812) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217707533) (lf 3342709) (lf 14764900444) (lf 42334217707533)) (node (lf 16040452267) (lf 102260219002924) (lf 16040452267) (lf 16040452267)) (node (lf 112713566560397) (lf 882810541734133802) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 747678909788897300) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 12215148598) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 981884780365381686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 14094426194) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104999932092) (lf 7748515306650433257508) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 33537050976269) (lf 9150485859658302554128) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980123837) (lf 113263388508236) (lf 16980123837) (lf 16980123837)) (node (lf 51133398294605) (lf 972875381952888840) (lf 51133398294605) (lf 51133398294605)) (node (lf 3293461) (lf 115460130095146) (lf 3293461) (lf 3293461)))) (node (node (node (lf 882795696851353733) (lf 3342667) (lf 891820485338775620) (lf 882795696851353733)) (node (lf 1351813) (lf 900805692213264412) (lf 1351813) (lf 1351813)) (node (lf 57730333745221) (lf 105012756643852) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943819) (lf 7231952416195958210572) (lf 16040943819) (lf 16040943819))) (node (node (lf 702640716170477700) (lf 3383707) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439284424723) (lf 112155823800364) (lf 32439284424723) (lf 32439284424723)) (node (lf 1071978770998050958) (lf 105015306780722) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306077785) (lf 103364025614356) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1677910035) (lf 1080973872671359048) (lf 1677910035) (lf 1677910035)) (node (lf 16711622839) (lf 9298023806540972556346) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 852031) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056415) (lf 120957285662756) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 864776894657298456) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601568) (lf 138552290541646) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 121510666272924) (lf 945863679390810120) (lf 121510666272924) (lf 121510666272924)) (node (lf 3473695) (lf 11946229810) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133852209159) (lf 3473751) (lf 107759925002308) (lf 40133852209159)) (node (lf 12349391012) (lf 7379562406379015110684) (lf 12349391012) (lf 12349391012)) (node (lf 58829979639883) (lf 990896931314827284) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 891789699013197836) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 981874338628845584) (lf 11745222795) (lf 11745222795)) (node (lf 12416606373) (lf 100067235512366) (lf 12416606373) (lf 12416606373)) (node (lf 50033618231379) (lf 882810542942093372) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056315) (lf 945837293393559572) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 16644333688) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648923) (lf 109964048269376) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865689) (lf 76972793364488) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249050865) (lf 8117414160427787976742) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 138546786959384) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 138553095848026) (lf 1663171) (lf 1663171)) (node (lf 876579) (lf 115456506216456) (lf 876579) (lf 876579)) (node (lf 3457325) (lf 882806689819557944) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 7453367414664683094076) (lf 1138821)) (node (lf 1564815) (lf 105558753935384) (lf 1564815) (lf 1564815)) (node (lf 98530627489893313900199942) (lf 115461539381256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258149) (lf 666609718449569804) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624369291) (lf 3309929) (lf 990907374527807570) (lf 13624369291)) (node (lf 11068316684945203691532) (lf 11677319212) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679437) (lf 765703202493775910) (lf 1679437) (lf 1679437)) (node (lf 68727597867123) (lf 7305649324896429572116) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1812111379) (lf 113260637044780) (lf 1812111379) (lf 1812111379)) (node (lf 65424633258023) (lf 105565330604086) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995624981) (lf 13289119814) (lf 51132995624981) (lf 51132995624981)) (node (lf 14020102025499227619420) (lf 7305712384087305895972) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12550627475) (lf 7527055287578597376016) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311917) (lf 113263120072776) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733373595) (lf 972867685371379720) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 6936804527508742930474) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 945859283626115132) (lf 1409392645)) (node (lf 352291) (lf 688152) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 860288693293219852) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7969741114352389636108) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 918839882200645676) (lf 96218744414351) (lf 96218744414351)) (node (lf 990904631520952460) (lf 14966669354) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 93468420816916) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509587) (lf 12483584058) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 122609640308818) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 882795694703280164) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 9150503874056812068880) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 8043744298613848326220) (lf 532543) (lf 532543)) (node (lf 51133398229021) (lf 882806686598234120) (lf 51133398229021) (lf 51133398229021)) (node (lf 3473689) (lf 11409358890) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 8117513256112264724548) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 1116978477548273692) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286921) (lf 860280997248581652) (lf 5973286921) (lf 5973286921)) (node (lf 15772246187) (lf 828739304229896204) (lf 15772246187) (lf 15772246187))) (node (node (lf 918820095354028164) (lf 3539327) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550856883) (lf 13825065004) (lf 12550856883) (lf 12550856883)) (node (lf 7583948877) (lf 1004411580903374904) (lf 7583948877) (lf 7583948877)) (node (lf 66527500640313) (lf 8117450179329202356244) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691175955) (lf 981897979403911246) (lf 3691175955) (lf 3691175955)) (node (lf 1581241) (lf 112162668904506) (lf 1581241) (lf 1581241)) (node (lf 9076798002144061571222) (lf 12818743400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023615) (lf 6567806593440074252326) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682637) (lf 1116978477548142616) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559201) (lf 14630469716) (lf 12953559201) (lf 12953559201)) (node (lf 138553297830044) (lf 13153894408) (lf 138553297830044) (lf 138553297830044)) (node (lf 3227941) (lf 7453331383668640809016) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3227993) (lf 972886378143219782) (lf 9740205138888510980100)) (node (lf 58827026571307) (lf 9298023790048298139676) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233316286277107722) (lf 12819005460) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 111060070252556) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 1116982327450206224) (lf 13892968591) (lf 13892968591)) (node (lf 12013838485) (lf 109962840309806) (lf 12013838485) (lf 12013838485)) (node (lf 102158438020455122562727954) (lf 105015977869372) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255266875) (lf 972858891157831700) (lf 8255266875) (lf 8255266875))) (node (node (lf 84626873552489231146975240) (lf 819734300642705424) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393243) (lf 9150503900445091135552) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564376776) (lf 765693303332175880) (lf 14564376776) (lf 14564376776)) (node (lf 17248952513) (lf 882796793409601574) (lf 17248952513) (lf 17248952513))) (node (node (lf 221199) (lf 1116988373152940056) (lf 221199) (lf 221199)) (node (lf 97926090784102505085681668) (lf 9298276037806919712880) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990885) (lf 118755041148936) (lf 1990885) (lf 1990885)) (node (lf 3440943) (lf 8117477220718175928376) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 882808888037507132) (lf 1204359)) (node (lf 2214830097) (lf 1116998268757737496) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 12818645000) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369543845) (lf 6789140486433576091660) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559947) (lf 3441009) (lf 990910672257384536) (lf 15944059559947)) (node (lf 1433647) (lf 918834384642424876) (lf 1433647) (lf 1433647)) (node (lf 51132458688581) (lf 1004418176765280294) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727329300565) (lf 738671709728833556) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10134659219) (lf 1335340) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 109963377180726) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 1004418179181199434) (lf 51133264076869) (lf 51133264076869)) (node (lf 14020088513050675216444) (lf 7305739405685070168100) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698373275) (lf 100065222246416) (lf 14698373275) (lf 14698373275)) (node (lf 11658900736126696652828) (lf 1135017065582329928) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 138003407855771) (lf 11140382728) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244301) (lf 7969840210036866383914) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 972880881390387260) (lf 4630683653)) (node (lf 1400995) (lf 14630469656) (lf 1400995) (lf 1400995)) (node (lf 7047028807) (lf 1004411577950584844) (lf 7047028807) (lf 7047028807)) (node (lf 13282160193960349040712) (lf 6789167508031340363788) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000834017453136398098436) (lf 3375485) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1581231) (lf 12885426220) (lf 1581231) (lf 1581231)) (node (lf 1695823) (lf 1004418177570586674) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 7231952420594004721684) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046451145187346) (lf 927847087293972544) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279136281) (lf 138550679928886) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215151126) (lf 14967046232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138689183988937637950) (lf 909817291662245924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 9664364560) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 136353133035596) (lf 1581247) (lf 1581247)) (node (lf 68725718556701) (lf 12348489736) (lf 68725718556701) (lf 68725718556701)) (node (lf 3391773) (lf 7748479285549995622450) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 8117540277710028996676) (lf 4765048839)) (node (lf 15503581351) (lf 9150404801462079504412) (lf 15503581351) (lf 15503581351)) (node (lf 118760746303684) (lf 882810540257738772) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211047) (lf 846753702739410956) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 89619861536784) (lf 5301739535) (lf 5301739535)) (node (lf 16308986035) (lf 14362001452) (lf 16308986035) (lf 16308986035)) (node (lf 7583948817) (lf 1004421476508172344) (lf 7583948817) (lf 7583948817)) (node (lf 136905775325369) (lf 891794097059708948) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429642899) (lf 1335380) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9150512904345811009594) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 666609712007053320) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105473) (lf 93469628776486) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730837) (lf 105557411594264) (lf 121508719730837) (lf 121508719730837)) (node (lf 17248559265) (lf 16912449620) (lf 17248559265) (lf 17248559265)) (node (lf 778319) (lf 108858631045128) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 846777891995222072) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3490139) (lf 13288407110) (lf 1138699)) (node (lf 129205167055019) (lf 9298059818845317169180) (lf 129205167055019) (lf 129205167055019)) (node (lf 113813212455051) (lf 122605479559188) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723048) (lf 945832895347048460) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140973581) (lf 105564055535640) (lf 1140973581) (lf 1140973581)) (node (lf 12684927125) (lf 11677630510) (lf 12684927125) (lf 12684927125)) (node (lf 133605092909203) (lf 1004418178778546244) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980599003) (lf 9932963860) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252200188107210760) (lf 1116971880478343184) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150620029098) (lf 1116998268757901376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16644776136) (lf 945837291111350280) (lf 16644776136) (lf 16644776136)) (node (lf 3195139) (lf 891803993469665318) (lf 3195139) (lf 3195139))) (node (node (lf 1319067) (lf 12214255640) (lf 1319067) (lf 1319067)) (node (lf 125907840344261) (lf 105013292728328) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 7785480200) (lf 1990887) (lf 1990887)) (node (lf 3162419) (lf 8117513249515194957880) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 972878682367131704) (lf 90119)) (node (lf 1269911) (lf 900822184887795736) (lf 1269911) (lf 1269911)) (node (lf 918844288368394372) (lf 105015708942344) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925283) (lf 6567707499954620760076) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3162467) (lf 13556842570) (lf 9597722763)) (node (lf 1053937981793255562) (lf 117658213859356) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 120410416439435) (lf 1004421475165995044) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 120955675049996) (lf 7718199347) (lf 7718199347))) (node (node (lf 2214731785) (lf 927831143905607708) (lf 2214731785) (lf 2214731785)) (node (lf 103366039732372) (lf 7379535399074901999670) (lf 103366039732372) (lf 103366039732372)) (node (lf 8929206034056095482002) (lf 13154115652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 7748380198661611896868) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 9297861653864642740240) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026797) (lf 136352327729216) (lf 35738222026797) (lf 35738222026797)) (node (lf 50033349713947) (lf 747687700647411720) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 120957419880486) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3473729) (lf 108864268189756) (lf 1335443)) (node (lf 10805813393) (lf 1117002666804314136) (lf 10805813393) (lf 10805813393)) (node (lf 127008023109831) (lf 12818743304) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 7969732107153134878732) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944059559941) (lf 3195253) (lf 14496464984) (lf 15944059559941)) (node (lf 11142328850567594819598) (lf 864793387331960876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6241755149) (lf 14966636582) (lf 6241755149) (lf 6241755149)) (node (lf 2023543) (lf 8117315071340380995604) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 138549404860460) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 9298077847537477845046) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327403610133) (lf 111063493148746) (lf 64327403610133) (lf 64327403610133)) (node (lf 140754468946108) (lf 7969840206738331500580) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 51129237069837) (lf 9298023783451228373008) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091067) (lf 136352864600136) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029609626) (lf 93465468026888) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 107763548586026) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 103361878491196) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 1117024657037197336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973286981) (lf 12818939916) (lf 5973286981) (lf 5973286981)) (node (lf 7449960523) (lf 6936777489418304241676) (lf 7449960523) (lf 7449960523))) (node (node (lf 112709673787525) (lf 3506557) (lf 112709673787525) (lf 112709673787525)) (node (lf 1974417) (lf 13422362668) (lf 1974417) (lf 1974417)) (node (lf 113813078204559) (lf 12819251250) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440295513) (lf 7231970434992514236436) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537312389) (lf 1135012670153392192) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058732695576) (lf 8043645209526441345082) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 135804250415303) (lf 14967079004) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105535) (lf 945846089486581796) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 138548129792016) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806208975238779568160) (lf 119860592590926) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139103053766813) (lf 103361072824328) (lf 139103053766813) (lf 139103053766813)) (node (lf 3359007) (lf 108863597101106) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 120959433146436) (lf 13356032135)) (node (lf 1368229) (lf 102265050841116) (lf 1368229) (lf 1368229)) (node (lf 14497161412) (lf 945860935041040404) (lf 14497161412) (lf 14497161412)) (node (lf 16175194343) (lf 882782499758440460) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 864780748316999696) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 1117024657037197356) (lf 133603213598867) (lf 133603213598867)) (node (lf 1513271052682756168) (lf 14966784056) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 136905708208312) (lf 8117513229723985657876) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 13745439023113) (lf 16107044899) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882073) (lf 846753699786227720) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658034753) (lf 7231970444888118886438) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939724) (lf 119852807585816) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 680003) (lf 138552827412566) (lf 680003) (lf 680003)) (node (lf 942181) (lf 990907372917112840) (lf 942181) (lf 942181)) (node (lf 3375405) (lf 8117450199120411656248) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3178809) (lf 12348883000) (lf 286739)) (node (lf 1237135) (lf 900825483422728216) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 107758515421192) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3178857) (lf 972892976018292818) (lf 11476787339)) (node (lf 24741897609229) (lf 138548935098396) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 11006631972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 6125057704176870785044) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170764) (lf 1134996726765027356) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339772796951) (lf 7379562420672666271798) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972369429) (lf 1004413780866187334) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727732084829) (lf 7305676355290286866468) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10537361547) (lf 79170474704912) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860077) (lf 918844280784126024) (lf 68723570860077) (lf 68723570860077)) (node (lf 138003542139091) (lf 891802890870751240) (lf 138003542139091) (lf 138003542139091)) (node (lf 3178761) (lf 6789203553321033809962) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 8117513251714218213436) (lf 1409359877)) (node (lf 1335331) (lf 1135019264605519896) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 1004393985764278284) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 6789149493632830849036) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888517) (lf 3252619) (lf 950376) (lf 24740957888517)) (node (lf 11745419407) (lf 12482723884) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849485) (lf 105014769811498) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130803) (lf 6789167512429386874900) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 1135007172595253302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 12214501430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 14093639762) (lf 64327135043605) (lf 64327135043605)) (node (lf 140754468700348) (lf 7969876235535350530084) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 51129237020685) (lf 7600977371862391160848) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472861) (lf 963882476215369804) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718605909) (lf 97863514603528) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326229) (lf 118758665027626) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3490127) (lf 108864805060676) (lf 1105927)) (node (lf 1876133) (lf 918820090991181852) (lf 1876133) (lf 1876133)) (node (lf 48933166948361) (lf 122604942688268) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943787) (lf 7305739392490930634764) (lf 16040943787) (lf 16040943787))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11289920815357227327522) (lf 13690830892) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1071978770998018190) (lf 1004406083345154104) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306077753) (lf 846758101591228436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910023) (lf 13691543628) (lf 1677910023) (lf 1677910023)) (node (lf 12953526455) (lf 109963645616186) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 1564776) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056383) (lf 990882085760368676) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638229) (lf 900805692213133336) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705568800) (lf 9298276019115222040654) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 138553297944732) (lf 972885277557686280) (lf 138553297944732) (lf 138553297944732)) (node (lf 3490079) (lf 11946328114) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3490135) (lf 13154287684) (lf 13745036271621)) (node (lf 1400875) (lf 7527136358968959959068) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918146) (lf 1004423673115541524) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 9663963152) (lf 13892706443) (lf 13892706443)) (node (lf 12416606357) (lf 102266258800686) (lf 12416606357) (lf 12416606357)) (node (lf 47834460741651) (lf 1004418178241675324) (lf 47834460741651) (lf 47834460741651)) (node (lf 8389615707) (lf 8117540251321749930004) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945329673) (lf 16912769148) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001394393267) (lf 9150485886046581620800) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526426767385) (lf 9395339272) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249050817) (lf 103365233573926) (lf 17249050817) (lf 17249050817))) (node (node (lf 270359) (lf 864786790262095896) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 990910671452045320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506477) (lf 8117459206319666413624) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 7748515319844572790844) (lf 1204357)) (node (lf 1826959) (lf 981890277923356696) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 122609640030216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 6125057699778824273932) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3342697) (lf 14093713490) (lf 13624500363)) (node (lf 1351112876580225060) (lf 837769590141796396) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 5167996997) (lf 1004403883113906214) (lf 5167996997) (lf 5167996997)) (node (lf 68727597867109) (lf 7748371182666264117268) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422724115) (lf 10939433004) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 8855301946572114755638) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158341) (lf 13288333382) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227619388) (lf 97867541135396) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14698111123) (lf 8043564121643404345360) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 963880277192114248) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003542139035) (lf 11006148616) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293449) (lf 7231952432688632627242) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 8117540273311982485564) (lf 2483134469)) (node (lf 417827) (lf 136347495596056) (lf 417827) (lf 417827)) (node (lf 4899528773) (lf 1004403881369075724) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720617126) (lf 747674510937079820) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 105558753935404) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713499443340) (lf 105014769909802) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880279) (lf 801722104512135188) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 1080966176089964602) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 119858981978166) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 122610042863704) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007727) (lf 7453376408669798318116) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 7896134284241535614992) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 117661435084876) (lf 516155) (lf 516155)) (node (lf 68725718605853) (lf 891813885987192840) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490073) (lf 11409457194) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3293521) (lf 945863680867319876) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 95667980976156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028745) (lf 860285395295158292) (lf 7047028745) (lf 7047028745)) (node (lf 1126030764498567338) (lf 101164465455116) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 918820095555379332) (lf 89619861889040) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12282388627) (lf 688172) (lf 12282388627) (lf 12282388627)) (node (lf 5302231057) (lf 945860937456959544) (lf 5302231057) (lf 5302231057)) (node (lf 113643749955258445950943288) (lf 882786897804951572) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838659603) (lf 13825761358) (lf 5838659603) (lf 5838659603)) (node (lf 16711688377) (lf 9298077849736501100602) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061472918) (lf 1564788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1958111) (lf 6789167522324991524902) (lf 1958111) (lf 1958111))) (node (node (lf 121508719763613) (lf 1134992876326060056) (lf 121508719763613) (lf 121508719763613)) (node (lf 17248559293) (lf 1117012562409111636) (lf 17248559293) (lf 17248559293)) (node (lf 1826911) (lf 107759924707336) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 7748479288848530505784) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205143286557491204) (lf 3293529) (lf 118760544075846) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 900805693018800156) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 9932890132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 909804098328018956) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 1134996725959720976) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685090981) (lf 112161863598126) (lf 12685090981) (lf 12685090981)) (node (lf 102158438020456222074355730) (lf 122608163913788) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 990873288862040084) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054144109948558278664) (lf 864770297587499024) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 102816351084699) (lf 9298077853035035983936) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644776150) (lf 828743699054886920) (lf 16644776150) (lf 16644776150)) (node (lf 1157563659344281792) (lf 107763280150566) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 188431) (lf 900819985864507416) (lf 188431) (lf 188431)) (node (lf 97926681079912863791333380) (lf 122605479125012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 14764703752) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 909828286778523704) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 107764756545596) (lf 1335431)) (node (lf 4362346525) (lf 1135012667535654936) (lf 4362346525) (lf 4362346525)) (node (lf 113812943986823) (lf 6980100104) (lf 113812943986823) (lf 113812943986823)) (node (lf 15369535652) (lf 6936714439023520940044) (lf 15369535652) (lf 15369535652))) (node (node (lf 24740152582155) (lf 3457393) (lf 120960775323736) (lf 24740152582155)) (node (lf 61026049810471) (lf 100061195714604) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 1004421475300212774) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434676557187077582389332) (lf 90169885884436) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10403094675) (lf 548908) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 9150485880549023481910) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672078421) (lf 1004421477716131914) (lf 64327672078421) (lf 64327672078421)) (node (lf 14020102025498824769596) (lf 7748461263454904713252) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8043618171440365453450) (lf 9150404794865009737744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 117661166649416) (lf 12953559227) (lf 12953559227)) (node (lf 138003407790235) (lf 828755793682972680) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293453) (lf 8117414162626811232298) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 990895279094595644) (lf 4630814725)) (node (lf 1466531) (lf 1080983764853276696) (lf 1466531) (lf 1466531)) (node (lf 4899528713) (lf 945860934504169484) (lf 4899528713) (lf 4899528713)) (node (lf 13282196222757368004680) (lf 6936741460621285212172) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 86321394720907) (lf 3391869) (lf 86321394720907) (lf 86321394720907)) (node (lf 1433745) (lf 1080969471201902636) (lf 1433745) (lf 1433745)) (node (lf 5302214727) (lf 1004421476105519154) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 7748461254658811691028) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981044251920580612) (lf 105564055699520) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023577) (lf 9150666024534118629430) (lf 66524816023577) (lf 66524816023577)) (node (lf 103367511432038939215052822) (lf 122610042962008) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105595) (lf 111061680865316) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 117657408552976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 138552156323916) (lf 1564859) (lf 1564859)) (node (lf 68725718491165) (lf 882808885621522440) (lf 68725718491165) (lf 68725718491165)) (node (lf 3440925) (lf 8117414167024857743410) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 972885278631592004) (lf 11208351879)) (node (lf 12282290311) (lf 9297978754052024352796) (lf 12282290311) (lf 12282290311)) (node (lf 118760746303684) (lf 1004410478975811604) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211023) (lf 103363488743436) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239499) (lf 734172510832263184) (lf 3154239499) (lf 3154239499)) (node (lf 16308920467) (lf 14630469676) (lf 16308920467) (lf 16308920467)) (node (lf 7583932489) (lf 990896933730746424) (lf 7583932489) (lf 7583932489)) (node (lf 141303956054201) (lf 108861583835156) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282159239) (lf 138549404860500) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 12482936890) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526426882133) (lf 738667307118723080) (lf 66526426882133) (lf 66526426882133)) (node (lf 8658067577) (lf 7231925408891845099558) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 109955994976280) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445602264933595545760) (lf 1135043453861691476) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1827035) (lf 13288128520) (lf 1827035) (lf 1827035)) (node (lf 3211559) (lf 103366441533496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885787659) (lf 3244381) (lf 13288505414) (lf 2885787659)) (node (lf 129204361715851) (lf 918820091528314908) (lf 129204361715851) (lf 129204361715851)) (node (lf 129207314784459) (lf 1004403882979688484) (lf 129207314784459) (lf 129207314784459)) (node (lf 17181843694) (lf 8117540246923703418892) (lf 17181843694) (lf 17181843694))) (node (node (lf 1140973577) (lf 119857706909720) (lf 1140973577) (lf 1140973577)) (node (lf 846777896962130068) (lf 117659421818926) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1089990970954113218) (lf 1004421477313478724) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980598971) (lf 81371645935636) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107194376) (lf 7084252365015470014480) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227824150620029082) (lf 1135012667535818816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1794139) (lf 972858889278226440) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 7969903258232626429990) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 1080963973643681816) (lf 1319063) (lf 1319063)) (node (lf 112713432342661) (lf 122605478772744) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 950280) (lf 1892547) (lf 1892547)) (node (lf 3195187) (lf 115461069619256) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p38245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192c8a7513387da44ca89ac3ed226944f6348913ca24f0fb4893510787c2441a895c3ed225544761f1911ca20b011488250fb87d243ea15dc3c3057513462f184d0850708f41414287847a0a1a142c23d050942c61f690b088130fa420445a18bbe1682202c3e90809124e1f68492891b0fb4246448b87da122a265c5e3099513262f184c8899f178c267432f87820cba199c3c106650cd61e0833489ff0fbc27f4383877e0e0a1bec3bf06f90dee1df837a84cb08ec1324289847a0a22866c08f2199141e1f785068a030fbc280443187d610c22acc5e10ab1155e2f085568aab17842aa432d87820cb2198c3c106610ba611f82e8851708f4145443387d610ca217c3eb085d10ae1f5842a885b0fac216448f87da123a248c3ed092114161f785048aa717842a943df877a0f7a868c66921a116a62ef85a88b4b177c2d245a38bbe168a2d3c5df0b4d465e1f59196a2e30fbc8b8515b847a456a87fc5e121fd442e1e0910a8f6722cc3d947c98f9207ea8d2c03d07f1468e0a091a1a29a0fe2437c88510dd20264598808a33f017c10c519d8d460fe441a88aaa337045c8104ead9d4a3ab28ccc7ad115518ce31986e2a32f019c31a8432a32b08fc37f86f905d1464e07880ed00510fe61f083f8a0a7414c28685270a463b42829d0530a36145c76950539dca14bc829450387de140a752d1931d4a14bc7b951938a36145c7515191843e0e240c381b8a0ab146c82a518f8a5e146c82b47c5905a1f128c6c18b0dee13b42c4518b8dfe0df274dce9b1e5a3a4c28a8f308abf15b42af8a38a313199c332860c916322cc458518785520a128c2cedb20c6143c82d51839df641a428c9094a3031d043a48724a0430f8401e813f229a0fe2281c6910a0529a65588a7314d20e1c52a4f838bc21aec21085569d5b3ab47c185191ef13b3e76790350a324082281c12d0a0545fe2d88beaa2fb2874505838713d52d2e1f686550c192ac65a58ac107122ac28bdc04121f1440e022910286ff0efc1bf440d895610328bcc04b081945de0918504a2eb17842bb517385d200a413d8199070145c62ef85e109fd45be319862f0eb50b4611b82d096970e341c98b4aa2db0fbc0918502a2d71bfc1bf4e9ba2d63a5c2888e9aa2d714ac28c8f42a2431db489051698ede0f7a8b3c3ef0a05459631380570c7e458e03b8e77912a1e5e44187969ce339c425f8e76a2c3036c1534381877e0e028afc3bf0dfe0e028aec19103cd456e32a809705114566309863ea2af19cc337860c87eb0f841fa504ba2ae417c222904aa2af114421d9074a2ab15bc5cf51538ace15945d34f999f3205cc0b78e089f3339440b68e0e9d5f114430983f89b3f367c757816f1f3145463a4873f0dd1453e11a808504f120d644188348497046401d851b049643f409f47ad91061eb28a6c8370f5f207c3d74de79bce14b428a8dec9bcf379c28d8df8a29719841dd80db054945263b183caa28f44b43b5875aa28b0fac2f185e10865450e0b9816f1d7945060b78527027d09de04282768ffb22e43fe513f81d6043a89ec12d0a0d0c761dc831ca2771e44418513980660fda89bc3eb00c203d421942e58052434c1728330a26b023424651338326063c24651318bc24354014818d043144be41087f1919a1fc2101c203042a043a3dec8c10f7944b637d86f90c19035e326867681a7034c00a80d6a257023424751298dfa171c39544cd8bc603d42665127811a1242892c04121e600a2891c3bf0e0e4486332875a83d7177c1df87090eb507a60f481fd03d5447e29781170281092630a8248a23b18ac02e8418a237091c88cc075222f1f4c3c8c8bb0f2144560ef85d48dd708c43e882488dcf1bac3a086e6a2271db4392486784620922421c6fd0e491ec643388cd0f6117de2fb85f51085444606681c1039a0862887c37104311e2641a8789221b1f6412347858f0a22a4352510b8d7e058c19851098fa2091a421c58d0a09102e42188b9105d009601280150815441e30b803d0a5e0fea882c6090bea440e258840ca203146c08c81408497186412550ff8d7e058c2aa50fd8fae1eae44c87aaa1f7011420448b58f6e221445a50f98116033287bc3ed0caa025c24750f581160aa414350f3823e047410c50e98ffa22e445247dda1d21f72266c67509991cbe2f1867509a1101e1f484068e5b1cb439f872ea1e3019401447e38bc613323c6c78d0fc543be3f0883f910620fa876c8b9108520e61f4840c8ef71dec41c50eb907243a645c888e8fcb22e43f250e790762112872c80f068921763c2885ca1c7189c20b48918c7e1dfe3bf8890a1c318fc2f5869e90031e14400483b8efe20ea86fc3e908151f7e3ef88bb0ffd437645d87de90971e2442550db8fda22843e050d991721f7286bc6290c7d1e8e45087a2a1ab05740b08028a1a7057c0ad8028a1a3177c23c84cc83f307e40fa86f106d21c6c40a88cd11790f361da83cca19f02a408450cd84760ad414150cb83fe081c0f350c9840208240f350c78a52144480042478462091a862c23b0bfa0b8c13250c38daa05cc51650c18e8e1cfc0c8837ea17f13645d650bd89c2134c4dd50bb89be13545ca50b980be018c10c50b1808a42c285bd0b5216e00b40188e00a16f42d46b980371ab942d601780350076357a859ce830952427a858c4ad0819) (ReplayFast.packedGroup 6 0xcf40a886ab063d4a86950900f0da242ba950c6cd0daa404294fc5670ada2f4294ed153148628948aac5631471454e8a9915517c94a6e0b18558a53304ac0938218a52f4204741849f20c142ce859905ca52b06441d281e0a527271426b8bcaa5231d8c37785b323fd4a3e1df8191043148ae079866924554a360c88380a517064c23f85a6a51301c490c528784b20aea942c339148548d6143866d24694a0e5f789c509ba2f2a940c67501ea133a93fc18f239b03bc8e6525182b2494293ec38723c309c48f0527b839e43ca93cc36924ea0f3293bc36924eb205c411527384520ebc1aa9168a4e319841c3827105321f9c3f687f1104e0a940f891bca4df137c5d3526da25e0a9290ac3a9242949ae41087f1054a196433f526987621caa399c271070e0a643f387ed0fe2209c15287330799499e4e28bcb09b62e9a931d263138949960c8916aa4c72fbc2718bbca4c320841e7525f8dee491292ec05504ad496e377871aa48f491c0dc525982b60cb292bc1630aad495618e880d0e79472613891c8a48b09c48a5924506d1494e138914aa4a31ab418e44818902493e0cd85a6a49711e4925524d832e0862925c73f0e86169c10487e2a4931f140dd52478f86206a922c8170fe5490e3d987c6a28301543149140a4830104066523f8412169a91ec7a1106d1e064238780a4771dfc4185239844e44fa8f8d1f1079d48de3d98825079d48d632a87e2a44f1db491352338eda4442918c41f099548be3de81baa45b0a1c141865523c948ae20f84cea4531bec14452278e5648963a5867e836f04dc0db5223879a06ec910c7c31051487e8f983f8a43b0314898480190021e0a90dc18d031e00a290cc15102f9485e0c981e6a42b06448af52138e821d2439552118d6e1d6a345c68b0eb5483e33182a4a2bb08a48ae520d8c7e482e3bf87d2a4131c1c1c051098ef24422903c3991cbd48160c38389037547661cb91d8a407061c3788368a4031d8c8ffc3cd0e3647f64548822a3f709c41b4488b911621ac29f51cf8326473a8fcc227019244fa8fbc045080d47d643391f38fb620da8f8d1ab02f947be8698332a3db1c242d451eb8baa169a8f4c6ad02b214fa8f3c041019d0b9e381819505ce0e0a8f2c19d0b4d478e3de87c88f8b1f1446451e183161bdc1b451df85c20cb28eec28322b6030c25c51db8cd619fa8ecc7630799475e0c985a6a3ab18d421851d38412043a8e8c1890b6e1bbc2c551cf88f2169a8e6c47d0131472e23c84cca353226c3f8881523520a928e4c6f10e3607e445e87f10549471e0ce87090b4d471620d84caa38704dc0dc51c18836133c3a88556a37f087c8dec769079946ee3d28828a3730f348dbc29b236b1fb441351b3831206ea8d8c08d01a946be37e85a6a35b1cc41e648a39056228a8d5c7b7105146a60fa8368a33b0624377918d89da16228c3c663054d461642e8832a2e71bbc2c451658192078a8b0c4bb096e11e42e7514982a605e28a0c7870f9944e60fd888ca24319a4267511f8c2e4672888c6690cfd43d620d8556a1c71fa414b50e1847e45ca867c6170dd53abe020911085cb0f0417248d58c224382469c44522c92346018911a919f414c8c248cd805e4502460c21d219d22fe2ec918c917700cc75748b98df64482459c23b230d10361f6840c915f0eec8b048a1876a4522125c231049522161f0913884ef192c13b488387c6438a124c231049121f601e911e905b08f487a42438462090a1e7c3b5079d0a961dd82a484f308d413c447787ca11da209c3e3082510661f18418863f0ee418f42578466095a12ac23304a90a9e1dd82a685430eec150447387ca11ca18dc3b906350c661dc831885470eec151424584620912169c23705a50b3e11b82ce87970ed41e543c9876a0f221e3c3b5078d0fde1f083f687e70f841f943fb87c20fea279c3e709e510561f18414882f0f8c20b44f187ce13c227bc3e709ed162e2ec858a905720b4415480d905a20323fdc82d0ff51ee641687b883f722140fd47c3910a1f0a427c885109d207e442887c8f4b22143d247b7910a1eda008c81f00211f6e40f87da8f43207c3d04799903e1e62402c81f10091e1e44187869103220c4404877910621da42bc88310ad1e7e441879e90bf220c42f489f9142227a3fbc8a10fed1fb645087ec90cb22cc432486b916621aa454c8c1117d21ee460887a90c7230443148179182205a3f4c8c10fd1222646688888f1723343c54815919a2052403c8cd100d226644c88a8903b226440e48119132204243fc8af10fd21564578854908f22bc423479d915e1e72439c8bb10e5214e45d8852910f22e4443477991721de242dc8b910b51cf646a873c9197233c39e488d91a61cf2445c8d10e792226465873c8bdf22242f74887910e17ba3e7c88d0bdd1f3644585ee83f71f3c0fd47cb8f9a07ea3e3c7cb03f51e2e3e381fa80231e2c00847878f0e00423c1c78300211e063c080108efb1df400847798ef200428d3c04910710d961db836486cf0edc1b34369876e0da22c4c5d90b1114e62ed85388a7b176c29e453b8bb614ea29fc5db0a7d130e2ee84c2a17f137c85f447187ca11c223ac3e508e911be1f2846e89eb0f9c27a518b877e462a8b4c3bd22d1440e1f49102a2f30fa48bc4b4b847a2d2a8b5c3bf22d545de1f79176a29f)) (q (ReplayFast.packedGroup 6 0xfc6569373070a355430d803f1826219c34281170fa21f643eb87fd0f5a20d444c82d105a621f409f83f907f61a94351830d062a0d8c10d856f0b7e1d7c0dd86db11621efa9b9cc71261b186c9865371861a339296cd2d902814dae08d936aa6db186c01f82468f131e241fd536b8d0e13d29b4d31b11194d761768306a6a305bc03b5335905622da97dc4af25f54bce16988050f9d40863b38d338db222dc41583ce9a5b1d9c1e740838b1a123202cc233010601640084d0b80823406091814899db160427a4c758f1a20da5fec5eb05a12ac602a935a85db2ff464682f5266a4bcc5588d0b18f634cc6aa935d0a320bb46748c27181b11240b6902095630bd499a92f3077e1d1c3aa83bd181a31d4696803d0a5e0464341826b19ca0bc467886e31562353a668d0d904a931763678a6895631b3c55886a323320502606c3bf0e8e1d541de82f505e20bb462e8ced19a234043718c0d0d9e05b48be5335a66a184430b8d00a66b342c3098d5497fb09046408bfca667005c01080d0a663006c0684d43802e008406a4b13867a0cfc5894c3f80aa112c9ad407380aa05b40394bfd97fa353a61cc05500ed30d628b8cd697fb4bcc61c803f17fa4d44090868105de09243ec87d7106a226461a804108920fe40a481db1a8530d661f8c4d186a145c930c6cf0d452ff661c92f324c2319c5fe851718f52ff601f83e117fa4cf445d530d807e32b612487d9106a32b2930cc39007e09243ec883524c214bc6565261807e09249798d330fb220d428c8cad88920fe261ccc3924c20924122803b18ba4ba41798caca4c330343e9877f0fb21e5c609862907860ef402a803108ae4cca88dc58108e9345622b93349947015c9b54c139826498465184ad26623082651d37126da4da46a7861519464c346238d152236308297cc7d90f2e4be288dc44500ae040c88d5371a6d2328c9aa9371188e0a3c65853719826308493084ad26614dbe03a8e770c794cc66a7936919464c3468a93311a42189c2228057097e1dec20b4c13a6da341465193691a9e18549308495261a304c1fb88370fb64db49b482491a9d4db69b4803118414dae25f8416a5af1d643a392d6a6d3328c1338c8ca6cf189c31e50e7a1ce11ca99ac0570c4e4cd29b2c86723e747cc1fb536383b203529b0cb0f067a2dba9afc60305154d7608c92f31a654d6e01983f9227601d2930cca304ce49829acc033106e20c43cc877f00ee0cf48ac5357867a0cfc54c4d439aae14a46a15355877e0f041e19309850a4c2414153378f2e4d1a930d261266e32069aa86150c2632029aacd010c36322299bd33719454d4e2289158995b32b41468ceca6a30efc1e0934f82420ba29a6c8b502f14d2e44c86a2a693163427f519b8a5e466a9a3c05700ed4d1601d816d257d4d0e90f8866a683015c0b68076982710e42288c12a66f4cdc6a7533f80fe02da99bcc21261a4cdc68a533d906e4cee3ed8248a67316342ac5337991a189c2228057006209243e887d90fa61dec3cb877f266b220c03a84dd0c794cce03a863d01f219e4164533180621f44124532f877e0f0c995c655012e0a2a993c86f11194986651930d07820f0c99385f10c1e17cc2fa861d04ca013c00d801d18424cac6ab83bf07820ba49308cc6a6274c4c27952619a2a353c3428237086a0efc1e1828b265e4984658532f8fa23234996c0310491498631383e324c14cae651932707860f042f882650026101a930c77b110e220c32584bd091e3482905d20b0c792ede9308bb6a653192c2394a2d945a2dd65ba8b24a4c32ef42b38a2a900f201c930532799460efc1e083c322f220e40098017009209942fe82e9264b09a41824b7586720cf45ba5323822e4c648cc88cca633184498c520d8c2a483412453218c32219a98fc567137d4c7688b8246a637177407181fa92ef20ec3be497592ea0cec4bb53198d0a4bba98bc16f144d4c5630c8d54814b1f443ec87790f5a02940a0531390be1f62988c7870fb14c3e85e8b9509ae26aa986c3c107864c2e31a806704c94b8601d816d25c14c262fd801b04c94c1e01f861b23ea0fea982c7db10cd4c0e3ed8244a6031b0c2be52ff8e1a175297ec08101771f643cf80ba8827189c20952fb8b1a449a97cc10300e94bde042864b08e94bbe36685270d45202e0d092ee8f6f202c3db8178a5eb1f5c44c86a0a5e70efc1e092f1825a1a4417452ef8e1a0eca976c04510714bae19e8a1e9717090c3eac7d5016d2c5e5c5833d162d4ba61df83c325c92a8e560833915454b9e09f91990d451f563ce87d4a5cb022c14152e3835e0502970c13f21fa092296fc4450c4e4b7602b8418a5b700ec09f92d9a1fa219a96bc67f25ab0f0c1de82c8a5a715048b652d18d0e046c27952cf8e8e1d5437152cd8d0a1a8a958c56725614b2e1db86f111114b264038820a58f2e945ca84dd13551a3e27e85588d171a3c34552c58076090a961c091010e12da960c0c9044e079a95fc077222e219a95ec055006601dc89d83f4a1e3086494c90f0a57714fc2078460a573067438485a4a56f03940738028a37746ec1e752b5830e0d9e3788366a5671af419a5203873209c490152b182a61aa429e52af85960c1a956c61b07f14aae94c8028a553434c01482d706614496045823d22494a9e0b78ec2a54b16dc2d88bdca547) (q (ReplayFast.packedGroup 6 0x18ac20b51018d064664880478390ba1e0a4dcc5e10bbe14048b8801d0bfa45124dbc5e10bbe178c4db84ed13714dde3a28753066e4dda9cdc74d0e8a177c25885cb0b9a077c39347858f0a20ca9ccc103097e26e2666cccd106d4e5e2ef85e3272b025c32a8492a727006c066539187621c9a9c7c5df0bc6123424580150be620e29c6c5e10bbe178c215842d0bf6006c2494789807e1e229c5c4a907f54e2609f9199a3321a929c3c33106660b649c2c2610c194e0e4e88a3d0b6e29129c0c0e3241d21ce4398830a4db038c331926ca6ff1e743c9537d8ed20f228fed1fd0e3134de98e807a8ac7178469b85630ad22f4269bcd3708ae30628a9c6c30bc2454a9bdc1230a0d4de62f085df26e54dde3719174a6e7048c280533b87de44f298fc6c322e94c4e384819d070147fe3b186ef23fd475603391d4a5df0e9c8b552558ee21ba28e9d23b0c79446e0fe91d2a21b4c7c4e24f1d8c224bba42fc7ad10be04fc2b384f29cff017412a4d698102128488d4d57851e36a2657c79f221931ce1b5915a91571dc437088618ea219fa406c6cd0ae1202e37e85a089ef1854123406d8caa124202cc045009601240158017002a004c201840100b201b428d8dff0026005400b802b00da146c27b8e8c8ba70d642be44f78026005400b802b00da146c7a98013002a005c015806d0a3642bc2f9860f0ba6091c3ec87970f3e115c081807b00ea001c27b45d3823200ac00a8293051e41247db828906ba0dac7e7868710160b4a27bc13700d602ca036c06d1df90a2e2be83210ee21d6a036cd830bea17cc30785f11c2601b4145446b8b961754208c1930b510c862be86b30ae90a2e7808e9f1dc61a0c9968491091e1f443ec857f097a1dec42d879702ce3b7c218853509ee115c081800900e901b61f380811e023a7c3418231265a1f443fe806d0bd2191c324864b1d6a0c8475c811b05a61de41ae805505160aa475543219e023a7c99687d30efe1f5c44c87d121b2143477982310d0631dc63983e705960c8402a93050ef20c2c0aa82e906d60c2419b846b0d961b1492a43219e021044190846b88ae18fa190ceab059631dc63986cf0d961b1434c8ec30e7a0c84406831b05d63b341498aa488233c0438693010d4101b699687d121da08c4341808107ce221c3138edf085e12f424d847280b300ac00a8013195e01646c1806d1c250296314805504a901b62f9860f0be20f9c7808e9f0d0608c40368edf088a015c5c780a50f1e1f4403a80ad048d0296313877b110e059c23584bd091e3b8a036c683086214d412480a50fa23b8c42d806d092107e6341811b26264cb2052c49b014901b62bf84f080b317cc30785f1005600540098d6900b2365c6b7806d03534cec430406d8d06046427984f50a6a15fc21884911bbe379429b80811be6355c208849b171d016634181190c1e39fc036805910ce1f443ec87d710b61eb444c84f309ea233488086a50d4614d42bf81a1035e1c3436185790ba6427a02cc5f30c1e17c402c41678c4e111402b841680b31a0c08c83e7191e322c78b8f1d05a20b4c9bb88ab0d4a4bbc351875f0de21b0c362937310c21ebc880813f035a06a40d181af02ce1c6c46188c7101207ec0fc80590d9e0c7a9bbc683023220fc42f84f309ea14d42bf843109223ce49bacf3f1947189c2228ca29e3b1a0c08c88030ffa1eb442f88a5119a1a8c361937280db17c4307806d0d0604649bb88a51156216c3d684f3220204fc29a81ad26ea05b421884451e3a0bac79153778be2183c036868325de1a8c361937310c21ebc880845726eb2e3c0588ac4a6e71a0c08c84f30a6a15e47a5406d8d0604641f3823110ce1f443ec87d700da216c3d6889909e6233488086a30a6a02c43618431171e15e422290769cff1a0c08c8e2b10ce1f443ec87d710b61eb444c84f309ea233488086a50d4614d42bf81a10e1a16dc36185d30af239fa9aec6ff0e4d4c16314925c9ad335a474652238c4e111431f4d698232183c2f8802b07ce3d4c6ff92e1202235a49118fcea53743743be52239ea608c46ff886700da0bac14990489ad3046401580130d0e219c3e887d90fa61dec42d87970efe13cc29a84311a2a41fa052c457171d01b63ec87ad027e02940368ac4814b02945664caf8be200ac0098efd195e42bc85185f30c1e17c40158f511bf63a246b48683023200ac00a801309e613d429a857f0862124483e908700ae02046ab4d69a60a21826abc2310d0604641f387790022229443084f30d4614d43618578995f32bc21885351bf642bc0b781190d0613cc4308ccd8f5e04fa657d07d195e110c6fd4caf944605bc6fd4c7b8e921d043934c6d8d7e4a6a633c4670855318e01b80311ad1202e4058866989b43743e94c318b1a45da615c61b007e219a1b1c3631a09202e3fe87d086c74d7464682ed06c630ac405852f1899202e62682ed1862045c30d803f0d0a202c4334c57a3b231563c5882086c70d8c62a8c570a5e333262ac36318aa318c638852f1aa9318e6098629195e355c6368c7b0c3600fc1f08c1304661a1428b886718ce1f4444386450c964bec6314d578a5231ea657c52f1aad32b610f922298ab4ba462a852f196d0d8e30d803f06c632b49748cae90170efc1de87d90fae1eb444c814110161a921b1c363261b4c3466243638c36) (ReplayFast.packedGroup 6 0x540a444c18b6e2f521f3d23b22b1003e6a9800f02ab18446ad400f9aa6003c63c84c119224de46989397196a161425085df0bc605542458645271e342401c83e7105e12941fb43e787ce08d4443868705ea332a0aac155092a354c0078c79098232442c2864707ee34246ad8585095617b444988991a8e4de469886830a260bec2eb86a28c8f32442c288310efe17b6250863f04d6339c3678d5a8baf1b3c67344c1801e13046a944a18bc2178c3148627094113062c293970a1200dc61284c125f213da2c2c435271a10f468c458380aa23422b1c2c904d20aea284c28f196906a625f9198801f31e400781a889eb1144442446d85fa1c9a0d4cd2501020f949bc8d311aa606a417d82ef1922332c1188037274a046c3e8846d0ef113062f085e300ae0154250cd19232e329a236c269184a015465341a999ce354c3a287531ab61b8c3678d5b26f234c48ba8d3d0a1a2b6a007c00f18f24de46a9874d0e8a081410687531a6206a46798293192209ac6ad8ce70dc60f7c36782f506fe45d48be8d3d0a1a4e7a0d4d3791a62354c0aa809b0eae1d142ef838503ba356c34185cf0e1a19fc0d48c910c220be467382490d9e4bd20d5c45126b106a66a982170e8a08143a985e304d61b8c17e810f19ee333c367928282ab00b461241018c5218f202dcd350d9e3362007cd530bc2175c2f1800f18de31945fb8c7d07ca020425086110356317c01c8529271620bc41b883121b243b43cc87a10efe13042ad84f500b611d42f686470c9211b4630919718a62ffc02a845102021de48ac807704ae055436286cf0d9606a40bc446d98fa31bc62f85290c2200e49c5882f21da1284040855b00b612fc238405b89ea14a43088039271620cc44c882f0ef60f945fb85e10bae177c2c0858318d20fbc89e8c59046e1a1496686c50d96221c323846d111a21bc9ce85390a7a10e402d841689eb17842f186290c4e314c8cb8c60898331f46378c5f0a52354c3a2875318d61b843668bda835731f46a987450ea606ac63586e10d9a158a0d5c1ab18d2160404d8217040a177c27a8bff021e115c26044f58136085c10285df0bc6116c6308bff021e4e620d5c3e901020f942f085df227a31648b88501046e17f4088801d228a2ffc630802d097e015c3be883b02cd003e04d8217040a178c6a3800f26f234940d584f50d3e116c08785091a22305c25f8103137514266a3800f1a4a06ac27a869f0a12144c2c2469f8bc215d22c2c09b042e081422d8d1b021e30a425f8103136d14266a393a91a4913d69bc87450ea6177c37084f50b0a16042848bd68b0b34d42b1c51f17b513d62ef8d3f1a56144c9d741ab9a8e34949bc931f0355130608189a88357177c0d58d3f1a6a12d628493b28357354c3668d2b0a264ea20d3c1a70d9e1b3466e41a79a7e1b54675400f9a8e354c2b19379001e0f8430980390952069c0d58d1d1a52144434183fb105e12d44438231046e321417a8cba896b17842f186290c4e326c8cb8d0e835712a401c8d530c260f849bc85e10bae178c040869f17f634d425a852908a222ec0d5882f106e20c43bd90d921da1e643d0877f08ea11cc0808583098234448cb8c9d0c5201549828255257a18fc31e86ab0cc2054436585848983189c02b84c109e91a7e25480390a2235a420583fa896b4de460b41a79a8e158c0078d5326f217a425a8d1d1a6a02043238649182e4de408181a689eb106431f80770d8a1b2c99392b0834f12a429481ab0072184c1fd88370f42040422888310efe2fec2eb80b5034e4d4c9ad86c50d96014c89c41ab88a2184c02881aa896b351c2b184b5001d06ae07d935a820312a401c81ab020202d225ac4a90a22026c25a8bb283531ee439e400fa6f2156c6a985e119f6343467e86110d06144c34f86c30d9e334c2bd8711001e06a417d8c82801f16041f28d691092212c42e87cd001e13d2388c5e10bc618a43138c99232e33e20d4cbf91aa61b1436580370a261a0c0d486470bae1924446886f0b0213c427a815725751c3e9bf80b48d3f34349bc8cfd0a261a0c6a9861117f2156c2eb8783114a320c118869f0bd21a8c44888a68d3f144c2c086830c220f946b488491096226442e87cd0d3e13c427a86230c4a189c387871102ae222a452c611114a0bd465c48a58a261a0c9b5885b114a1a8a3c1cd0d26f233f428985811aa61d143a98435193e1b8c3c18cf9088a30423c1d37919fa02042f085e3232e10b464c804f04663044016878305de32e23c1c3e526d6046c3c145639a8e354c3a287530dc2158c67d8d0d19fe1b3428f8c9f0b024de467e4c9f8bbe2f5a2c2c5850b0644e22b1c7530e8a1b846a38d530c2600e49d8938b105e1dec8a993ad0d9a327c60c80550ac6040c9ad4c9f9aa6327c68f8ca31831327e2f085e3193e465c68951539aa634fc22680390c264ec49c58d29106e1e643a987450dc24eb49da937b0bfa4edc207846322a64d1c61453b78bc2178c6338d1aa76b177c69a93b38b022f529d8c5290a3a34fa9d6d3ad1a5234fc28e93790bbe34d49d7c58117ad4dee2f085df26f54eb62948bda99870bd466153ab8bbe16c45dc53a98b02177c5ea53a78bbe2b7a9d2c615274700dc123536b8b024daa9d0c35f229d4dfe9bf8074a73f2f6c2f0929ea73b17842f18bc4a3e747cc123519980ba)))) (q (q (ReplayFast.packedGroup 6 0x23c14341b98f8a06e2a0dc8170f9150665638ad509a62b3aa0bc119185d50561cb8a50a7a71d7c34c93d2a82704dc0de541186b24b1aa07c34b280d50360c985c50b4d4d369a686d8a8170dac1424af995ee135c57c54098042007407b540785aa442aa02c163066905660ac853ca8072b8c19e8aa086a30d44371540180ae4b7c9ffc6cb00e94ff63a1875106b61b8a9fdd31b1cfd4fe652b867515054fde276853ca7eb2e942b78bee967f0cfc19c8b3ea7e7089c64b53f186960c229f7c15d0a094fb61038334863b054418e53eb80ea1df63c8877ca7d30b2c18e53e78b4e16840cb9166a7cb1aa429f53e382a205e29f0d19708c14f7e313920ca7bb00fc1fd53db80ae4ad49b353d9a1e605929ebc4d916f14f563888fb4a7a716e438f4d37806234da9e8c41b0ced490e9218178a79f04a410c53cd89b22b529e5c6f711114f260ce81950a094f1e2828554a78b00c46b4844500ae446245ac17d116a1b629e1cc4d10cd4f060b18332a77f112c6fd53bd806200dc6b751f3807e47ca73fc62b1cfd4c9e9938ae2a77721ec41153b9a532141299fc037195e4cfa924c037195e02e20f7c1892492496a0dfc36b060906f60de81ed037d05fe3a587430e4d05ee0bf81ef02f54ede0f981b8a76b202418e48cd822e23325b4c52f0f1128865108b69067e2e4a9d9c36b07654ec61d280d4a75f3d446cb84511e654eb68078dbd08a23faa9d5c4b1080d4c7e044931ea7533ccc2528e2a89e71a14279539f8b861c929ced37f17dd4e660ce8382a7273cfc799849d1e9944ee89d807aa2034404132538d80aa49829c5c629014a1f763ee863c8db70f2c99a86daa6ff29042b68bd8a6f700bc8ce536b8f1e01d29acced7193e3bfa9a1c5050ab14d060099392a64f159c56e531f838e033298dc7e1107e447297cc089038e0352970cac9067e2aca96cc33b13b14b1e3a187510dc54afe0178d8ca57b0dc414452bb83be034a95ace7700e94a2e36790a6a513008406640bd8d561b6a05cc0bd000602e2942c2ef03c14986019807524af44ec442524d83220dfa1afc35f1f9948ee41a84f4856f0adc33b5205811603428ecd06f2112127c74651d387024a340cc80d4a39f00cc228919d80aa02948bec84900e945e611381e0a2e31a1408b82d2a2a7474c1fb514598ea029289ec1171885440600d8286981b0adc14246098c263032172c60905c9343e35b8d0ea17b184493049a98a2a26a2226c613089941ce3b0871ea09708849444d198a46346264cc44b19312f962af8be48f13186c3c44c3b8a2a30ea6f4c3bb263537662d8919c9a3b186c68e4cb982be32e26e5c393237d35a601884f69a9716ec9d54c63807e318a347c6b70d1d34c61c892b49a5317149454d1f843e476245dc5c5239d0f861f088ba84ef08d413b405b8262016a68ec03f07ed13d630984f49a37011425691b09a33185c22783f89a2316342484d0f8c16182486a80290846155a686c47d01de132a67fc6bf24ad0c76355831c99f333e45d04cfd99c24b1a67dc1930b4933e64e084db178d33de3a8874b0d264622676cced08ae10f46ec4ceda0e610fc6f44ce78e02339a675c065085910de8258ddb086e373a673c19309f217142d24ce199c2136c2728bc899c326ec26c89c299ab19342494ccf8b8a1412665c62d085d330e0308218997b42f44d984db175932ee65d89c309be26ca65dc4e509c22eea65cc25f066532d65bc84db16d9329e59584db1639130e07186630985328611380e70431327e294852f1ded326e64d8c9f193210f46e94c9f993e326e2258c9a993f32646e54c9d822e30ba64dc457087e413264cc449086e377264bc5e301d60862642c22302f12f96521856117c9320e32a80970b92171c2484c7d8cda1832637c0950b2a1242634c08b0511319e3a1874b0e4931962ef924c98c31bfc16a83a706fe081c1964c5f84520f7a62cc21f2409314e19d9284989f18748bc4c438d0a0b4261ec16f146930ee08c8cec9867046408b8cbc985f00ec96c4c2d83b245ea614c03110cd305e2fd8284982320fc3ec4bff805e4d025fdc61d0096191a448d0fd11212fe630a92e100124d125fbd20b10cd2f7e0ec924097af00ec4334b418a361a8a4dbc34d0aed26a60d88713220122963c887a8912300ec09f488b8eae1d1433f444d807e11349a1485d8e8a17843a986e30aed212e2f085e319aa465c64b4849a1b21e3a3dcc03f26851e0e02a863f0fba0952388c08b050d1b2e3cc88408a6f00c402a92be82ab011486f405b80b614dc0ed85df0b9a354c02d853702aa09ac9bc87450ea6125425886cb08921b8c3888ce71a62356c367851707ce0fca388cd530bc2178c310862722ea319c68c46cb8962342229bc00f185a09ac6a982130e8a1d4c61b8267066630bc3718c4f0a6e1b3c61e8c4f26f2310402386cb16620c3417a8c328d97145c2868c3b18861874323c45b21bd14de61b8d5326f231043a287530dc6313c36786cb0a6e191a365d379188217845e9850d0c8f45d4621405b8e9a1d143928c7900b6356c6a3871305fa33ca02dcc791aa61d143a9826b0dc6016c6a58ce10d9e099c67082130ea60ccc6508b41061a330a02dc7450ea609ac3718d5326f2339c323805b17e5191e6a98d5b0d9e144c5ef45ed82f246ac1e545d79a4a160469845858042) (q (ReplayFast.packedGroup 6 0x3b9c28b8ed4a93f015ca4f55238c364e324b6c615267d24b6496896ca8ff1d2c3a886928ad351fc5128a350ad2290aa90c769079d47ce30d91f293f30cec19f89f8aa3f1aac18d551d8a5e4d6aa8dcb3906722902a8cc121029142ee85f90bb1721545e11d823904d93e962258fa4a7af2e149eb8b6ca2d70e9c16e916aaa2b2e145b984df16d9544e5f28b7d28ea28522b7cb87143215bc5b6551197762a2c5708a4116022d8c058833f04e238f2a87c89f0cf95416a828a67070e2942a86c16f1d75542e5818ae317de2a345b287690cfa09c493882a3052e02bca84c6292419228e3b4867d114646f2a83c2711f2954161c98389155d51863b494609a671d9c36186ab18a634ca9e8c46108ce4f442bb455fa53e157c51a550393e627a451e927d141154065338a8914a249f452b54ff8182031c86953878696513c9c353858696513c0b193c1285a4e1299fc28f267d4ed657a8271169d14e63a5875118fa132c349840f09d614e28b5d18b276a45aaa7ece8108ae35aaa69c7590eae1d4486a83ef04321554316812b0cee534c014492d925a25228c8c76723220cfc9db54fb83fe50ee107810e925b1d9c4b4943b125953e61a59484952353a454883371676521453491bd17dd49be5f7926f17792a461e383cf0ed22a42a7bc33103fe043aa7acb4f174249f457a51918f8628248c889d0889b148c2264ae790521f0c41288b129de2b9ca7680b129ea2d541388af6a9eb208c3f4882511621d9c5738393053202c45c88b2128762eeaa79d4b308cd14e63548538a9e329445338a5704e20a62a77c76729da31645868b4f28762d8aa76c76714b629e4a1d8a8a95cf1d9c5508ac728762b82548ca9107262b9a80ad4ed0946126480a54eda056125c80d54eb87d60fa422f54e98446087c4e854e7a9ce0e2c1cb8a66a9cf2d9c1c48a8ea9cb1bc40c381b88b131bbc0c485b70b1129763a5819529860e0a0dcc1b90e35275652e833913a92cee6298b3aa9c716dc92d54e197de2f2c26c8ba6a9af156ca6b54df951a31645b253d18c5a4f4251dca3b086d53760a88c54a9b7017412b51c38b7a470aa6ccf830c19531e3b394c6a9af4d5c94e54d589ae2f22a41c223043625fa18fc14b063d2d1e3778b46a33f052417f50758eb21d5c83a919f04c926960e9822c933f04b4282499b85aa520c1bf497d8d560cec36d497592fa25d419f833d133525f64d2897d0672267aa69c0f321aa53462148068a63b4c7403b4cb5996a268aa3fd47f0ade15b45cd54cf8ace2bfaa66c41f00d1532e0ff8332a9930b6434949cb939a0cec4e554c78ebe2e22a62ca2509b228ca942c191250a0dfaa61c7590eae04949e754c18afa4012a5fc6010c0e19da1e5c76707950fb61f583eca97b29c45a4839117110c660a88318a9772fbc52094b98ace2f8aa5bc54108c152d63168432a967106c2bb45ff893e3b621f6c3ed0bfe52c607584caa95f1d9c5c254ad89aa2a0a36dc7670db545560738068967f015c46849ff93fe0cec50d4b17967e2c5a83ac0632915376e83a8457087a376a83acdf1087e41d280cccb925512f4e81c901908a2370a51dca3b0aca15bc2b58bd29477455451b855d147552ae2d88b82a95333fc94e54a78c5a10aaa4dc5f12935529600f801b0026097c8698068a947289419f8ba6a85332e41725357a6ae50a2a50ca19043629c2a4fc61324c152765c28b7909aa2dcaa4dc5f30ced4aae2df85b71771181691081b487df1d643ab875100d215641f792aa8bff17fc302548b8eb21d2c3ab874329155266326848ea92f02240438218a92b0114066510f8eb21d5ca32941d221d524e009801501ed5246030842ea91f193c143548d81260862a45d16f04c952261788382a90f070406a548585aa4bbca41c20706615206009801b01a951fe5ed856b174d51f63678df0a8f70104a3cc0d500420522a3bc149024616a2a3ac56d16f5517e19e945ea8e71b3c85054718ada1d9ca37c33f28c551b63b3833f28c151ae19f856d28ad51a600d842ea8cf1bbc5b054658c9e0a12a31c393026e16ec9db5461872604dc2d893b6a8bf1d7c10d856d026e1a649a65453a8a60b4a9f4c15127d1517602190f8a8b70e9416e924ca66b13e434948a1843e0e5c4509335288551662fe86030ced4ede10d93b70795515e09b8223072e16f445093b7904a20a43d987c3276d4d360a886ab269951561378382a76b066414347c7a76a1f1aa13cae3284e2b5a302c6050ced514e03a8797100551460c883a505aa0dfaa27c23b047e0cbaa26c64f0e214ede9db8178a7231d2c3a193909bb3176c6ec86ef10f6232aa25c7590eae07140a392b70431491e6988391030e491aa24c8290f864642a23c031223235a263ec67118f9511616e837ea8871d7c34c86d8954b0ce455254418eb21d5c87981488bdb0ce42f6543f833a0ecaa1ed43d159227ac2b58adaa87b50f42b7856d158950f64ef856913c950de1a58259286d50ee31c942aa87301040a4543785b20cba2a9c5550aa60584217543595660ce454d535787de0fac2a94aa3a6ae2a8aa19c23f07de1a44306543180a201d2490c91d12421832a17c1c901a950b616c8330a8570cec05e5429a1aa155aa13c56d13d150960c98504a84702c462c47198d321c62a10c0f70431507e2e185a6a7df155c9f78552a83b) (ReplayFast.packedGroup 6 0x39c075948f297e4adc08884fb024604b466a84152032522c4fd859a882b09a413590b7082913ce88d82bf058e068c07c8751021e089c68084f312da132c25c878128b2170c4cf850529ee4bbc088801d28ca522c4fdc9fb1bca36a46c18d6f1b3a377c1f28081046a00d402e8977223927ee4fd9401005a00bc70949fb9f523fcc76f90711cde3dec11a807f005e0f9402a877d00e525b63a58743081a1c923c0c2c7057e1d4426584b928b2170c282899f003a53dca45859ba01e3e2477e8dfb210e41f47e6816d061a12fc4fd44f3892a09a41358c67216e170c25584cb28b21414010948f082b105427994011b2e36a44b68d6e89e73ea479c896d1cdd10567c48dfb20fa017420a4419a7a2193425b43ef857e0b1c0d1857d07da15dc16180f901920304085810d018e4ce43ac87570aee52fc86a821928b25104a26809b0a6a15f421a84950e961d4427983ef0ab21184134862f04ce4ee427d859b0962406433b857f23ca0ba40148645009e1e0220ac0750f1e1e443bd87d3083210542f28867097e3cf23c0ca01142a37946cb8da91b62360c1f2808508ea08c408b803b0f01285650a9401006200bc74f4a159fe63b7c79c86152689280677e8dfb210e41f47da8fcd1ea2403c01d83e5010a2ffc11a8609822e1df2279c7590eae15dca5f90d504320604a2085350afa10d424a87510c5a108c22d854101ae00a4259811114ba530c63285ab02fe0e149e58ab12032522c50a84f31baa41bc76c8fc51eee3fac0b6830d0d9e2802279c4f31bfe3c048088609213513ce2798db11bd6360c6de86850a2e00f4367911e89e7184c27a9261105e015442d8f611d5a13cc7c04a159dfa37ec857900f231e05b450a4ab184d209ac558933d1bfe41bc30993f8a67b184499e8dd51e663b647e290590a3607e299ed3f91b2e00fc99e8d1ca7f300cc27a9261106e01543ed82491e112ac677e8dfb215e41ac7a88f890a5e186c55853cba5b2314c41488210f8620540dd95008c131464304537f9b924114795901f00664cf427a50dba1b629c299cc1a302160afc163866d0836132c25693d098b331645368ab3071a2d0a96cd4e9294142ee19f8a2a97932a8c4ee41a3a822068a269d0bb174a2eec2698bc8a323205493e50db96920e3455e4c5998b20e4c1c48aa898b329341c38a6297a7061c65645398472093401441a3858e0afc1f682c7057e14e41048201041e03ac08594bf03460ec486481e1028a512a21bd4ad1515068e29c80e701d6068c21b4b6195464b644f54a699cae126c7fc456f874e0e0221bc2bf058e526c1618ccb086e15bc5b689d58afa376a21bc57d0ad2101421b8bd293970cf49a646599396275229cc5390347068c0bf458ba9fa2ef20dbc16d13a1068e1d883a7070a0afc161874b0e861c942d581a329422d245388b7315e62af450c8b7b030e02c413881b721b60a620d1c7430e961c942d582bf28ca0b1c161875118a620a441387c3113e068ca13858b151a2ef405894de8b174dfca7e87670cb2316433e942309aa1b349fc82711f6d068e16182bf058e10d42d581a30ea2314c41187e910521f0c534941916c2464452889e90b162b5a8c8c5ab09aa3164a118a832a2251943a894f127f2026c24d827129f63ebc7d5857708b64ce262cca6716be51c45044b61950228ac5d9858b826e46420d1c75118a6209c44f88230fd220a43e1882129d219640d188150fe20ed4a80952716c21da462c950b0cfa2b7c55786c70bb24f2a0d1c75118a6208440a8829103e1f0ca748a692a0246445b081a318b22b3c56f8aaf09361bdc2c54c59816254a25b0cc59037606245b0552997722d5493e8af6aa4f2fa45b18ae124fa2c0240cc8190fee4e02a88c66d27a151d65c39475143153f6515856d176553b672f8fa3051e3caaa37c38907262aaa548c74b0e4d29a632c8751152229a44108823104e1fc43f4889f2a1550663b38bbb17b22904570946f151549be1c68b44a17f1d643ab8c97a53214024e5c33f13952b9e00c802301a914e62b48c97057e14e45734bd3aa522e9a573c17f074e0ec4a328a7917222b1c9da80b11c8514e63a587430e4a325c16382bf058614e4087822717a62b9ca8a4bd3a93615f420294fd1bb62f4c31694190cee0a443278fae95cf1d441c283a718a620843f890bf16022d8c5e48ae1125b09c49c04539992e0b1c161892d0a725452496c227021d14e616182bf058e325c2be85ab0ea214e4203817f002a0e141d3948f18a649bc573834b200a544419f84df145514e664b85cd05860b1c2be85ab0e9610dc26294fb223616a4338866d0e961d0c3a88727294e0e141d393872866314c412882910d622c4496860d09f249bc26294ed0a7246445e881371471529e127861ea7231d443168553294d325e16382bf0586325ca4d90fb01361d2c3a1875127221c9c3929481070a0e9c2d58ccb1936527462988290f8653be53c8c59169d325e08682c705861d2c3a193910e4e1c941c283a72a4e54542b4857d0ce21d643a88c53104a20a445887c30b56520404d94ef29be325c21884cb1a3610dca94cb9b14f22e4456394711449325e87f81630b22325aa93c7430e961c949c885cc98a753a4548876707992cee6298b3b067e27f2a77d4ef29bd4ee63ac875727714b8697089de939f088c10f89ceaa4b))) (q (ReplayFast.packedGroup 6 0x1b2a85c0672a15549e1d8872caa331acc37155118032008c06850b9a1720992a85c635085d541634686890eb53cb62898f2c9e87145c7a15503a1d64d9aa80c21d073202a40dd47158dde16bc38a54fd844a53e61ca83cca30f05140a3919299bb038c8c34cdb99ba336c10c47b1826e15840bc87b10a791ef63de8823078d53de35886af0c1953c63b5900786421b8a7fdc77306ae537a7f2cffb200e145c7f254eb883643d410784cea7cb054c2b393e4a9d3106c23254e7859252fe07a8675297d537e1d58c5ea35746aca90407b8ed61c9203cc41b2501000603d800100f153761d2928ca7df051c06581e88aa717c42fa855327de141400e842ea9af18c43ad54d38c3a437aa61c23b057552fe266915b057552f611283cca1fb00ec43390fd027152be832851520ad3a86750906ca95b1bc40f641ef843a0e6405481eea4f3012420341f18ca2122a0f6c38704e21da433081ed054a07c40fa927883db1fcc3f8881710420da40f691bc828719fc164413d8286001409e5311a622090aa50d4e72979527e5c485b71705526e5f48bf10b6e2a2aa41cba916da0e5c53c4073805e01ca15bc64f056d297630d8a5c9a17076c685546f8442520aa2dc765295d50b635c942ca86f1ae4a1b431d867a0c72606c64f181934660198d18a7831c0ca2d52f38d7e4f02347c15d0d1d34a63828d28a4cb0ea493250f187d643c211bc23725e5217e08c885ea64f4c9c4f4544b9fd6129472b53cba7962a32279c03709e54a7e0ed947a97cb2f945ed929f146946c625791b0a0a319342454a4f956a51bc5274f179ea23c5c7444e759cea126c25290509ceb39a424b8e74a2ff45fc5464cff883633faa20c8cf20a614942858eeca83305f48d583c6a7f316d45ea53658c3600fc9b24e638a36398a750d0990a323bfa74bc4870b9927d674b89f51d413a5e28b852f1d2d4f4600680b4a7970e245b253b994b60e245864b3582a2054c59a42b78c5e0ada9c8c2931c854cf630a844500ae446299cc137276d4ca67908e57051e3e6a977c02d22f94a9e7d78e83051e3d2a90fc4d51795436ea8290daa12b02149944f9d8a1e148484a4ee78a4e147c2868ee69e4f396c793828f1f39447e294911e9f4b0eb48b44ebf80aa45f26f6d36d0c3600fc90f4dcd81c653726d3cebd1d8a145c75f4d8589621c92629c3092a320c025e9c615215d2e7e24b8de494bb184c7a84a3b8c2a186c8354a0b941614bc28c900094173fb428d8fe293f727ec6bd8d7d0a2e36124fdc9fb0a5e14646f649fb9bae146c6e649f58a323d1a352c6850d4922ce34186a48c133cb4749851b1e6915be5cf8561144910661c48bd2882b25244a784df12d10fbe336912729610fb61f68da30892369a1f6c4571f49068e0d18dc7089236fa0d1c4570896407206bc74b0e861c9416382bf07da068c1f78751116653ac88d80d707fe0ff42558415047609a431784651476019ca4592a901ca026220ac1a307de0fb415f82c71166035c25583fd223653eca7585c30b920b0c20c80f90ea227ec304823904d6105423283330c5a28eca13874b0ade29746298dfb1b7a36a46c186d502e2282c13889f498a751d421a802d1f9601ec3c78c531f6a3d747cd8fab1d6a08cc02a86d50cb20f940408779026a28da629d475284e1d441488c5310422054a814fcb82e64a9a52ece571ade3a247cc86d5148518264fd81a307de0fb415f82c71166035c25583fd092a03e4a758435083209b4232862d284e29745c586091aae3f2c7a8916b8c223d4a7e5c6151e2f0a3c7da4d579c5618547444b8b9ade355c6cb460997163c5c99f82910c120be47954f179e262ac47ae4609805a08d403f933f05223c2479f8e9f1e5601541f282eb00ea182478b4b8b9c5638e4558c055223127ee0d183ef07da0afc16388b301ae12ac2e180f913f609ac20a8e831f0a37cc80290811de600b4119805507ca0204039878f0ef2045c08c8fcb0f02423252ec23d1477193c142916b0c19035e22f80d7096d22ce1f784190ad228ec0d182bf07da0fbc24a80f90b36099c3a890a31d063d2c6f9802d0c2a4464279804f1f5e522c32794f9116528ee0d182c7057e0fb41f784191476093c12690df0ad2125407c84b701ae2e2a51dc3ef083215a44fdc3ef01f2166c8518f851e9637cc02a86152231166e85184571be5035e316859b01ad10663a1875106b21b921f6c1a3018e03041f7849501f21d4415f82c702160fb452e91e513f608ec80c948b00ce11949ab94d7083228ec55851e58e861d4437249fb81f2068c1f780c1018e0afc163810b021a0fb452e89faa23300c488c8866a277131406b4f3d9da605b47f24ccb910a00cc89d4c65851a40ea500ca0120c241bc2869058940328042858523213528068538517211927ee24a826d049e319c2e184b108ce15a44fd945914022e2e6ed8ab1a0c241dc851949f1be527ee11c89fb05e205fa52ec49506b209a41358c67096228562338569133d28066659391003a14124fdc66d29a631f485f947e933f41848518df30c26112c9fc496d80ae01547bd43efa8220fba3c0c691133d166e26284b689e701fc1478b8a88db00ec6bd4419895a437c265949a882b1d2c3a1846c87df068c2be83ef29f60afc16383ed0aee14d421a849501f21d4420c83ff07fa116c2ac84f301ca) (q (ReplayFast.packedGroup 6 0x21a20cdc19b10e92326464871699671cfc912488199762202652cb9b17b213944de4c8f951613944c14c77944a312652084e512f5308e2a08576908b15f42bb841b1089303e885878121fd21ce26488730fc5211642284ce976b106c2304bb18b82183424285a691430cec4504b97833a20342818b96975f06745cbc70906fd2326464882b079922ce359857321e922065c889ab09c62e9243fc4610af921e6a8d8b8490ef1d0c3a094ea90eb065c01448738412131c2d44871883a19c4267485386aa0f7a428c4c909961d44422c20f0ab120ee26484cb0e9648fa406c19d23d91c061c894e48b831c04382860c89e319a43f144778c32144c38988b2882703ac267440b8092437a1f9c019004e0522001c0031aa107e62a0858d1a22180c27f40039ab21844205849503f2341c22488731a760fcc294852f0a2e351463b8d2f08ee150468b84130ef6000c4178d2307ee00e46814477824614042c68d0b096d0fce3088d07089212544398d3b0bb60fcc417877b10b611dc2788d172a7634ba2b8c0430199000e2ee85d9000511de21e841288df012468041f983f231242e085711a76102c24a8d590bba176c6118457020613a4428877b10b64b7c2788d171a5e116c5cb41f98ae234ec0fc85db008a11bc422883b21be308c22d92df1a2d11be20584b1095a12546918477196617742ec846f0c8a17742ec8c690e22471c2668bc68b8315c469d840b092a07e42ee85d90bb6308c22b85c11892011425690df1a46116c68b8413107a211c23784770c8a32cc4168ca50e220a749fd45c183f215c469d8c2308ae102c24a8d590bba040c27488510ef643b4209952f1a2e348c22d84ab21be3514024852d18ed15c620584951ab2177422985710a3e351425884ab1892348ca97884510a6552a2b8c40b08a612546ac85dd0bb22034438887521da215443f84e901f255246248045095a12c46918d4508ee170465981a121f1102e20581f91ab215c46a288770a5a20e40248c7690ef07e441c8bb3008a129c62445718816303c0fc8d590bb6469c63b88771a761b34293857110f21f6c41c8c4f005609246474877989e10148818c8f10ee5524624440b981e356430885d90bb6341c44084a5007221cc205918507ee34ec6918d2f105e2ebc3bd8d450826163468b8541176922066078d071ab21844a9c8c491a5e4bec6918497175e35145d9852f11012ebe30888730bb216ac29483f3175e54f427c8bb0a5f734bc62486111a0616ac251852910e60fcca9e8baf0c0613e48934d0388d234bc6a28d030b1a180c8bb92fb18ed102e01c952f08160fda23bc5dd0bb202143258476983f17742ec85db17c2106c5e34c0f83f210d42248457080a303a0fcc1f91aa2115c61141f9983e35640fc8d50aa7f077c68d4cc98fb64cb242cc6690f431dc433f45f78ee21acc37041f98c3a323c2fb85f50c1e332469d81f918464cb4a9f8d4503421f443d0877b10b2104c22d8d169993551443c87db1852308a0fcc61d191e33240fc8c7723ee12c46a2852d1735332630e8c8f07fa550443b41f9808a47dc2588d451846176c68081491a5e048428981f91991551e00e8148aa7f0114258840708b6308c68b953f26595516406851f0a1a149c6a28d2f1103342c63b48778bb6116c6118d170062500242cc49523ed20362ed880c8bef18742fa954d191e17dc42c84952a9d216642c95451721216662481a11a8a551c3d0c5d90fa21f643bd88810826170468b852d0a3e144c63b8d3b25a634ba2fbcc490c3a323c2fb8d17082621043ed95468bef312430e8c8f006e55340d085db08b6308c69d81030d9a1e84253849b1a8a348caa387d90f2e21dc000857102de143463b8d2f024617da3d0c1030bba13a442c87990f4206ac00380b4aa9f3124253849b1a8a348caa88406aa9b18746478c492a8e553424a84a71a8a126c691954f2aa317cc00a80591a2234baaa7c4070fa21dec2098d170fb221dc2ed845b1a761b342b8850d0a4e34bc6808c76aa9b1774aa387d910ae552e27495498206308aaa3c037049155162ec85c51741550e01b8866aa8303e40694c1f983e341aa9fcc11082554de04680d0983f356460f85f50c1e3544a9b8d45094614a443983f3105e54f442d84f0aa7b20bc3bd84131a8a34bc68b84a30a5234ec2a084ff0bba176c5d784b308f22f025d7c5db175d54de6a88d59183e17d43079537094a00e4439918507ee20bc3bd90ed082654bc6978d171a4634ec2c6854109fd54de6ac8c1f0c1e54dca9cd1850066308a001c83d0ef6211c417847100060fdaa9bcd59183e35442d585f32a6e125c68155378b56183c2ed9539082621cca9b852f1a5e34ec68b953b8a822f42439c5db0a461b341f988730ae154e62f9860f0bba176441e877b108e20bc1fb800308e2340aa9bc5f51a5e31dc69d92d31a2d54be2ee85d92a5d4bee29785d917a9461628b83f9230a13c2681cd451892348c97d8d2e89e317642ed868309e1307e681844b0892307a681cd0308ae303aa9ac01d22cd54ce08181aaaa63021c04687e2882717742ed8412972f15045cb552f810211c2a6cc3e907fa5362a96c04103b646c23e3c68705a106ae0168074822b18a402a882f0356436492e4113822a044c08b87c6a61f4c3c5c8552ba8ca4cac3f1552987821ad43ad406d812e) (ReplayFast.packedGroup 6 0x16dc14f88e7019a572405491e31c620c4c723429fabe608fc11e837b032224141e595cb128216dc2ec93ed12560df4376897104763dbc4b8823d1f4657cc494897107960eec11f829f058e25143b0871b1f820c5445e519f92e224747cac239047a53b24b8c3cb123a57cc11f823d072a0e64aa6930312090f2e48e95f3047e08f44a383cb070e0e4c49d9303121d0f2eaf9894704723e5419b834b06b224bc480897104460f2c41292af0ada257a7cac23f047a24a448e8f9504e224ec1bd8191004e08e400c919e9f2b57cc4a3823f047608f47ac8f911f2a0c3449795f512e20cfc480431790421fc441483bb01b60894457831703f557de3b194bd1a3e237a18ac315111157d611f823b06a61ffa423c84721294fb611f823b047a0df41bd874927d957ce1aa8239047e0c02af8c32f065a1d04af7c1ff07bd485e1149216abdb50142bb55e786960cb2494c929058225a415f95e6a9fb1d8ca7e55eb926a572c4b055e98eda19faaf3c8f112524a6caf2c4dd12ad578e4b0890d0b622572af0c2252a4155364898947071e24c248bc95b1212245c49f895f01525532aefc0a907325532aeec20f0575576e1c594bca53703d433a929a90d321a445f55d98ec21c5aae5c19d2b95575e11f823d074e462a38fc66f05751c7638f87310e3957561a494dea35309c433091a90cf956863a48741073e56841bf52af82a21ecc4048179063a04c495747df80aa00c4aea87d110ce179c2f282cf0fbe4972aead0d90ffa095c2f582ceaba7186c2258ab0aba315048ea55cf86fe0dec3298710a3cf02348f35441975229e42db8ba0a0a714ac28c8ffc9deb1ac431b48cfa0a6233ca208ef4a3fb1d8c8fe83c8ab9b16c42de8becab9708fc11e87090705572610f821d11cd571e2d485a30dfa175280ec877222110e621c8dbf088a407221cc43b0872371aae2d11b03c146ae11191ab1909570e30b83f882b31ab40ac494b8ee21b8a1f4c3e9129540063b586e2929740044a555c18ee61dc41644c57876a062462b55bf8d6a0cca8f1c0db23c65402adec3a118bd56ee35a86e2a4af00cc92b517389da14f40f99172ab731aac19d86d8a107125c8415555831216d41c99554ab6f407c24b902cab6b08844e5477d8efa01daad9c2232a4148f63b3833f26710fae91e857682b313b40ac43e987d20fac23050eba1d6488aad8c77529bd40061f483eb19353b561cb954c8a173b54291850b200156be93a8d30ab5b02a465655ab841a1d6a3ffc6b5065d1f1e18687c70ffe4374a6d530383220dea884c231006e020488448ada60622b2aa7c2d5065e0cb43a4954eab53125c9b255a7822a13d291fc6b5247d495e92b8076a9b718aca6d4ef59dea146484755a58dc61d2439354418ab65102ad1c38f239156860fe83deab3f08a41d7916889df0b54180415782ae13bc29e559d840e07fc0f25091a122146477b559ba08256667a6828d1f61565e33484c88e5f03d4397559585aa47b2ac9c2c1050d06360c6814503c94d3634c856d269917de2b985f6ab2308a41d581e4837f06fc184558f8b7a2a02690c017002a072c0cf45998eb61664ab0449f893e3482ac6c0950925399625184a71cc95086a4b9420930f0e4c4c3558b8e7e1a4aac4cf33092e3cfaac3c12d21fd297629287b8891303bc2444a3b94762974799528ba516428aac2c7410aa94d763b7935c9dab3f8c2868fec8a3f3b6c28f8ed4ab07560c77985231e01560e292852f214d560614382832aff194c1bf557d8efe0402abdc4a500720fdaabcd4c31d1155de04080b6aaeb135c5bc5573807a0fdaab7c0eb01ca123a0aec3eb08420574ab74af995f22662ab8c68505a555be2aa84fd0c19454e309862922a5217e287885e891312243f147b98c361ee2ab6c669296901662038059080955ae2e484ba9a2f1a1468b51a1a34204f2a02c6bf28090f9e22883e709e955a62c68780aacf106c20955658c6a09a488582648b2719442c98490aac7025c32a8286aac3541428246cb8d964d1aaafc595038a173299bd3370fb155762c68504aab70e248df552b850603bca95521986724862181c26b060555663018504a423178490855578d160ba2aaac0b119590d960c38364a5cf1a0c08c92e6aaa703ac8e0841b29f6117c25694b0948f2c5c5235551948228ac26a8a32aa9f081c1bf554d8ec606242db8caca4ef0e248df818724ed552e3f487f2aa9320343848503070551163819444aa8b106ca58554180aa4d6e309845126b554f62e49526a91b0a0c047948caa770d2497955398b1e13fa6d3ca0b1b4d534ea698e8caa5f1e04636417b82f648de1119236a9d7129c73447c782361f1aa72c6150489534e252906ea987129483553fb9d121b3c74653d9a7b2086291ec7490ab12d5e715828d1c852b4e252803907ee48f405a4aab96ae2b4c1c58aaa96af0e541c38b5697931e041804b6196c22f229e7c6130c2e42ba99fc49b210d4bee741849b21014a6e11e94c2a47f1dc41a986e8a44b0f040ad93cf23db1ad4198518585ae0cb26acd21b03c135467d38f33051e39a26a2c04b0c3a102269dd29b04a92d861e28b609a5f12942518e869a47088c112897a9a2f18a4186863f111e43643fe825700120b42683c23500fe1de2681c04b29a521ee081933e8dd7186437548758e2e1cdc33e486990f6))))) (q (q (q (ReplayFast.packedGroup 6 0x87c49483bb047e08eca02832d11d6052c2ed81fa862f0a7c18b83ad125208dc14e923305910c5e18a829f062e089410e89470756243a18bc315053e0c5c49d95cb074a0e7c4b2890f0312249c0548947053e0e1437988290f8617ba379c29f070a08e411d83c7066e09b22f7c1bb0b62245a18bc315124e08dc2f781870316243c4b2829f0756251c49480db0e66026c056895308f20c5a2f7c92901b61a1c0018929077608fc11d81fb029617bcaf3892e8d0f24a4138829f070a1fe440d8601854a1cdc8fd45ef82a2240218ac31511e10c5e2e284b8862b0a7c18b83ab058a1a1c14f8315073e17bc3b089688bdf24744b4829f070a24a433091c912690c560118019019a08dc2d5831508f212e218bc6870e1a08dc14f85ef0c020c5c1d995cb06290c5e14f83a50b560a7c1c28929123a250c49a8317044a1d8c1e6924b104246444b046018bde1a1c11b86f30c0217149259111046d18064a18961044a1d8c14f8385079a208440a89290c1617e43038601074a24d493e89208de708dc486829f0e1a0ecc3798943053e0e1411f823d0ec656b40c083830e7e4442379c60b0bf2181c30089208d0f54444a786f3053e0e14494823d123a1a1c4a18e43044a4a4413895ea8de70b142718929053a0a7c491951105920e7c49b4687923a02b44a746638dfa4e7a13ac3d1059108de481829f046e575c1d8895711e20a7c1c28929123a24d413893810ff21f0c13a86f3120a087433191c3036909d64788225053e0e14494881904e21cc49c087f3102e47ec0c3890c846f240c14f8237074a25bc13a8956862f24a413880db24d6433a13ac8f11286247449a82250ec6206211bc903053e0e1411b8905121e1d8cafb8823076622a448495cb121616bc92d4237920623c414f89290c1608fc0138239004608ec11e80190fbe236c1d980cd062e24044af814906ba572c05481370a0a38147068e031c0e3804708827502361a1c3148615046d1f7e4788903120e0a7c1c2891106ba572c47f87f9105257dc0118019019a23c410e89031252036c00183bb047e009c11c8913128202a42db818919ba54048f188fd238605243e081511c0e38043d187df118123fe10e829f070a1f0c47f8913128202a42db91b291ff0a7c1c2823904760c5c0548ed504da23fc1ac891728d6258a488c3b3053d241e478829f0766572c48a890712b224f4aef8954920750a4162896890330a7c1c2892904e249b41e6466381522472321c15102a6190a2ecc2711032480a18bc29f0766572c49480db077617e4303891b1206249c48a89130bb21bbc0c4821d1a3e198c3b18c571042052c44486a7062e4c3c4884937925208f44a88937015a09c47215429abca23c28b2c5c503264592a0fcad713d2158456e4cc380ca330a0f7c5b703dd45961139164a83303cc0145401818a45e2456c619115a42f29fcc4ad225744ac2f990b0a7db1bf439353918112521a988c23126214c6e060810e8c874c6ca6d46418c8617943205351805e4d425d8c62d29ad21a68778e7e82b321a40ac43e987d22ec22e0c3e90b81066e1f4819a9ab30fa46ac521d87d2487290dc3e924354e1e1f494f6a30f0fa48c351ef87d247ba9c2c3e929fd4c3e1f49386a56f0fa49c2453987d214e2954c3e9294940661f4901898fb0fa463e4cf787d233da942c3e9256d497e1f492a8a24b0fa4892515787d2455a8c4c3e9231143861f490e0a28f0fa48a3513187d244c2896c3e92259434e1f490d2a1ab0fa486a402987d200a2306c3e90c19470e47e8905026e24fa8cfc4492af5464e7ae828f1c71462e111941886fb0df425b51858d6615cc92a510f841656aa86ec57708c9433e3b195daa0eb019cab24cbd997a4c3a498c2ad126124ae305892a85cb182c1724fa3869a56527d0c68d2a713e7637e941e9f2b18545eb4f9182b64612244c66d09113d661f4829d1252464a6d0c03f219d0fbe1f784128cb30f1432c49718436470a4a2c3a5250924c6327910e92571ae4a144925888a5002172c6b905c924662dd93f891f7149c7ce462f8c5e41d247cc0f3299923663b3942a86fb12ec2e28492853f247414f823d12520df447c43cb8316497a14fc23f047a0a7c8c5891d07960e1c49a43cb92860b0c1e547cd81d61f8a1e5c8f9126224ac1c383cb0bb2062c112892901b60eec11f823b0f9a23ec4928767067e0f3c41481fb02a2054c488940512310f2e47c892b070e236414f876d079644a448d492b9256250a498c92b11f2239c1c388e092570b1446c48f9847e08f414f918b1269236614f83cb24e617ba3e6c23f04720d6418046f39262061c48243cb923a0f2c11f823d053e462c494827112690f2e1e5891c8bdf24a414e82c8879708fc11e829f231624d41e582c3121a0e341e58929058e250c46c89691b9619840f688210dea1bcc3f882a501c2037c11e82391e1a08fc7c8823b1eb208bc7d08da10c52185401887cd0bde1e1c86e82cd24b90f2e0118019019a3e5411c823d27223c4a14fc29f126a25c448e8929047a0df61388fa2853f08fc11e837b0322572c1e5829f062b0c54486429f847e08f41bd8191233e026c14f83cb0ec606041be86ed12e232b4900822311f10c562db8960853f08fc11e837b030206449f695cb12e20f2c48e95f312520eec011823b0032250449589050bb2) (q (ReplayFast.packedGroup 6 0x1ea42328d029217372422284f50c2613549b3490580ae111448247a99b92242c3d487911a0610d422d8bff204d242e017816d0096187441c8d03092a10d422d9045204e015c5ff878f0f261dec3ce8883097e40b4858840d1cbe410408181af27a204e2483c61121ad24160b6802f00ed240e82284591b9124061bb821891ff135456a48fd8c2e469243ec52f10fa4534ae148f78382086247ac8f511ee3bb42948ed091ef14442898eda91eb549477d48f1812608621a8c6b506a123b61a59018891b123c24686510b4923ae35985730dd1003e0078cc291d3003c5d848e7801e50822ccc00f0b312396007956091c7003c9ec48e1801e523246fc00f2aad2376007922491b7003c64b48d7801e525a463c00f2a09230600790b89173003ca94488b801e3282145c00f05151a2e007868a90bb003c878484b801e49ea400c00f251d1f5600791248eb7003c94c4753801e3aba3a2c00f11711c66007916e8d4b003c8a3469f801e448a2f6c00f21e517a6007875a8433003c10c45e18ebe1c62276c1370ada272a254c4cd246912860078cc3085d0bdeab191c6842f17a4239421381022002106d2931779016e3ea93a4801f003c9bb8d3d0ea6003c19b87450d49003e02d8c91184a00c40078d53094245d434f84350d864832007cd3d001e0d64276420580624832007c21704261d142f08205041a1d4c00784350d3e336c374929c801f0814109800f1812016c63f8217041a0bdc254885d19b50bde17b87910fa617b217bc03110324d1c425400f80b631fc604821704261784102820d1116336c2bb86c300620bdc6a38d53001e128461b920d27361144669488b8e8a17843a9855b0dd22f92260c6172335069e342830d227a43a485e405b84d61784445805b0aee2f9463584c11a7e30640178d530c22069c4698a371a26146c4dc8d2a91171d4c13587450dc5210ea22860c903300c461c4757857a0a0a3a6c02105111b9608a83e08d4b1b942764509a20e20bc3fe81170d0a44f430b91070a1220cc19e934a8983085c1098205041a13022f1c03d2341050601e8141229a0fd22efc6190d491426883803d199913b62f08be48983336c60c816d18d512a60b7817118110b461688bc285ef0bdc2d5874d0e8a1c9217bc2f7098212a45ee44c18bbe573426085af151d13062ef95cd151112a617b8a850bbe130217bc4a918f213b440c8509005e00ec60182f710b9142627685e3103206846a985090f561f5c42e82f719224cb461245098e8a17843a981410aee142417586e28bdb4cb46a945e3895231e42968d5a89db13b43a287530dc114262f085df0222140461944ed903213b417582f7095206842f08be51a7e31ac6438cbf0a5a186464e44ed89521d142f087530dca2f9469f8c6b0a5a354c0d38bda8953016c27688190bbe2f540ec84a926f2142206ec3b501ba53f41128c5489db4de40988819070a084c2f087530bbe0ec41d582f905e60cc427685af17c22e0c51e8b370ec6088c2b081530bd913b64218b89148a2cf419c8cd8895313b456b93a70b5e12a42d58757040a08342f181e30192264456a8ae509ba57a457044ed903204c40ec937909da003c62044ed8bc2177c56e8adf09da2b5a40cc8190b56081410681e526f212a496088c119de235c44588c717b9235e2ef8bed118f1c4c69a488b8bc616bc5e689c709ba222c5f848c19032210c6ad871319e5210e2f085df17ce2fb42768bdc903316ac3a687450e551a1e26e8bc28baf0ce459045099896175c9cb8509192112a625486868fbf506c8fd44a98fbe12a2401c2c7197912a625485df0de71bcc5dc47df8b561d343a292688de72efc2d78bb2895312a437947878d26183239dc01326611bce24c8d248953177c2f19135271e34242548c4a8d0f177c3438a85150216b454446878bbe352c48c8bb28bdf101c20280130be210ba2edc0dd241d0c5e463881f118621ac8b94315869256844cd83310e7e57ba188ce8d051e3eda187c76b10850b4626e8bd8859b15b45e54237a1d64b7a117c16d25cd037e25792ba80330a7c1c28929062a0c5c47b83ad2bae0ec447388e511be238410f81870032206c41491ad23f5006618b831511ee575c472823f047621bc06f8019059a046c47194052bea23ac46e92b111e9037e18b831511ee238449495d711ca09c411f823d1f2500661178317062a23dc14f88e10762237c11e823911ae008c00c80cd1252575c4728271061e038406f82371c8602bc3c388030ef21f4411d831110ce179c1689329061a3d72188c317062a23dc47089292bae23941388239047a3c4a11bc929062e0a7c18a88f7075a23841d888df2bae239413888e7043e0e1419b83c710461fa414c8317062a23dcaeb88e5053e23841c283b111be24a41d688e7043e0cdc1e38821102a49f4476830f01b208dc14e80b111d24344164430f862e0a7c18a88f7075a23841d888df2bae23940c3892904e2239c10f838507761a1c187833706960f1c46e88e3104205443f881fb0e760a92187c317053e0c5447b83b111be575c4728187075a2384343892904e2239c10f83bb047e08ec11e85db11c60c3c7aa8ca91f1e0c440fd430f92520eec11d823d0bde07ec189830f1ead17be11d823d192a0c3465545db862e0a7c18a88f70762237caeb88e5030e0eb4470868711ce) (ReplayFast.packedGroup 6 0x6444fc53db838e0db41d953d980624f6a9e8c2f323492d5ea768b5705220a4c78953b3925e0eca9d8c4930b2a12ea9d3d3a720fa115c6ef53a7887a10fc6fd422f805e08ba9d2c44b2a453c961468dc898cb31947d74f239e4a439c791539f818e00a29cdd3970b9d4e667b28ff31ff2439e32590e6a72f0ecc1759232a1cf021425f90e703513d767cd828d1fbd2d367ae828d1edd29ae329828494c32d345358a61071e29d27c9ceb51f263e9c2608fb6a723194c2f44937a07624dc7a5538f8526395a9bccfdf05223e6a9bbc5cd27da17529b0c2f1246524061e08900a0ef37cc8518f4b267a41da480c1631202442a204c285050617cc2044a6b870e0e545354aab95562d141c78b76969b0e4c1cc838d16992d0e14282830bf651a24fcc9f916e20e3c5a14b758eda1c9a4fcc395070e2d4a4fbc9f9144e27dc19d8a0e963f1a2c1834a2d8d6605924fcd36106720cfc58f4923945a248c4fc8a109247248c5ba534b8442260a99ac17102e635d27ccc6bd06611ede0a887b725453b8e7cc8ee2a66352241d952bd81264af26e8c16d0a5e14b46e84df982da37e42958dd6a5d7195c306526ba4d60eca687c09305111a3e687815d0d1d4b9e4f994cf16051c1e1c187030e0d4b064678a34a5633b2477d529980824e42204c01508114a4616a83b2a51f022c9d892e4a5170bac17c812ea4f71afc4765269ab0e442a6a9cf851be64184ae98f4a9a431d2493445979aa623821bac3750b2e3482935c2eb070518ce31986e30d6a099290ec0bf243946b632991aca4d3195c35e525ba7ea290291fcb03067a2bb2919c7092731489625b84bb08fe173a703c1d31c0d484617883830332065429c520f8c6e1832901c77311d547ee46b80d4a3c743e48e4c08b23870e941414d5b8036356a8d9d10b23a946b61b98284a34b0e0c1d951a188fa1f8a8cdc5470aed46461ad8c38a2eb3a043678e8486a31dcc1a85173898e239a8b7c22703c545360b78dbc91431aac4504f578e423d5a89ad355040244d28a3d3e709fd44d6a0e85fb11810dbe3a4836f0661449606b83b2a247344c10c50f3a1e61182886cdf320c2114485150f388ce15cca5a50f18d6a0d3480050eb8ab652a286bc52b0a5e3d3a868c52b11e942f647a852f230542e690886bb0c19401e803857ca0d315844df4b1996322e32823c4210c6d40f62d78b829093212403b5025808648126a5cb151a962e1a80cc4fd0aed08de30886cf046d404e9a4865685cf0b9c1c187078e0e18326e0c5fb1b81330e6618d8302e237ca7ecd2a125153e667cc8d5d02e235aa7cbc5c126693e3e77e8ed908a2360a73ec5190a5e39f270ac8c71c1b1d6c8b34e0b9c16385428b8e0c9eaf1c8c2f44ee39f323592588ce510d9a3952491c923162117fe2ff8ee296230cf45884f5583ae08b2797c1df21f13bb6776852b0a5a3fb2776cfe70a5e403276dc5291d813b46297852d20b93b2629285270a4241a2759c8e9085d1af635e86b90c193ac6886897a9d5f170474cc19b0b4d39862a391969c870a2430182e89c0f4ccc068816511ad381632885e89c0315b4a214dc7ab0641826e0c6030d8136966ea933d209d35e636085e89ab700840b24c419e5e3a642958f489097212c0e781c31881354e1b882188dbb1b7436f85e89a970cf450c4d478732287a65fc66f22ae4f041444caf997e05cc6574d3f811e03da692cd251a7e411c36890389a7f1b3c36a903c9a7b34fc69e8dc69a7f34f421f90248f531ea47ef4d3d887a115c6e04d358ee230e69c386e2887310e461c90129a5705149424d259fc23f743668fd89a2f1b3c3088d169a2711842a484669a13150c3604c2388c2308c2334cf387021c1c4214cef9d6205b47cb4cdba1ee39d266ccc870e924002669c6ff190d334604595cf0505333604480cc96334bac58c4987a6163f4a4bfc98712fd30266048e5c998705cc0b68ef2997f35e40b88dc2995f05b47644cab9b6654347ec4ca99b4a05b47594ca1811250ba64bc54519291ea63d49044992b571c2e64c9184a6304c10c90d31181321e3b5872698ff09f4421c29f049e210a63cc20904020792635c7490e7e1b8a612cc6b184a29b2635c395072629f262bc1d5039208624c3c395130d179601980550bc9312e29a8576934f022c625924092ff25fc1cc89a698ab11149ed45e580ea49843c785e519a1312e0458753039a018c3ea4c4182ca086261cd02508a2370261bc52f0f7130ce9c386a4984b0e645b84c1980aa18a49b74c098d9e3982601c8d701a12ec63b89151247e1c641324b25824200a258bc10d02160862523d12d0e49224644892c492df25bc4c849ffa7660c124e5c19b0b4902ee05d824293732c5c4ff8a4692df2b1c26d8ad492cb0db40cf49618c322f5a4acc037195e255601b957692a70304014495189b22fc24a7c4d91505251e79c8e6f051e3ea22cec59d221d25065e684db138d24f62e085a69277198c0cf493785263a0a497c199032a00a2493c77f0c81248e19c833f16492486445948092374a140874917a6261e0218ac2d5073e0c5248acb4b096d244e22d95d0922316f42f0471d8d3216f438e490f8c364f72486d15712173d6415d49058552558a441c06300be08623d4cecd1b92409c02b8445120a1e3c3cc87910ef620dc44b87d311063e54795890b203e))) (q (ReplayFast.packedGroup 6 0x598a7d7ce831f5e0a4481d4c6598ca3d2ab31c0f50575598622593649d631854996862924152ede7588bb6acbf102c25b562f84fa58ba506c395070e2832b2ec55517c9596e00d819f1105551e0099546acb31af419756578c26403a6bbc033007a35dab2ac5230a4a3b129bcd3791cad594ea1c8585023e047458b92409ebb3d74790538f9fbe4e3c79050cd87ae0f548d6930928ca43342f4832b0b2d594609282e8ac9f022c06a564d85e20cbab25c3ff018e0132b24c08d096515762ae8a34ac8f229409e41ef8ec207ba588cb111cb1591620d8be4ac87022cb20c2ad291d58fe63e87ccac7b16dc4e0563b8eea317ab1cc77318bd58de115877307bd58d62b48936abf731f42644389950a2dec1c48b5eaa4354841e7945b17dd5686252901e8a3b147428f522585263a22261cbc309862bf2791d22527613c367868f231e0555d6ad08a2a93eb34bc4fa54d589c65352a75d57513453ac6afd8eb093eb53ac83345db9a46176a304c9f50c1158ce1c98a80a13318545fbc62917ed3bfeb1990990a1e3bfab19c50d0a4e3ba2b18d157057558be7ac871eac5b2fc44e384dd1799246648c8a84ac5713545e15629962a2e0c5c081591691589e5288187155d58968538ef30a364232b11ca870ac22742b10c619215d587eab6867ea96b19d4a5a4cd599aa12dab0ec0b10531586e20e847b0c19269e10389a68bb70f3c41087f113662bdc2ed8bacac3313348cb41cb83ae072c10c487989be21e2b0bc19b0b511d1e14f81d907e50b9e0ca82e68dc31d543a386e0ac2b074c0e38218ac270f0409292589a431d4469055d7aa5e15da8d1c03d234555760148125824a575a9acd0472259416e3338636a0ab11fc0cf48f5a0aa23d4296905a8bff17fc709448b8c9a122a832cd110c0655722cec59d2b0d38163268490993f4d6464f90648c9b193470254c5a98a2902b08cc7d0825583e2c68500ac17582cab14c9fa6b2327c29590aaac1b1dac61c47298ed61ca2a4cd4990b2617a2284c52f0a114d7e1bb935f05d1497e35a925e922b17ec2f986031229582e94090f6a5230c249488304ac1326cc5d684dd1775581e3a580d724d558161d2822cac071d443a5869318f937066e085e8929f29e44a78a8aac0313745ad55b998fa133a9aac74b099d4196836852d20c94d3610d81370b7a1c023d8c6a90f61269e0ff81e08bbb4d544d344ed843613b206ec5dd01b908be28d822e862f16bc18b475f8ebe4d326acc29f1ab11ec610d87b0a7b311149ec4ed18a4e3b4289ac2b5226921f601e887ca7571d9cadc531b81ca4c6a95bc6bf256d477e02293aa82b7056c8ef52ad807e4ab2affc2c7003157f62c684ab0be6124401085f50a091c6612987189a7708cc69d510987ca44229a6c33d2699044e1dc81128f63054c3d855ad872656b291ec56d2479497ea27925eabf7135c9498a330ace2f12afcd5c92bef16e454755f3ab922a12af7ca5515814ac696180f6a0c703dc10c4cdb892a336a82ed2e52ac620040ea84b29da741842528e829d93125c7fc451d8a3a4ac228fced31d92147a769d05d20c614b476951efa3de402a8c1c2c70032460a958c52325614ec69d884b6abd72e245b985b916f5579e198944f21a53e667cc823b0659416e28a90d120b547be2518fea9a97513c8f74b3b9676352aaf2ca4506722cf22ebc5d71455577e19c8b2eabb72c74512833916d9575e0948218a50b0a7c94255c98b7616fc5ee55ab85b60deaad0cbbf1502515c5d950b397ba2d7c1c58b7a9ccb399485952eba1aa15528c1d18925d50576013815ca0ab460c85e905511e9565686a854100d1561e3ad88e4aaef27a4571833f157942e685c85e8863f1aac18f49db93b62772395c76d0e555056a0a8abca6c701049b15565860a0e9c174556185ae00a2aabc0bf018a00a2a35d46b157927264e489dca99b0a7ca668308aa9b2b5c4f4856b158d2ba686a8b1694ab29541cb8ae896eb1bfc5ba55398e961caa4edc9ed0716276aa0ad41515c954a61c58aaeaa4b05140a38028aa231d9c3b18ae8a3e3054c8f849c993da0e5c4e45039844e03240874dc39b86115c81c50178a5e146c80b550d808a12c4650550587fa1182a80d385066553fe8d88656a9ef4ecc58b405b806e016a9d9d21b27651c666098718a9db071c58b4cd58cfe444466a54d7a236533c25c546b95ca27a45718ad728d62942a67d56307053b1e2d78ade9b7f184460c4c259b7e3f440b68ec693f30a7c61289f9044e45e440094cd828e34aaa54c42108463abaa52c19b0b45525e103809921a551b690d88e294cb0e1c1c98a649e2302fc0628f109fa70b541bd4f279fa636cc78c933d1fb93c461e090d30052086409483349c833c9c7888e41051a389a788c29105263c425d5d11b22dd2e8e0a8918a973b17b40a44b7197722ecc2d88a8088331d9c20c4a2996e22eac5148b9d174651b453e50eb8ab611948755385a70a53eaa10c3b306de5082a46cd130aed52262bb8466a1d343a496646bb8d7618da823c6bb208d521e2e784ba95231db4548867e9e4b3c946cb53d183b24f42a34c7470eb219fa5a6cb4d1e111f7631487dd26093c967928da8a85f43540228d12a327464c78448618e822182a15c5fb086550a61d9942185aa0e0aa0dc39523714f6630a93d8a7eb17b4a1c53dd984a) (q (ReplayFast.packedGroup 6 0x237a9acc7430c6d406e21386ba9e9f4dcc349444788aa111c2298dd29e8f07440e282189b1338640818d889e87026486a4c0182062ac25b7c6cd2a112c3e0818c0094db283c5368b6f28be2c3a796c74b26b13ca67948f471e593cc6463916c9e5b3cb479a4f299e9e3d0c7984b719e5247cc80d491992322dc2b37c9fd147a28240ac8a38ac9b2dc42d685bb151158ce0c985a2a07b40f45c455f3951e16bc544490d85b62432af2d5f317653d1e29485111e8d536e3668e28a5ef516458f50efa1de536a712ce2525ee3862937ca8b13061374541518f8e921d443aa90b8922f245c9784ebb84a6304c0ea81c9110639f2750c0d3028e07346014e7d83aa07244734b53871a0e645a94e6b9d42463c77485171dad1d3654280a913790de632983790e9a237a731c5c10b51382e0618eba94df382c73e8e631cd52996532926f14dd3f9602a86291fc9563e0818c18862f0c5c38a54d1a9a25052ab6c99101562942ab2c6d10daa3a2aa68d4d117120e6453854d1872a0e4c54754b3ab1e2efa673cd2919ce1832a51c69916791c2697887090f0144b68968726a933003c10c808f0051525e1d982f3246523c604788f089c313844c85289802e4a22a1ad41d0b2d448e91995631019351e6a391231399351e1c98d46845f1b3c308822e96fb140c6d34b3196620ce45be53b18a2e3d12703c1cb0ba92dde7468e391a2e3922593c0d301a2006c7034ab58fc657ec0798430954b27b45528ac2945f2ddc5938339145d2a7655a83391539175e2eb8b72a7234044389900a91931d8c46452bdabca2e22776ceed13d14ac65728b89070e2d9a891c39513ad3cbe1bc966e82830504791d2c70f413bb655e833915413b2ea1a89de9b8b3b2c0b68dc49db729341c88aa89d8b05847624df59afe14bc6fa4ec581e65342434c86923313af67768ebd1db63b126bbd2e9272231a2506c0a90cb3196452c89cd067a29ca0a0c1410afa2832637c7432a6128366378a0d221931be6378141058a2c62637c141141a53025a2c09109212c66a518b6c95e3083ca4b4753883e122429c459587320e4c58c4141acf216540a0944a8bb72bc41388b448b2b0b143a9814108ce2184230859518de176c160826d2966119c16384bb1eaa11844308cb328d23cbc3b68f2322464cc2637c5950ea605046378d76a17748441d94d77959e4ca421a867905fa35da637c46108ce52cc1608467058a1d4c163814109763d542ca8461196651a4797826d0eda31bc791c5771a26108c95881ca98df12dc99880951e45165643082c50ea605042ca85db096e269616095628bb7248cb26826c8b2b118423394b304de51a4162875302820b1c2ca82c1134a1d742ed49a5a8d20b1c33f8c6f2c0a51922cac467097612dc7aa9563272a165415589a498df19fc33292bd1262344cb3e4c1796e642ec5de47538282119c16282c10ea6305c913944b26f22b3a60bcc1708c2119c21a82c7092a12ec2bb92f31a26108c20d92b1167609b4a3482c7003219e4126921b043207446bb4c1788c2119ca598467182e1db49d88c6f293217544fa549992464bcc2bb53b1858e08b4230886128d2119c6379123001e4ac44d25123840e0ccc59d4c6fa6f250547ef4c17858e08b4136886128d219fc3328c171e5e4ec44fa8e7518de5264b3e809122454ec616380191246093c19782d923113cbe33f8665096e3cbc04a93b09e5f1184a3482c72cfa003c68992b10431305e33f93791fbe05fca0a475384da0b04162846110c2119c0a095631cea12dc3a98f2f2aca52cc60b5565924632e41978333049a0bd4b384c178eba558c25b8e7504de0b1c2edc5db2ced1d4e2308467296605041609563096e39d4162846110c210d43a9892325e632e4aa78c1708651d4e16386790ea659dcb198ace9e5f0b0465994690cfe23a4332964128ca024c42149a5a91a08620a0c2c704da010c0a0931f058a26941609469196611847979565001e235c10c88e701a2131c2595565a91a119a797c2c7134a010c98f8461001e077c79785712aca008468981652ada57a4a145679858a119c913d1310aed050623381410aee0b14898d2f3167505060a094889fbb1d2431b4ebb801e00a26bbd00f1fd63d946bb9152828309b416282c102811cae7f5900b093a3fe20a0c043086a0b1c00c867908ce51a465984611a26108c2a0841b2aca486c0a088e7204a59e40ea928d0ea61cac555caab159d1d4e7ee8db31fa23d8c019915282830b1c00c804328d255940d08cb3092a4ac4061905d005244c43a9928d0222075491388f521663f440a08ebaaacb08b4ab2567d8cfe1184007956cacf708744bd4a0d8ab628343738568acf3512c76480432a6d559646b8570941b156c2334a05941a287c1c78a04a2c755941844fe5a2c618f2285c50b1fc94d3e180934f061159dea758b72aceb019c6a55673802610c22b7c56f17353b267648feaace307fc6ac565b9fa247cc78c547d81ee17b253fd47d1be926c600e965a930326c405880ad130126c653f80a9136159be329870aacdb395c7f5900f1eca48ec6de4cebaa1633aab35c3d7235a17a2b34c42300d109fe13f82ba8b3b167410c4953818e254ab2ad6551d7a149c7f6566783b2034a675d2f3085633ac3188332a47702948e787e1015a48eab32d32d189b313405256638cea) (ReplayFast.packedGroup 6 0x304c6138583192516ce2d98ad6886323a421852b3a80a4acc219521fa43e2fba887c5cd13e9124604a8491221d54be27d95c6a07f54bc8854fe19b92411499e90269f7f019c1364acb9a060c02562cd1b02aa1f8c2f8842a949b569c7b748a1958a2a6c5598ac9149a22845654f6d9fb63efc7b690431a2e40fa7ebcfd71fc2145c7e856ef8476019c01456ed857e39e2426cae50b7a2942008cdfb20fa015c7da907d1f9a421c6fd8efd046a0f8c08b864b010a12fc0178011109a11cab75cdf71e9a41e499e90a88c0b4f5c4a7821f0c0a0f329cfd5e3273e2462b74cb7b17862f645428afd24da46fa61acc3519d13b067f390531d81167e7e2906f20d63ddc68b8fea8923167c24853e7971635442288f168dfb1bf49f34e4395c218e45714093812604941bb8e42a95752ac53856e7a31e1562789ceb51f6e25847894edba79e41ac308906e9b570a347d34b5396a636bc2248daa96a7115c2258fc294fb41ac22b8dd494c73b6c5a98a7d071e298a76dcedb159551ce1639472adcb0a0c142801b28551e1630b8784a8e744fc26952b980d24eca8b5c6d528e52cae78b8b8b088a251a549d1d504d9295652a839507262a4a382c61522d5168695c915b05121c142d044d989b22caaaaaca7916da55545d055a1ab422eeab71c937208a1b3482441f1a4d64e5c0f85621ac42219ab70cf4b0d9a3d4ab3fcacf11fe2b82868c219024a4342b3dd4d1208156865f78b8515c22fa4545945b2aa92f866918be10442268aa4fc21b2cf545ceab18b56866b1cec0e991732c290c9600c90d3064a0cd25f0cd23143107de0fb81089587527c1e3882510d62b0c9f285b717c1536e06d89ae9fbb1c9c7ee912c872329445728391155d4abead08e5e9c5b199c8234abb81a607546014ab9883657ea553d4db1c592a664d1967f1709056655c8a99157605645534be797d628f49f28be095872fcc5f393e514891d7e54c89dd15821d7c5614d3f937a34fc5d95201a55e20925fbca3b17ed278e1ca92008b6716e457245a397ba16cc5ea448d891a168a4b9c97309ae278ab6fc08701ed5b76944943897ef18247358bf71d595b6e9cb85d0adb3004c00e96caadaf14547f156d5ac5a1a6416846cb8d964b7ab69c20f28591c062df8700ada31c64132560188b6132aafcd60116c54d663a09358a8cf1bc4a3345b58b6a2a0454785b3151146ee11291bb021157ae16c8264aaeb5794af595f92ae95a864de8d3f89ae2f0a15ac2b51a7d5a463a585a6ab2b1074adc54f98f2e002403b547d95e256fa9afc58528fa052293fc4dd1655497e0248c528b5b16b42dc8bec814302840359310997f08f465f492192421cea28ec55b0a3948c614f96908e5f1cbcb5050d181264d7a85ec34d24bd0b9e86890bc804f009c17350d18b564342614c619185103ce0799230a2bb030c93f501b87424572338c67120354d763b194f884ff03b413f43a387464d7289ac20922690ae632782b8964b08fc592496980320b1c4b4494d80320b1c4a649f9870a27e2957c33d255d3c4600995949bf3089c788468f8bea1a3a64bc207192d37466e88df8a3231dcc8c84cbf997e523a648c23b192131fe63f8cf2861f170c1874ba386722e8a85ec3f1217943461f890d09fb30cdc7ec4d798eee35e2af9d5f31509196e32d865d110d0b4616889bcad9f19d49b9d6cb234145b69b985f522d94c3e35e930e8b2b165432c55dd85b21af419991572bb95b367568609156227eab65c41f2d355b2657096c79322137456a56c5979215627a1c207041e3d0a486c2dd121902ee01b80baad8700b449252ef814a015408192eead83486c0f3425d84ba0aeab5fc25912155af6134966305912ed65da8576823b04742ac4feda18e3fb2532d10b0aed293e5328a4e93c32b444f0923d15995aee5788330ad7302ac4c756b786f217a2b58d6b1159d5ad612c82c885730ae4a0e56b392160b22b58c99109c62b82b55d6ab08cd5abe12c92f2ad5b1b3c483530f95e24c3ab55c0790aed463e3a0918e91f3097c0af88f8ad53107431b4471a1da11c2955c26504d9402635e930ea007403480186cd20113a16130826c9cf31184985826c9c1f383c742851b1cf116d695585b49207240c6e15137a26e465c15d502b904a202418e5023a5ee0ba27cfd02320563e7c8738f6c831f107433884c88133063c04c5629ac522deab53c7e3099619c421840cf98f2033ab52d4192d4731f43f156a18992132c02f948aad3f126c8734efb91f63b9c77d569d9dde428428d908aa6e74dcc0c990628b3b15142a1859cad37506426748b58d56054445a4e638336398ab4cc5851a024baa8d0c02928324682a4cc09329315a5e3429681a5ea09121e9c3d30eed37f6b408449089637f22dacbbf0b6a2fb2b4ac08f00c3018407b5693828e43547a35691a30e5a12b23d64700ed35661148d58ad1b5a344de568f97e616bc5f5568d938e16bc4e0568b97b65a2654685bd17e551b60a3946cad0f0bbc5d75619ac3211826b9c033007a35cab26c6cd0d412466b268918a0c745b49b985fd12790c96441832520c558262a09196a9ab5354b045685841208040f056838ada27ca886c44722195a066eb845720d959fe26e8b78acfb25ec51984dd14815356a6a89bb09aa270aa0cc0ef283159e602f84ceace331f480d545f824a)))) (q (q (ReplayFast.packedGroup 6 0x88c34c8d3292b753ec85b830701f20ecc4ad95cb224615f42bb843507fe116c29a85432de201f44af8705139e3ce44928d96939f09243e8970b0ef62ac488e8dde92bf3d44118907d1f9a3bf47978dfa92b70c1c1d994fb058e1ddc2e7857d0aee0ff422d94d70e921d2c1b98559208e009c472493f945224fc53689cf078e209441188b11152256c2f087352885256e513945714f524fe5118a7716d62e6410d91fe83e3004413482bf04d60c1c1aa835901920ecc49f81f1296e448a0f8c26b06b20d541348011127e0324063809b060e173ca5b857d0aee23d42308d1303e2108ca7b462d8c5a44ea49fc30701920ecc06380c101f212b425891c70afa15dc22d893f162e45540ca939f2dd524fe07c90d52bc65baa498c23d121343542cb41f192be256c4848ed5127d0046134826b06b207c4008910d08ce0bde51d80f91aa65c24ac187b91e96365c7a896e1262d004613581f100220c1c17b80d70aa33d5c190919b08c11266301912685ef09ac0f88a3b002209a415f830706aa0d641a582c701f24454a7d804d0eee175411392952472072c17b80e52cfe4f9c6a88b8b28e6527423084991cea4ea4a6981f90f722ac47524499977e2d5457b94ad17750bde88d94fb047a46b4a1a8931123617ec30185e91a124a2a0f8c01104d20afc1358307070a0d541ac834b066e07c417b83b1074e035c7ab87210aa212645ae8b5b082659142b44b5ba5b216ac163949d078e20a43e1858b086e508c5ad84d516c52d76163943d2cfe53a49934499a2364b6416380f916ba41dc95386c12ac654ac2d492fb293a0f1c93a849896bb0b1cb3f84130d82589456b4afb89be2b822a8c2c7021654fca408d4314a61f8c0b2855108ca134a17bc5ab060e0b1c07c82f729f61754113929524722384a398435293a59fc9538b8b1e2e162c9ce97070ed2135433d8afb179e568c5ae4bb9858e59fa2a5c0f920ed0bde02281df251e5b6a0f8c011057e09ac1838359058e03e42e9845b05ee0ec406b8f570e42104c2bb85cd0a6a152c2a18a53216e446c2d4960b03e1294e0228ca1162d0bde18382c701f217542bb822703be4a5491c8535216e53ec47081f19b8259fa008c269057e09ac1aa8359066e00440f882f714a6119c51d843501f252dc47a8bb31b4a128c6a94a53886a0c1c1d883a7070a294c88d94fb08b646045dc8c412ac60a14141952b2dca46bc3018021278d310622d843501f2427c6208f170e0a3692620c2c72cfe106c9934bb9886a4b6416380f923c22ee4137952b293a0f1c41087f117592ee607c843523c231045dc51e1894e38e47158d6f1aae2ac2620c0f9177a2b3c5c597071e2d2ee69538acf094e3a0a529c0f9008a346c97c91af123220e43078da485ef0d6417b8a530ba644342b48e651721294e17b81f104d60c1c1d383b1057e0d6416384090ba615a4953909f158e2b3c26f8a5289332d545dc8af723c22b3a17bc26b060e07c41d8835525b20e9c1c28359066e0b1c04d91f70ba644342b4951514f20f1c41487c329de2e6c28f8c410b764d920f8c01104d20afc135830706aa0d640f88499175610d407c82f72257369438290a885ef0ecc89582f71231126621a8307066e03e424c8a3b08ce156c2bb8d1329da55d46d2518b80ca059224cc10d021610d418380f908b6011497c928f001e20e430785f91b4a44ac0d080bf243a21745f2908d1e963bcc7c28515093144ae9cb89189b4b37dc7a68ab11f0d354e7bb8f33156237520f8c35503e22eac1ac83370ba615a45acd575213d169607c91c70b6a42a43828df71e9a3e1c22b8ab083e309a4135835901f247dc2e985691aa50046135830706aa0d6419b82c701f200441d883a701ae104c0f8846108ca169485b911b2cfe2d64b0585770a6a37025acd2d9070a0b1ca4e83c710521f0caa8855b235e59fca4e89192b421da46d2843709aa508ca318b589b4b2ef45d9923d1501169607c80451a364be48d789192dd507c606b8413058e134a008c269057e09ac183835506b20cdc6d284610022446c5d583b30b4a582c0f896070825169607c91c70b6a5baa008c4650ab610d418383850136011497c928f162e052c008912b08260fbc3a585a50a8a15da008c2c701f252c4aa8949d2cfe462c11183c710461fa4b75801112da0a6c38291189b4b0c1c1638da522362eac26984132962582cb034da5a3ee03e464d8da52dd6128c9b2935b21af435c74f4499956236c464e8d828023004424c9086ae1736747c48f09267a3deab84d5830f723a7ab83c7050d9a5b845588f8cae0b3c5c22c8b8aae070a3c7844bad975a4e0457b570185ee48cab7fce351ad62ac47134dc1928e3c5c4928b8a95b346b46e0859694a7294c2dd8ad89b83356cb208dc1050d4d6e7a88f391b2e015c9ad4da5a0d636947994bcb97964e0458156fd817e4874ab7d0d522a950ae07380eb285655bab7dc02f1b7d52de2bb94b70af938362a28e0ca3371c847ab86dd23353cbe08b93ea8d171a2c79785e8adf34e541bd56f7810201fc7d553eb87c6015c9f556f59c7218a4744517da2fa4c12b79c62904ad1b062a686310d121b02b78d1550ab213ec01452b5a56a18fa658c291196155feab192a6a50b07749428f468b6716cc567541d8e6a1b5a687cd0f05753f867f08f2aa80b5074abf88e08b07) (q (ReplayFast.packedGroup 6 0x534485b903b0ad2509c21a90451ede3cacb71950889d30d54a68835900220bac0138409018e030411f903b0ad22f9423290d50253108c0148129162d11c64268ad6881309ac20485d3057e009c00882eb047e0d541ac94d1058e1ddc2bb847108b6151c20d8421096e187c32692f70c1911c607c8fe08813174c1348027002208fc1ac810b021a03040638125005215dc0aec4232add009e00882eb047e0d541ac834b04d60b1c01382bf0eee102411382690986042c092955702ba1194007841f0322408a0aec47102b9130e11395c488e3089c11f810b21f604942fa955705d220040b08065253a152a204c26b06960d641aa801105d6009c07c8269081210d423284670baa11c4261858b23c259ea261c5d506aa0cdc5ac44718baa03e40868d43008a346c8fd8839040e462c2a7860f2b8e16d46d2440984d60044175802706b20afc134815d23ee0d641348471287a2d5cab184090baa1692238c2c706aa40ec49b815529050bde11f810b018a02fc62b812525d6462a0f8ca55171a0e64539415da21a0bda013c01105d60d641348027044e5714113823f0216031409295570afa15dc21196fc82ab2bec56740278022156c1758355066e55d42ea967a80230d541ac834b04d60cdc07c8307070a0afc1348011004e0ec41d380d725b207c40aa815d086a11c4a3a942717ca0f1caa988210fe2130cab18f1717165c1c5e58b0304e22d92261cbe52aa6509c23383fd08ca10d488d80d7074e0ec47ce8c1f22363e743f882c7273a51d43b483b517ca0e1407c84b91eae1c8436084c304de0b1c07c855117963bfc36697071bfd130e3538f171716195c33d9707231e222449c86f712c511c62328435216e0ec41d3849501f211c4ab192a71e9608f412184bd0fb2215c274447181ae0ec43e68495070a0b1c07c84b921463d5c3828f4b0d825bfc2798ef3214e423428d96e882bb0c1c1d883850ad20574ab192a70ad24b641638ac71c862a84571897d1579057618385690762035c1d380f90f9a08f49538b4320ed055696c810b021a0304063815508ca119c25684b123021f340ae9475284e2f941e3842310421fc4238875b005224a449a892d12ad11c6975880b12ba578c77d415d8f9a460420780c701820434085809b047a057421184c30eb611c401444c3a5d6202caf1969d12b9057611e815d09d6236c7ce818125b20b1c2a884c3078e2e1c5c08a710f622862261c82510d6130c51c91e913f9130e412886b10522cd429d84c282bb202c0ae8b7b29565a720aec23d25b20f1c412886b058e2f9c2a8969d0b6245fc4e893e5150d055624a80f90ad2267c04d82c7095a12c40aa91810f9a05742a986631f3a1d740c0823d129e531430281370aa32bf4b74827116bd05760aa85f50f9a15a496c82c7158a1bf411e8ddb02b9130e59a8bc51bd22bfa0f8c011004e035c13482bf04d60c1c1aa835906960cdc0f884c30aa212ea261c5770a6a035c2be9567086a42dc2ad830707620e9c1c282c701f2116c2618f570b861a9c11e8dc104de5ba4163859917de2a345c38beb28c2290a2ccc00325b20b1c07c945b0b322d245388b83170a28645bc8af3162a0edc0c386f702a2197c9b44599878e1b6c81088230c221fa44e78296898715f422d85770a6a035cab390b7060e0e9c1d880f9047a12e4ab18dc0847b4b64163800313d22b845578aa1152a294455e8ad52c4e0edc6e6955a82bb4f5c0ae83c683e309ac183802707620d5400892d901ae0afc1c28359066e07c4a5b857d0aee154447a84610836103c259846916f60f1c414884f098507c61358307004e0e9c00880c70182026c1d8835504d20d6425684b1230215f42bb845b03e208f47ce82072de211c6494893512d249c44a1423d81f25bacaf190d5162e1564095819e83e32b5c48e81f121aa5bc20f8caaf15c6294455e8adf0b6210620aec821102a53d2013c011092a09a415f826b06aa0d641a580f903e2009ca7d815d0342089c5d5929511c2285485b849501f212ac11e8569284e10d45c58f172e0e1c145ed86072dee02d43cd879f0efe1f6431f8f130c525c0a11ed2a712bd057624a80f9142a0c1c1d994fb058e1ddc2388be502ba15a49cd85cf07fe1194211823d224613ec27c8029050253620aecbe529f612e4a6b86510e921d2c2ab85550ad216641fe815c88e30b1c1d98777216e125407c88a109564e6c2e790a3235a15fc891907711d21b042f4948f0c9e01f433b84bd1e9609243e884712101228625c9563254e51aa303ce130a4e3a321bec05b000e0204a238de2804f0c1c1c28337058e042c08680c1018e03241d9802708ce44343bb837d12924e6c4848ad886fb15a445097010ad2510449f4027860e03241d980c70182043408584ad0962471c1be856917ca10d423283fd0842108c49880f9004e4e7c895437d860e043425880c9076612b48e380c70182042c303837d08ca0ff421084231262009c9cf909e86fb0ecc8e3859b06f9181e1c283370b360df4232840f213e4b64b4595f32b9a2b0c51a437da882427a0f8c01104d20afc135830706aa0d641a581f129f6446c4ad804d296e15f42bb928b08c2106c511822712364c6c303837c94470ecc891948692b753ec85b855b01f2256c113929511c215f42bb845b0a6a37044afcabd15ae2a845718ae513d2) (ReplayFast.packedGroup 6 0x8446829307092a0844682803f042a076c99087d711324bfc2ef4215813608441768d0528d2304c10a826b25aa03e43708c1b1a92330466f8d410896345a370cc130dc21d3c6138d550946569a3a7cc130c2e14a43a38c05183a112468b4747987e304a370cc1319d2301c67185292a810856a34821525a9155e17c826c842b03e41088c8d1a0a304cae98c2084231b842ab874728d2304c1298211042a1d54020857d0aee116c034855902462b2c68045578e9e34e4370946904221d54020874717ca1554b4c85570246108c565d55725a91d3e69c85690dc30d64a348c1304a609b4a8b82f525d2187496a82fd1826094c3a787590eaa010456591a72162195c0648d010dc21a4c22d920e99db4e447ef4c979d8e2b92620d46723f9135e567899109ae2b5215cc4c90572132a60fc2a904d9165e82c906f0a363b62105c2070416165a5f5c76f17d530461639551293a0cfc607d21f17792fae11583de954f2a9c7134be7a8da2e720cdc19b0a092f3e7b782931c710b361668a32977708fc99780972ab924be24a8c4e913724bc8af46c980061d94330838f0de2226c36491a897731984ad1489b8de21d94965889b117a19f43678716973318348ab827e971b356c4784b418d062d025c1c35920012e060ed965295e32bc4690833291fb14bc47e4b6ba0ea47525aecf9502da2d7209ec521036204f25aed11700012d6e9b384dd02cd2d6616483d104d92d56113891a9687129408193a495ff25543cf87d925892bee21f934495ef112cabd4ae982e600021a6c34d23d92136135884c95b309ac566c267158b313c0a04ac3886a340a53dc4ad21f529de34186851f9129ce0b38c111ad129b62ad8c0f17c914667488f1b0a323c7a52ac5692009294e69183ce909f01544274a2d8ad25302514cbe5144f15dc802449d893a4052511c405080e17c4b39449da72636acacc828d093a3eaa12dc25b0591285616489cf855e09b24cfc2390592099cb18497d9c1a0862392cc6b0e4925a601b92fd2745258e30c92f510cd257eb5c8acc92bb33bc6d1495b83c60be40f346e18eaa084469c86e12cb9255e10481911a1d252622b938a928706248c6493f98b2457ca414939a36a0a5a49ac8b91459163e2c7958692630ffc233491daac64ca2484d5af1a3d23a65b982231455233e30c968089b30b1c9eb82c7298a0ce4a8d84d916392286a0189e891134bcc49148578e8654e23efc3b701b61f7a427c0312639213613381409017231c85c85068f6315248c5479b85f25a1a37ed30b2cf2099236dc02f2c8d1b06b778549293119de7b7923b203d19462e4872c8a9701d473b922280230d64008437b8e82562a11ec0c92ca5004616180110cee53ec88d86c10cee152c008826b05f2446c177834b057e1614328958116ae0deca3580d70e5a08f407587e30826106c25594888ca319dc008826b05f215f432846c185f2171a33bc54b0192594c0084607850e0a0c329924c8aa3194c143454b8a96004417c94fb2236171c2a582bf2236004417d82ef05f215445ab85a58b0a56022a8c54b00220be41aa82fb06960cdc30385d502fe169496c85510af9181e1aa82f90e5a51aa2e3c22703ce05140a392848a97004417d85c7053e010494c810b021a2c5c2f68607017e555c86a800f0aee2f942a54607a8f600422e3c2f900211546163967f2ace4c9c2a8453baafe4bea204c05919d90df683f8fb72112439c7c642f799a20644972412989621cb2013c08b246900461a5801105d6009c09484c30e5a0df4261872d0b8e1e0429d85c70f02032411391f708ca31ec17b437d817e031411f835903922ba42bb4129804e0044135812929f60bac11f83590e5a10242d284950b861e04328843508ce0ff4255837d0c0e2f921bec0f9126e428c56b8f4b06fa383a328c3590ad224dc2b482c72146390c56345a5857e035c1aa835906960cdc2d2942716ae558c3e682c72aa2162c9ce84d5059b0b345e146079f06561489645a5a5b224dc2a8459982aa2b1a204c2eb0e5a0afc13494fb01ae08fc1ac80f90812170c2be85770f0210d42cc8a3b096e5b34ab18b5715ad166622d83fd0ab21d047ee44098ab60bac39682bf01ae0d541ac834b066e4b642e984090b321f34ab18b570aa116661638bb9293a55445ab8cdb2a422ef49008b2088134b64163845b08264ddc5dc949d2aa21d745ab83cf04de20843f88bad179610dca3883932dd104a6013801105d60d6420480c701821cb42e184b10f0204a429dc467221a233c5cd4129847e15f42bb84611a2604a2204c355004e102496c80d700220bac1658359069609ac19b82c70e5a350c8ca853b08ce346ca8680450f9a035404583810b322d74a4e95510b4a2d6a2cccc65177114ee013801105d609ac20480d706b20afc0858569058e14ec8868ac709a63194a9892348a770b1c68d85988813009c00884090a7518161c9949c8b4b54849dc902b279516663e684d28aa72db41c98a7888130bac1aa83590e5a174c2bb85cd0812344c58b819d21b5154655082c7157a2b8c4f492012a4114ee01380d700220bac1ac834b04d603e4396857d0aee10d4ab38269057e042c0868bb9081228ec68990d11ede3c945588f2a8813346c64b8a52804f00441758027081213a606484c288130044175835506b209ac20484e904d2))) (q (ReplayFast.packedGroup 6 0x6bc8204ea184e245c25bfd0171d9d23ee5bf88fb0a5a14548474e91843e34b2731c51f1da2147429590a09c8701a429c47858f0a570a3aac4570ea9152e22280570a952aee6508b1715753876225888490fb360c6d88dff10fa3752707c04301a9382e9c0954b053137a605f81c121a62c5a6f1c661054d1cc6398941c9b9b0d643734acd80ae2b32220c627088218fa6dfc4b1257536deafe8839002a005c8324dabacfe0b1c26b4da5920a3c5a6d1c03b12c24b6ca7c87d89afb045c34293889af317542e6857d06421dac7ab93ec90bf07547068c568d071f5c44c87d900761a0c42f8b409a73006c69c468f8c061a3a664d5f51991226e14f889a9733008c5cc420b8412082a5c0c2111701250e2d889429a6b084475046e58d72532200fc01f1a69182e30586e486f31cfc1bc45518aa248b20cac1952b550ad602f82b484ff19bc13f48f7808203340e6821111ed354e11f95dc956b31f455a49f9a7ba27e2486c23f12193526a2796ba87e70fccb4c4d47877a59aa6a0c227243934e600f8f108d1f182c3474d3580265b2a699c29f2d81349e30c96968f6f0cf43db4d0f8c225932372c5fd0dc90de63a583789a170a7c8964d098422594a4e4cd47139133d6877919899df38748f98e4c99bf11e43e64cd78c1a11fc8c14cc98d6a23b2660c2531826230444190bc997f23c41434cb7ac562f6263ac4a32105317662e8ff1087e36ea62ec43d08ae36da61fc5131af930d64cf80a4984f0e4c7934c1da9c24f5c19f94c49837411c2bb4bb98ec22ee260ad173096d2f369e68ae092a32ea44a88bcc8b6b16ac25c85b498171dc4b0f4c05a96657925e3c2d12c5a16bcb468bc709ba2fa25bfc8fb2d392cce63a8884959b02040168103042e4daa565c1bf25c9213e1868fce84af00c427b87d30efe185431484511bda4d4c12b856d109d095e3148055006213dc3e890d904ae1f4c3bf87d90f2e1854228935300ea040442787652b69276e22b861500620154a2389db09ed2816664889693b71f4c271957c933f015430a803108ae1f8486c8797106a223c03a888509c60402468c10308aa23424bbc05712ee4b7a2dfcba90b7e29e2487c10327191f567e1906d22e23b5a399c0db0e651d560818dbe8e5300540468e628dcb1adc7cb466b841208040f1441783d2294210bd0ed0ef6015c25f8217082d194e86a96e688733ed41468f5086f7465c19742fbadba0bd417d82fd0032084402081c1039a051421c824f0ca63344133866b02820b2462f95f10e7e1d0c3728087011a235c6ad86570e52153c1bd860d208e59c467e472988c6134467e46e5803200a4007846300325a6c67e466b9a06313c70584648ca7093c160826705f610e40e68211038200648c38219028a0bd402082bd0cd6194c3a8874b0cea455c19786930e5200a4a3680c30a9e313c37247298872076c0e681c10032084439d800f02c245b425686e588c633f2329c2fb08721b9c0e68211038200648c3821903b6549c02082bb011631a486990d50bf6180c3298d788cd707340e082f505fa08449818c7f04f60dfc65f87d50e92003c31b4439828a07340e081db05ea0bec17e80190422010421c95cf0cd60344014800f1106057c394963b1ff6317cacf86e50afa15dc3a193590c3a10d49b98ce70eaa58b44878f6d05a24a0c2d7967d067a2cda487c8a1071e1a94b3e47298382010433582fb121e4b1c63580d105fa0bd421c8cd103b6267c2568728933f006425986570c3a34d4164490f85f60bd40208019028a19ac014821103820734441815f001e034424a82fd0872334412782c90282340c858887f886a2cec42bd3991f35057e0af832c8e5308440e081cd008200640a2866b0052220c17d814108720b24372c00f1ff621fa352cb65067a2c32335c1cd0422030c46b8c4f0cd63feca46857c8cd70bec21c82c901862b3221cc1c105ea0bf417d80410cd600640e68211230e086486a86a506fe05140148883001e076c16086e51ff61ca496382bb049e456c83184d108721d6654c962d072a5b223aacced2c591d3e3a78fed20191d3e3a78ffd0a2e3f9a3a7d0c70a263f8a3a3cb3306722dfa21cc747086a340c21c47479eda0b447ef874f0a261d1c818474f9f9e40d47b887c720511d1e2898f6b1a2e3ef2372c019042207040e680410cd6461c10c90d50aed1b8650289da8d4b31ac2bb466b8032461c045866b0e961a92335c08b0032461c33586a584ce0aea335c08b0036073410881c10032461c10c82f505f61d443a182b10cd6537c197946d049e1514349899e8b07076c3964215a426215c3524211842a076c2c182f905fa084451d8c8d1a0a342c61587d9106a4b5ca3d803f0eb20f041de8495095e243c1fb87cd186a10d426c4583813608443728c8d28d208540ed86e10b0634142918d390a2e0bb4609830125aa174c07c8d0b28f610d460a84952a45160e6828c8d0c3633d497492d5196e03e46fe828d0b051b9610a81db0422341460980410dca09ac6748d55184e46c4ad384971a4d1b963708215042234141e083bd0a2e09ac9678d0b1676335a370c2150dc2323437282111a0a185c0ed9469077e0ef413592cf25aa03e43a38c1d1816317460346e584223414609826b19d235543728c268dc3084468286e10f72112c61346e1813608441768d05261a) (q (ReplayFast.packedGroup 6 0x10dc540507785560a0a67fc55b19fe15a2832d38f1b55214e1148852a0c7042c65f5035858e00648c44f9d88263e72494c29d1252455a818c2ad28c91f7ea5b88448007000c3ef502b800644e2811c0032485044e0018112a02f000c96547c980061f223e5c0030f9507ee00181fa8f17000c3c5473d80061cf2465c00311952236001888ca02b5534475941e8a172d84285500da56e15da7fecb252bcd1c963b587249cc7264456384e515c1160e1ac8cd88a3f07642c1451d8a3a147c7318b0f1ddd3fb65d48a790b7a2e6a6e2cdc51fb53f9e1ac826c9fc70e5465a4fe199620eca7eec35918d5178e0b681190a2a4b6a228c4510c2605b429581b10bc53b3e0ec8d088787116c1e145918b2225f230bc6171d9d1a0e30c86829f7b03ac65f9238968f1bc45a34db59df63dda1afd04506be3ed24e5c5c51395362e6da91f31b153ede65991129f5706441d081e49f3b4a041644ee7897e3b9a204c40919353e5e85f94090a013e0e3a585930fc53dc61ad9638939740fc2ba44fb805213ec4e5426384c659a27b5c2bf15f92a7e54f833913c93d5e113952528020c0c09280289e8f577c51a4ee782ce015c9ff4ee5979e385a722c6271ef50ac615882c89ac72b3472948fb9dca23ec7738f009abb40447618fb91b7a403c9919004834f35846b88d5d1ada358c0d38d649c1339147048e5526463962506cb61141a25d2798c2492c41155e17e85569bcf46045c1425d8ce6097261fcde71e0230fc6c04ee591f65a7478085131dc93cbe9968031266d151e2a385789df7129471c4de996ae1662101c2031bd135e61018d789577080c55d485f8406217a759c2032ca139f610193f297cf080c5f34b9d84062e725c6c20317190856101821491e3080c478458f8406163a70ac203219908f6101823c8b8f080c2e3480b8406202a218c2030861383610193f48d83080c3604e0784065012049c203012538161018e0c8d17080c345433584060cd2192c203064936de10190d0964f080c5934d5584064d7a6a7c2032d6d1676101859c9a83080cb494d0584063cc2678c20328d933a61018e0699cb080c7a34ce38406517a663c2031cf9315e1018c569807080c601437984060de24d8c203136133161018e04824b080c09241cb8406072a65fc2031a8132c610196148c9b080c326448b8406122a58fc203163d324e10194ec991b080c7ab4c81840647ea425c203109531c61018eb28dbb080c36e4c33840630ca5d8c2031761220e10188829243080c4904b1784062c5a250c2030941003e101800e91cf080c47348e584062392471c20311c5238610188e091bf080c46f48db8406236a46bc20311ad231e10188c69183080c460488b8406222a145c20305152176101885c8eb7080c3ad474584061d122f6c2030bd917a610185e88433080c10c4c5b8556524a2b7cb572d9115762b7855d0ad615945e8455d8aba28e2628c2031c2925f6101897c988f080c0e09525039a003a622c45b09653086af992a52b9a2f52587c52b161d304e1019459118d200e111921889a7200c2694a1184364f8a10fc21f1421301e165923296874a04a6a42e1802e0b84af34b3f923a29a2598d61b2d45148e29185251e010c1e98590ff232d0c0e181830685734a04ab182b8962712b4a9b4b0f8a523c0221dc43b167d0046101801093033a3482482931ea5257e7db82911d191e8e1018cbe83ef08740de87bf0f821ecc3d181f702ed213e024804109751cc639887168f3326044af8a5089ef32dc5d944c189822c4c51a44c1966228da1ded2692ddd080e10183bc85db1b3c780420385da340c10143bd877a353a1e1c40b0bea4b4a1e0d23719090ef61e08c211826015464683bd265a44643e980f90efe040433c92d48783115c61043bf8d0a0d8a1dec61526290d8e3258efa85db0d8c13582ed19190d8e1e083bd259e2cec67242ed886a4b5c07c8d4f182618545588c20842312ac6db420398420d8c426821125aa026c1014211877e0d8c42692d504d6341417683c3188a3314671821118e235540b684c0878703e41358c1300aa00cc228849f00ea1e3c3cc90d9106e4c1460982fd0786213c67443c391fa1b3c62d436386c6320460980551a0a00cc1df825309ee11441e180f900ea1e6441b826d05f2446462888fd19250f0e6828c81077e13dc5878c1304a60f0c5ac4b0f9826114431480330cf23b1c60c863d015a225c3ed8d69161d13de5a18c12893f015401986130c52114495a43bf87820ef46a784f704d6213496a80f9077e127c60392cf16c1127e07c8c130c52341430983c1077a00cc02a845100ea1e6444b863f0d862d8467243bf9a0a304c1df82ed1842311c019805508a245f21dfc3bf078633c46638cb12656127a27bc4f706c63cbc64644f786c6341401c8d4f191a13dc3ec88351913184c8cf4b4396863222663cc131842569c6724c4798264dc46634363988e08441b14f2f852633c278fc6cf24453c6e74f828d1d693c4e2b984649e2350642654ea59d4a3b3470981b31df139de02a8eff0d9a39da77fc45926a139de73b890683f315040fc44c18896130277dc3e5010a45023c2c03d0a5e1e12768c0432c9d3b3e1fc88310efe20cc44c86a30bd645620fcd60f004207e26bec52702de00bc6be4ec788a2454a752cea5036206b47434ea59cbe) (ReplayFast.packedGroup 6 0x36366c680371b2d3886a5880191e2136369de8d5e807300e46318d8d005a3882300c7f1102a1802844c39f2c0930b60458c2d047a4d8a04ad2c3012a0862829c42f0ae610ca7a7c6b51a950ef697983bd26ad304e60985049dd750243ad4cbd9102565c65e43bf806a08cc6de900f1f363ee47fc8611022e0efa431c86310451ede55087b715c53b063b5951923a90c865c183210dcd2afe3b38765157d1c063b087009a9334846a44e7798ca24dc25892049c0b49bc09b967c9b4711ecafd4c438ffa43641868c4300125bca6bcd0451ae748947a84d5b82de149c22c8da29977116473b4ca188b2241a64ac6cf27bd324e367861698db1f2c3fb82a4980707fc10790cb173902ae05580ad14a12fd6230961926152c9e17a8f4e95770ca41364a31a4de5b241c98a98944703546ad8c80936f044c3bc485f9d82414cb6b483b89ba28c236fc1dd0ba9070e0e181cf043113de01f8d72807b00f401d92be89af1d9c3b18bf4891b384c74f828f1d69078ea9281e2851710d4246828b1975123621a84d287d702fc8698cb087a71b7c1e9412b82565092067c04500b213dc627883b0bf2217c2468323019e56748d385f3224e481419b835506b2083c265959d0a3e04c40a5855b05d3135cb3b820d2b36531c69f83c10b5a28aa067c85f0bf220ec27b804500b2123419192ed0be617d41ac834b224e033c430857726664d0a067d205019e14141748d3506050ba617483eb2519033e0a280cf0996535242fc011107517e641d8011107647dc02284f71446083c0ef81d303b2016458984cb25da17d41d88e05086a0f441c2809b17c2217c5938f1304d2135ca6a96770cf20834a6389b70bf234fa4dbd0a91df23e1c6fb91b9005e426242fcc6d136d20ee27b883b10be230e79188c290bf20ec14f804525da17cc246912700b2313c27b8309028a3c44a6a84f7017e043441d829f189e0c240e09525110609b241dcc4f09ee01140ec81d31446083c97685f5074a0c1409282e9060a0c9c136468d872a4ac227bc0d3091a01641f7810d02160b1c19184372aa2246470684f7026e3be2067c10b010e033a2fcd089213614b47754323891a173424691030be6449c2fc9105008a313c02c81db03aa077c2e58a9102fe2aec264820f29aa02fc86a8577190e1bfc191448d808a01642468c4f220644142f985f90d1a076c0ea81c903be20ec08580bf162e217c86a8577180602fc24784cf00224b1a601c80d064520ee24680451076083c55d4ae787b61dda41dcb13091a1a34882885f23ee5804573841086470c24181812506460ba2346c0d3008a1234650848d008a440c6a1810d021617e4882897d0d1a220c014808d2b8d1a366278e50891b1a3402c92ed0bea1234589883b23ae2b9e65994d4891b064c085810d017e25f467d935509191a360228ae701a60354a408d1b021604340448e99294a1a344be4a239926074c6014363846a0d8a2f7cd83036237da02cc45b23ee116c2f78059051719a4659828a80b3288c849845b00b2425c6f58d451e8a4cb43ec879f1cf617bc203802b222e3eb4147807f110203e405981a11af2446c64a86750c59445e22d8d451446101c00a8059080a17cc84b8deb1e8a4cb43e890d9050e0a7415480a51f01424e22d92791446424c88b909b1bd635147a286191cf600dc775852d035e258461787d9001a1e7c08184a70169445e22d8058a127288c22d80592125288e22d85411445168604b85a100d93946008826c9c87099c72141a7834e39420f8c1f12bdd445601a802f1acd15368cb854d060d325e64b8ad68b6b4e542da511385a215b494150ff9a420cba589c045162543be94490f9121543463c78bfda1b21ff45fe925c9037061c0fd881b06d1433625b8e7515011fee3fd873c9f5708a47d54847994612fc423883c9dcf115c77350c9874e334a863c1cb218100e601c8033007e357a5e6cbcd158d42fea14826713fd42f62568045011a019c31a823b1a360344831921b021a50ac15f8c90833352840cc94450c1a0a0490448c3989e0c248d385f10be617d465982c104da230c9a78265251a248600d959291870c2443091a70be615f422d804909de0c041638019058209b44768285064e34d45ab88c319ca03bc26b48c3858e432489084d68c63089411089dc86f7442c219863106f521d60a993f68f931f2419b8c6b0762321a3e4d53d076221d43e48a91066e567cb5a8c6129ce535243ac3b1053e1f2419b952710ea248446194fb065924860e480c5017e434c58b48c3866e0ec444ec267060121d619b87c92a4e0ec443a832704ce4fc4a668ce490eb1f241d8829f066e549c16b8875113a089ca1d8332913b0ec463d48758392031405f955721a624820afc25f02bd1f2619b959f167518060c382710c011ce689794fc8e6348bc3e446d78ec221d445887310dae231439c950e90eb1d8444e88c310e9368e3088da29e3b1b3401d8961241a1f5c2f588991e39382600d96749173032c0618e088dbb22e436e96d104d92b16562826c80bf017cb6f4e0985c200a20d3ce09034d42e61638019234142c60b8914c88db00c423648738cd211e443985412b2d423e18283a511bd394e0818e52a11b260cb1e89c6a113144c28a8f00959b10fc5665083a436239a840c187030a09e2195c32b04312226444857a886f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c0678d130ba5050e2e981c1162e34d40208143039a08640918f590a3e15cc0ec829f2832017c46b854305de0c94ae78cd104d6076c09894b709d62c4c2fe904711d245da275c573086a150427584950ab60a7ca5b83f116260ff46738355066e0b2433c853115fa2b5c5bd8bdb146a1d9c52983c11042054440a8b2d24fa2c2a298c531169a3c94acd903d2d1e1d9c529882510ca14cc34c869b0a6e4ac47864537806214dc84c83c10c8641f2298cbe1192e1d7c298951110c6294a0a1c1c1162e073410c81d9053e232c2ac87410ea2461c1aa81429197073446b884d83b20a7c62347ab9be64cb47a54795801e414a31dcfb11e990efe1358b5683e3345c6d841a79152232a096ca3d06722cda039d2a11fb24012006c267109a0efc0068073049e093486f80f70cf235bc21a812d1c2638e40b6802f1fca1844746412d85ea2dda05ace311a2e391a039c0f71d1100361df81a7049e0934135884d04ce0b141638f23135a0034039802d00aa040c22b80750f1e4364982830b12e901ce03980f70cf237fc31486cf0c2218ec4478c43016a0bd46d840b58c2218ec44988990606360c5a08deb1b921a4409681f103d2333c41c40738cf20bf417880731bfe18a433c86cf0c2218ec4478c431b6101ce016805502061d5422b8f011f9e02d403a400d858a099c426826b077e26b47918861058e37ec081800d208a0bf41788efd1f9a01cc05ac117061a4342006c00d1dfa0bd41978974801b00b40b681ad00e61e543c987ab0f3a04e4006892f01692b1608b830d17f926b67c48f8d10c20b1c33c86cf0c22252c6ce802d0206115c4d68c550c823dec44a845b0f2e2ba47c243bf84d6099c33c83bf201e3d9480887551b7921fe08b868528a51206a139004877f03dc1358e56834f093c126826b109a099c16280f7158a125479195e910c205fc63382fd05e20e9c206832f206212042ad8b3b1d8640447b28527077e069a240cd03086a12048028bfb10ad120643082f1065e3c8c59d40f795b209ac79180f70902030c13595b100860b1c17d8019109a2c4c2588861196656748eb905b0ab62f9443f92eaa0b70064476826b167640145fd857d21ba156443fc781060503de24080c304d656c402182c70032074c1d283b1109a18741608861129623b443f80f717ca2cec80240f7a63e006486a93571fc2003c07b90f521bd21fe24082c7109a2c4c00c80c300862184476826b129656c416091c904ce074c98f849520b600a4007887f1a05416e42684810582472416382671626187417881d317f632cc43082c72b2e416ca0491830eb61a4a240c2c500860b1c66690f9090241dc6599330a0ef0b1c0699077109912065488043058e033404680d3092a333487c884d04ce12c44308cb309020e04a5090b9220210d422d8c211f3d440630e804321bd42e6135925518423f6c81b8a6d167541de2588fb69e3f5634b7c432389620c8a43ac56110e93b1e33490b882c30584b344e1580663b1a394c6111e3d008e01187288b1f1cfc2c74c5185523852248c64d09211ade2f88c508d1f1adc3474e61802a44aa26bc76909ad1536730854c9c13023c83b401380263822236c03f08d9087e10d821e85c30084170420b83fa082a049c2090125007e00e801e8c1717d4305509185fa3c02050c0ad01410cd60e38334864b0c94af34cd7abfe335a6aac495221d25deaa38d54926b0f8c4bb46c1926a17a20aec01302b908ee11d86c0832f065ca974e079c0e08623aac02d0ea9085e21f82168e53006c394458f8e96163a2e3c5c722f131462fe95948b3b1674628409383fa024a846d29b2d9d3bde16a832c998323d47b54b55a11a5104272949a8a232d5477b8ed70a223ba25aad4af0a564242510d20b1f292616759830291d31d2c8eb40ab8156264c058898484c7058c13148c39a3e0e5c910897088bf03ac20d91c52382117c68d94fa8d971dbc1d192290e4d10161c980a905310a2e0df858b051640141628405037e11946ed8a208517313c16288e90582101416381bf019e0a2c2bb8ac50a6a094c461838516aa2b3c365826f0572305c57c9677078e20843f88cdd29b60a82365d0b716863c5c4a386cb17152d5646181bf0afa2b142bb80cf189e0b1416091a705e62d542f8910b12460994994922b1b55230e6278cc10092230c6294cc1989e0c225aad1a705e617c42f9910b220110260248b9c880b0b1402c81bf182e162c80241bf8dce101462780cf00b209b4a8b92c70f4210240df85f10be610048a0914d29aa446c660802116aa1612660ccc9198209941139546a29b133c26486fd012233228a0d2c70f421024a8b826d060a0c248a094d52b825b643195141882636aca059140837f31ac9638c4f04da01640678839234e004c00a83050dba57040df85fd2bd506fea8b96111b5655445a181bf05054506aa88b4397164ca40b6848c88130afc5a14407857a0992202c6e7258e016420284070bea005c5c884090ee245042694409aa32459c20451418826220289dd0991c6144e61e89396a25f022ca4a512d9ade365c1498dc8a2570084045890aa24f1ac48005123ab9257dcaf24fb19d0e0a3c7d85117a3661ffa21dc61b087544163a482f30661426e1fe845ca12759548024dc79b8e560c76c852720dd3c4603390529b1b3634018802d1c55) (q (ReplayFast.packedGroup 6 0x148c6eb8d7b0a4e373a6facdfd0a5e3e3a291c5231be906a679d81a91e81408e979850324b2459a7eed29d0af640125c2c2c7170a0b1c5f7833f14813f4e13782988e17326c385487da5620e54a94412b8a8a0864095860312ad1c2e13382f10b3e21f476d870b12da42bca8e8efc8e173b6c2cf8033093e152c7bd468b8a0a23ea1b9c70b0d160dcc1814fb1858e28945b68af5174a2e5493695b2958318442a545918b221412197c267065d2afe3b48abf15813df6024845b023b0524680811d0aed0d5e16183569ecf07746804f2f8ada43ea682d2c72a32341278dd50b099a2daa775d56913e93a4e04d81031715378672b84a72015353e01d90988eaf1d5c1d94cf5a71e1b546bc4cd386b20c8252fc33914bd32a60028248994b542c136442b88b610aa351c615040a17ac3514bd1888a3cba5cfc2bf261518b62f4862d0b4d2dd61568d4e8e3f195438f477d822e1df255cc20704124ae24c2c04501a122ee99a8ca890eb2e2c9538173265112fe18687c719ea12fc6f0485f844a26423c5cc6525ca24da343c60308f62ae22ecc9d1141229144f985d913d10e2600d828111350da600380b686cf3c6c7664349811a15c20f6c85f1d8500f601e8e92836b32c462b872c832b2e7c6ea41758692261207dc3a716e901ee03d80fb0ed60ec41ac95a481f701ec0ca8b5f17b226f407d818b17aa13745e184e317663f7445d40fb86ae2dec4de819516be2f748678821102a42cc03d8367059603ec0ba830305f60ba41804175937a2dec5ec809b09ba2f0c37890cf104220541b4826f06ce0b2c41187e903b22b5c7be8afd053619d407a82410ac60c1207dc19516be2f74378835721662dec4de90cf104220541b4826f06ce0b2c41287b300f600645ec81b50262051c0ba80fb05f2073c7be8afd09ba461c5e181c32cc6018cb5a952517ce4574510888081f728d4865834d1e8e03ec1ac8e4a82eb2d7c378822502e906d65bd89bd0de208940ba86f116f626f48678821102a0da4137836705962f643358f7d15fa13745e186752cc6158c133830482eb16ac4f18ad680f70d5c5bd8bd9032a2d7c4de8a852ab6208440a88290f86061c1c4822500f62f7469882cb02ea07b40da8131060507b63a68ad682eb06541ab807b076503ee11283b5165e3d1c0a8878b01f605d203dc35716f62f640ca8b5f137a2a140c3876915ae56b426e85ab178601ec5ec86ed03da49dc57e826f2cc609a4392419586ae065434390c917b91a1e54289bd17b2138c5d98ad703de13745ea8eeb178506561ab8b7b0d0e2f740ca839515ad1a1e1d28cd2832b0d5c4de8b7b044a2f648de8ca509c62ecc16889bd00322b5c41087f1104a20241d28225032a09bc15c914b0836107c57e8bd104f6549418182cb05aa2cbc7a39250832b0e9490a94dd032a2f74376874b26e6278c2d593ee86af21d47d88a85137a2f647b38bdd09c62ecc1ab877315ae07bc5ea868709ca11e45cd8fd316be0e7c1ef8b9703fe22ca7e9cad70732061c3788f7c9f6326f45ec8ad70ee60d6c15e96392b7a2bf41c28b5f0796138c3438bd5176631ac45d4f7d937a491456b4f6786b60eb466c4f0d873e2e5a2bac57520093bae8e582c89d030d6c9014e5d8c46405a3afd0991ecd16263af85890b0247fa70fce1f22763972713ce811c4e426471a442b8a8210aa650c6cd1941376e225890e99a30f6411645b18b6202a44e04397a7ae253c1cb8950995f527c9a5456d8ada1192047c08f012e1342655c775222132169b083b287bb0f742f4495f92be41225fec30d17fa4392623c4ad0991310e0a89022982716f40549412980b1abc3494143828658e42be4a9f953e2ada5bbc43512dd2d064ff830882ab0b1c0aa4acd89362b32487c4a5121d2cde49b8c6918c92cc60c386f120552cb63b99518961718a43138f7c833708643ad819a95d332bc6554ad99fa65282529d31b03c528862b986e68c0b36ac3028436885b2f94802442b885610b42fe9534935b0b1c92d48d9966256e2401c33f02a223649d5880325465bec64248b5867a22d24a1c3d5059124be8918c0491d3232c3678dfb02da3bf2465cf0102da37fa43ac2bd15f921967758c1290c71854510475f9a3e4eec8e8469b92861cd443a4643808a44bc66683828adb033c23045439a16077c52345378032420a299c7051fc913ae2b68afc85d30d640a181d9053e076c0e682e909d602fc061808d11ae45b42a7853689d7050c0e681d9053e070462384652a4a220c27580110a663b1467e453385d2048c0ec829f0022311c0a184650ad209ac27581db0a0245b43cd915b0a850ba6008826b09d6050c0ec829f0a660ba4623846485d313ac135851f06aa07640ed81cd02620cdc061808d0116235cb19814b2d7a0ba2299c5690a66076414f8c4719fa0ae42a1cc651cc514ce061888089d713ac16382fb00820bbc0a181d9053e076c0e081cd02620cdc28f82c506b2218465982c119a214cc00d80870186023446b84f11d32052c174c2e90b16509cacd85ad2d4114de2328cbc8a67076414f8041188e4d5a298d53109a513ae0a1835917ca0d2c0a281d9058e0bec17781c1039a0b046688c6509d608648c590dd1bb62b1a275c14503b20a7c02080872832311c86e896e8287050c1ac8576864b1dcc2be4143808207640a1829f21aa) (ReplayFast.packedGroup 6 0x5ac3b188572372294242bced50259163e163858f143629244e98ed5147d163e1c1858f143e275c3b493831959163e3b0829b0fda2314413858f139a538c50b458f8ec24b641e6438394a2279c4ee8ed513d9084e135858f04261c1c68d838320211c1e30e80c925d90e0e2c7826707060bc417e80f9201e191e7618dbd1aba3fe4017845b1dce3fca1c1c58f04260bf476182f10586351406483b306ba403c07c8f651b7a3ee422b802f00aa21fa109c2c329f6099c17e82f1057e3b0c1c195630b220ecc1ae90111cae3d946de8fb91ff200d41198055022e55c41f282128b23089c1d288e08707163c02582f105fa446ca7d82c304720e0c1d982271756246c0978c4f042212546ae8d03086a099c22d88568707163c025861d05e20bf4133911b04721c1c1c187490e9618dc3238d5c8b1f163c0d6d3ad04ce06b47f5458f82160b0c07c810d057e0bf4133858f1fd6403c7b295411b79163e7618ebd1416424c0ef875b0b1e16443018711190a42ec69c850093f34eb41488fea8d130f5c80345d983460cdc88d94fb0b8e336495e94d1223653ec2e385d914322dec5388b1504ce04dc7b78ecd061a0bd47e045d98d1241142ec826713f1176688d94fb0b8e1a2415f8337034633642c4d2d90ec60f3441087f11052207c51989d113e617649c0858904de4c4c09649f989b210d407c83391b92397c7b7802d1d7d1a2615f81a30d12558c487d4110f991a26776911b29f6171c34487539e8229c2344c1a3022a1a24627833719b2407c1cc8e69016228ba344c1a3223653ec2e3833719b21a2456191608d130cdc0d194110f9a336466f826701d6446ca7d85c7022a1a24a2089f9203e12ac820468999b208e4a08824d049e1adc46c93730b9e33cc16f8f6c83472cec19b94fb0346099c19692f31dee2c6417a82f1253a15ec26190db1b85149e1338f910a71068e08a833729f608e4abb82bf04ce093c126900906660cb49798ef71f2217ec3a0875105ea0bc468584c32942149c0d18c108a4f43749b996e5203e2f9422d8fae83471d4c209411584ce0b0c08a81a32aee53ec19b95bf1dd9142691c8cd922c104561618267022a112c2248d6d094a0fc417e82f10a11045613583f129f6149c08a95bf29122c6208ac1151e8e2dea293d2f30a4e119c2b98b3a8a4f446c26c8b3b24720afc359941105e240043e68c6b299e0eca08ac3f11db609ac34482fd0a4e04549798885184627da442ca21258e1b9c26c854108251a261f884bb13ea28ac6e882fd07e22c3c64f8ea72b4e3602293c3f11db60afc13594fb05fa0454281832d07ce39d425b85d687cf140c7d0911b29f6558c9a4858d2c1e0e0c30186890042344424991f901d64494293411587e229bc75689fb1cd60454abd41ad87e2595c1f341a384d60fc41338c59086a06b430981a307cf512c148c0f91b7a4e347b241ad87e203e4abc8dfb1f124f3c9c641a384d6099c62c843503460f9c6ce826b057e099c62c843503460f9c0d682f503e237fa0d6c3f10986360c6b78291035a36a4ab190cc87cf184c07c83e7093e243c9fd43e78c2603e477d888524c220cc00388991f1a1b3c1f385eb0d4238e41cc8ad283470fc40d14c5984ce09ac1f88c590347068c82286131bfa4abc5268dc89bfb36cc725890f1ec5316613594fb1bfa4de4760911713f22c648648c58a22f112c7dec4491bf53b0688d94fb0b8d37f615f83f1223653ecab18e75096e37f4540822722f20bd47034dfd896e0b1c1c9951496a7442c8f685768943089c06491f922361282284cb531f1e14246fe4e0f88f658fa6fcc393016246e256cc11717f9258e018920d0bd6258a02dc00700b50d165ae8ecc8407010410190d319010556a92947a802710d464d8ceb01d6383c087822b2236459c35a8013289e37e48ea8fbd222e0c2c15f81550b0a0bcc91a900115b2068a0aac26714764ebc36193ad1f1e2f5c3eb8811068a50443e6890516860552707c2c3086a326c675916701d61ad46fc91d50026513c7de9117064e043470688d71c1e3b049484df9a2ce10d464d86b50026513c67580eb25e656fcb5394fb011a37e4707826ca2cf10d42be910c923b247425c4d2b853e13a469590389d7f3afc982515f80ce18d48294d4b818a0faa49dcf910192030406393851a9608641968ef70e8224ec9ed515d85862c622a8d1c70aa229ac927515985d2479a205c61d0815169617a82bf0b8e16928abcabd229b2b8c56b8ae51a5a2094458869927562a828a0d6572ae51dc63b894110cfd2a8e8029329264d272614287450765266e00693288b2b0e14a5089c913361654551512b8ee24444269437786ee23825efc2c717be5924b33512380323a648eb9340a21f45ec174826ca2030ba468450fb88b205bc7f250f583960eca872c9f509762eca868c2a9261131b61dd8c6ca19f099c19650b98a720bd40af50b3849e0bd4b2c50838a720bc40af4e6787622a424b7d36d0486539401b8e66928325bc4a04ff5849a23b27f1c10319dd25be7f1896e9fdf0b049854f6d98420ecca508f6c9ac736e47f78d631fe941de4ce84e51671416e83a9196a05711942a6826c928325045d445b18b6249ba5e9c61917a53d0652d833913a1240e06789029baf4b24a8f4dcf830e07ea6bdc7ff2bd92dfe5bf8ecc8a4f32340e585ce8a47))) (q (ReplayFast.packedGroup 6 0xea61d48ba905821dc41b783c516320b1c5638a790aa62e9c4d58af51d22036c410860101f62d3a1d4ce6717510e5e89680311c3d0e0e1108a0e86df0b145b6434d974a44ac5d3834d06dd08d61188235052d0dbe1b7822326ba208c454839527a62e6a1b7c3c51632088c9ae882511622e4c58d86ab1c022e3a1a6c223078a2e941a68b1906de0d2c378935d10420e543b188c91b7a403c308800d1e424cb43e9877f0c8218f43628e5c86df2e941a6836f078a2c641ca82691fbe0e945a7436f86960d4e006826c869b2e941a986b512950cee2b09148865f0ea4396430f88f25a4466f422b8b7a504a097c12f1ca1084e1498e6882d727a409b8ad682670ee4621412f825e2e7c1a5812f173e53ec88d85c7058604cc15f816b16d6542c8ea82d52a5633fc86d857d1c82370c970900482d70afc09994fb025e2e7c88d82c30b8e039ca7d911b0b8e119c5a9857705aa106c0b584bb182a16ac52889e915ae2af457190db247905ae6089064826753ec88d85c7025e18d45cf8fa3057e50b4163829f0266542ca0887cd2a5605ac30680e70c3d05ae23d8de8826753ec88d85c7025e18d41618b9f1f4643c4a5082bf00ce373421a94fb2236171c22d90530a124abca9585d5125e2d5c5b8412fa23609a409794fb02d504be097826929f6446c2e382c701f204ccb1b81ad179a253c9eb84d9184d06b6a088412826753ec88d85c701f206b489f82b904562cec09941ad858e2f34187894e825f09a409794fb2236171c163829f285a58440d68bcd129e084c187c30f07320e4c4a88beb27ad0c3e07c8f271a7a4572109c2c7129e58dc1a690f11f464f5c165839712a234f44848b4e835b09a4a7d911b02d7171c073846082673c9c62e893e825f187ca7d911b0b8e0044073d25f0611020e230840118a5001615f82c301ce09ac0218083000a08e406b83a70762093c972816b167628a407382fd0472001402180d70762093c15f83a725ca020c086810b05e204bc68d82670266030425891811a06411c0ae8f2d0052195c3ad87868267001404180e705fa0e9c1d8824f25da04be11c804304d6035c12782bf25ca05ac16182c7025e119c23085771676106c2a081331b4e32da0b5cc6b0e4a53fcb06413388ce3b6c13382c30ae62cec4fc412f858609ac6698b3b1459045629880d481d353c42be40e784ce09ac00283a705e20bf4073822b0106093412780e9034604543618dcd0ed6400439295190d5e04bc0998dd508ae167a099cdd31dae3f0c7ba816d15b104be2d5855b0d861c34627840d1a060c3c5fd843509fe067409788cb0c2229dc35088a70efe18fcb568e44825f04bc0b68daf1b3612fc6ee412f9d523adc77487c71db903a6127824d05e20bf400280f9035a03a46e6812f0e4903a617e82f101d23572097c40d1a062fec3238dbb1fee3a245668ff081d306b407c8bfb0265039e88d94fb000a03e411c913f021e039c07282c304d60bf417880d7074e14e41278e09025e03a40d181ad1aba10ac099c5770a6a395c8078dbd2d863fca074c76b18721c946359519118e404a041c2c304d6099c041810b0472010c1f5810d05e224ecb2780d5011a093c87f4083a9f60bc48674005858609ac00294fb22360bf41788083021e089c1d980e906de42fc19640e9857e00141618083021e089c1d982f105fa446c109826b070a090413381a3258e31ac998826f2ac61f3495e875309b210d40b580e90266232c7558efd1a2e3ae2041c2f105fa0014109826b05860e1407380e50a72149c08881a318d6020c1d990bb04de05ae1ae8241257a1d4c0b580e993d2286449c8d1e81070b0c0028213034637342ad826b05fa03940738527074a2eac2d58083189e340c8b2857301d20676b378a3481d303a45a48339161903a6b14822306722a8459e86f113c5020e161800501d2084c0d194fb05fa0bc488d80e501ce14e40978bab0b220e9408a826b0a4e03ac04184b7110a0f9a041c5ab033a020c73a419d858e28ac5178a9d12ba176c19c8b0915d62ee4591400585e2010c0858239058600141ae83b307d6084c77682390586084c021810b021a0bf4002835d0766077c0e38707017e067442e8cc1053a09c48e48eb51b520fb40b68f92833b1c1c021810b04720fac06481a105fa084c13582c301f2326c2b689f70d861c2a002c10b0086084c1618385048208e400283a507d62d9c5a4809b14120ce454b822302bf1d8c8dc40058136084c13582c3058e0e1412083b302be081c0ce8005065e0cec642933107061bb4635865913721d8414d87ed118a209c38d8d1f0b6e285a19dc10b01360b0c1c2824104de27a414a833b0fda273441392d926b90cee137809b052a1fb44138d1f057e27bc0138e0b14250cbe1638a1f154a29244eb8a031b960cec4118a4b0fd231aca2a8294800b057c002819d840e010c13582c304724e14b2793310e920cba002c15f05fa084c161875301f2330c46588e902d6001408881330f623bf46c18ac11dbd05ae46588e90e8e05b409b887e82bf0b0c1d982fd0086026c109826b070a090411c8b17030206749d9858f02be05ac84887479dfa360c75c84571a2e099c755416b82d61d1c52f8a748e8f04dc3a3416b82da09040b58857026604dc474887f9b6237ec6ff95710c2243a242bca591b620c341338d9c82d7) (q (ReplayFast.packedGroup 6 0xb0c2ae90d506424f6c58b42cd847a0c12087c21505220b0c087810d02160b340df84b1047a0c14237c26d2a2e04942db872527b6220a166c10f021a0a4402282bf059a40145f284650842108c20d951704da09948159075064e235c1de42cd81f2033c22d857b047a14d47618dbd1fe600bc492900e821f10d410a82bf05220b0c163911b0b1e18fc9949563235a09b4166845b057215dc15b864721a244d4087822708de24742d389191ac511be1d385cf168211bc40646478d7e40fc2f485a70e461dda166c2bf0c7e4ca4ab1826f0b1e08541c282c3200a2f94aa282c728ea4e743b483c910420b343f88bcb27025a0c7b5463f8b1e0a4407c86468b1f0a442c7845b0dcd0856148864f037e1a8409783fd053e0afc16180c9096208f4761863f1eba1c442fd821516811a86148864f057e04bc08591df058e1c946768951004e3d74572464f8c9e15f452a864f857e0a44136864f021a042c350900508ca509c5f2930b1eba058c372c90111c11a86327810b021a0a7c15f80cf08b60324060857b1c1a50bc761863f1eba23844808db705fd193e07c938f0c8f509c7908dbd201e40149e2845b1fe50deea8b80c7018200a4495812506f6529c46c4291a75a191c1338feb2cae0a42323cfeb1b7a403c27a88370fb630ac790463f82d62942312cbb916c9176e94895470b0a3ff402094fb025e3e8c1d945b7a636592c01445ad98d2193c6bb43a187424304ade457ba1ba15ea2d1cc21201515d637392c708b6104a2aec55d0ae9167e88b8a7c893f001407c90451b923dbc24f901e8b234ef4433458f81f2403c6de8f21267a3fca2b0c3b71b9d14c62d685a28a13378477c816d1bed139e5f2909e897f040c5ae44b586de3f82215c2a317490fae186805d2de50ea61648fab25c902de21a80370136372408183eb0752511c9e287d90fae001c813879f113202dc22d84a7093640ec820902d042240cc82486cd0a1a1a8a1f5cdc907d61e443e9932c87d7026c6e48103086a00dc000807500aa015c5e7902704d2116c7ef817320750f9e018810306d223421d4c6151ad24e8c6b34397a08240ec81684b520650dc6161810d16321194b778b9f064e235a188c3111ea50dbe1b78fb70eda0b1c069934109620dc48888cb318e2326c15143719f6e0b1c1b780d309624d043b691112bd243cc1b78fb7058e034c2e18a91096257a43b691db222232cc23382c726825b7c07b80d30962187c94480190aee0dc41e88cd1296e344c67b831b12ca08621b8c2c701a612c407b861f206a52dc3728e7886df3edc0ef8a90869b00bc87d431fa1d6275218dc0c3045a235a151c00d004909ce30a8f2a81c30a8415180db01c2188c9b740258ee22b1c18f83e7004a09a4160831f06362b1c3b8836f078a2c6433c83a505f242dc1a68f171716464c246870500aa08cc84c8fe51292040460c87dd1b120884139827101b6223c5a88933136d0d361639563050a0a0ca9585fb0be6005400d842f197a437c25b4025863e0c6c56382c107521dc41b783c51632266c9c79563074a29a41428283069a17cc0128914863f0c6c1d4836f158e0e5465982c10ee20f1458c831f208a0dc41368db31eba3c64996956325ca1f447ea94510ef6328c4c3437187520dbc5638395063e411404d831b0ee20f1458c87630792208c3f4826905d23b347e986791e4a2d3401790991e550c7e18d8ac705820ea41d281d925ca0dc41f5831f006200ec1cb8d7487d70ea4563809b0ee20dbc1e28b190ec60e548db83c8872f0b049da434d86de19e41a68a2a86e30e9404d82c106de0b1c33c8495069a348c4f889790e66281a18fc31b03be0b041d281d3038e1dc41b783c516320ea43b18ac7072a0f244108815196619e44a682c726ca0c7c1368feb110601145898e9929e90c7e9b2831b03be0b041d281c70ee20dbc1e28b1907521d8c56383950792208440a8cb3058e19e41a582691e621f4c3bf831f213253d42d3857d162615a482f431f86360dbc1d28771078a2c641d48763158e0e541e48825101220845128f890cf21c1431e86410c4a188c9519017160d0c6e3b8836f078a2c641d48763158e0e541e488230fd20b041638679063609a418f826f06e2026c069917b21f24b948978295092a00ac1ae8a3b26ca219c3e887fd072e0bac3ea90991d463d7c8b88f78872f19e43af904486e30ea418f826f063609a43b8836f078a2c643b18ac7072a0f2441187e90cf20dc414a83970ee22b1c1b8831b05f242dc134867907d615f471343eb8ee215a21b8c2c7135602a453c431f863609a4163836f1a461dc41e28b1907521d8c5638395079220a43e18cb30e1a19e41b88b571e2e2e2c8c982f9063e1c1485b958e86e30c6c13482c706de348c3b883c516320ea43b18ac7072a0f2441487c319661c3433c809b063e41147928b4d1d623caa18fd13924d651040c081bb14f10c6e3b8836f078a2c641d48763158e0e541e4882510120b0438682c70cf23f74136853504a60c7c9948f5d1b7a026c9a080d307661254a07930b04ca3fcc31092dd107a215418d84bd09cd0c6e53c9267163a3b54355831b180e33e218fcac704da1dc41b783c516323f74163822d07521d8c1ca83c9104a2024160870d2ac63f7c12983b306e20daca078f1b226a0ae410c9267063e2c721f3c57d2c69) (ReplayFast.packedGroup 6 0x37cc850916b12c63d220aac0eb000a020c24a82c31f0650a418280d715763232087c005018204340ce94fb0106125402c8155021d067615f8083092a0b0c6088b3f1b550556041849501d6104c06b8ce8821f030408685770106125402c94fb2a2e0b0c6f08c11167649eca1684012c210436002826d021a0014992410d8dce04342b98503021e1c9488d916f01061254163892f0a1215d4aa8410f800a09b415f810f0ed6449c80095bb04ca1abc00e9162821f020c24a82c70baa172c91c8c6b082236acaa890f71685043600294fb01061254b768e7513ea119c23086b5200215cca158ce881830bcc00280c929f6545c041849505860cc48f686b9021a03047cc8c11040658fc24291a71aa90436a7d8005019247b488582bf0be60a1c07cc2c317ca28a42bb92a72aed032615f911b29f6020c24a826d1cf2012441c85f104ca222caa340c1810612548d3944a8107545c06482c3021e2cec16180c90182043c07c875102aa043420987cd095a020c58c85472219020e086808303fa03040aa80f90ea21f34256841301d623e41bd4155a2360434041c0f90ea21d2406082bf0586020c00291f9047a1f34ab19429230212ac30f410d81f2043c06482c3021a1afc15f8083000a15dc815410d858e307207cc0c1270a0afc16180c90106001408782c719720cc416b82f305aa254c07c82270766449464684bb0972558c08688ed2342120cabb900916860ff4a62410d857e030465c938506620b5c4a9808305aa0b0c07c82270766449464684b92ac612ec17980c9000a043c16384032c9608f458c8bcd19d62caa07cc0c119724e1419882d712a6020c17982c30192001408785b7227e2c64675831e8193055416180c1010600140d682bf04da39e41fe80c901f2042c684810d220611bc99240f9819203e40d681550106001415f826d26163c4c0608e7907fe0ff4161911b097206748d690d1074e173ca3b89fe833b545c161819d07664494b068c6b0cad06761d395490b9d032607c81ad02aa020c00282bf04da4c2c232855b1e26030473c83ff021e0b0ca8b8eed044e032481c83a5123612e489a81450b5617145a1819c81f306b40aa8083000a0afc0608e7907fe0ff4a8b84ad081a53ec88d80f9044e222c52940f9835a05540418005057e39e406084ad2ac6043c1618eed04da4c2c1ff83fd081a18ec4a38b8b1b4a446c36180f9037e123485b854b1aae06bc3a941bf85e631ac39291a4835b0b0c0aa810f09b205540418005035905560608083000a1ad4afa8cb92a024e1413091ed02aa089c06490392236039416b82f303c616dc37384a11395055606095f5270a020c063c2c31f4643c41d940c1818e06fc0aa8083018257d423380051d0a09b42308f1104061ad416190f10bb5080e0758d4b2471055606080c7037e004c5c840c78586305c08740c18586175c08740838106030408780c70586175a063c10f01061f24161829f018228ac06384c3018a02fc66488ed21a630443a487511cfa104ca28921b1556107c033888915d1031e1138147028a246c05f8202818334ac0a384e881070b0c063821504723364148948502aa020c86d80c082ab031c10a8291290a32e466c80d705860a7c0878c111456293c6e4816d03463b34a988154852331ec0634239842a0b0c11c90db2a9e0b5444e4239821e0b0c063821521e22c646e484572089085606382c3021e336459d40c7842a0a4411c80c7035b0afc136930b035908561488239018e08540878345057e0c3a1a2c6c304ce15d424f430f8d860b0c12794110bb2104c3e6930b14f6127a148c239021e08fe1618b3a8347068c0974239818e03ac10a8dc905860a7c08782bf0472411422b8b1911f2020c515816d1d9a0a4411f81a305ea009c0aa808d04ce43fa148c24f047f51ec0974083853e08f412783fd29e6020a11ed385285a383c8044239842a031ca08823f08261f34133812f217a4dfa063c215047203066e4810f208a115c11e823f04c2099c0978291018e03046644291837e134c2b68f1108cd08fe35a8dc9208a0a7c08795010ffe09b452681bf14560bd4612423d857e0b0c14f8c1116324e1411e954f2a024bcc7c8826d21ba5b940d1824f1a42030458b9055201108f615f829f04ce04bc06380c111da49ec2a690dc84730854161810f09b208e48228435057e099c5cf812f010639e47978dc901f2099c0978f2b047a0d1211cc2c3021e136459d826d049a17640868239144606fc6898c808473043c16192bd04da176415f82151b9208f4766816d0b12286210ac2c329a1043e14882c3021e001430e804b042a313c6958d0308b608fca7d911b04ce3f7c8aa94d1000a34ac11c8cd901ae15ec35d8f2d21b6210c1bf82db071214e2166d0db1fbd08fe148810f189e12b4258804b000a34ac161812919da2b948058c21238e29847ef4215a00a043c00282c30dce0854a7d911b0b8e3f7ca13937928ea16941c98dbd1d8605bc4e84215852240140878d030dce2f94025861d000a08e423284230836042c65f93f9042a12c409494a90b450856087800505860b1c3028fde821f0a440878215047e06fc15f82c3058e0b34255890f179a3294994826f18ba3ec2166d11b058e24745e69239061e1c942d1423f821e28b210ac10f145a0a440878215037e0b3411f80c1008a)))) (q (q (ReplayFast.packedGroup 6 0x57ea2c4c00515f10836002820c8af700149a04575800a53aa2b8c0052c5915ae00294d48acf001493742d1800a0b422b2c01925d5157600296768a9b00147aa454b803224f22a3c0191d5d14e600285708a130014a2e44e9800a409226fc0190d79136600c91908987006461944a1800a177224fc00512fd12260028ccc88df001490240df800a037a22fc0052b8110de00288e688530014b64441580325362209c0190b81100e00c921a87df001499943e980324e1a1c4c019230d0dee00294e686e30014a374345800a25d2198c00529250c7e00c9356861f006447642cd803231f2164c005263d0b1e00292ba8587001467042bf800a33f214fc00524810a460029292850f0014931423f800a4a0a11ec00522f508e600290f8845b0064869422780324352068c00501a1033600280cc81a700140694215800a0b22101c005045907f600288f283eb00144774029803200a20f1c005131d06fe0028990835f00144c441ad800a264a0d1c0051341067600c860c82bb00144cb4155800a2652097c0051331045600289ba821f00144e2410d800a262a085c005135503e600289be81d700144e140e5800a26ba06bc0051365035600289b4819300144ce40c7800a26f2062c00512f503060028982817f00144d14083800a2632026c005138d009e00289c08033001400c401382323f22008d46b1842173c31d400580220b1c04184950586001426985992a2a10540758013044e48e406280bf057e026c01384df15ea49c45a7880121aa434caed855c804f020c24a800509a6004c91c82c30856009c0268b850181013601380050856020c24a84d3002648e405f80c5058e0b0c063804d23aa3d3c43c80c0809b00142158083092a134c0099239017e0314163841505860fbc0c98e7d21a60132063c083092a0014269801324720b1c20a82c320c61acc65c8429009b21e462e4027858e020c002842b148212542698013247202fc06284150ab626b42b28be320c61acc214935680270b1c00280270856004c520856b17b1009e041849505864b6416380052a2a166426f87690aa629e4aaa83cd1bf202c44148821104609043e187f10fd2587413782bf15ea49c45a7931304da094c6f181f503760e9c2df40138106125416382c3000a16642158a8b0162009c02680c710f247dc00940c781061254060d005019e4eb2026c0050856020c24a94fb009a3594802844b087e393402c8e4e809b0b1c041800508560b0c5c28fa310f1009e04182c7092a00142cc842b151602c416195150726134c5b1802729f60afc580952b04e238f471f8b85018e21e2013c083092a0b1c16180052a2a16642158a8b0726009c8928115008a004c43c93ac804f020c24a82c3058e240c00988791fbd00160608083092a01340648043004e3b4400280d701aa54c43a591d3011a0b0c86d95b7019e40ea060c083092a01340648043004e3b4400280d701aa54c43a591d3057e0b0c96c80f908360904060809b058e4c9ca8994bb25ce1da49388df914cd009e07c80d70836107ca8b80eb0d6e01340648043000a030404d82c3058e089c05f955724360afc64896130bda04940139303047e3b0c07294272a2652ec973927121622822072c0d701f2106c0608a2681af0324060804d2a2e020c24a82c3058e303c608810b04ce039406b8a2681cb02fc072410b858e020c24a82c30182303ca2d9551293a088c6d580c9048237e421b40f9809a020c24a856c8193020c24a804d0ada020c060849501f2106c2bb8be5200a0324026947b1a8610d41368467008a0dc499240f98106125406480c105860b1ca4e8dab2aa210dc6079471196d03260268083092a03242b640e582ba418a06bc083092a0b1caa88567297213545e240c9844e0afc02680bf018a545c136810b0c6a019c90d8c908183013404184950ada030411380c5017e0afc064826d02164c2c46e96ee81930304113804d017e031404184950ada545c0028c4f08ce15cc064942b01ae107c90d8f5681af123c89985fb0f2903260418495189e119c2b98005009a030405f80c50ada0b0c16395b71d921f24487949d1b5655448cb839506723d3c59e40c1809a545c041849505860b1c6a19481018200140218029011a313cadb890f0c0903060418495009a15b415f826d26160b0c878947b25210136a8b94fb009a0054010891b044e030400280d7021a031c06440d785860134a8b80150042246c11380c1000a067415f80e50d6e006c13682650b0a1224948932501ae502cab380f88183545c02680150042246c11382bf01061254163810f018229a46f0956326f22b8474b88fe821f545c02680150042246c113812f0aea545c02680150042246c113812f0106125473a8e9713e90136026810f1d8204be041849505860b1c30292af189e04ba087c04d010648e408781550aea27d20aac0eb010612547c18c870ba9043e15f80eb246a48e488d8083092a0b0c0608a691bc2164c1c082cc81830b0c0d1404daa2e020c1618005018204340ce810f2896013459d88f92ac20c12087c2bf000a0304086819d01d648d491c911b29f60b0c087845f15462ceca1080c1000a1c34182911b01820434002819d24720afc075923501061254161810f2a2e117c5518b3b02aa23e4a7d942d0d6e10d416b802908020fa45f28919213a) (q (ReplayFast.packedGroup 6 0x2bea1dec6bf07791b6630189088d7b072c25c468b891a14bc188467da3be1cb2304c7412221181653c80a9021517e610e81be8b670eac114959d0a6d16861768ed71dc256a474e459d86a222122c5c5030c11073e1ea81cf040515463b2867c8a7719845d48b4f0ec2568a299cb112aca45d206ad00322d642ac368909c815702ac5408ad10152035228cc23f067e176a27bc0bf01920ce40624411aac61542176c2ed1d850dde2a386bd0bfa25f20f6c46103da3fbc0b1910b058a4614108820306ee51ac0b182c1001a4ca446386e486ef0b14101806701ee0b0421b818106ee4f6c7ae8ae515ae2af44f488c314a107b610884350282119c2308d132c1205041628cb3058207b4104806100be02442d4851883db003451d82c1028232cc27b89050822146430284a120ba07b43ca45199d9212dc37985cb01ae394c6dc44f7834213dca25932919de36ac56b8d8b0206492425d8ce50a3113de3028cb123de4a347ae965b09e321f455e44e7996215ea170c67917163c5c299919284472ef434c8bbe84230844233822304224074655885917ca4014abb8669003e2164108901d08ca107411182c1001a09b45f286fd1966218427384f105160ff4763802105c20b94a9585b7230513c624a853b2a6224fa273c3ff008a14ec14542238422407442c8be50422119c1358223086a09a41608669097a19e42369531008a24fc4798879092a12c43f18c7911ce139c6bf8d951be2353c6cc44e79e9619e40188f310fa243b427390992145139e7ad90951efd11b685b8e271be6040c851870518323e12108c4e708da218442c866908b6565c108884489cf21645da446d90b211b45da822308b64484acb88f30cd511b665986692bd221642368c210aee21cc497446d801a218442c866908da15dc422841b296e565c15c88f30c7511b642c86692bd232aca354223a2222164236887717ca139c11187750eda1cfc334801f09e201247638021023e04841bf82c1001a1e2c2c5946a89e311b423344e7a2221d0442c866909e2139c4228d01009252da273c4f122221db42ea892f10b221dc27344f189ee088c888876d10b219a42c58015004203bc32384f10836025c2438be50aee3ebc2e585b3213d162e334801f114d13de334953100820342111c2230cd2007c888877505f21d0442c82c1001a09b4236901d08ce11949858ffd004203bca98874709e20a2cab18aa32aee2f9429d446d844644443a088590cd22ed422d864702462112111d11110b219a400f8049008200543b687410cd2229c8b085d5125e27d42c587df213d05f60e58219287e173a0bccdd5094a35ba009d1a3022e004a05ec809063a1ecc0a882230ece22dc35583b902f205f405e86d91006045c02a802f0c52184434280750f1e1ff432d88872ae21bd439e403d89ee11b401e43d3804a09a406981df07a60cbc1e8837b0ad50f4e2fc802507a6009413a83d101a6077c0e9856b0cea205407a84cd0b3a16822fcc5f908ce00941e8804508de20542b545f98c9e00961ac8cb301a6077c17480250bf224fc479808709e20114479833592a20fbc97687950bea1a2a012c0250ada0d2c06981df05820fbc174846712ea25dc63a87b1066925de5d994b705cd25d61358f33004a10d433c826901a60ba42368f77213241aa012c26b004a134c3349531127e167a4b9cdfb20fa110c8514005800a25ca1d4c00507510c6e002831a8c8700143214965800a45622d8c0050b61006600c90b292c700647fa4953800a31da4a0c005128125460029122929f0014702494d800a443a42fc00510bd252e00c930e9287006455c468780321a1a1a4c005069124fe002898480c30014030493d800a32ba03dc00500f524ee0028b7692670014b59492b800a33422a1c0190a8524960028c48923b00145aa4865800a21920cdc0190335246e002894284eb001413a4537800a14da48cc00519791d6600287588adf00142b74915803235221dec0190779243e00290768157001405549098032368a481c005225d23fe002908891ef001473b48f3800a2c4a477c005146123b6002911291d3001487748b9803222e2473c00523c5237600296de80bf001402f41998032066246cc0051f2d232e0028a0c85630014158474d800a1d3227dc01909f523260028c5a918f0014b4a4799800a1e62458c0051cc5229e00c9524913b001465a488b800a23da444c0051b7d221600296b4910300145e3487f80322f9a17dc00505f521e600294948ca70064329485d800a2d6242bc0051429215600c8af084b7001412d4563800a158a405c019101520f600c9602902b0014b5e480d8032291a400c0052da90cd600283348fab00145f047cd800a34d23e3c005293d1e560028d3e8f2300144bb4787800a2a623bbc0191e851d7e00c947c8eb7006474c474780324dca39dc0192cb11cce00c90088e170014b5847078032585a35ec01929491aee00296a0856b001415a46b9800a2eda35bc0052d8d1ad6002968c8d67001483446a1800a323a32bc0191a81193e00288808c8f0064b4d463f80324682306c0192d4918160028eba8be30064a0c45dd803233c22edc0052cf9176600c8f2c8baf00648c744e1800a13822e3c00525111706002956c8b7f006467345b78032586a2d2c005198d1666002873a8b27006455a458f8032) (ReplayFast.packedGroup 6 0xd741b080e319ba1b843fc816903f502ee03a8dfb0062020c03f82c105460d4c06580c30342403c24a81df03b2071c0e990a91dfa220c05d816d00523ed4088808521fa04e42f387a721da216c2398c3b097a425c09385368177220c06580c3105a4b942fd8265192222e4304805e80ff03dc82290870106125403f8e89095a055203fc9a51f6a0a34041849500fe02ec0d990a90956055610b906a81ef020c24a9087134a3ed407b84ad1d12055427940f78106125483580f71dfa4c1c29790ae81ef41ac84389a50106125407b84d3277e47ca07bc4af17bd03961b7804109121bf203ac08301ca03dc25690870282039404180f704d232cc2568075008a254413582c11bf600c413c894d11ce3bf448190a9208a0bdc5e990af13521e0484b427981ee020c16082a31bf600c403a90a9092a3ed40428405208a0a341a582430fa21f94876827908ea0d741af858125e2425a202cfb501ca020c07b8dfb04d23e2403a90a9058a32cc256804506de125417c82c91dfa49ac0d080c303a6101421a90e720fa311485184398a4230f2202c0e501ee01d485480450cf210ac9d3800f00522f4c85781110a5a30ba151c6450c964f5207bc075010612e474480810106125416095631bf6040c2798fb4810300347a8407581ca020c00684ab096212547448f51210e37ec0818075010235e44ac8aff0c1e597c77e408181ca020c6fd82691f1201542588e890956421c04083e5001a3d4411893bd05f23bf485789610fa20bac3bc81171f9901d607280830956421c6fd84b11d122b3483e82691f12015404083e5001a3d441188103277a125421a83ff08b6110c03a90a303421e3c3c987790f3a04444aa81491af23bf417582a31f99039607280f71ea209468358083092a085eb308dfa828309ac7a840e584d63a248358a3b042d020e072814101060f4c82280f704a20114237843884a341ac04180f701a6050417482511dfa10d47a88291986e42ba041c25101060a4421a814104d628ec835840526ca38a2202c141042f09a47c48ddb1bf5020e12885c1028209ac04184d31af20b0410b807d2385085e0a0826b080a35b471482510422134c87b8e731af20a441758fcd0896116c7458e6d1852085c3e8444b828235b41348e3700aa094410884d321ee39cc1f28e291af2428c1288031046210d40a082a305f23842223c103088700b43874405828209ac13482510422134c87b82910106068421a8f51210e3e246fd803101020154081870e854705bc3be429184a2084407284d321ee0a8a10fd4270bee507a072c5c104a1020e128821101063a2424d908721ee134c3de408381ca020c7448155820637ea072c2c51502087c5b9814104d60b041288211066e3c5c6b9826f078e208441187f10fd210140aa938101c909466fd86790856094422a90a284a319e421593a71bf619e421580590885050633c8141085609441488dfb1d12033c221c44b20d50a461288679028210ac74490a323ee111a128c679028210ac1a98dfb04a2428c221907d00ce542c7f788770de9094612894c30cf205042158059274d05061288141042214441a94141828208441a982510b32033c43b900f1fb20a42288ce89001a36ac24d8da5210d0506128957912e60504108825108ce2424b0482c1232e017c68986bb0f9a315c288497384a2034cabc44d3801a3c5a151d33f1d1109461628251086a0a2c2698669275a1e8460b425185460844128828b08ce1184162915f182e403a484c6790ada10ac4b986790ada10ac0678c9a8d1719e43458f7b21323cec6c787551c451a2e9b3888f112e1dec3ed92df223a219c6c342238cf2464c78b8947223a1c14a814013866e156c3ea915704d6068451d94b704462d5c6a882f905d61a2c009848c8447558c66d84b716e62ecc590820d0d56088c81048c38ad6030c15f884d08c922fe632836702e23d7245dcd090186229a45bcdc9208a3f6c8218ecd045e40ba2ebc09100c10c7e2eb831e85c70c4431d85291aa10946145814082b723e433a80f504b24a1c266887106f61c7c04b815b00520b8c1288c1e85c70674171873a910f444449d47bd892a1c2c2e0c2111b5516ee55e8a510b764b6419b85c10f7a504a227c44f1da51c963458d5082b3056466943a7817e03245d180c482b315cc2ad8771110e2b5c3b58583075a1dc4385866315c20ec452883a7070a43c41ac87250b5605643b489e91dda4ce2443c583074e0ec41d6888700f6379c2d580eb0b060e1405f80c1018a068c8df81372891221e03d8583075a1f541d383b10ae60e143b58de70b56221c5338a8714e22a2c27191bd150220a4331881f117e2a22443c0a906b215cc6f38583075a0ec4101876b21e21b8c3578215110e0bf4aa388b7294e16de13689cf08c22fd49f088e30b6e557a45bc9cf0811221e2c1876b075a4b1c87883b104060e9c443830510ae338a443c215049a099c474837b129e384a1abc2c506ad21de1608bb090e7329c06448599176367a379c679157d18665d78f1e8a6314c437942638a361862078c0f104c521161749438870708941c146d98be61b6240dc3af0ede44a2222c44516b5200e8478308814300c405043b7876e206a0ccc38503311f7e2098cd68eeb354c39d46fd985a4f42300c38d0c01186630c94168deb33fc5f246e580ae))) (q (ReplayFast.packedGroup 6 0x4abc2eb8ce8810312ec25b85d721ea3054abb403780ea084421a8005058200ec33c855d0aea2af4040846708c2020c01c8c15097612dcab185d71aa2454c8c993e122be344c01b88ff02f9020e03a808108c2119c1088abd0aba000c21a867916f61dc450c8577296e344c21188bb007a2fdc03a82110582108c46e800504d24c2c0f6940702da4b9425a836681031dc403a8b7b000a2e2455e8003086a00ec33c8b870d32531c041835d01022604382831106d63f3c1d28a711ea600c479887d10fb21f4c3fe87970efe18f42f582d3059e002427680768103001403a8211171215745bd8b870d320ffc65980808107001403a8211171215745bd8b870d320ffc6598037010323cc2588951207a42b201bc00517122dec5c38699157a26041d9800500ea08445c48b7b170e1a6455e8cb305820c441c28b8716f62e2455e855d2ac64774a0685ab168e178445e87f116922de44968af2800700143b8800317122dec6ff8699170d000e01b8cb3000a01d404080830ee202541d2838501aa0b045c58283002a0a142f98e092ac60e14659883923ba503406c81cb17da2d9c0268b0502961bdc0c58225000503661608b8b0506008414286031c12558c0d0821119664774a068ccf03ba072c6c1814b1bfe03641318dea81b336446c9851b1786031c5ea858701b90356572885f15c654441e68ad710461a644548aaf0de21c5a04acdc9225a2b9455e885f15c654441c58ad70d322abca288aa1043e22d44f44085977e035c39c8bac810700dc040807510c20b040228083289a11bc3d084b125ca022c1d2830f05ee2cec16d8dbd005209a48808c7902c215dc5f28df2810700dc0028cb301063724792928d09e1020e03a8771010223cc01b8cb303be475c00281c70dfa011404d821110c200ec0418337004a030c382808501b202546fb86b5207a46ec3b3968e812b2dec5ed87672376031a042c2eb03be074c0d08cb1044e236c5f28577187e35fc6ca8c9d1b59020e0ef80451b7a020c067820d0a620352041c0c3061e2cea01bc08100ea08440028cb305821dc404283ff006e51ac0418b8b1e4a23cc2e384b109121bf42d3926b285214146de8c3f098100de0408005120600dc6e4912d282900de03a80810582001421a8211120600ec1d9836b06ba36c43828d97007619e404a8037049242643e98d9d0efe416c9b38dde812b35c43428095112e190408086cf1ac209a46de4095900a1f6c65482d2810b034c6d58b8b225a558c10591eb184217446fb408397163c9447984b107660b7409340818ee201d41088435007619e46ea8d97007e0204041808506a636748a984951b560094792408580ea3754040808308c20844160826927c24c2c02f8dbd1a2655dc79294070969020e6cb84350582558c0ca93648103365c03a843502f24d9203ac0750cd21e8401d86790856115c229857d1be501d603a8005128222743ae803b0cf210ac22b8453274e542c1a98337079220943d9834b074e21cc26d904b146501d633c842b0cfe24ec333803b0cf210ac22b80752c863c949d3842f2922019427340758cca00ec33c842b08ae02049d3400590c20b0401d867906de1db4af48745222200142158457087a01d4040894701f65192040c667085e24845c540758eda221a002c075086a1db488895e906de218401d86791706399c0bf80fb1f6e1c141c290310b56020413482eb05f242dc002831123262e2c2468101129242643aa888f1c32386c3fe8ea0800b294404180050b761e6455b8adb08322ab2040c0750eda44440408daa810727845b94081abd203ec818886117061db4888836f00764ca418886cf041901fe382932906222e2c4a386cf11a501d63b8807510c257a421a876d22221d141b782c1007619e4733817f040603ec7db87050cc60e144e485ab00fe02041ff83fd0f2240d40419329091a09a417590b523262e2ca3f90fb11b24a9c29a845b0445020e5718a51157a2b5c91e89e881031db4331836f096e335400d8021012a344c0b2407f869601fc536861f201a401203ac8612bd21db43a2836f066e1f2459d948520623edc331807f00ea335416c8585060901fe1ff83fd0956252a03ad5e90c3e40d201dc08100763a2403a8dfb1f6a020c24a810309e501d601d8e8900fe11a403a808306a60b046fd825101ee03946598085159a5034108907d20b6116c3c0830681ef020c3b6911104a237ec03a82c106a600ec744807f10c232ccaf48085159a1d1438c964128ca0ff483e819d0036431482d40e584a237ec03a82c505820d4c01d8e8900fe020c4308acd20fa18d4985808504220ffc1fe845b20b6465c18383bd2866066414089c92089021603a8353058237ec01d8e8900fe2b3483e930b08d2542c78d82d52a5500ee162808501ee039401d41279966190c259403b9dfa00ec1b7808500ea3c8c80782410106125485792911e621f6441a910720d612c4854852d0981039665980e481ef02141b7807f208a0b1407b8fb5051a52841ae914f0fca1f445e9824481ef01d482282c5010a0dbc1208083092a5284481823d05fe0b54835835305824c2c05dcc9b26c902161b78d4d00ea403c03f8083092a0b140618353058237ec12982a30faa02ec82280851f6a4b943038f2305aa2cea042c031010a0a3412187d10fca43b48a7827708e6) (q (ReplayFast.packedGroup 6 0x5c6d5801310c200442aa820f03fe081c2338003000a32cc16095630b52020c01185b50ba2427c028816f08123be2040c0151739014651589d101623a1a011c1a1001a01d410880171b56004c43080110aaa07fc04a87d5006e008c1378337070a0bac1e388230fd20a5c17c8080802f004c43080110aaa07fc0a5800d00ea1194211809504d20cdc3ea8037076a119c0018435000a32cc160849507fe159403e801704de558c04584b90e0e173c0d08023070a0bac0ee83c7105220843f880811c56040c221805100aa07ec1508f051e0e161c0ae4081801a42dc1348003002601d421a803b0cf21854040810318323aac7c08f851ec2143c64e40818076003485b826900ea004c21a86790c2a42644338e271c6638ec3418e0280470254134800d006e004c03a8467000610d40028cb3007619e44a2887d1e5600c405b8e1e802f004c0088861001a01d423383ff0aca0ff42aa8207012a09a47168003086a0014659803b002e06649358f2b016e020447984b100460e5a040c0310cf244ea00bc20f03fe081c0618099081a256a008c00d00ea004c2328423012a09a471683370faa119c0018211086a001465982c10a9e004400b83fd07fe02042df84032566035406e88ab01b2155c1df821f22ad036601d867901b103761ff83fd11e6030c347918281b311b4a138311232632ec24640d5aac6231c06a8cb10d790356ac0837f0042556414240178022003403a801308ca153c2118467042200146d580170c0617d427c92ed1072172c29880152b2618ea00bc00d00ea084416085891b56025419b87d5006e004c2328467000610d4002803b0cf2036400a80170056011420083310ee2141481a820d0e0a19fc69680d5104a20841378283082220243f880e1218e1f749f48fe481b336ac0068cb3058200ec41c85f31156083406c80d52ac6231cac980210a0a1d6c67488f70d9a260206cc8f30b4a1f3419a40d586221b349534011801a01d400984650a9e084400282c1040600440698dab0baa24bc31d88c70f46238410c860327910046101800d00ea004c232854f084602541348e2d08ce084400282c107fa0ffc00880610d1e066a008c20300420c6c47880d509f222ac00840d58fbe141204ac00d00ea004c23284670422001443082c104da0c1c82d91972616153c04a83ff01020fcc948409590c24954039820c8107022c49f40818d221e0469484148027004c040800d00ea084421a800519662184160803b0cf2000c1a9825300be020c51d846127c239e482d8fbf1a2607b401b82d505ae12d404a932d0fb21f4c3cb877f0c8218f4369833f0c46000437080ff297a20843f882a713e502568af9609012a1654795409580be169404a808d0186562460b4095adde222c0658e9b0f29020e00982c1001a01d4108808106a6017c0418435000a32cc22d88f3008a0c8c0678951012a030c06c80d51e710366108835300be00342508aca81ab00ec83c8c970cf23ea414690271d9e0b240e98edf1922188443140959966004c479804506462544006807508b6020c0028c2120f1020e009800d00ea10d401d8679081e000c23080830c2a0252041c8f30076189c0068083111e1dec9ba4083807619e4382863c80270034001800d00ea10d401d8679010618540098095940a4d9a009c095002639ba04ac03b010618540068075002611840408353042210d4160867902064f647f98b5d1dbe0254ab189471ad234dc0d787d3067e249a04ac04920e2126c4ac828b128e0a4c25c82b5010a409a041c00d0026020c79c408583ba15345ce4083801a38ac081802d007619e43828c548027003403a845b002502060068075086a00ec33c82690006020404182f9216e1c140428c192132040c715408580761c147848435007619e499687d90fa620d43bf863d26ce5bd47bd8c8908b63dda041c085001a000c1348075007609cc21a867901050206042800d000609a403a8435007619e4040827301073dbc08088970fb64cb47954081801a000c1348075086a00ec33c82f9004a1c1424a80811e0200bc04180d91e1618f49b28094810710d40808e152132223c79a877b08b623cc0d44081804a1254006807500761c1417c82eb0ee202140018435058219e404081011c2a223c44b877b0fb64cb4799845b11e60114473808318964472041cf151d2a3cdc08b8685005e0d8c7874081804a1254006803b0e0a0be41758269086a19e404080d926ce3c2499693650fa2216c06a8461010615da06cc8970fb64cb478440d588b63dea04acf7908b62c2a042c771010a0e1413483370ab6003403a8211086a001465982c10cf200dc3ea887d0aee0d2c8ab839507262a3c0c894dd06fe0bbc16d809508c2004ca5b803d1a26231c5fb905d0f29025629a8269086a003422d809501160114191802918f2058204ac03b216e1a2a042c00d0e0a00ea041c535086a116c2a08bf71ebe4b447b94081805e00c40168e171d1e3b3c781401380ea119c00987710aed004e03a84670ab61f541088435000a0b042b98081066e020c25d84b72ac60d2c00991570b9e44e460a4083810201d42338573006e084421a8005058236ac04180138696004a041c5d5125e27d431d826f0109020603a84670ae6344c2308037042200141608e7906a607b4a0380811b56305c34689f51cea) (ReplayFast.packedGroup 6 0x33c2568101099a03aa034c05100d20f44344406980d2033c2568051096204040c787e3028631e20c7c74310a501a606784ad00a212c408084cd045a01a402285c70af621e44818d09091238842f8863f2d4e1d443a1874b0a82152415388d705160f641ea8381116e298c06cc1af073201b2034c0cf096219f463383af2a6221e2028c06900a2116c06780d903260594094818e8327064c067845b00d20364028819902c9064e15e818d86aa03aa06cc4ad096201146868e21099621e4100818c80d3014422d80cf07fa12b40228069188e3434940858f01e609d410b82e5291501a60b2806900a2116c1d6819880d3014422d818f07a20c8a028c0cf09620114135826700a20084045806901b2116c0678d0d0326059206ccc67075a0a82034c05100d2033c133845b086a0362028c069019e09ac22d84b10a7201443e4900a81b312b424a84b10116030c6868f9f025205f40b28399032901a6067845b01b201a40618d0d0252087a06cc0cf07fa116c256804505e203646238e210b1e504480c883c81b30364143c3ad0756087e168817481b3033c02282c904ce12c407580d90a1223a43a58c672661036602282c908b6033c1fe84ad09620ec410f83070a9501a6022853905f6033c1fe826708b612b42588c792b3a580403484032b220c1c2a39527043d0146022826b0a720bec0678267095a12c40288c792b3a580403484032b2209e46e2819a80a314e4133826b096201141d582f1074a057402880d92015064e0c782fb019e0ff41338435092a12c44798045003600840458089010e030c686817d02ea06541cc85bd1f3e064c075828507ae235c1bb8287187e0afc0f680f727fa31ac36042bf9f6642ac83d88472109064e045801b057a39843a590ba831f033c1fe88f3008a063c17080cf02ea12c40c980c31a120b441588ef8832709b415e88790452033c258832b110607040e38193057e087cacd432b90f2033c2588045117616ca0c7c18f1a1a4a042c780f305ca4aaa191c26b03330b841ac80eb05c211842b68323008a09a40cc874311d254f417084610646096c0ccc269060e15b423083fd066e03ac14e880d0656022c04480c31cc206643a5926b169a3c94795966520890cae2b6846107fa03ac940887921ba07940ca80f704f216fc0f6821f20860e94620430781d619cc77a904721b90bde0178139114a4d1a170c56d08c21254075928111e609b460f822305c203660f2819b0672032493f80d885c336f47f98ff9201e211c7cd42d98b920ac40ba42d783da03da160c2c103c90b561a592f285a70a74075406d809a139403642d182fa16f40ca42cf9cea293c9bf42c589ca043a001c00311850b0e001859c8583000c28c415b8006056a15fc00307510ade00185b0856b000c4a942b18006253a153c0030c590a8e0018bd880f7000c03d42a1800624ca146c00312490a2e001891c850f000c43242858006246a13ac00304e90a060018ae084f3000c3ac4277800615ba139c003121d099600184d684c7000c477425b80062b9a128c00311d908fe0018f9c847b000c158422d800622c2112c0032bf1088e0018884843f000c44042178006217210ac00310ad0846001825a841b000c40a41ed800620020f2c0030f0d072e001870a835f000c35041a98006193a0cdc0030bb5065600185708317000c2b5417d8006159a0bac00305a10596001842882bb000c1bd415580060ada093c0030585040600182be81f7000c14340f7800608fa075c003042903960018be281c3000c54540dd80062fa206cc003167103560018a40816f000c07540b180062d8a04cc00316010256001896a8107000c4b3407580062fba036c00317e10196001806d102a41442b1406180aa3bfa028c22d065900ee20d84230a6d00de6ff85291bed00960ac86e680472c7c0ba4017925e475c29840138d9a28da008d3e716565c1402c92a6801b034c1e98cb10a922a4a001c2c50005001615a888306565b42001c00d006e01d40098465081e000c21a800505821f5404a833704d2004400b8025004600ec0288be50cf20be423640518f42302c00d9640807724dc4558be4804b084416084652dca558c1378269066e103c233800d19662184388944d129a020c301869f0f4212c45f291470eba23ec1e78afd104a208443587f127020d2c5e091e91651005e0088095001a01d4009846508ce08441608025008a005c2bd82030b8e122421b834b231500960088095066e1f54006803700ea004c232840f000600141608023254e1dc45f24023842210d401d867915ca1d8c1e7941f104a208443587f115ba2a5456a81bf23d233740818d570fb9005e0088095001a00dc03a801308ca119c0018211000a32cc16088f3008a0ba400b84b1281a00949468023192e507c43e9036804b0b0400680750026119410880950022119c02280170186018421a803b0cf232c40328c0b08662f9431087050c7a225c3ed87aa80471e2c1b384392b35005e65985991b560094605840307021ae43c54011812a09a400680750026119c0018211000a32cc430803b0cf200442aa820703fe005c6d5802300a20264012804505d2079447b8b4d06ce1c141a6409999660034002805104d2004c03a8003086a4a9c1df895b03ba42dc246816f05c1014693580d3077d008e00680750422))))) (q (q (q (ReplayFast.packedGroup 6 0x4e37384c11b7a3b0c808900f200a05bc009402b84d2099c15e81c107ae0f54182802b0412083c02f808700a6018c33683ab10f2187c39940638756099c13481c1060a0af41eb83d50056082402983290bd20984043801101a621e47d2861f0826018a044d0591baa41ac76c822f20dd018e2e784b280a7022c31783ab0b8e237a015c26704d2070418283d507ae022c15e802b04320c9c3178ce28057099c13481c1060a0f5c15e8011040e02240e384e710f218cc029802b2da2187c19487330bd219b40ba82b101ee049c2d04053838e034c0448879002212ca015c3750591008e18483db07b2008a008c2670022018c256802b00a63b640088063095a014c06684af14fa41ac6ea90671e662fe4296906e80a7004403184ad147612bc015849500a603ec29590a9089255cc41b87db17ae435a07dc01100c612b451d802b007a12547c780fb07ed014e0088063095a28ec015803d092a0fec02980fb8056004403188370fb612b451d803d10ce3a7a029c01100c612b451d8495005600f41fd88370f5e0334257809b260e4ebc7a88d971e9a322c0b684511996495c14d810701fe002402987ef027606940fd40cd84d23c84134802b0022018c256803d275a3b0c257900b1fd614ac24a83f5147647d2031c90500560d8c19b8b43018a03542728e9300c62e2c2468011092a355c71582bf26ca354425589130c76178c73d4063920a00ac1b1833716862e2c2468011254e031422a8e931e2e38ac5fc8a5d0a423544255863a8057241407d801108fa03345ab81670056070c03188a68057004407d847d120a03345ab802b07aa059c2f68479073e0eb44d88029009245820b3c90501f6004423e80cd1e2e0d8c25e84c7128e2e2c0b3877b111e1ca4188402b920a03ec008847d019a0d8c19b80eb0422273c453802b040617b2015c01101f611f448280cd04220d8c07588a71e2e2e2c22b9281047a11ec23c84952dde00ac024884f1aa228ec1fb8837106620c43ed88990efe354478b8b570b9e0c4430f870d0e421c8c3678c2910164ec446a40cd8382010406680eb04d2084401481cd139e17b207dc10101f624140d580eb04d2119c9f089cf08c215245108205011a222a102c22316760d8a0d5c0fb0022070425d890503822d5c0ee831100220eb42e781ed08fe03dc30f84d881f7004448284ab095a18ec5ab8287120a0d8c19b831116ae18ec07582110446273c78b86cf01ee0094510884b043d037e5a182e88023099c008407f811a010c068401184d2004404680d10082034c1f789050612037c0e9807f047a088c10a88030e7e537418292f11d6633ec24c407f80220234068804106120eac0694011920a0c441b18f170d9e00445c5807f128e015c31387290157081444a87971c563a4c0d5407f920a0d8c1888f170d9e03ec482836300fe02ac108822301d60a9c5ab82f300220cdc4e783111e2e1b3c3738d052a3231ac02c8c05109610c46c68d510c3e080c30b85b705c50a9e00883111e2e1b3c19b8b5716761dac37380591b1a354430b86df05c502ae48283c506220d8c78b86cf0e0a2d5c1d582a706160d441a180ab102238ac3eb8590854f24145ab83ab1716004415e831106c63c5c367930b128e189c10282a7015638aa153c90500fe0af41b1833716ae0f5c153407f920a3c5c1b18337171642dc5a1836100fe016495386e706a6430a1b1c26926510d8685b89051b4a0c440088d510e4a324a172c77327fa0b92174c35314550706684800380820bec045822905d20eacb1c8c5f028a45a439f8743057a000c2f8805f04d9000e97281c1008208641b08227109a15dc267800286c3076c17d80c3011a005cacd81ca81170e7c045435f859a15da045c35506be064411495bd07420af439f83812ac61c4404585f30c060d8427482fb00863eac16d84b100521834007846102010d8618a835f032256f439f8381057a1c442fd822911822534184435f9a120d542bd85c706be142402193130912226c1c092090e921cfc3a5870318d60f7c13381ff108618dc1b083630a0e109c210810086c7155461085cf17ca28a4845909d1dde42841178dee86c3306c803435f86aa0c22166c4790836214426484f92a0a0b321a9c0d509c603121a6c5c30336492c33143398d8a57620ecc2e905f607641804335ab7e1ffc13682f5134d0cc610e8b3086571bbc4f143239166083c8e24307878a03aa176cec31fd614bc80842e586a2237a168c3b90d5a376215fce6f1cae38ac6b786e51c250a9e7fd95470c650a86052805510910a2e3c0910b11b65b4c27f42758a82326a11cca6f094a165a032cb4500c906d63c08304835f3b0c78082ed0da23bc20ccc2f1049e3e4484184830e750246940816480433bf4854952d210d00560cc8229075e1dbc40d865118f605fc2458491198a007c00a8021011a02446ac8647083657544714199835e0664a9e818a835f320c197915a833306640758675047e01e4106966304ce06d422d81ae836b1b9c3e48aa2835f03acb318267041a0664ab587c92652072a0ccc0eb0cea007c0cc88f301d603d40da861f03fe099c021815d2cc62eec932419981d619d411f841d0a861dac47996aa832715eca5a88e8831f378c4579430828705842bb40cf84d203ac164823924d61d2c47440698e2637fa028c06900a2) (q (ReplayFast.packedGroup 6 0x58422d842c827701fc30e9411000a0ab4135866f0eea2cea03fc675005e12ec0c5402f808600bc0698539001604e40288461027e344c15e831a805f01fc26682bd001604e40b1813b03aa0724007804303be00bc028826b05f61f240c98155086617142fe84ff02ea09e45bf416380fe00bc09c826b0086058a0c9c0050ae644c20b1c0510016001423084b307de11bc2cc81551eb20974829913082b7002c160815b167501fe03f813900a2002c2308349000a058c26284c708f6598c438895722b6059e1d28c7e82c70d240058015013609040ca82bd03ca1f543b1941a805f00bc0b184af00fd058e09c826b00a23b2417d8ec31fd6002c6de8435053a450441790d9201e00140528f6482770144230402f84d60bec7618dbd005e04e40288ebd0275055600283ef08de1664a5a890a827f00140c9413b801636f421a829d000a3fac7b2900f0c2645141fc41398016119c13582fb027240146de8ec302de0ba406280d511e612c4266900b0a4220ea09cc26b02721b9c15e8b3a8273049c479861d04d60af40218005286e3e444948f592d7e39842548cc90581049e233800b81f6002c2cd800b024e11546fd412788a6002a085c2f905fa307a03bcf91210609fc39d400b857a002c5b6839517520e1c2a981a9169e1724197400b96da042c02986c3163210ac00295e110461fa40058ba9020206a4b3181391fa5002e21580530d862c6408595e1104622a41c180fb053a0014005813b024e3e148108077189a37ca09dc42b001619ec029810b0d862c64af0882b09ba0ed43b286c70e7a1bbc5ca81a923962e82005c42b00a61b0c58c810b2bc2208c3f48235104e227c14e80050aa21b5c32e86950d2e01dc3e890d90cb6002c12a8f8880ef014c34b810b08561b0c58c95e110461fa4002813b04de01da09dc2992a860a5a09cc00502721814197815d020104e62e48604824f1cd419c40fba602014e029859f1a060014136835901f5041e1098f3281ff0e4c50e40fb80a603ce162807481df18945f940df800a3c5c0319192819b00146c18efd00c63aaa055c26b0025021e002826c80a72e9c029826b0642004a03bd6630201018e075829d0c521e0a029cba7000a3f9a009c1010482001400980eb2cc609bc2158ba90ec22db40858395127252f2009c0631fda004c0d4849500a5018e00981a9092a014c15e842b15ea018c045853a80c706a402fcd0322c1014e7b880051a0615f42b48a2d20c23e146f995a7214500ae7b8857c8027004c5d3857d00e5004e1eb81a9049e1b8c59684d90d5e1ac423d8592802309c414c86010fcd001613380050056004c1b18f170d9e0c42002c087002600ac02f848d06c6014c03183d507a20f14002849500222e2c5a190b7068e203c409881121da1eb43cb87d701562ffc03b8001128e002402786350272101c054828b0afe38941248f16815710d4015801316565c148ea8541254d021e05580130056017c246836300c60f14043834710261eb485a813f02323d147d6828f1cf502ae009802b1e2e017c246836300a6018c1d583ad078a001424a8011010e0d1c4078813102243b43cb87d71f2a3d1428a863b0b9e15fc5c58e2508ae3a4c000408780a6018c1e8805f0056004c5a14063805609a4133805f00262d0c07582af047a00443f1819a80bf017c029802b00c6077404394970b9d021e029805f0056004c17e836304460be40128b3a80c7001400980110971017e02f830b078a004c02982fd00560c441b182f305f2001424a8011057a3c5c5c586cf0686204c4088835112613d43948d51128e01245b583fd1229017e009805305fa00ac1888363057a3c5c5c5930b0d9e1c144a38b2b2446189c02b80aa80a7014c015c02b05524c2c133801300be35e4134938f01d60f144c08063010e10d41929006810f004c13382a904d2017c9c78d7900564c2c89680871cbe409c795802d1929021e009801104ce0aa4134805f271e35e4367802b261644b403382931e722b3479f40679c5639bc9de93de80c726043678705225a24dc0b9834710221f5c449932d08823ce2015c05f055209a4075826700560bfc1938329062a30344708a6b07b900ae15480eb06a2099c009805f225a09a49c7802b126e33d40b98a4280570aa412f805f04d203ac13380050afa15dc01582290b0a13bc141402b8d7e058c47888e10f463ff448085f30d0e2322002c02b000a017e15480eb073e3142002c0110056062c1338269000a004c26680df01d60f5c98581a90836019c174887500be4b1c2bb405f899a1f8c10791050dba15da015c0130056062c00282a9261603ac18a952a800b001415c818a800b0014029c0130057099c5ab400580260044002818b12321cbc26584c901e609a413380ef0ea2037c23080491ff9001615482b9235a082c075828502aa0f5c0028d46802f148451a401384ce09a40098309038203ac11182a9002e01447ae86e703822cea00bc26904ce004c18481c101d60aa410a82230422004468483090382073428f81db0bda00ac7ae849d2b36248c63580168057032c061802880273b3c009805104ce09a4015822301d6004426680531676457c170810080a700442668ec320223fac2978174802700ac075826704d2088c008801311121334233810080270c14009851d11f601140da870912a1) (ReplayFast.packedGroup 6 0x2bf497983bb0cc2036c597833d02a21aac04f83ad073e2f745988b5e813f027c1c6839916be0e8c5ee409f95fa392c04592e52a0e2d7a03ac03b026e01d41aa8ec3038216147ef83ad073e0bf43ab932880eb001419b92f3026e15cc15e923f000a0cdc9798573007609b403a809f1a123b3203ac0ab00ea0eb41cf968901dd02ae19e83ad2946424204fc5730076001419b826d1b92027c17a8ecd02da03144e880a91812290a04fcdc9057a00ec002833704da02ac766809f036d02ae6e490450a6a001421a80470b0a052408f958112be1b3c11b80ed083603da04fc3c5000a3b340b680c50152391c7188ac5061a203c1a0404f807609ac002922680731f5404f8279032a057c0f240358072031200dc03b049e010c04785c501d6002c2b9801b09fe50440028ef524620674055871f0d8600d401d8043011e03ac00585732462093424a84350342074443f804f019637242238e5e815700ec075800b086a02ac17a907d02863f1a076d04520523da468b8fba815709ac076401b807603ac00585730086023c2e2826b0bfa180c9e086af18d62c9c055828900362e34219854d01db1ea4065c03b0193005413c4035807603ac0058435053a00d40648e7f0fc243643cb888f01963c044838efc819704645ff8dea8193001406481191f0100d601d80eb001610d40d08005006a03240658d9c81930014755403587c603ac0058435053a21a43158e7f00ba436469d888f086a0324b568f01006a39c2064cdfb005a3a22055c08f0d5e00ec075800b0ae6010c2e2826b18d62c9c30185fd28221b0c1268495086a068400282bb121644dc076811105be124c05580eb001610d400280c91d5636747bd80cb82da0bda064c0eb001610d40648fb520fa3a24b4f9086819303ac00584350c22018c0f840ab800a0df2047c03b008609ac075800b002a001425c80c9011e0bf417a801907121c7c30c915b26f204ec15d408f84d603ac00281e90cd606641d2915b0576504459d807d85ae4042021c03b01d6010c0b0818a808700ec1358c4f01d60a74002857725e62cecb36403b9ff615f408a826b29be1d0c1d5803b1ff608a400a8005008602ac06581e703c208642bb82f50a6a195c2a4854500fa023c08d8dbd1cae00b47b2900f1f723ffc7f9823301e5046e21a811b05ae37fa08dc11b05ae42ba08dc0050236050c96f823710821e341f58f8c8287050c68b907e828700147bd411b9f9e08dc7e340f3823624d2065c229040e064415e88e08157010c08a8ffb000a09340558143080502ae08a8043049a093c1d5803b1ff608a40f382190aee1ddc2068d12808704541d5803b1ff608a400a8209041e5a1491882f5008e051470385f105ae257a01dc2bd00a208a400a80430186032c08a826b1ff6537c3a0830f007603cc14693ad067a09ca01dc0ab08c215dc06580c3044e00ea021c043022b0d54043404384d6010c06894df18de062a00ac01524e603aa00ac00b002a13340c580150b9212cc02884b881af0014a5f40c9a502116c25d40bf89be18da05ec33702b603aa01cc0b70faa03ac005855b000a02fc3b480bd0ae603e40ac8359009a09b41ca935d048200bc126882328361fa401c829704de598c08a865f09aa228c06b80c909ee1d7c0cc83348193054c075800b086a0a7400291f107824dec7b240bd817e07d40fe80eb001610d42ad8005021e0cfcad98825105620242bb82d5019202f49514161899a093c075800b000a598c33a865522b6255c1f496a902cd03c601c80f102ab02a406240f193a200e60788155007209ac3a681371d860bf47ef40f182aa00e41358dbd0206030201cc039015a02a454080f102fa03ac0058675099a01e4940841d08f615dc22d861f098503c601c80ad01522a0404d80eb001605f4940845b22c100e6075800b0072116c94081550ab605f40c5817507fa0ffc075928103ca03c4a2b819481e304dc057820306e2026c075800b000a07941e38825016e1ecc3b491ab067628449db814b01f2370406485ab056e23c407885d909f500e604d80eb001600e421a829d000a0584a618db5233a05e20b0c0eb001610d40b08dd526ca365a0b0c09b01d6002c01c8435053a00140b0906b233a3dda0b0c0eb053a002c21a80050bca4d947844155800a0cdc13680eb027e03ac0668337000a093c01282f100ee232a09fc02f001610d414e8005208a372472f802d1ede0a840178dc91cbe03342c1826b000a05b40aa88ca826b001433b40cda9a20334822826b000a04fc09a815580323b3209ac0cd1b924114126802f001610d40028203167604fc3618ecd173a0aac4af861100c63dba066c24f04d6002c21a800505e2155c03b81352122055436192bd00f61a740664155800a093c13582f100ee2cea09ac005049e09ac1788077005e2cec361800509ee1d4c03d80a9026a04dc71c8d6f17fa392200ccf91003209fc85c413f9b9200bc0058435053a001488a816d05423dba03fc07f055a19bc1358005049e1dd409dd411167501fe03f813b049e002c13582ad005e4de417e8ec312521a0433a90110e1a10d412687851fd60b6441c413b855a09ac017937905661d2c3a8800b000a4cc464290bb076600740b0836d049e24a4280869280ff0ab4159874b04d600bc005800500fe012ca088c6702764de499890bb1286))) (q (ReplayFast.packedGroup 6 0x88c07587b106360864184830506da067c8e58164801f003c01380eb053a001421a826d0042005471581411e124bbc6cb4015802a116c01093bd000a009c075829d005a36746ef8dff1cfe4364375402d805a0014013801508b60084075829d086a25b45e993bd000a219c88c87d121b2040c0528e38805b00145e98021086a37ec7448c011f11005601093bd000a009c007826d002a03ac14e8435147600cc023802d008641ac7449365015a2ac2023c02701d60a7400a802100660014007826d086a37546ff8c3705f2360a021c0eb053a00b4052804321b239a46d08e8c805b00147bb82f90059010e075829d02064672019d0451b9204d472f4021800a009c007801501d60a7421a8051147600cc02190451b92407c7b780210149010e21a8005004e03ac14e800f002a0144019826d07a6125402193651eed010e0078051000a009c13682f9007a10d4075829d002a00cc51d804320d60a4477e404387a612540178039a6ca3752017c0eb053a00ba019ca3b04da3cac0a08f091e66365c1e980a5092a2cca010c033278500560078005086a0e1400a805100423c946ea894d1b2e360c61b8dfe8043003c00a80511476009c075829d000a00847998f7720d600c4017d3c301490086007801500a228ec002802704da03ac14e8435005e00840a08949014a473c3f084e3006b20d470e4021886a4d9401380eb053a10d40078015005e30d42518497004230dc21a8027001e0054028802f147603ac14e8ab109c62524857402f870a00145a68f09129a00b67558c371f19005601380eb053a0e1400a800f000a3b948968d73014a436444787e10f2e20fc6ab8e2b277a267c68a810708b639ba00ac385001e009c075829d000a10d404d8293225a3c240168103233a35ca007c02701d600bc1358015001e03346de8e5701e2040c24f401b800a39547178e590c22018a007c26b004a001401380eb00720054007838504d6093c178807701e200bc59d8e56801f080c075807f04d60014055830318f6436c37f824d049e318416e82db121a4384b178093001e18dc0ce40158072009c135801b1b7a03ac0178043006a10d4023808f002a03ac00285c50f020c0c0eb804f2cc640447b28175032a040c0f6869d00c63952027c2ab055a04ac46d4047807209ac00d8ec3008e01ec808851b1ffd011e00d802704d603ac0178043000a28a4014826b0036005403e401b804e03ac017808f004e03ac01780430b8a16ac00a826b000a006c1d282f101ae35ec0f287d5025a0cac95e401b804e03ac0178043007209ac00289a72d0a011c03580d7009e4b1cadf82bb0036456c22d84b680d7093c126826b03223bdca228167121a0b6c1bc827b21c210947214047860600e6013826b01d600bc002804700d6010c01c80af03a2077406082f51af6013c2b981450712006c8c58ce4815f009c075802f011e01aa01cc039004e03ac017806b04d6023c0ee8fde8073009c075802f00d6010c02380af03a200e4060c0f50cea17b43a3401b804e03ac0178035002a090400d804e8073009c064806a803700e400d40af804e03ac017808e80d7011c01382fd015602bc07582fd04d6033417a80ab29422ebc03540af804e160c63d811d0aee106c13140ab81e201d613580eb005e04fc725406b8b9e168a026c8f521c9009e01382bd000a02ac035835b08be0d5c136807502b201345228b670152022c1cf83df03fe56fc59e8e57026e013405480051c72384c18682f51c9101d6035835b057a009c03a8025160901d6055806b0f8e009c03a80b7015e036c0ac804c816f29141c680c501aa0ba41e5834d147902be138838d015e1cdc33083b702a60392057c271030e0e3400282a518da1fcc0a58b35102e0d3c19682cb06c902ae01d8027151e05640354027857a01d401d8005004e03840608a570aee0d6c1368241012a299c1c7925304e2438c3f9409581822a1404580ab012a2a22055c70d0afe16bc2e78df702063a1a04ac0c101c202542718a80814719841dd87610de21fec929409581c2030426e8a83010711e478640278f8e009a037d3132ac62e5a013c02700d701d42bb402787320af403a8005086a156c361835b06ae09b42de824100d61d8403780a9014602bc0aa81f501f204dc0a9934d0346009c4b881b90f7e1cd43d9886b0a7e055c9f58176804f03e40fa876104820e640c48183004e020c3f6829704de0e7c989408382a61ed4462886d02ee1c6c9f587350a7d01be3b085bd07320a6c3f587ef0fda21ac3e188c5045606f40dd90730e3628e428d81f30e6a14f2035c2410b7a0e6407280b70106025404c80d50152304c1dd80db026e07dc0a987bb0f821cc4037806b0c021fb40c48183030a02c414a80dd0ef209bc44793130c820bf477e409f87321c743e28c1280eb00ec03a80e1018200142718a8102fa00a620d8d0d0db23b14338846107fa0ffc0ce865309fa00a203ac57300ea0ba406280d5057a27cc04f8a3306be28f40f78a45074628241c683ca813f035426e80c480eb1f1c2b9803b000a027c09b8075070a0e341cc953b06aa02ac06386a516ce3b0c0e085850d964de2063c2bd000a54ec01d855b04da022c1d18b05167a013406d833d1d8604cc9bc858505ea0604ac040ab96ca0e8c5f9409f97b60a8c3b280c70e9a1f1c00282bd06aa) (q (ReplayFast.packedGroup 6 0x2b7456b81530d361f2c56f9627073e01ba00bc0110d86005c450401b9b7a040c72b40178f4a004448f821d062a2abc2b08169029a053c6cb8109013a029c9884011800a006c13681a10022008c00d8017001e10d40548005009603ac14e8d5700ea0be485b835900da35ac8518e350162018a03ad4d11cbd012e0d080110046006c00b800f07a224dc1ad806c802f003c233808700960f440e080d3001e240c258807b06ce319400b959a8097171c069800f01d6119c1ff890309624234067821f2b35006e0118011001e068423384650c3a012c00d841d083e01d406985c7069212c43a3854728223084036909e80eb0044007826b004602a40d08081057a01d2040c0eb019a395a00dc011001e09ac01184350152068404f808101d603346de85330035027e007826b02720bec284803b01d60264045885904e20892040c011001e008c05482bd04d601d604c8ee30dce14cc17e80230022003c054807507322fca03ace5b1b9205cc7254023804603ac008800f015201d41358139001e1b9c05e8e5680eb01d4011870d0022003c21a80a90102355c04f800504da03ac08582eb016a42bc8518fcd1bf635f477e40b5a16e001405a8d5f1ad637fc5b78d60816b355c075829d000a02c40318e3881632a9c79887d121b2029471a86cd1c75027e5c58311254e3c5c36680de8103004400781a101a602043a1874b1b0a119a040c011001e0684069802301d6001449888e880eb008c008800f086a02a40d08583013e01d404080d30252119a03ac0eb034204e413580750a663b8c07f409f834202a4008802302fe160c075800f086a027c040826b00ea14cc1c98b86813f0014730829e810300144c0912d1dca24dc6ab8d790d9a018a011c3ad07461dbc008800f000a06849f68c7b02fe027c13683d9016202040118b5701a6171c09481c111ca4b02011c3d90ede1c9c37c86fb02fe31ec1d180228103003c3b787270df60e8c59b86f902fe31ec0b780b516ae008e3658e090102008a05ac1c10b5a0d9a058d12d0b5a3c9204fc3a30022027c058838d141102c62c1800f04d63494521409f8ede1c9c1d18011001e10d4054809f04d641140028ae9057a070417a8a6b12be02d49bc409f8ede1c9c63d8583074600440078005071a09ac1ef82bd03fe29ac19986a5018d01ee6328f2502de0d9a036c46517ca106c128819a80bf0af401d40118152004402986c300f2002c08083a32a56017c0368b57056a15f40e08355117d01b61d6807880bf09ac08081a9075a45a4074820100f614ca008c00b0076036c03c80a900be2ea41cc8011169e022c1cf809e80bf002c01d80db00a6068427280d900da017c05886010de222f448882a280bf139403c808b00da068408081a900a6002c00282a300be1a6410b898081632d3c27280b0816f217c8a640af813227a493989d10e1a00ec05b83a31411026604c89e90076001406a8661018a0ba41dd8a4514861d84057953b13fa1aac0518a09011603244e881ef03360b3451e40c9a036171451a8a3d0d321bbc0d38714815f03545228761018a0ba451c86a901462824045839f013e274480d85c5146a157c51e8699062d027e0549206813300ec06a80c506b61dcc04c89e9001e1ba43538a4501460e7c504409993d21dcc62f89d10ee6003c37486a701aa031401d80a9148a0e640518e5f0116282201dc30715e6026401d83a3160900ee04f8afd060e2bcc04c8a9500760e6452b8f7106aa0c545818aed0d3227cc19e90108077027c57e830715e60264097808b1cbe02a452b803b1ee240ecb418b02813f0c1c579839f013327cc04f8b05152a026409780af09ca2bd2057c355075a2bbcacf8a57071a009c0578b0309d640ea063d0051eba4de46de82fb1f9502be361835b152a014c01386e6813f2bbc04c809f015e3fec52b40af8ec24d3457e409f825e2a5458180af14ae027c57e40af86aa2c0c5778a95071e001401d83ab20763f7c973833d2a762bb204bc573064611f420d845d0db2426c1ff831e8047008c1d181eb06e5024e04b81d1028e051405580af24e63dc41ef85770e86031c20d85f10e8e024c26840c7812e003c0b240af812e003c0a280ab01d60e2467280c704da088c05740c781d60e246728097001e05140558267003202be3d88090812f0514055855b0262025c133840b005601e40758389003233940a580ad0f62326a056c28115663b2c8d589de812f02ac1368101038a074444188a7028e05145c08097239a06a204bc5f1012e388411d96a68157174c1ac83550faa003c055834b066e156c8ab85c9039502ae1ac80ab18f6174c7be8b810156174c13483590aee02b401484b70b8609ac9ca8276815b02ac2e9826906b215dc0bf90470b0a0bbc1aa8b810b9a1e6c30580ad015e17cc0ae848e815f09ac0ce8b4b090a09da056c3550b9a1e6c1ac857704d62e040cb814900920b3a055c35525b20d641a583370ab603ac0239156812717542e584870cad023e5e9924880ff003c0e5407d80f208b203dc72d02fe12bc3f14079801603aa035c4351b7a138c7f1404f84462d82023c00f0015010e1dc86ad111900ce012800f01d600b62bb807902c9005600780150043116c04880ea802b0054007843504da088c01281bf16c236f4a258fe2802b034c68485c7001e080c136821508c2) (ReplayFast.packedGroup 6 0x10c0758047066e0d641a58269008a013c005825b0faa23cc02884cd00da03ac1208c6516ea1a9c01a404fa84e018a022c045025205fc73080d0808f0904006801b0056010c028826d000a3734023404386aa0704184402b80360904015833705de09a41ac834b06aa42dc0758f31053a1f4486c8043009e509c031953d0395018e05b8abc809f003400d802b04d20d54075829d04820bbc85b8f310fa24364021822d1256013c155812503960ffc8468164809f08340b24043848235e489680a5179d00b61ac802d0ba500ae120826d000a00ac6e68043057a011e00e848080873734120826d000a03ac1e2942717a6401412288a10fae0c2c408807a8057006c021824106120034024826d000a00ac0758211183e2c9420181cb239a0592015c00d04820c240248093180604840158c5f242e406c172857708b61d04b62404380360904073800c806b079407b81ed2041006e12082eb04da0014179838505962f4c12287d71022006c37380351b7a3b0c802816f13d6010c15e80af2879010e002828104a6088c4ee89d91bae4df201ac6e7048209b400e83c5006a0c2c120826d000a228201ac341068606bc0b6817114fd0076002804e80370bac179801b00860eac120826d000a29440b58ec280370904175826d000a00d402183d7057a2284175801d0035010e0758241001a0bac13680050086116c048404384820bac01ec26d000a08b201ac24105d609b41618035001a116c12082eb04da00142bb95d703960904175826d000a0b340b24035848209b4161857c803b0074319400d848200d451d8269066e018c15e829d001a0b2c177834b06b2187c01e88670fa24364021804701021a44281891725e224a413e819d208e002c03540819d5a39ac05289fa808f018c0238127008e018c15e803506960d6402183370596119c035c2810de6043454d8ab31592277c31888070639011e031804715ad010e21a800b045900d6031824104da096460f82bd001a0b2c0358917006a0224120826d04b2001460f809704a600140408241147609143ec88350132010c3a78093002a173c98994a08133001477640898482018c1368259000a0af404440979b9a142a044ceed27590206140810d15362acc4ef8ecb2bc24b2418c406b80c60af4035824104da00146f68259153e3faa03fca9b015a05444ef406b80c609041368259057a0904136800500d627946de807103c501ae0028a9e80c70634031800d048200d40758f71038228ec63188670fb220d403f806b00ea509c450900480d707047b8806a80ff00d400680eb0382318c1208a3b10ce1f5c40887d9106a018c62f874104523dc41e28147061632e4699809300ea509c802807b80e60d0a03ac241126e26048968d19020e407a035c2410afa003c14081bf114201aa031c063048209b4985800500ea118c1164075848209b40028a510bf2094c03180350262156c4f487b7048203ac01a8c6b27fa1dccaa386dc80df45a463d94ca80c7003403180eb048209b4130861f00de001427783910dce509c81d4063848228ec1368261000a0c2c00684ef048a1f643eb8835102203ac1e283510c3e01bc1c894b700c501be3b78d0a80c7411402183430d9e4122021cdc9208a3f5c1f08fd0806b00341208308801b0bcc1758035001a119a01ac063001a00d41208a3b007a219c3ec883500860fdc9568495058e1472021c22d00a641840218fea80c74434006c2eb001a018c01a824104da00146f691f3092a0b1c06982e7038e074c34883ab042a25f2031c241147600f443387d90f2e1f443f28035001a026c1c282cb0c3e09b412980050502375403183d701160af41d583ad18a200ec0698a510cc2063c3fc87f30f86205c0378e7901320ca4193873312ba086c322864d096616ac84081ba80df2aa46988ba880c709041368005050203ac11684610d6e072c20d91cb2676165c56b400d806a29f412080871bea1e2424a80d30756090410a8435048237d464c9307092a003201ac2eb00c600d421a80830c3610d4120803d001e091c6f691f30fb220d403a8eeb00dd01d62ff88fd23b1018e01a8467006a018c24a846113ea39d4a2581f90111018e01a807f1baa090451d84b718e601d201ac063048228ec03d8081006a113c041cdc70f7100d6120803d10ce00d43ec40818a4605e4983407b80c6375403d8241010e44344ef407ba2863cf203ace6910f63e9a037c9fb15ee29ba031c241010e018c03793651bda34bc73a9569047101be0318241010e25bc3ec8797147601bc8368dd31fd23b5c9a2816d17fe0154125904d1eea574482b406f80c63fac76c8e69097e3752031ca7d089237d4abc930680970fc405d40238ee6008a021c6d520d5008e7fd83571d021acc80a80112c45007e35481530661006e1cf82e4802f005c00881650396006c00f88a1057a23e418a952b049a093c133852708fa215200fc0110036072c0b28017043a068404b8ad713d204dc012824d28222b94238801f0e8e0af401d80db00461fe400882810ec22b5c56e821d007619848a58de304de094c7c88aa1061a010c16892470dda2b7c557921100dd008e56e815315ae21bc40f85610d362abc0418ade802f004410e81a104da094c15e828102ca072c01d80af0cc20eec06d88af0fea1fe43fb886b103e006c00b8ae3012e)))) (q (q (ReplayFast.packedGroup 6 0x402c7b38ffe8013010c24a8035086a49e2003c0310086125401a8f310fa61dfc3ec879f0f2e1f443fe877b00360904028826d000a00340988059274e011c0819533000e002402b80b31fe63f1c83f907d0f8e1b3c69395710e021902021c04300a300d4120801b001a3b3c180404380aa010c018801b048209b451d800510ce1f643cb879f106a017402880430062090451d88670fb220d402e801b04da003421a8b6b0552090451d887b07d9017673484f51d1101560218031003609041368a3b1936001443393650fb239a43cb879f00a1010e0218241003609b400280730dce2b8a021c0310482006c136800504861f4c3bf87d90f3e1e5c3e8877b008610d422d8051008d010e00d8241006209b400282430fb21e7c3cb80550086014202acbd3001a006c1208301006a00c4136800504861f4c3bf87d7113201247468e891c92395c3678729259a39bc1e18b6b1cf60af41578513010a3a1a028c10306d254ca023ce891cde355c68a4045a7f6019a021c435045900fe60f803a807b186c222843a806f090400d826d000a138201ac24100360034182402f848200f400dc02f18561f5c44c804500360be46e48dff006a02ac6f9844d1bf500d66ff800d1b6237dc01b80690bbd006e022802f18561f6441a803f0c36006c6c180351be6149488683f8806b0d5401580451b0600bc61587d9106a006c6ff804300690116022802f18561f6441a801b06aa09a4023910d0f72014409882f91402048c422807500aa34647c68257215d015624a92971cca30c42c6860300c90146017801b008e44340414047808a00bc00d804705f202ac24a89f512ca31d2023c355005609a402284950036003418183d31b6a276cabc4045805e30ac3ec88351a3a3ef4b30802f86aa006c6ea82691eee41ac0188241147600ba021c01b06b2003418183d3092a4c1c68e852313f610d413a8578806b05e45b4401b801a0904134801b0086011401a8dc9008e25340ec8bd31e4a346c12287d10fca00346d88de5274236a2023cdc91bf6014400686151b6237cc6fb85ef0102360a01ac0432202006c0068043008a00d4822805104d20d547e68f89214642a477e811700aa05bc0d8852111221b6c21a8078808b12c494f8302806b010c88082690036010c028932d0fb21e5c02287ad0fa243641aa804708b200d40b7813d10323e1a01ac0351d55011e134804300a24cb43e890d906aa011a022cecd1ede018481d4043808637ec120801b008644b4134835906aa0cdc00694e50fae226440e93bd1b3a35bc6d8807b026237fc02280ab1be6114c5b740459bfe1a146e48df70e5a06cc034839d0736343c132835d02f61b82021c01b04d200341208031008635e412187d90f3e3a247c48055008a428c5e988d0808b01140558302808b3a2482290a90366129c08180b8808709a499687d90fa61e5c3bf8043092a011403d806b24f2017402dc35900d901160218495265a1f4c3bf87d711321f643cb87d10ef6006c134800d00b20c0c055896d00b60112021d32d0fa61dfc3ec879f0f2e006c13480630086006c055807b801a006c1814043803609a4021807a8103148464e407ba65a1f4c3bf87d90f3e1e5c031c61500d6018c14983e700bb01747c2406b9d063a346508e3880874cb43e9877f0fae22643ec87970fa21dec00d826900860114035805d1f0d01ae134801b265a1f643cb806306aa00ac0d98103011d018e7b7805d80aa016e22b9532808b18540188e5f1d1a3a1c68a84771cde0f0c73d404386aa00ac7528416803709a41aa82f900360144075829d008637ec6ff8d831be6114c78e4043801a00c479887d90f5a1e5c021804521463f344668efc808b3e2c8528f0100aa11549a8404380623cc43ec87970fa243640528f8500c6356c755401b85f2090485b8f310fae226400d8043001a37fc6fd8d831b624c646f94043803637ec1aa802b00360be412090b71e621f4486c8bd304d2003402184951b6201646ce8d6f1b06377c08b83e300ba39fc6839109053a36a4ab18de480870d54015855b00360be412090b71e621f643d687d10ffa1f6c5e9838504d200341188dff1b3a35bc6c18db10c52045c89e91710d0a016c1898df7008612ac6f283e512b225a43e7810501fa192c32483b680872dcc5d18a2a80370be412090b71e621f4c3bf87d90f2e1eb43e890d9001a010c03d82f90035010e021849505f2090485b8f310fb21e5c1348059008a3a244b6907d087e54ca022c043092a01641aa802b05f2090485b8f3117a609a4022806b13b63aac7bd811707c62f44050933c80d71f4c3bf87d121b20cdc0068eb91ec23f1c98280a507c62f44539933d2446088407181130141010e17c8241216e3cc43ec87ad001a010c035807ba1463f3477e88cd215d01ae02182f9048242dc79887d30efe1f643cb87d121b2006e13483550036018e7c68f0100c2429a00dc01b1ab6011e01a8f8480870d5401580470085011617c8241216e3cc43e890d90089016e29692e2808f0be412090b71e621f643cb87d10ffa43645e980471dfa3a24857810310f645c44ac8fb506ba456c843404788ae0114081805b2a6501161348355006a38e2021c35505f2090485b8f310fa24364134800d1f9a3d8401ac2d3014900ae007807880373aac6508ef2801b0904006801b0056) (q (ReplayFast.packedGroup 5 0x2c136800505a600e4a08803f00623bb2015c24d04ce3e44015824f004201049548527005e02fc01e402daa8e00b200cc0190075011e14e80ae800300046cb4045853a1e2a021ce6100750106494803a807b2e6401d4039939e00ea01bd6af007500d6b5f803a80634a1c01d402f84fe00ea016c29d0c6500ae7ac803a804350dc01d401ba50200ea006c0011d3d002600180090066000c00486e7001a099c07583b1049e0bc403b801b16c20d1400886588037000c373801580da4012006c00d000600241d8801480130024075801b001e000c56b826705e2093c03b82fd00423bb417640218036003c010401b8012000c37380eb04ce0bc41278077003500765b0804e80370bc417e8b3b1ab90026000800304da0014004800d0ae603ac1118211042a08f460f801d15ae006c0e785dd292e173c46d8f28803715cc136800500362a7c005401d88b608fc0b2401b8002162c182400d9b9a0022005c0011e410026000800304da00141118b611e41001e0008f4a80070d54001802b005a03aa001c355000209ac7a5835901d6016c005943c8003090400d8001001a0c0476783048003001c0018241003609b4002800102f22b3a003c0030002125401784350071000e00182bd0011000e00180070482006c13680050002003483a941f1be50026120801b04da00140008dbd04463bb2003c45b005d000e00d8003048209b400284650459000e001800102f2000c000804b1ba9000e120801b04da00140e58241003609b4006830500920c040008dbd005e0ff400281cf02ca030436c80eb09b22994450400180360004001824104da443403986e708ce0152001c009006a010c24a801b048209b4003804128f2000c0a287cd04461ec2003c0310002090451d88670fb220d400d8009000e00d4021800d003a1ee4a258af7092a392474693fb0d0a447c28b8e871cf607e473a401d8482003400d830104da001424a8feb1f8a41ac83786850d9e22b4467870d0b721b7c8334009800e00d42ad800100861254098801b048209b4002800900824a7ca3c8003039a03442cc8223042a02342ee807f0e5615cc00e4009806200041208a3b10ce1f4c3bf87d9106a001c004803715ee09040228e88806f41ac8378729209d00260188001048228ec43387d30efe1f443bd801b04da00148078feb007a3fca003c037008500060218031003609041368f31000a01443ec87d30f2e1dfc00380730dce00240238001020606b2000ce891d0619040b984e3000101560028ac8808f002400d8043006a001c03980311e621f5c44c824104da001400683010092403c7dc90052022349c35185b90a1a) (ReplayFast.packedGroup 4 0x1a9c547800300220384051809514cd00260df8009284e000c0048ae300be08b40238001200a22840038267001a537c1d587412be2258c19982f5134e030c0e5400d80060a0406d8661077629440068ae5075a01ba004c00300be08b402380010046002400340018002000c01380fa8017004453c84e501c100060008267001615f40058165039600a42bb400d80060a043b2953b062a2b7400f8aae801708b40df8009849a000c7fd8a5102ca072c00b94110b8e1d1a000c0870006002402f8003001a0704000822929be0eac04981470e8215dc90b90cb1a662f247df8558800300041368253001627a40b481bf000627a449e8a510502198406d88af11421fe418a8561155d00364f48001001605b4006400980061b0c004802700a50026001805f04da27a400480031ff61dcc016400980063fec5288357026e0032001c003003201f400d8009001e005200dc0090032120400482d300fa006400d80330039006e01b8a288033002405e957700131b9c00c802f049a01f40048cd90ae6003c572800905a600845fd801b02c900860078ced15ae00840498d0129a23f5a010cb7d0605006603e8019001e1b9a00cc6e7005e01f400482d31dda09341338cd9282200847c880190056408caa780351992116c8ad8c6b0086013425b846a805f))) (q (ReplayFast.packedGroup 2 0x2fcc661903b05ea0e3c1d08b648027000c54780e1151a1b2419e8a67062a296a007c003075601cc546400b801a15a4001800900be0004029800b01aa289431c90a28017000c00592730756003c00980711be5003e0018045011624da006c00300120044000805f0d86454401291e50ee63fec02985e911d6) (q (ReplayFast.packedGroup 1 0x3734039810e800b000c004800100be0034005806d0006011c0088003200a00140039273075a2a3419e806f14b5001e8028007001e004c0398003200a) (ReplayFast.packedGroup 0 0xc1aa8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38245 : (runProg 6 (evenMask 217) (s38245,get4 s38245 0) p38245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h54 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h122
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R Z7677 u122 122),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R Z4989 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1754,(R Z5962 u68 68),Z1754,Z1754⟩,⟨(R u113 Z2533 113),Z6884,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3747,(R (R Z7810 u54 54) u118 118),(R u1 Z201 1)⟩,⟨Z1069,(R (R Z5161 u48 48) u112 112),Z1069,Z1069⟩,⟨Z1906,Z6194,Z1906,Z1906⟩,⟨Z2912,(R Z7028 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z364,(R Z4118 u76 76),Z364,Z364⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5503 u48 48) u112 112),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R Z2131 u106 106),(R Z6558 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z7172 u54 54) u118 118) u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4761 u106 106),Z618,Z618⟩,⟨Z1497,(R (R Z5739 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2300,(R Z6744 u68 68),Z2300,Z2300⟩,⟨Z3321,(R (R Z7386 u54 54) u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R Z7696 u122 122),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),(R Z5012 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1799,(R (R (R Z6022 u54 54) u68 68) u118 118),Z1799,Z1799⟩,⟨Z2594,Z6907,Z2594,Z2594⟩⟩,⟨⟨Z251,Z3830,(R Z7845 u122 122),Z251⟩,⟨(R Z1150 u24 24),(R (R (R Z5348 u48 48) u86 86) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1933,Z6280,Z1933,Z1933⟩,⟨(R Z2987 u26 26),(R Z7052 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5621 u48 48) u112 112),Z1369,Z1369⟩,⟨Z2149,(R (R Z6622 u54 54) u118 118),Z2149,Z2149⟩,⟨Z3213,(R (R Z7236 u54 54) u118 118),Z3213,Z3213⟩⟩,⟨⟨Z671,(R (R Z4845 u48 48) u112 112),Z671,Z671⟩,⟨Z1529,(R (R Z5779 u48 48) u112 112),Z1529,Z1529⟩,⟨Z2342,(R Z6782 u68 68),Z2342,Z2342⟩,⟨Z3380,(R Z7441 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R (R Z7728 u54 54) u118 118),(R u65 Z66 65)⟩,⟨Z864,(R (R (R Z5051 u48 48) u76 76) u112 112),Z864,Z864⟩,⟨Z1826,Z6080,Z1826,Z1826⟩,⟨(R Z2672 u20 20),Z6941,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5371 u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1989,Z6434,Z1989,Z1989⟩,⟨Z3068,Z7114,Z3068,Z3068⟩⟩,⟨⟨(R Z484 u26 26),Z4534,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5652,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2217,(R Z6690 u116 116),Z2217,Z2217⟩,⟨(R u127 Z3249 127),(R Z7271 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R (R Z4894 u48 48) u112 112),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5817 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2370 u48 48),(R Z6830 u68 68),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3455,(R (R Z7586 u54 54) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,(R (R Z7761 u54 54) u118 118),(R u65 Z127 65)⟩,⟨(R u84 Z952 84),Z5127,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6136,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6991 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3986 u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1273,(R (R (R Z5412 u48 48) u86 86) u112 112),Z1273,Z1273⟩,⟨(R u40 Z2043 40),Z6480,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7149 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4694 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1455,(R (R Z5698 u48 48) u112 112),Z1455,Z1455⟩,⟨Z2246,(R Z6715 u68 68),Z2246,Z2246⟩,⟨(R u63 Z3266 63),(R (R Z7330 u54 54) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,(R (R Z4943 u76 76) u86 86),Z718,Z718⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5853 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6857 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3505,(R Z7642 u122 122),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R Z7682 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1761,(R Z5984 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2537 113),Z6889,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R (R (R Z7817 u54 54) u118 118) u122 122),(R u65 Z225 65)⟩,⟨(R Z1074 u86 86),(R (R Z5183 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1913,(R Z6222 u116 116),Z1913,Z1913⟩,⟨(R u113 Z2952 113),(R (R (R Z7034 u54 54) u116 116) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4162 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5589,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2137,(R (R Z6564 u54 54) u118 118),Z2137,Z2137⟩,⟨(R u127 Z3166 127),(R (R Z7186 u54 54) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4788 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R (R Z5749 u48 48) u112 112),Z1503,Z1503⟩,⟨Z2318,(R Z6749 u68 68),Z2318,Z2318⟩,⟨Z3326,(R (R (R Z7395 u54 54) u116 116) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R Z7704 u122 122),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R Z5020 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1809,(R (R Z6028 u68 68) u122 122),Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z6914 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z261,Z3847,(R (R (R Z7849 u54 54) u116 116) u118 118),Z261⟩,⟨(R u88 Z1156 88),(R Z5353 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1942,Z6299,Z1942,Z1942⟩,⟨(R u63 Z3024 63),(R Z7065 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4354 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R Z5625 u106 106),Z1382,Z1382⟩,⟨Z2153,(R Z6628 u122 122),Z2153,Z2153⟩,⟨(R Z3226 u122 122),Z7244,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z682,Z4863,Z682,Z682⟩,⟨Z1536,(R (R Z5785 u48 48) u112 112),Z1536,Z1536⟩,⟨Z2347,(R (R (R Z6791 u54 54) u68 68) u118 118),Z2347,Z2347⟩,⟨Z3413,(R (R Z7459 u54 54) u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3666,(R (R (R Z7732 u54 54) u118 118) u122 122),(R u65 Z70 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5055 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u40 Z1830 40),(R (R Z6095 u54 54) u118 118),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2717 49),(R (R Z6969 u54 54) u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z288,Z3879,Z288,Z288⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5380 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2024 u104 104),(R (R Z6443 u54 54) u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3080,Z7123,Z3080,Z3080⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4574 u48 48) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u90 Z1421 90),(R (R Z5659 u48 48) u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2224,(R Z6698 u122 122),Z2224,Z2224⟩,⟨(R u127 Z3253 127),Z7283,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,(R (R Z4905 u76 76) u86 86),Z706,Z706⟩,⟨(R Z1628 u24 24),(R (R Z5832 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2394,(R (R (R Z6837 u54 54) u68 68) u118 118),Z2394,Z2394⟩,⟨Z3462,(R (R Z7621 u54 54) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3718,(R Z7765 u122 122),(R Z139 u68 68)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5136,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R (R Z6999 u54 54) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4014,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,(R Z5417 u86 86),Z1287,Z1287⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6490 u122 122),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R Z3122 u116 116),(R Z7160 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z573,(R (R Z4710 u48 48) u112 112),Z573,Z573⟩,⟨Z1471,Z5708,Z1471,Z1471⟩,⟨Z2256,(R Z6721 u68 68),Z2256,Z2256⟩,⟨(R u63 Z3273 63),Z7344,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z722,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z722,Z722⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5863 u48 48) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2514 49),(R (R Z6871 u68 68) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3528,(R Z7649 u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,(R (R (R Z7687 u54 54) u118 118) u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z5003 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1774,(R Z5992 u68 68),Z1774,Z1774⟩,⟨(R u49 Z2543 49),(R Z6898 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R Z7837 u116 116),(R u65 Z233 65)⟩,⟨Z1084,Z5190,Z1084,Z1084⟩,⟨Z1922,(R (R Z6228 u54 54) u118 118),Z1922,Z1922⟩,⟨(R u113 Z2958 113),Z7041,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R Z4262 u86 86),Z406,Z406⟩,⟨Z1349,Z5599,Z1349,Z1349⟩,⟨Z2141,Z6580,Z2141,Z2141⟩,⟨Z3189,Z7197,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R (R Z5757 u48 48) u112 112),Z1510,Z1510⟩,⟨Z2328,(R Z6756 u68 68),Z2328,Z2328⟩,⟨Z3352,Z7412,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R Z7720 u116 116),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5029 u76 76) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,Z6050,Z1815,Z1815⟩,⟨(R u113 Z2634 113),Z6921,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z267,Z3860,Z267,Z267⟩,⟨(R u88 Z1162 88),(R Z5361 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1968,(R (R Z6342 u54 54) u118 118),Z1968,Z1968⟩,⟨(R u127 Z3049 127),Z7072,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4470,Z459,Z459⟩,⟨Z1390,(R Z5636 u106 106),Z1390,Z1390⟩,⟨Z2158,(R (R Z6668 u54 54) u118 118),Z2158,Z2158⟩,⟨(R u63 Z3232 63),Z7253,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z690,(R Z4869 u106 106),Z690,Z690⟩,⟨(R u90 Z1545 90),(R Z5797 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2355,(R (R (R Z6816 u54 54) u68 68) u118 118),Z2355,Z2355⟩,⟨Z3432,(R (R Z7484 u54 54) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3689,(R (R Z7746 u54 54) u118 118),(R u1 Z89 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1834,Z6102,Z1834,Z1834⟩,⟨(R u113 Z2743 113),Z6977,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3883,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1259 u26 26),(R Z5388 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2029,Z6454,Z2029,Z2029⟩,⟨Z3087,Z7131,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z518 15),Z4610,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1427,Z5670,Z1427,Z1427⟩,⟨Z2235,(R (R (R Z6703 u54 54) u116 116) u118 118),Z2235,Z2235⟩,⟨(R u127 Z3257 127),(R (R (R Z7290 u54 54) u116 116) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,(R (R (R Z4917 u48 48) u76 76) u112 112),Z710,Z710⟩,⟨(R u88 Z1643 88),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R Z2398 u112 112),(R Z6844 u68 68),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3488,Z7633,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3725,(R (R Z7774 u54 54) u118 118),Z159⟩,⟨Z1025,(R (R Z5144 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1893,(R Z6158 u116 116),Z1893,Z1893⟩,⟨(R u127 Z2849 127),(R Z7008 u122 122),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4034 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1319 90),Z5455,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2104,(R (R Z6526 u54 54) u118 118),Z2104,Z2104⟩,⟨(R u63 Z3128 63),(R Z7164 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z581,Z4730,Z581,Z581⟩,⟨Z1481,Z5716,Z1481,Z1481⟩,⟨(R Z2263 u48 48),(R (R Z6730 u68 68) u122 122),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3295 127),(R Z7352 u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4956 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,(R (R Z5870 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2525 113),(R (R Z6875 u68 68) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3536,(R Z7657 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,Z7692,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,(R Z6012 u68 68),Z1789,Z1789⟩,⟨(R u49 Z2550 49),Z6902,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z244,Z3823,(R (R Z7841 u116 116) u122 122),Z244⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5341 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u40 Z1926 40),Z6256,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2977,Z7048,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,Z5607,Z1362,Z1362⟩,⟨Z2145,(R (R Z6596 u54 54) u118 118),Z2145,Z2145⟩,⟨Z3200,Z7227,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4809 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,(R Z5769 u106 106),Z1520,Z1520⟩,⟨Z2338,(R Z6774 u68 68),Z2338,Z2338⟩,⟨Z3359,Z7429,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R Z7724 u116 116),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1821,Z6062,Z1821,Z1821⟩,⟨Z2664,(R (R Z6930 u54 54) u118 118),Z2664,Z2664⟩⟩,⟨⟨Z271,Z3866,Z271,Z271⟩,⟨Z1171,(R Z5367 u86 86),Z1171,Z1171⟩,⟨(R (R Z1974 u104 104) u118 118),Z6412,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3057 127),(R (R Z7105 u54 54) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4506,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1400,(R (R Z5647 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2210,(R (R Z6682 u54 54) u118 118),Z2210,Z2210⟩,⟨(R u63 Z3241 63),(R (R Z7263 u54 54) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,Z4878,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5807 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2365,(R Z6825 u68 68),Z2365,Z2365⟩,⟨Z3439,(R (R Z7576 u54 54) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3696,(R (R Z7757 u54 54) u118 118),(R u1 Z100 1)⟩,⟨(R u84 Z948 84),Z5116,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1838,Z6120,Z1838,Z1838⟩,⟨Z2806,(R Z6981 u122 122),Z2806,Z2806⟩⟩,⟨⟨Z300,(R (R Z3959 u48 48) u112 112),Z300,Z300⟩,⟨(R u90 Z1265 90),(R (R Z5400 u86 86) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u40 Z2036 40),Z6472,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3094,(R (R Z7135 u54 54) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z531 15),Z4646,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5680 u106 106),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2241,(R (R (R Z6711 u54 54) u118 118) u122 122),Z2241,Z2241⟩,⟨(R u127 Z3261 127),Z7296,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z714,(R (R Z4939 u76 76) u86 86),Z714,Z714⟩,⟨(R u88 Z1649 88),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6850 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3495,Z7638,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3732,(R (R Z7792 u54 54) u118 118),(R Z166 u20 20)⟩,⟨Z1048,(R (R Z5153 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1899,(R (R Z6164 u54 54) u118 118),Z1899,Z1899⟩,⟨Z2859,Z7022,Z2859,Z2859⟩⟩,⟨⟨Z353,(R Z4050 u76 76),Z353,Z353⟩,⟨(R u90 Z1326 90),(R (R Z5484 u48 48) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2121,Z6536,Z2121,Z2121⟩,⟨(R u127 Z3151 127),(R (R Z7168 u54 54) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z588,(R Z4741 u76 76),Z588,Z588⟩,⟨Z1491,(R (R Z5728 u48 48) u112 112),Z1491,Z1491⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6737 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3317,(R Z7361 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z738 15),(R Z4982 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1736,Z5914,Z1736,Z1736⟩,⟨(R u113 Z2529 113),(R (R Z6880 u68 68) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3542,(R (R Z7665 u54 54) u118 118),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,Z7678,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R Z4990 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1757,(R Z5964 u68 68),Z1757,Z1757⟩,⟨(R u113 Z2534 113),Z6885,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R (R Z7813 u54 54) u118 118),(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),(R (R Z5168 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1907,Z6196,Z1907,Z1907⟩,⟨(R u49 Z2920 49),(R (R Z7029 u54 54) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4126 u86 86),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5504 u48 48) u112 112),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R Z2133 u106 106),(R Z6559 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),Z7177,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4764 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1499,(R (R Z5743 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2303,(R (R (R Z6746 u54 54) u68 68) u118 118),Z2303,Z2303⟩,⟨Z3323,(R Z7387 u122 122),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,Z7701,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),(R (R Z5014 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1800,(R (R (R Z6023 u54 54) u68 68) u118 118),Z1800,Z1800⟩,⟨(R u49 Z2595 49),Z6908,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z255,Z3832,(R (R (R Z7846 u54 54) u116 116) u118 118),Z255⟩,⟨(R Z1151 u24 24),(R Z5350 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z1935 40),(R (R Z6286 u54 54) u118 118),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2989 u26 26),Z7058,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4302 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,Z5622,Z1370,Z1370⟩,⟨Z2150,(R (R Z6623 u54 54) u118 118),Z2150,Z2150⟩,⟨Z3219,Z7239,Z3219,Z3219⟩⟩,⟨⟨Z676,(R (R Z4855 u48 48) u112 112),Z676,Z676⟩,⟨Z1530,Z5782,Z1530,Z1530⟩,⟨Z2343,(R Z6783 u68 68),Z2343,Z2343⟩,⟨Z3395,(R (R Z7442 u54 54) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R Z7729 u122 122),(R u65 Z67 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5052 u48 48) u76 76) u112 112),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1827,Z6084,Z1827,Z1827⟩,⟨(R Z2673 u20 20),(R (R Z6944 u54 54) u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z282,Z3876,Z282,Z282⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5372 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2003,Z6436,Z2003,Z2003⟩,⟨Z3071,(R (R Z7116 u54 54) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4538 u48 48) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5653,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2218,(R (R Z6694 u54 54) u118 118),Z2218,Z2218⟩,⟨(R u127 Z3250 127),Z7279,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,(R (R Z4898 u48 48) u112 112),Z703,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2382,(R Z6834 u68 68),Z2382,Z2382⟩,⟨Z3456,(R Z7594 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R Z7762 u122 122),(R u65 Z128 65)⟩,⟨Z960,Z5128,Z960,Z960⟩,⟨(R (R Z1868 u68 68) u116 116),Z6138,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2826 63),Z6995,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3998,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R (R (R Z5413 u48 48) u86 86) u112 112),Z1274,Z1274⟩,⟨(R u40 Z2046 40),(R Z6482 u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7150 u54 54) u118 118),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z557 79),Z4702,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,(R (R Z5702 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2250,(R Z6718 u68 68),Z2250,Z2250⟩,⟨(R u63 Z3268 63),Z7332,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z719,(R (R Z4944 u76 76) u86 86),Z719,Z719⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5857 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6858 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3506,Z7646,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3578,(R (R Z7683 u54 54) u118 118),(R u1 Z11 1)⟩,⟨(R u79 Z749 79),(R Z5000 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1762 u106 106),(R Z5986 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2538 113),Z6891,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,Z7833,(R u65 Z226 65)⟩,⟨Z1075,(R (R Z5187 u48 48) u112 112),Z1075,Z1075⟩,⟨Z1918,(R (R Z6225 u54 54) u118 118),Z1918,Z1918⟩,⟨(R u113 Z2953 113),(R (R Z7035 u116 116) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4170,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1341,(R Z5591 u106 106),Z1341,Z1341⟩,⟨Z2138,(R Z6566 u122 122),Z2138,Z2138⟩,⟨Z3175,(R Z7187 u122 122),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z634 15),(R Z4789 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨Z2319,(R Z6752 u68 68),Z2319,Z2319⟩,⟨Z3327,(R (R Z7396 u116 116) u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z7708,Z35⟩,⟨(R u79 Z792 79),(R (R (R Z5025 u48 48) u76 76) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1812,Z6030,Z1812,Z1812⟩,⟨(R u49 Z2610 49),(R (R Z6915 u54 54) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z262,Z3848,(R (R Z7850 u116 116) u122 122),Z262⟩,⟨(R u88 Z1158 88),(R Z5354 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1955,Z6303,Z1955,Z1955⟩,⟨(R u63 Z3025 63),(R (R Z7066 u54 54) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4426,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1387,(R (R Z5628 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2154,Z6656,Z2154,Z2154⟩,⟨(R Z3227 u118 118),(R (R Z7246 u54 54) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z686,(R (R Z4864 u48 48) u112 112),Z686,Z686⟩,⟨(R u90 Z1538 90),Z5788,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2348,(R Z6808 u68 68),Z2348,Z2348⟩,⟨Z3417,(R (R Z7466 u54 54) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,Z7736,(R u65 Z71 65)⟩,⟨(R Z889 u26 26),(R Z5056 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u40 Z1831 40),(R (R Z6096 u54 54) u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2719 49),Z6971,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨Z1235,(R Z5381 u86 86),Z1235,Z1235⟩,⟨(R Z2025 u104 104),(R (R Z6444 u54 54) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3082,Z7124,Z3082,Z3082⟩⟩,⟨⟨Z512,(R (R Z4576 u48 48) u112 112),Z512,Z512⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5661,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2225,(R Z6700 u122 122),Z2225,Z2225⟩,⟨(R u127 Z3254 127),(R (R Z7285 u54 54) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z707,(R Z4908 u76 76),Z707,Z707⟩,⟨Z1629,(R (R Z5833 u48 48) u112 112),Z1629,Z1629⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6839 u68 68),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3463,(R (R Z7625 u54 54) u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z146,Z3719,(R (R (R Z7766 u54 54) u116 116) u118 118),Z146⟩,⟨(R u88 (R u84 Z1007 84) 88),Z5137,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1874,Z6152,Z1874,Z1874⟩,⟨(R u127 Z2841 127),(R Z7000 u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4026,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1315 90),Z5434,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2083,(R Z6492 u122 122),Z2083,Z2083⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7161 u54 54) u118 118),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z577,(R (R Z4711 u48 48) u112 112),Z577,Z577⟩,⟨Z1478,(R Z5710 u106 106),Z1478,Z1478⟩,⟨Z2257,(R Z6726 u68 68),Z2257,Z2257⟩,⟨(R u127 Z3291 127),Z7347,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z723,(R (R Z4950 u76 76) u86 86),Z723,Z723⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5864 u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2515 49),(R (R (R Z6872 u54 54) u68 68) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3530,(R (R Z7650 u54 54) u118 118),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3586,Z7688,(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z5004 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1786,(R Z5994 u68 68),Z1786,Z1786⟩,⟨(R u49 Z2544 49),(R (R Z6899 u54 54) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3797,(R (R Z7838 u54 54) u118 118),(R u65 Z237 65)⟩,⟨Z1093,Z5192,Z1093,Z1093⟩,⟨Z1923,(R Z6230 u122 122),Z1923,Z1923⟩,⟨(R Z2961 u122 122),Z7043,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4270 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5601 u106 106),Z1355,Z1355⟩,⟨Z2142,Z6584,Z2142,Z2142⟩,⟨Z3196,(R (R Z7200 u54 54) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R Z4797 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,Z5759,Z1514,Z1514⟩,⟨Z2329,(R Z6758 u68 68),Z2329,Z2329⟩,⟨Z3353,(R (R Z7421 u54 54) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R (R Z7721 u54 54) u118 118),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z6052,Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6926,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨(R u88 Z1165 88),(R Z5363 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6343 u54 54) u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z3050 127),Z7077,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z460,Z4475,Z460,Z460⟩,⟨Z1392,(R Z5637 u106 106),Z1392,Z1392⟩,⟨Z2160,(R Z6670 u122 122),Z2160,Z2160⟩,⟨(R u63 Z3234 63),(R (R Z7255 u54 54) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,(R (R Z4872 u48 48) u112 112),Z691,Z691⟩,⟨(R Z1550 u86 86),(R (R (R Z5798 u48 48) u106 106) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2356,(R Z6818 u68 68),Z2356,Z2356⟩,⟨Z3434,(R Z7485 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3690,Z7754,(R u1 Z90 1)⟩,⟨Z917,(R Z5085 u86 86),Z917,Z917⟩,⟨(R u40 Z1835 40),Z6108,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2744 113),Z6978,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3885,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1260 u26 26),(R Z5389 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u40 Z2031 40),Z6456,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3089,Z7132,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z519 15),Z4618,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1429 84),Z5671,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2236,(R (R (R Z6704 u54 54) u116 116) u118 118),Z2236,Z2236⟩,⟨(R u127 Z3258 127),(R (R (R Z7292 u54 54) u118 118) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z711,(R Z4918 u76 76),Z711,Z711⟩,⟨Z1645,(R Z5841 u106 106),Z1645,Z1645⟩,⟨(R Z2399 u106 106),(R (R Z6845 u68 68) u116 116),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3489,Z7634,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3726,(R Z7784 u116 116),(R Z162 u20 20)⟩,⟨Z1026,Z5146,Z1026,Z1026⟩,⟨Z1894,(R (R Z6161 u54 54) u118 118),Z1894,Z1894⟩,⟨(R u127 Z2850 127),(R Z7013 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4035 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1320 90),(R (R Z5460 u48 48) u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2107,(R (R Z6528 u54 54) u118 118),Z2107,Z2107⟩,⟨(R u63 Z3137 63),(R (R Z7165 u54 54) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z585,(R (R Z4735 u76 76) u86 86),Z585,Z585⟩,⟨Z1482,(R (R Z5721 u48 48) u112 112),Z1482,Z1482⟩,⟨Z2276,(R Z6731 u68 68),Z2276,Z2276⟩,⟨(R u127 Z3297 127),Z7356,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1733,(R (R Z5871 u48 48) u112 112),Z1733,Z1733⟩,⟨(R u113 Z2526 113),(R (R (R Z6876 u54 54) u68 68) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3538,(R (R Z7658 u54 54) u118 118),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,Z7693,(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R Z5009 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1796,(R Z6014 u68 68),Z1796,Z1796⟩,⟨(R u49 Z2551 49),Z6904,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z247,Z3826,(R (R (R Z7842 u54 54) u118 118) u122 122),Z247⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z5342 u86 86),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R u40 Z1928 40),Z6264,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2979,Z7049,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z426 1),(R Z4294 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,Z5608,Z1363,Z1363⟩,⟨Z2146,(R Z6600 u122 122),Z2146,Z2146⟩,⟨(R Z3201 u54 54),Z7228,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z659 79),Z4827,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1525 u26 26),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2339,(R (R Z6776 u68 68) u116 116),Z2339,Z2339⟩,⟨Z3373,(R (R Z7432 u54 54) u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R (R Z7725 u54 54) u118 118),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5045 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1822,Z6064,Z1822,Z1822⟩,⟨(R Z2669 u20 20),(R Z6931 u122 122),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z272,Z3868,Z272,Z272⟩,⟨Z1181,(R Z5368 u86 86),Z1181,Z1181⟩,⟨(R (R Z1976 u104 104) u118 118),Z6420,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3061 127),Z7107,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,Z4510,Z481,Z481⟩,⟨Z1401,(R (R Z5648 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2211,(R (R Z6683 u54 54) u118 118),Z2211,Z2211⟩,⟨(R u63 Z3244 63),(R Z7264 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,(R (R Z4879 u48 48) u112 112),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5811 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2366,(R (R Z6826 u68 68) u116 116),Z2366,Z2366⟩,⟨Z3451,Z7579,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,(R Z7758 u122 122),(R u1 Z103 1)⟩,⟨(R u84 Z949 84),(R (R Z5123 u48 48) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1846,Z6122,Z1846,Z1846⟩,⟨(R u63 Z2808 63),Z6987,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3971,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),(R (R Z5401 u86 86) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u40 Z2037 40),Z6474,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3096,(R Z7136 u122 122),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z550 79),(R Z4654 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1438 84),(R (R Z5683 u48 48) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2242,(R (R (R Z6712 u54 54) u118 118) u122 122),Z2242,Z2242⟩,⟨(R u127 Z3263 127),Z7302,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R (R Z4940 u76 76) u86 86),Z715,Z715⟩,⟨(R u88 Z1650 88),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6851 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3496,Z7639,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3735,(R Z7793 u122 122),(R Z167 u20 20)⟩,⟨Z1063,Z5155,Z1063,Z1063⟩,⟨Z1900,(R Z6166 u122 122),Z1900,Z1900⟩,⟨(R u40 Z2865 40),(R (R Z7025 u54 54) u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z354,(R (R Z4058 u76 76) u86 86),Z354,Z354⟩,⟨(R u90 Z1328 90),Z5486,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2122,Z6540,Z2122,Z2122⟩,⟨(R u127 Z3152 127),(R Z7169 u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z589,(R (R (R Z4747 u48 48) u76 76) u112 112),Z589,Z589⟩,⟨Z1494,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1494,Z1494⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6738 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3318,(R (R Z7368 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R Z4983 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1737,Z5930,Z1737,Z1737⟩,⟨(R u113 Z2530 113),(R (R (R (R Z6881 u54 54) u68 68) u116 116) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3543,Z7673,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,(R (R Z7680 u54 54) u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R Z4991 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1759 u106 106),(R Z5978 u68 68),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2535 113),Z6886,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,(R Z7814 u122 122),(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1911,Z6204,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z7030 u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u40 Z368 40),Z4146,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5505 u48 48) u112 112),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2134 u106 106),(R (R Z6562 u54 54) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),Z7180,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4766,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1500,(R (R Z5747 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2304,(R (R Z6747 u68 68) u122 122),Z2304,Z2304⟩,⟨Z3324,(R (R Z7390 u54 54) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R Z7702 u116 116),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1801,(R (R (R Z6024 u54 54) u68 68) u118 118),Z1801,Z1801⟩,⟨(R u49 Z2596 49),Z6909,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z256,Z3842,(R (R Z7847 u116 116) u122 122),Z256⟩,⟨(R Z1153 u24 24),(R Z5351 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1937 40),(R (R Z6287 u54 54) u118 118),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2990 u26 26),Z7062,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4306 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,Z5623,Z1375,Z1375⟩,⟨Z2151,(R (R Z6624 u54 54) u118 118),Z2151,Z2151⟩,⟨(R (R Z3224 u118 118) u122 122),Z7240,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z678,Z4857,Z678,Z678⟩,⟨(R u90 Z1532 90),(R (R Z5783 u48 48) u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2344,(R Z6788 u68 68),Z2344,Z2344⟩,⟨Z3397,(R Z7450 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R (R (R Z7730 u54 54) u116 116) u118 118),(R u65 Z68 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R (R Z5053 u48 48) u76 76) u112 112),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1828,(R Z6090 u116 116),Z1828,Z1828⟩,⟨Z2700,Z6959,Z2700,Z2700⟩⟩,⟨⟨Z284,Z3877,Z284,Z284⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5375 u86 86) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2015,(R Z6438 u116 116),Z2015,Z2015⟩,⟨Z3073,(R Z7117 u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u90 Z491 90),Z4542,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5654,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2219,(R (R Z6695 u54 54) u118 118),Z2219,Z2219⟩,⟨(R u127 Z3251 127),(R (R Z7281 u54 54) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,(R (R Z4899 u48 48) u112 112),Z704,Z704⟩,⟨Z1606,(R (R Z5824 u48 48) u112 112),Z1606,Z1606⟩,⟨Z2383,(R Z6835 u68 68),Z2383,Z2383⟩,⟨Z3458,(R (R Z7595 u54 54) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R Z7763 u116 116),(R u65 Z129 65)⟩,⟨Z969,Z5129,Z969,Z969⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6140,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2834 127),Z6996,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4002,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1277,Z1277⟩,⟨(R u40 Z2049 40),(R (R Z6486 u54 54) u118 118),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3120 u122 122),Z7158,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z562 u76 76),Z4706,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1468,(R (R Z5703 u48 48) u112 112),Z1468,Z1468⟩,⟨Z2251,(R Z6719 u68 68),Z2251,Z2251⟩,⟨(R u63 Z3269 63),(R (R Z7341 u54 54) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z720,(R (R (R Z4945 u76 76) u86 86) u106 106),Z720,Z720⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5858 u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),(R (R (R Z6861 u54 54) u68 68) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3517,Z7647,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z7684 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z5001 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1763 u106 106),(R Z5990 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2540 113),Z6895,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R (R Z7835 u54 54) u118 118),(R u65 Z227 65)⟩,⟨Z1081,(R (R Z5188 u48 48) u112 112),Z1081,Z1081⟩,⟨Z1919,(R (R Z6226 u54 54) u118 118),Z1919,Z1919⟩,⟨(R u113 Z2955 113),(R (R (R Z7036 u54 54) u118 118) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4174 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1343,(R (R Z5594 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2139,(R Z6568 u122 122),Z2139,Z2139⟩,⟨Z3177,Z7191,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z645 79),(R Z4790 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1508,Z5752,Z1508,Z1508⟩,⟨Z2326,(R Z6754 u68 68),Z2326,Z2326⟩,⟨Z3328,(R (R (R Z7397 u54 54) u118 118) u122 122),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R (R Z7710 u54 54) u118 118),(R u1 Z36 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5027 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1813,Z6032,Z1813,Z1813⟩,⟨(R u113 Z2632 113),(R Z6916 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z263,Z3849,(R (R (R Z7851 u54 54) u118 118) u122 122),Z263⟩,⟨(R u88 Z1159 88),(R (R Z5356 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1957,Z6310,Z1957,Z1957⟩,⟨(R u63 Z3037 63),(R Z7067 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4454 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,(R Z5633 u106 106),Z1388,Z1388⟩,⟨Z2155,(R (R Z6666 u54 54) u118 118),Z2155,Z2155⟩,⟨(R (R Z3228 u118 118) u122 122),Z7251,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z688,Z4866,Z688,Z688⟩,⟨(R u90 Z1539 90),(R (R Z5792 u48 48) u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2353,(R Z6813 u68 68),Z2353,Z2353⟩,⟨Z3418,(R (R Z7477 u54 54) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3670,(R Z7738 u116 116),(R Z87 u68 68)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z5078 u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1832,(R Z6098 u122 122),Z1832,Z1832⟩,⟨(R u113 Z2738 113),Z6972,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3881,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1247,(R (R Z5383 u86 86) u106 106),Z1247,Z1247⟩,⟨(R Z2027 u104 104),(R Z6446 u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3085,(R (R Z7126 u54 54) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z513 15),Z4578,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1424 90),Z5662,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2229,(R (R (R Z6701 u54 54) u116 116) u118 118),Z2229,Z2229⟩,⟨(R u127 Z3255 127),(R (R Z7288 u54 54) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,(R Z4910 u76 76),Z708,Z708⟩,⟨(R Z1630 u24 24),(R (R Z5834 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6842 u68 68),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3464,(R (R (R Z7630 u54 54) u116 116) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z150,Z3721,(R (R Z7767 u116 116) u122 122),Z150⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5138,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1885,Z6154,Z1885,Z1885⟩,⟨(R u127 Z2846 127),(R Z7006 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4030,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1316 90),(R (R Z5439 u48 48) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2084,Z6494,Z2084,Z2084⟩,⟨Z3124,(R Z7162 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z579,(R (R Z4714 u48 48) u112 112),Z579,Z579⟩,⟨Z1479,(R (R Z5713 u48 48) u112 112),Z1479,Z1479⟩,⟨Z2258,(R (R Z6728 u68 68) u116 116),Z2258,Z2258⟩,⟨(R u127 Z3292 127),Z7349,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4951 u76 76) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5865 u48 48) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2520 49),(R (R Z6873 u68 68) u122 122),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3531,(R Z7651 u122 122),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7689,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R (R Z5005 u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,(R Z6006 u68 68),Z1787,Z1787⟩,⟨(R u49 Z2545 49),(R Z6900 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3799,(R Z7839 u122 122),(R u65 Z238 65)⟩,⟨(R Z1097 u24 24),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z1924,Z6235,Z1924,Z1924⟩,⟨Z2966,Z7044,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z411 1),(R Z4282 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1356,(R (R Z5604 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2143,(R (R Z6594 u54 54) u118 118),Z2143,Z2143⟩,⟨(R Z3198 u54 54),Z7218,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),Z4804,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1515,(R (R Z5764 u48 48) u112 112),Z1515,Z1515⟩,⟨Z2330,(R Z6759 u68 68),Z2330,Z2330⟩,⟨Z3355,Z7423,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R Z7722 u122 122),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R u113 Z2636 113),Z6927,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨Z1167,(R Z5364 u86 86),Z1167,Z1167⟩,⟨(R Z1972 u104 104),(R (R Z6344 u54 54) u118 118),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3051 127),(R (R Z7080 u54 54) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z466,(R (R Z4498 u48 48) u112 112),Z466,Z466⟩,⟨Z1393,(R (R Z5639 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2189,(R Z6672 u122 122),Z2189,Z2189⟩,⟨(R u63 Z3237 63),(R Z7256 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,Z4874,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5802,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2357,(R Z6819 u68 68),Z2357,Z2357⟩,⟨Z3436,(R (R (R Z7486 u54 54) u116 116) u118 118),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,Z7755,(R u1 Z91 1)⟩,⟨(R Z940 u20 20),(R Z5086 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1836 40),Z6110,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2745 113),(R Z6979 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3886,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u90 Z1262 90),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u40 Z2033 40),Z6460,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3091,Z7133,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z524 15),Z4630,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5676 u48 48) u112 112),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2238,(R (R Z6706 u116 116) u122 122),Z2238,Z2238⟩,⟨(R u127 Z3259 127),Z7294,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z712,(R Z4919 u76 76),Z712,Z712⟩,⟨(R u88 Z1646 88),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R (R Z6846 u54 54) u68 68) u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3491,Z7635,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3727,(R Z7788 u116 116),(R Z164 u20 20)⟩,⟨Z1027,Z5147,Z1027,Z1027⟩,⟨Z1896,(R (R Z6162 u54 54) u118 118),Z1896,Z1896⟩,⟨(R u127 Z2852 127),(R (R Z7014 u54 54) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4042,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1322 90),(R (R Z5469 u48 48) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2108,(R Z6530 u122 122),Z2108,Z2108⟩,⟨(R u63 Z3139 63),(R Z7166 u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z586,(R Z4738 u76 76),Z586,Z586⟩,⟨Z1483,Z5723,Z1483,Z1483⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6733 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3299 127),(R Z7359 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4964 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1734,Z5872,Z1734,Z1734⟩,⟨(R u113 Z2527 113),(R (R Z6877 u68 68) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3539,Z7663,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R Z7694 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),(R Z5010 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,(R (R Z6018 u68 68) u116 116),Z1797,Z1797⟩,⟨(R u113 Z2577 113),Z6905,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z249,Z3828,(R Z7843 u116 116),Z249⟩,⟨Z1129,(R Z5343 u86 86),Z1129,Z1129⟩,⟨Z1929,Z6272,Z1929,Z1929⟩,⟨Z2982,(R Z7050 u116 116),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R (R Z5613 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2147,Z6608,Z2147,Z2147⟩,⟨(R Z3202 u54 54),Z7229,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4834 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1526 u26 26),(R Z5773 u106 106),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2340,(R (R (R Z6777 u54 54) u68 68) u118 118),Z2340,Z2340⟩,⟨Z3375,Z7439,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R Z7726 u122 122),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1824 40),Z6068,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2670 u20 20),Z6934,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z273,Z3873,Z273,Z273⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1977,Z6428,Z1977,Z1977⟩,⟨(R u127 Z3062 127),Z7108,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4522,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1404,(R (R Z5649 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2212,(R (R Z6684 u54 54) u118 118),Z2212,Z2212⟩,⟨(R u63 Z3247 63),(R Z7269 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,(R (R (R Z4885 u48 48) u106 106) u112 112),Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5812 u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2367,(R (R (R Z6827 u54 54) u68 68) u118 118),Z2367,Z2367⟩,⟨Z3452,Z7582,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7759,(R u1 Z104 1)⟩,⟨(R u84 Z950 84),Z5125,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6130,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z2811 63),(R Z6989 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3974 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u40 Z2040 40),Z6476,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3107,(R Z7142 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z5685,Z1447,Z1447⟩,⟨Z2244,(R Z6713 u68 68),Z2244,Z2244⟩,⟨Z3264,(R (R Z7305 u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z716,(R (R Z4941 u76 76) u86 86),Z716,Z716⟩,⟨(R u88 Z1652 88),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6853 u68 68) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3498,(R Z7640 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3739,(R (R (R Z7794 u54 54) u116 116) u118 118),Z194⟩,⟨Z1064,Z5156,Z1064,Z1064⟩,⟨Z1901,(R Z6168 u122 122),Z1901,Z1901⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7026 u122 122),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4078 u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u90 Z1331 90),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2125,Z6548,Z2125,Z2125⟩,⟨(R u127 Z3153 127),(R (R (R Z7170 u54 54) u116 116) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z590,(R Z4749 u76 76),Z590,Z590⟩,⟨Z1495,(R Z5736 u106 106),Z1495,Z1495⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6742 u68 68),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3319,(R Z7369 u122 122),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1750,(R Z5958 u68 68),Z1750,Z1750⟩,⟨(R u113 Z2531 113),(R (R (R Z6882 u68 68) u116 116) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3553,Z7674,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R Z7681 u122 122),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4992 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1760 u106 106),(R Z5982 u68 68),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2536 113),Z6888,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R (R (R Z7815 u54 54) u116 116) u118 118),(R u65 Z221 65)⟩,⟨(R Z1072 u86 86),(R (R Z5179 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1912,Z6216,Z1912,Z1912⟩,⟨(R u49 Z2932 49),(R (R Z7032 u54 54) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z371 40),Z4158,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5588,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2135,(R (R Z6563 u54 54) u118 118),Z2135,Z2135⟩,⟨(R u127 Z3165 127),Z7182,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4767,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1502,(R (R Z5748 u48 48) u112 112),Z1502,Z1502⟩,⟨Z2313,(R Z6748 u68 68),Z2313,Z2313⟩,⟨Z3325,(R (R Z7393 u54 54) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,(R (R Z7703 u54 54) u118 118),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),(R Z5019 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1808,(R (R Z6026 u68 68) u122 122),Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6912,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z258,Z3843,(R (R (R Z7848 u54 54) u118 118) u122 122),Z258⟩,⟨(R Z1154 u24 24),(R Z5352 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1939 40),(R (R Z6288 u54 54) u118 118),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z3018,Z7064,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R Z4310 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5624,Z1381,Z1381⟩,⟨Z2152,(R Z6626 u122 122),Z2152,Z2152⟩,⟨(R (R Z3225 u118 118) u122 122),Z7243,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z680,Z4858,Z680,Z680⟩,⟨(R u90 Z1533 90),(R (R Z5784 u48 48) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2345,(R (R Z6790 u68 68) u116 116),Z2345,Z2345⟩,⟨Z3412,(R (R Z7451 u54 54) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,(R (R Z7731 u116 116) u122 122),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R Z5054 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z1829 40),(R (R Z6094 u54 54) u118 118),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2712 49),Z6960,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z286,Z3878,Z286,Z286⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2016,(R (R Z6442 u54 54) u118 118),Z2016,Z2016⟩,⟨Z3079,Z7118,Z3079,Z3079⟩⟩,⟨⟨(R u90 Z502 90),Z4550,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5658,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2223,(R (R Z6696 u54 54) u118 118),Z2223,Z2223⟩,⟨(R u127 Z3252 127),(R Z7282 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,(R (R Z4900 u48 48) u112 112),Z705,Z705⟩,⟨(R Z1627 u24 24),(R (R Z5828 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2384,(R (R Z6836 u68 68) u116 116),Z2384,Z2384⟩,⟨Z3460,(R (R Z7603 u54 54) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R (R Z7764 u54 54) u118 118),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5134 u48 48) u112 112),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6146,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6998 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4006,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1280,(R Z5415 u86 86),Z1280,Z1280⟩,⟨(R (R u40 Z2051 40) u48 48),(R (R Z6488 u54 54) u118 118),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7159,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z567,(R (R Z4709 u48 48) u112 112),Z567,Z567⟩,⟨Z1470,(R (R Z5704 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2252,(R Z6720 u68 68),Z2252,Z2252⟩,⟨(R u63 Z3271 63),Z7343,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z721,(R (R Z4947 u76 76) u86 86),Z721,Z721⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5859 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2511 49),(R Z6870 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3527,Z7648,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R (R (R Z7685 u54 54) u116 116) u118 118),(R u1 Z15 1)⟩,⟨(R u79 Z751 79),(R Z5002 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z5991 u68 68),Z1765,Z1765⟩,⟨Z2541,Z6896,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R Z7836 u122 122),(R u65 Z232 65)⟩,⟨Z1082,(R (R Z5189 u48 48) u112 112),Z1082,Z1082⟩,⟨Z1920,(R (R Z6227 u54 54) u118 118),Z1920,Z1920⟩,⟨(R u113 Z2956 113),Z7037,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4186,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1344,Z5598,Z1344,Z1344⟩,⟨Z2140,Z6572,Z2140,Z2140⟩,⟨Z3183,Z7193,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4792 u86 86) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1509,(R Z5754 u106 106),Z1509,Z1509⟩,⟨Z2327,(R Z6755 u68 68),Z2327,Z2327⟩,⟨Z3351,Z7411,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z7719,(R u1 Z37 1)⟩,⟨Z811,(R Z5028 u76 76),Z811,Z811⟩,⟨Z1814,Z6040,Z1814,Z1814⟩,⟨(R u113 Z2633 113),Z6920,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z264,Z3854,(R (R (R (R Z7852 u54 54) u116 116) u118 118) u122 122),Z264⟩,⟨(R u88 Z1161 88),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1959,(R Z6338 u116 116),Z1959,Z1959⟩,⟨(R u127 Z3045 127),Z7070,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4466,Z455,Z455⟩,⟨Z1389,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1389,Z1389⟩,⟨Z2156,(R (R Z6667 u54 54) u118 118),Z2156,Z2156⟩,⟨(R (R Z3229 u118 118) u122 122),Z7252,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z689,Z4868,Z689,Z689⟩,⟨Z1542,(R Z5796 u106 106),Z1542,Z1542⟩,⟨Z2354,(R (R Z6815 u68 68) u116 116),Z2354,Z2354⟩,⟨Z3420,(R (R Z7481 u54 54) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3686,(R (R Z7739 u54 54) u118 118),Z88⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z5079 u86 86),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1833,(R Z6100 u122 122),Z1833,Z1833⟩,⟨(R u113 Z2739 113),Z6973,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z295,Z3882,Z295,Z295⟩,⟨(R Z1257 u26 26),(R (R (R Z5386 u48 48) u86 86) u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2028 u104 104),Z6452,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3086,(R Z7127 u122 122),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4606 u48 48) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1425 84),(R (R Z5668 u48 48) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2230,(R (R (R Z6702 u54 54) u116 116) u118 118),Z2230,Z2230⟩,⟨(R u127 Z3256 127),(R Z7289 u122 122),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z709,(R Z4911 u76 76),Z709,Z709⟩,⟨(R Z1631 u24 24),Z5837,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6843 u68 68),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3465,(R (R (R Z7632 u54 54) u118 118) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3722,(R (R (R Z7768 u54 54) u118 118) u122 122),Z152⟩,⟨Z1023,Z5139,Z1023,Z1023⟩,⟨Z1892,Z6156,Z1892,Z1892⟩,⟨(R u127 Z2847 127),(R (R Z7007 u54 54) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4033 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1317 90),(R (R Z5450 u48 48) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2087,Z6512,Z2087,Z2087⟩,⟨(R u63 Z3127 63),Z7163,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z580,(R (R Z4718 u48 48) u112 112),Z580,Z580⟩,⟨Z1480,Z5715,Z1480,Z1480⟩,⟨Z2262,(R (R (R Z6729 u54 54) u68 68) u118 118),Z2262,Z2262⟩,⟨(R u127 Z3294 127),(R (R Z7351 u54 54) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4955 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5869 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6874 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3533,Z7656,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7691,(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z5007 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,(R Z6008 u68 68),Z1788,Z1788⟩,⟨(R u49 Z2549 49),Z6901,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R (R (R Z7840 u54 54) u116 116) u118 118),(R u65 Z239 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R Z5340 u86 86),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u40 Z1925 40),Z6248,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2976,Z7047,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4286 u86 86) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,Z5605,Z1361,Z1361⟩,⟨Z2144,(R (R Z6595 u54 54) u118 118),Z2144,Z2144⟩,⟨(R Z3199 u54 54),(R (R Z7225 u54 54) u118 118),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),Z4808,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5768 u106 106),Z1516,Z1516⟩,⟨Z2331,(R (R (R Z6762 u54 54) u68 68) u118 118),Z2331,Z2331⟩,⟨Z3357,Z7424,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,Z7723,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5040 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1819 40),Z6056,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2645 u116 116),(R Z6929 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨Z1168,(R (R Z5366 u86 86) u106 106),Z1168,Z1168⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6346 u122 122),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3056 127),(R Z7104 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z472,Z4502,Z472,Z472⟩,⟨Z1394,(R (R Z5643 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2191,(R Z6680 u116 116),Z2191,Z2191⟩,⟨(R u63 Z3238 63),Z7257,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,Z4877,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5803 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2358,(R Z6820 u68 68),Z2358,Z2358⟩,⟨Z3437,(R (R (R Z7488 u54 54) u118 118) u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R Z7756 u116 116),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),(R (R Z5098 u48 48) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1837 40),Z6118,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2750 u118 118),(R (R Z6980 u54 54) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z299 u86 86),Z3895,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u90 Z1264 90),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u40 Z2034 40),Z6470,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3093,(R Z7134 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4634 u48 48) u112 112),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1433 90),Z5679,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2240,(R (R (R Z6710 u54 54) u118 118) u122 122),Z2240,Z2240⟩,⟨(R u127 Z3260 127),Z7295,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z713,(R Z4920 u76 76),Z713,Z713⟩,⟨(R u88 Z1647 88),(R Z5845 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2401,(R (R Z6847 u68 68) u122 122),Z2401,Z2401⟩,⟨Z3493,Z7637,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3730,(R (R Z7789 u54 54) u118 118),(R Z165 u20 20)⟩,⟨Z1046,(R Z5150 u106 106),Z1046,Z1046⟩,⟨Z1897,(R (R Z6163 u54 54) u118 118),Z1897,Z1897⟩,⟨Z2855,(R Z7015 u122 122),Z2855,Z2855⟩⟩,⟨⟨Z349,Z4046,Z349,Z349⟩,⟨(R u90 Z1325 90),(R (R Z5477 u48 48) u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2109,(R Z6532 u122 122),Z2109,Z2109⟩,⟨(R u63 Z3140 63),(R Z7167 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z587,(R Z4740 u76 76),Z587,Z587⟩,⟨Z1490,Z5724,Z1490,Z1490⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6736 u68 68),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3316 u112 112),(R (R Z7360 u54 54) u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4981 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1735,Z5882,Z1735,Z1735⟩,⟨(R u113 Z2528 113),(R (R (R Z6879 u54 54) u68 68) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3540,(R Z7664 u116 116),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R (R Z7695 u54 54) u118 118),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),(R Z5011 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1798,(R (R Z6019 u68 68) u116 116),Z1798,Z1798⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),Z6906,(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z250,Z3829,(R (R Z7844 u54 54) u118 118),Z250⟩,⟨Z1142,(R (R Z5345 u86 86) u106 106),Z1142,Z1142⟩,⟨Z1931,Z6276,Z1931,Z1931⟩,⟨Z2986,(R (R Z7051 u54 54) u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4299 u48 48) u86 86) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,Z5615,Z1366,Z1366⟩,⟨Z2148,Z6612,Z2148,Z2148⟩,⟨(R Z3203 u54 54),Z7232,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z669,Z4836,Z669,Z669⟩,⟨(R u90 Z1527 90),(R (R Z5775 u48 48) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2341,(R Z6781 u68 68),Z2341,Z2341⟩,⟨Z3378,Z7440,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R Z7727 u116 116),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5048 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1825 40),Z6078,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2671 u20 20),Z6935,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z275,Z3874,Z275,Z275⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5370 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z1978 40),Z6432,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3063 127),Z7112,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4526 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1413,Z5650,Z1413,Z1413⟩,⟨Z2214,(R Z6688 u122 122),Z2214,Z2214⟩,⟨(R u127 Z3248 127),(R (R Z7270 u54 54) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,(R (R Z4890 u48 48) u112 112),Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5813 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2368,(R Z6829 u68 68),Z2368,Z2368⟩,⟨Z3454,Z7584,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,(R Z7760 u116 116),(R u65 Z126 65)⟩,⟨(R u84 Z951 84),Z5126,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6132,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6990 u54 54) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3978,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1271 90),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u40 Z2042 40),Z6478,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3116,(R (R Z7143 u54 54) u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z555 79),(R Z4670 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1452,Z1452⟩,⟨Z2245,(R Z6714 u68 68),Z2245,Z2245⟩,⟨(R u63 Z3265 63),Z7322,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,(R (R Z4942 u76 76) u86 86),Z717,Z717⟩,⟨Z1655,(R Z5852 u106 106),Z1655,Z1655⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6854 u54 54) u68 68) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3500,(R (R Z7641 u54 54) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3745,(R (R (R Z7796 u54 54) u118 118) u122 122),(R u1 Z200 1)⟩,⟨Z1065,(R Z5158 u106 106),Z1065,Z1065⟩,⟨Z1905,Z6188,Z1905,Z1905⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7027,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4102 u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u90 Z1335 90),(R (R Z5495 u48 48) u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2130 u106 106),Z6552,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3154 127),(R (R Z7171 u116 116) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z591,Z4757,Z591,Z591⟩,⟨Z1496,(R Z5737 u106 106),Z1496,Z1496⟩,⟨Z2295,(R Z6743 u68 68),Z2295,Z2295⟩,⟨Z3320,Z7372,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R Z4988 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1751,(R Z5960 u68 68),Z1751,Z1751⟩,⟨(R u113 Z2532 113),(R (R (R (R Z6883 u54 54) u68 68) u118 118) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3555,(R (R Z7676 u54 54) u118 118),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38245 ok38245)
